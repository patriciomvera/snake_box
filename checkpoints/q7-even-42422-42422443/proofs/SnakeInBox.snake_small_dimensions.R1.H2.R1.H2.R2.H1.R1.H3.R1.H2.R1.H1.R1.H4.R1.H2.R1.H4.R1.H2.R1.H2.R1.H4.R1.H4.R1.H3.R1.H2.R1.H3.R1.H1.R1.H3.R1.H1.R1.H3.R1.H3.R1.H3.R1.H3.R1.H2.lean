import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s29486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300893047848976) (lf 57349) (lf 57349)) (node (lf 32438747488267) (lf 8855301942174068244526) (lf 32438747488267) (lf 32438747488267)) (node (lf 61028331806795) (lf 1004418176765280294) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880243) (lf 8117450179329202356244) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 112163071483968) (lf 11476770955) (lf 11476770955)) (node (lf 3557187621) (lf 7896107283534492270646) (lf 3557187621) (lf 3557187621)) (node (lf 12618104419557713788998) (lf 1004423677678944344) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389501021) (lf 972886377069330468) (lf 8389501021) (lf 8389501021))) (node (node (lf 14161207443) (lf 7379508356586416799760) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998013082) (lf 981894675970031688) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876645) (lf 93463857414152) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 1098971775352045610) (lf 3440913) (lf 3440913))) (node (node (lf 221199) (lf 864790088797028376) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 134155384815624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 666609717644263436) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 945863680867319876) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335431) (lf 102265520603160) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 819754093865517108) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 1004421476105519154) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549813) (lf 9003001981259928535060) (lf 16980549813) (lf 16980549813))) (node (node (lf 112709673787531) (lf 927851487487967304) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740181) (lf 7379562422871689527354) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603593) (lf 882782497342062600) (lf 48934106603593) (lf 48934106603593)) (node (lf 1056879) (lf 990907372917112868) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 918836588229115920) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 1135039061183922288) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 101160438923272) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 9003001997752602951730) (lf 3260709) (lf 3260709))) (node (node (lf 1564815) (lf 102260219002904) (lf 1564815) (lf 1564815)) (node (lf 48933166948361) (lf 122605478903828) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726093) (lf 7453313345080875483148) (lf 15906726093) (lf 15906726093)) (node (lf 3539291) (lf 972888576092667978) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 837765199141748782) (lf 2483200005) (lf 2483200005)) (node (lf 16174669969) (lf 7600959377255090946100) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020455122562727954) (lf 1004418178778546244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 882798990016725028) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 117660831105108) (lf 5301723147) (lf 5301723147)) (node (lf 101717107859607) (lf 900825484228100160) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191309338) (lf 990873288056143880) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023615) (lf 7453286337776762372134) (lf 2023615) (lf 2023615))) (node (node (lf 48932092846089) (lf 9298059812248247402512) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 108857020432392) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 909828286778523704) (lf 3424567) (lf 3424567))) (node (node (lf 417827) (lf 1135017065582231576) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 122606686879780) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 1062926485121990668) (lf 7584210991) (lf 7584210991)) (node (lf 3260781) (lf 1099008059235991632) (lf 3260781) (lf 3260781)))) (node (node (node (lf 891803995751956615) (lf 112162401181750) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 100617462112403) (lf 963869282075836468) (lf 100617462112403) (lf 100617462112403)) (node (lf 46734814781461) (lf 111063493050442) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 101160438923300) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389081661512728588) (lf 79170474541072) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825639449) (lf 8855401031261475225664) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766861) (lf 129749620129800) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 8117540261217354580006) (lf 3162371) (lf 3162371))) (node (node (lf 14832328853) (lf 8855401004873196158992) (lf 14832328853) (lf 14832328853)) (node (lf 47834058006599) (lf 122608700391432) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161893) (lf 990907372917112840) (lf 7584161893) (lf 7584161893)) (node (lf 3195205) (lf 9003002001051137835064) (lf 3195205) (lf 3195205))) (node (node (lf 1035923583015338118) (lf 1135024762163740696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 122609640030244) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323242064) (lf 7748380189865518874644) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3449251)))) (node (node (node (node (lf 548869) (lf 864770297587589136) (lf 548869) (lf 548869)) (node (lf 10994736874783047434250) (lf 112161863663662) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 122606687420454) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 9002920916466635718676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 105564055699520) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 963882482657837110) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 122610311299164) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067180253) (lf 945866977925742628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7748434236364146507923) (lf 7896017190651223769104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140533) (lf 8855401035659521736776) (lf 8389140533) (lf 8389140533)) (node (lf 942115) (lf 1098971775351734280) (lf 942115) (lf 942115)) (node (lf 3178773) (lf 828760193340211250) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 981883680853491736) (lf 1319067) (lf 1319067)) (node (lf 57729259987013) (lf 1004393985764278284) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930661) (lf 882782497342259212) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293523) (lf 8707836088069808390212) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597579) (lf 109964249595928) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 918836590645035060) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965201) (lf 1099000916571226162) (lf 7583965201) (lf 7583965201)) (node (lf 7986896983) (lf 801731996492808228) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731940485) (lf 981894683016511560) (lf 9731940485) (lf 9731940485)) (node (lf 101167217918100) (lf 918844287629197370) (lf 101167217918100) (lf 101167217918100)) (node (lf 48934106505241) (lf 990868890009567240) (lf 48934106505241) (lf 48934106505241)) (node (lf 14093889000144529899582) (lf 990910671452045348) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3691175943) (lf 918839886764048400) (lf 3691175943) (lf 3691175943)) (node (lf 12953526433) (lf 1135020364117213262) (lf 12953526433) (lf 12953526433)) (node (lf 1597603) (lf 101162049536008) (lf 1597603) (lf 1597603)) (node (lf 3424553) (lf 7748515317645549535288) (lf 3424553) (lf 3424553))) (node (node (lf 2214797329) (lf 112163071459352) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874249) (lf 1004410478975811604) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091597) (lf 7748515293456293724172) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440993) (lf 990907372917112912) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 112161864310830) (lf 13221601413) (lf 13221601413)) (node (lf 16174817425) (lf 8855337974269622157364) (lf 16174817425) (lf 16174817425)) (node (lf 981902380672499858) (lf 122608700686404) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248985305) (lf 93465468026916) (lf 17248985305) (lf 17248985305))) (node (node (lf 9731956871) (lf 1135024764781297750) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 927853686309896256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 91262015537160) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 7969822193439333613606) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252196339615170568) (lf 981896878617214992) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926681115941660810297348) (lf 105013292728328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134156258156740) (lf 945866977925742600) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244349) (lf 101162049732664) (lf 3244349) (lf 3244349))) (node (node (lf 3557072901) (lf 119860458373144) (lf 3557072901) (lf 3557072901)) (node (lf 12175328519691862294538) (lf 122607492284452) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 828743699055018004) (lf 16175194319) (lf 16175194319)) (node (lf 3375473) (lf 9003002015344788996178) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1677795333) (lf 864793393975787578) (lf 1677795333) (lf 1677795333)) (node (lf 102816619585683) (lf 8855401024664405458996) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 122609640030288) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599003) (lf 1062950674377408548) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715085) (lf 1134986279256260624) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 9298239982621621616704) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944780) (lf 828753594659684360) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227907) (lf 1098969576328986662) (lf 3227907) (lf 3227907))) (node (node (lf 14832377997) (lf 810743593928343576) (lf 14832377997) (lf 14832377997)) (node (lf 118211393167559) (lf 122609103093768) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 990910671452045320) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 7969885260326791331908) (lf 3342661) (lf 3342661))) (node (node (lf 2617548809) (lf 7084360467899201519662) (lf 2617548809) (lf 2617548809)) (node (lf 130306960629957) (lf 122610311200804) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248952557) (lf 7231925398996240449556) (lf 17248952557) (lf 17248952557)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827137522073616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 981880382318870574) (lf 15772016811) (lf 15772016811)) (node (lf 1071978770998051014) (lf 891817740988891178) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936101522781798452) (lf 81370840432660) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1206973497100812292) (lf 981890282822516800) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852204085) (lf 8855364996966898057270) (lf 7852204085) (lf 7852204085)) (node (lf 135804116164807) (lf 129757338239080) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 1098989367538040868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46732801155093) (lf 7084369458605781860368) (lf 46732801155093) (lf 46732801155093)) (node (lf 173731159162932) (lf 113263388557390) (lf 173731159162932) (lf 173731159162932)) (node (lf 1990885) (lf 97861903990792) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 9002893911361545863218) (lf 3424537) (lf 3424537))) (node (node (lf 1826977) (lf 900819985864507416) (lf 1826977) (lf 1826977)) (node (lf 44535120453641) (lf 122604942393356) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639378441600868458) (lf 990868890009763852) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408215) (lf 1062957271447568452) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 117658683621400) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 918839889179967540) (lf 11745419407) (lf 11745419407)) (node (lf 47834460741651) (lf 1004418177973239864) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023667) (lf 91264834125860) (lf 2023667) (lf 2023667))) (node (node (lf 1155205) (lf 113263389204558) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 9298059835337991585850) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 747678904554258440) (lf 5973286937) (lf 5973286937)) (node (lf 2105567) (lf 1098999263142838308) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 8043645186436697161744) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 9298239990318203011150) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 909834881834975240) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 9002893914660080746552) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 981890277923356696) (lf 270353) (lf 270353)) (node (lf 99135754527527676485861384) (lf 1004418175557320724) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980484325) (lf 945832893065330700) (lf 16980484325) (lf 16980484325)) (node (lf 3539297) (lf 118754235842640) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617319431) (lf 878307492533633076) (lf 2617319431) (lf 2617319431)) (node (lf 63225610018867) (lf 963882482523619380) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133264076883) (lf 108864469794886) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753999134936) (lf 97861903990820) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 13892706443) (lf 783705503086870544) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1135019269169315904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 107756703219720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 7969876236634862157862) (lf 1056881) (lf 1056881))) (node (node (lf 6107389979) (lf 7896134284241535614992) (lf 6107389979) (lf 6107389979)) (node (lf 125907571875973) (lf 105014500835336) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 1098989367538040840) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 8117513249515194957880) (lf 3350935) (lf 3350935))) (node (node (lf 3691372583) (lf 963883575726948376) (lf 3691372583) (lf 3691372583)) (node (lf 129206509461643) (lf 122608700391460) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 81369229459476) (lf 16040911055) (lf 16040911055)) (node (lf 3482023) (lf 9003002018643323879512) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899151881) (lf 927843788759089210) (lf 4899151881) (lf 4899151881)) (node (lf 8929061901273753084066) (lf 7379535399074901999670) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045637) (lf 14966128720) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 107757508788260) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 918829991159250960) (lf 5570207763) (lf 5570207763)) (node (lf 3959840811) (lf 1080976074177642568) (lf 3959840811) (lf 3959840811)) (node (lf 6241853521) (lf 945847186716147720) (lf 6241853521) (lf 6241853521)) (node (lf 3318163) (lf 828755796904312874) (lf 3318163) (lf 3318163))) (node (node (lf 120957017735316) (lf 112161863352344) (lf 120957017735316) (lf 120957017735316)) (node (lf 118210990497927) (lf 118760074313736) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 120953259130888) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 7969903274725300846660) (lf 3342663) (lf 3342663))) (node (node (lf 7046750217) (lf 918834391219093550) (lf 7046750217) (lf 7046750217)) (node (lf 1062970472097464516) (lf 129757338239012) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679219) (lf 801722104512135188) (lf 7852679219) (lf 7852679219)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 95660598911000) (lf 1335429) (lf 1335429)) (node (lf 1941675) (lf 6863008549512073887796) (lf 1941675) (lf 1941675)) (node (lf 8781650092016033906830) (lf 882810542271004722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101521842143284) (lf 945837292588253204) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 147335430619140) (lf 1080971125838446656) (lf 147335430619140) (lf 147335430619140)) (node (lf 3557072917) (lf 1135007169977679926) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061472918) (lf 666609712007053320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548161054703836) (lf 6979977252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12147925139) (lf 8855256889685120040976) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 131955086458964) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1098976173398310920) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 7969939293626715226162) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 1135007169977434136) (lf 1826971) (lf 1826971)) (node (lf 48933703852101) (lf 105012756545548) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057873101) (lf 7231871351402665394188) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391835) (lf 108858631127110) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 138549404860440) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 8043645206227906461748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 1099000916973879352) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 91266444738596) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973579) (lf 113255335444515) (lf 1140973579) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 963872580610719802) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 882786895388639240) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 6567806593440074252326) (lf 2056415) (lf 2056415))) (node (node (lf 48929945346069) (lf 7600959357463881646096) (lf 48929945346069) (lf 48929945346069)) (node (lf 1614019) (lf 1080983764853276756) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 990899676335603720) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 909828285167910968) (lf 3162419) (lf 3162419))) (node (node (lf 1335331) (lf 927851479636181016) (lf 1335331) (lf 1335331)) (node (lf 13490503876) (lf 122605479460884) (lf 13490503876) (lf 13490503876)) (node (lf 1957999) (lf 9002956940865608237068) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 1062970465587003472) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 1080971125033140276) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 927840484922605620) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995625029) (lf 122609103142986) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753998905528) (lf 97863514603556) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 7600842263877932630150) (lf 864770297587499024) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 963875879145603136) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869909) (lf 115454224138248) (lf 6241869909) (lf 6241869909)) (node (lf 17249050865) (lf 7748542329347709157414) (lf 17249050865) (lf 17249050865))) (node (node (lf 1794203) (lf 963849490866536464) (lf 1794203) (lf 1794203)) (node (lf 8412634141899923931268) (lf 105015306240008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 6979977224) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 972878681561825336) (lf 3506497) (lf 3506497))) (node (node (lf 127005875364007) (lf 119852807913496) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 122609103093796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 81370840072212) (lf 1974385) (lf 1974385)) (node (lf 3277173) (lf 1099008059235991656) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033271307) (lf 1135009371618508858) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 864791189650931766) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 115461539561554) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 107759119400996) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 9297942718657935556624) (lf 10403094675) (lf 10403094675)) (node (lf 138001260044443) (lf 8043708267617806041160) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585337443753328672) (lf 1062940778772611080) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3260685) (lf 9002893906963499352106) (lf 3260685) (lf 3260685))) (node (node (lf 270363) (lf 1080959575597105176) (lf 270363) (lf 270363)) (node (lf 8486466157489772093634) (lf 14966128648) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 1099008059235991560) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 107759119499332) (lf 3195211) (lf 3195211))) (node (node (lf 7046897673) (lf 8043618181331607306286) (lf 7046897673) (lf 7046897673)) (node (lf 8707854107422429315212) (lf 1004403883113906214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147)) (lf 107212047581200))))) (node (node (node (node (node (lf 90117) (lf 819744752043212816) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 918844286823890990) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920481182758551622) (lf 1004421475300212774) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16846315731) (lf 882786897804951572) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 112163273834560) (lf 13624254603) (lf 13624254603)) (node (lf 3557187605) (lf 8855337975369133785142) (lf 3557187605) (lf 3557187605)) (node (lf 12617969311018801217558) (lf 118760074444888) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 114852675792889672658419804) (lf 108858631045156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013756563) (lf 918833289694183440) (lf 12013756563) (lf 12013756563)) (node (lf 4362559541) (lf 1080973869248577608) (lf 4362559541) (lf 4362559541)) (node (lf 942181) (lf 945849385739436040) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 945849387216158762) (lf 3457297) (lf 3457297))) (node (node (lf 188431) (lf 900818886352863256) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 1004384090159480844) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 9002677717688710758412) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 9002956971651933814852) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597575) (lf 105557411520536) (lf 1597575) (lf 1597575)) (node (lf 11142112669538808283150) (lf 8855256909476329340980) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583965257) (lf 1004423675128807474) (lf 7583965257) (lf 7583965257)) (node (lf 16443547829) (lf 1062930883168501780) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155211) (lf 109964249694280) (lf 1155211) (lf 1155211)) (node (lf 134702591025331) (lf 918839889582620730) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106603545) (lf 76971182751752) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007735) (lf 115455700910116) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 837748701165731856) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 963883575726997582) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 945857082320945160) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 1098976173398753330) (lf 3309861) (lf 3309861))) (node (node (lf 1826959) (lf 963872580610506776) (lf 1826959) (lf 1826959)) (node (lf 57729259970569) (lf 1004393986301149204) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 828739302619283468) (lf 139104396091621) (lf 139104396091621)) (node (lf 3318163) (lf 990902974870585418) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 864786796906020910) (lf 4630683653) (lf 4630683653)) (node (lf 1581201) (lf 900818887158333492) (lf 1581201) (lf 1581201)) (node (lf 102158438020456222074355730) (lf 1004421477313478724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896665) (lf 93463857414180) (lf 16577896665) (lf 16577896665))) (node (node (lf 5301723143) (lf 131954482479188) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669479) (lf 8043681241621995257920) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 81370839941128) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 801732000116785190) (lf 1958111) (lf 1958111))) (node (node (lf 84626873552489231146975240) (lf 927853683088670736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11953940565910847266882) (lf 14966128703) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443613413) (lf 972886377069330440) (lf 16443613413) (lf 16443613413)) (node (lf 3473719) (lf 945857082321141816) (lf 3473719) (lf 3473719))) (node (node (lf 1368227) (lf 113263388508184) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 105014769303588) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 1098955282677825548) (lf 7449731119) (lf 7449731119)) (node (lf 3309933) (lf 8117540285406610391122) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1140924423) (lf 1080963977066709046) (lf 1140924423) (lf 1140924423)) (node (lf 133602945179827) (lf 981883680853753908) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 122609103339594) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 972878680487821348) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389081661512728584) (lf 963849490866044944) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4362543129) (lf 9298122889031309770816) (lf 4362543129) (lf 4362543129)) (node (lf 14832853197) (lf 134148203511816) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 972868785957175334) (lf 3187075) (lf 3187075))) (node (node (lf 14832328845) (lf 9298122862643030704144) (lf 14832328845) (lf 14832328845)) (node (lf 98531217785703672605851654) (lf 108864469516296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 115455700910088) (lf 7047258185) (lf 7047258185)) (node (lf 3227973) (lf 1062950674377801784) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 1080983764853276696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629963) (lf 118760074313764) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132323209296) (lf 747678908983590932) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3187075)))) (node (node (node (node (lf 90119) (lf 864780748316999696) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 1135019267961356334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 1062972118746890278) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 945837291111841812) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 107215269298240) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 1080976072969682998) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 1062972122370768988) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719069) (lf 972888576092618788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 8043591143241168617488) (lf 1220629) (lf 1220629)) (node (lf 173727132631092) (lf 8855419050058031251528) (lf 173727132631092) (lf 173727132631092)) (node (lf 106994141370981130044981282) (lf 828760191729549320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 828760194950823986) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 1080962874132037656) (lf 1319063) (lf 1319063)) (node (lf 40136939708425) (lf 1004400582834143244) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 909804095509135372) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 9002983993249698086980) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335443) (lf 13691543576) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 837768492375031860) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1004411580903374904) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 828753594659684388) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187981) (lf 1080973874818842696) (lf 1187981) (lf 1187981)) (node (lf 134152768102578) (lf 900822185693216826) (lf 134152768102578) (lf 134152768102578)) (node (lf 5973385289) (lf 76972793364488) (lf 5973385289) (lf 5973385289)) (node (lf 2105595) (lf 118754235842596) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 7600923328666862616592) (lf 5838921751) (lf 5838921751)) (node (lf 17248559289) (lf 8855401038958056620110) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 1062950674377408520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 7969876246530466807864) (lf 3162411) (lf 3162411))) (node (node (lf 4362346521) (lf 927847081589604376) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745161) (lf 1004411578487455764) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980517101) (lf 7969876222341210996748) (lf 16980517101) (lf 16980517101)) (node (lf 3473761) (lf 115455700910160) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 1080971124630487086) (lf 13221666949) (lf 13221666949)) (node (lf 131954281660560) (lf 9298059832039456702516) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 1099000917779185732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248985273) (lf 1098971775351734308) (lf 17248985273) (lf 17248985273))) (node (node (lf 11745239183) (lf 1080983770423492698) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 112163071623232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 93461307228168) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067569) (lf 828753597881057318) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210760) (lf 1080976070419546128) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953940565910645915652) (lf 122605478772744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 972888576092618760) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 1062950674377605176) (lf 3277117) (lf 3277117))) (node (node (lf 6778429477) (lf 131955086458904) (lf 6778429477) (lf 6778429477)) (node (lf 120410416455883) (lf 105015708942372) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 882786895388770324) (lf 16175194287) (lf 16175194287)) (node (lf 3408241) (lf 1062964968028962898) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1677860873) (lf 878307492936286266) (lf 1677860873) (lf 1677860873)) (node (lf 133603213631667) (lf 8855419039062914973748) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610181) (lf 122610042732624) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980598971) (lf 1098979471933243428) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170764) (lf 6641611572038928285712) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953526453) (lf 927853686846767176) (lf 12953526453) (lf 12953526453)) (node (lf 1827035) (lf 882796790993436680) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 7231952432688632627242) (lf 3252619) (lf 3252619))) (node (node (lf 14832279693) (lf 819750793317302296) (lf 14832279693) (lf 14832279693)) (node (lf 127007486189767) (lf 12818448392) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449976939) (lf 118754235842568) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 891820485338775620) (lf 3162439) (lf 3162439))) (node (node (lf 7046750245) (lf 7379508373079091216430) (lf 7046750245) (lf 7046750245)) (node (lf 121509793800333) (lf 12818645028) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663541484) (lf 801722102901522452) (lf 140753663541484) (lf 140753663541484)) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 112161125957648) (lf 1106053) (lf 1106053)) (node (lf 15772115115) (lf 1080959575597416494) (lf 15772115115) (lf 15772115115)) (node (lf 999912930287337614) (lf 105014769811498) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936101522781667380) (lf 1098959680724140052) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1206973497100812292) (lf 981890277923381312) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339638464533) (lf 963870381587464246) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 134153237332072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975724) (lf 115454224498724) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182836929063844724740) (lf 7379517363785671557136) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 173731159212084) (lf 1080977173957705806) (lf 173731159212084) (lf 173731159212084)) (node (lf 1876163) (lf 972875381952888840) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 972875381953134642) (lf 3473689) (lf 3473689))) (node (node (lf 1269911) (lf 112162400288792) (lf 1269911) (lf 1269911)) (node (lf 57730333745223) (lf 1004418175020449804) (lf 57730333745223) (lf 57730333745223)) (node (lf 1639378441399517284) (lf 76972793561100) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424599) (lf 1098986069003403332) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 117660831105048) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 7600923348458071916596) (lf 16040452263) (lf 16040452263)) (node (lf 63228026200147) (lf 1004423675531460664) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023655) (lf 945847186716147748) (lf 2023655) (lf 2023655))) (node (node (lf 13758472325) (lf 13691543636) (lf 13758472325) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 112162668970042) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 765693303332175880) (lf 14564384969) (lf 14564384969)) (node (lf 2105535) (lf 129749620686884) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 8855301925681393827856) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 981902372551442516) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 107757508788232) (lf 7047258181) (lf 7047258181)) (node (lf 3440943) (lf 891813886658396216) (lf 3440943) (lf 3440943))) (node (node (lf 532513) (lf 1080969471201902616) (lf 532513) (lf 532513)) (node (lf 119310502125765) (lf 1004421474092253204) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676941) (lf 972854491232206860) (lf 15906676941) (lf 15906676941)) (node (lf 3162467) (lf 1062968266563715152) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764803079) (lf 900827139937992756) (lf 4764803079) (lf 4764803079)) (node (lf 63225878454323) (lf 981896881033134132) (lf 63225878454323) (lf 63225878454323)) (node (lf 48933972369477) (lf 122608834904134) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753999134904) (lf 945853783786012708) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 11745222791) (lf 810727101253746704) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 927847081992372288) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 108856349065224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 8117450189224807006246) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269907) (lf 8043708236831480463376) (lf 1269907) (lf 1269907)) (node (lf 125907840311429) (lf 122606686879752) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 115454224498696) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 945857083797553208) (lf 3375425) (lf 3375425))) (node (node (lf 3691307015) (lf 1080977167783411736) (lf 3691307015) (lf 3691307015)) (node (lf 8634058124478226456770) (lf 108864469516324) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911023) (lf 945837291111481364) (lf 16040911023) (lf 16040911023)) (node (lf 3506545) (lf 1062968266563846232) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1138699) (lf 102265520816186) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 918836590779252790) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995510293) (lf 134155384815696) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 945863679390810148) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570256915) (lf 783705505637187600) (lf 5570256915) (lf 5570256915)) (node (lf 3959775259) (lf 1135019269706186824) (lf 3959775259) (lf 3959775259)) (node (lf 6241853473) (lf 972868784883023880) (lf 6241853473) (lf 6241853473)) (node (lf 3326211) (lf 882798990822244394) (lf 3326211) (lf 3326211))) (node (node (lf 120957017735308) (lf 927837185984806936) (lf 120957017735308) (lf 120957017735308)) (node (lf 127008023109831) (lf 122610042732552) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 1098999263142838280) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 945863679390908484) (lf 3424585) (lf 3424585))) (node (node (lf 3825508361) (lf 819750795330633774) (lf 3825508361) (lf 3825508361)) (node (lf 990904631520952460) (lf 134153237332004) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986896979) (lf 9002812830075578630164) (lf 7986896979) (lf 7986896979)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 95668450738200) (lf 1597573) (lf 1597573)) (node (lf 15906201741) (lf 7084369478396991160372) (lf 15906201741) (lf 15906201741)) (node (lf 5436465225) (lf 1004410480989077554) (lf 5436465225) (lf 5436465225)) (node (lf 16980549875) (lf 9002956945263654748180) (lf 16980549875) (lf 16980549875))) (node (node (lf 147335631970308) (lf 1135012670153392192) (lf 147335631970308) (lf 147335631970308)) (node (lf 7852171301) (lf 8855401025763917086774) (lf 7852171301) (lf 7852171301)) (node (lf 9076798001593970114710) (lf 76968229961736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204256988) (lf 129749620490276) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12147925125) (lf 9297978747454954586128) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 138552156323924) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 882806686598234120) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 9002956961756329164850) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 864793387331960856) (lf 1237135) (lf 1237135)) (node (lf 57729796874309) (lf 122604942589964) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177963) (lf 747674510937079820) (lf 16175177963) (lf 16175177963)) (node (lf 3440987) (lf 972886378143219782) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 810743601377476654) (lf 1409392645) (lf 1409392645)) (node (lf 1581231) (lf 8855301945472603127860) (lf 1581231) (lf 1581231)) (node (lf 63227757748243) (lf 1004411581708681284) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 1062940778772611108) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973575) (lf 1080977173353726030) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 1135009369000935482) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 81369229328392) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056383) (lf 765703203097755686) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 900799095949033488) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 1135026961187029076) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 107759119400968) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 7748542339243313807416) (lf 3227955) (lf 3227955))) (node (node (lf 303139) (lf 109956800512024) (lf 303139) (lf 303139)) (node (lf 118760746303684) (lf 1062972117538930708) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211051) (lf 8117540246923703418892) (lf 7584211051) (lf 7584211051)) (node (lf 3211625) (lf 1098999263142838352) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 1135006073083625524) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 8043708256622689763380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045651) (lf 1004418179181199434) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753864687800) (lf 1062947375842476068) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1187857) (lf 900799095143333904) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 981890277923520576) (lf 3825655833) (lf 3825655833)) (node (lf 8389369947) (lf 118753161674760) (lf 8389369947) (lf 8389369947)) (node (lf 17249050817) (lf 91266445082662) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 981863889644453904) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 105015708942344) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 129749620490248) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 8707836081472738623544) (lf 3522881) (lf 3522881))) (node (node (lf 127005338427527) (lf 131948912214040) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 12818448420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 1062930883167944724) (lf 62129856946281) (lf 62129856946281)) (lf 3309941))) (node (node (node (lf 5033517067) (lf 900827140743299136) (lf 5033517067) (lf 5033517067)) (node (lf 3825639475) (lf 8855301946572114755638) (lf 3825639475) (lf 3825639475)) (node (lf 102762974726248130400518164) (lf 122609640210514) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366109) (lf 1062957271447273508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 6715425569931664982032) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 8855365006862502707272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585337443753263136) (lf 1098969576328445960) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3293453) (lf 945849385739747370) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 1135002771930857496) (lf 270359) (lf 270359)) (node (lf 7896134315035445444742) (lf 129755190755336) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 666609713080860684) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 1098986069003206724) (lf 3244363) (lf 3244363))) (node (node (lf 1333122668064718856) (lf 8855274920576303972398) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1062970472097415308) (lf 1004410480183771174) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662547) (lf 882786896194338836) (lf 16443662547) (lf 16443662547)) (lf 783715955024183312))))) (node (node (node (node (node (lf 155653) (lf 878301992559493136) (lf 155653) (lf 155653)) (node (lf 10994520702000933650442) (lf 900815588623450158) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12322920481182758551566) (lf 1004423674323501094) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 927847087293972544) (lf 11476787339) (lf 11476787339)) (node (lf 7852171315) (lf 9298059833138968330294) (lf 7852171315) (lf 7852171315)) (node (lf 12618104419557713788950) (lf 122610042863704) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139105067245805) (lf 1062958370958917668) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161240211) (lf 7600869285471334072336) (lf 14161240211) (lf 14161240211)) (node (lf 8389140539) (lf 1135017065582329928) (lf 8389140539) (lf 8389140539)) (node (lf 876647) (lf 990885382684229640) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 8117540263416377835562) (lf 3490065) (lf 3490065))) (node (node (lf 516119) (lf 112162266054680) (lf 516119) (lf 516119)) (node (lf 44535120453701) (lf 105012755988492) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 747674506507878412) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 8117540277710028996676) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1204363) (lf 105564055535640) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852390) (lf 7084387492795500675124) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436416017) (lf 105015306682418) (lf 5436416017) (lf 5436416017)) (node (lf 1135041812513980596) (lf 1098959680724336660) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13758472331) (lf 963880282359513160) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573461) (lf 864793388674187322) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 945832893064773640) (lf 5973401673) (lf 5973401673)) (node (lf 1007727) (lf 1062964968028782628) (lf 1007727) (lf 1007727))) (node (node (lf 3691175955) (lf 9297996761853464100880) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 981897974504915022) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 972878680487821320) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7305793459875714990136) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627507527822) (lf 1135009369000722456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333810761) (lf 1004396185324437524) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057823949) (lf 7969822179145682452492) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375457) (lf 111057654382666) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 878307492130979886) (lf 4630814725) (lf 4630814725)) (node (lf 1974465) (lf 7896107282434980642868) (lf 1974465) (lf 1974465)) (node (lf 120410953375891) (lf 1004423676336767044) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896633) (lf 945849385739436068) (lf 16577896633) (lf 16577896633))) (node (node (lf 5301985295) (lf 138549404860500) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 8855337980866691924032) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 1062930883167813640) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 7231952430489609371686) (lf 1958079) (lf 1958079))) (node (node (lf 84628054144109948558278664) (lf 112159850397712) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11953868501719538221060) (lf 105012755791880) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676933) (lf 108858631045128) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 972878680488017976) (lf 3506487) (lf 3506487))) (node (node (lf 1400995) (lf 13690896408) (lf 1400995) (lf 1400995)) (node (lf 58829979607051) (lf 122606955348004) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194347) (lf 747678904554389524) (lf 16175194347) (lf 16175194347)) (node (lf 3342701) (lf 9002984000946279481426) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1677795335) (lf 1080971125167358006) (lf 1677795335) (lf 1677795335)) (node (lf 102816485367955) (lf 1080962874132299828) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076869) (lf 1062972121162809418) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599027) (lf 990893079265738788) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512712200) (lf 981863889643962384) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 106115288719541) (lf 8855419045659984740416) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353243) (lf 765703198936973320) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 990883184466690086) (lf 3195139) (lf 3195139))) (node (node (lf 10805747853) (lf 9298140877041540218896) (lf 10805747853) (lf 10805747853)) (node (lf 98531217821732469624815622) (lf 122608834625544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161865) (lf 1062964968028782600) (lf 7584161865) (lf 7584161865)) (node (lf 3260741) (lf 1098979471933636664) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707295297670) (lf 1135026961187029016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 122610042732580) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132188991568) (lf 9002758786880050085908) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3375485)))) (node (node (node (node (lf 155655) (lf 864770297789153296) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 927837186387722286) (lf 12550791339) (lf 12550791339)) (node (lf 131405532717199) (lf 1099000915765919782) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 972858889278717972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7453250302387237781643) (lf 963877535526600768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825639461) (lf 1135019268498227254) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415303) (lf 1099000919389798492) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 111057654333476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 46730922074131) (lf 8855247882485865283600) (lf 46730922074131) (lf 46730922074131)) (node (lf 1423205656265441332) (lf 9298140907827865796680) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 1892581) (lf 882803388063301640) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 9002839868166017318962) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 1135006070465789976) (lf 1319055) (lf 1319055)) (node (lf 48933703852103) (lf 1004403881369075724) (lf 48933703852103) (lf 48933703852103)) (node (lf 13429788193594314408036) (lf 76971182948364) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391829) (lf 990899677141106756) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 113262784528408) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 8855274923874838855732) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 1004413779926663224) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 882796790993436708) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758505101) (lf 1135017068199903304) (lf 13758505101) (lf 13758505101)) (node (lf 134152566751380) (lf 7896107285733515526202) (lf 134152566751380) (lf 134152566751380)) (node (lf 5973385241) (lf 1098955282677071880) (lf 5973385241) (lf 5973385241)) (node (lf 2105591) (lf 1098997064119549988) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 864770298930003984) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 8855419053356566134862) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 1098979471933243400) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 8117450199120411656248) (lf 3244331) (lf 3244331))) (node (node (lf 270361) (lf 105558753935384) (lf 270361) (lf 270361)) (node (lf 99135164195684672269221896) (lf 1004413777510744084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175177933) (lf 882782499758440460) (lf 16175177933) (lf 16175177933)) (node (lf 3490145) (lf 1098993765584617552) (lf 3490145) (lf 3490145)))) (node (node (node (lf 107762072780933) (lf 1135002774548742190) (lf 107762072780933) (lf 107762072780933)) (node (lf 1466419) (lf 927853685504589876) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 122608834707526) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443449529) (lf 828760191729549348) (lf 16443449529) (lf 16443449529))) (node (node (lf 13892722831) (lf 1135026963804553306) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 981896881838440512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 97859890610184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 882796791798988838) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107194376) (lf 1135019265948090384) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 125907840344261) (lf 12818087944) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 990902974870536200) (lf 7047274567) (lf 7047274567)) (node (lf 3309885) (lf 1098979471933440056) (lf 3309885) (lf 3309885))) (node (node (lf 10773348927598900822020) (lf 138552156323864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206509478091) (lf 122607894986788) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 891794094777729044) (lf 16040943823) (lf 16040943823)) (node (lf 3441009) (lf 1098993765584797778) (lf 3441009) (lf 3441009)))) (node (node (node (lf 40133852274697) (lf 900827140340645946) (lf 40133852274697) (lf 40133852274697)) (node (lf 133602945163411) (lf 9298140896832749518900) (lf 133602945163411) (lf 133602945163411)) (node (lf 48933972254741) (lf 122610311200848) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315739) (lf 891820483057057828) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 7084333429808762830864) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 112163608494152) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827031) (lf 891803990382395400) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 828755795293700138) (lf 3285391) (lf 3285391))) (node (node (lf 87971266199692) (lf 837765192095219736) (lf 87971266199692) (lf 87971266199692)) (node (lf 113812943986823) (lf 14965932040) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 1062968266563715080) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 9002902928456405270596) (lf 3211591) (lf 3211591))) (node (node (lf 3825524745) (lf 810743596075876398) (lf 3825524745) (lf 3825524745)) (node (lf 130305886822541) (lf 14966128676) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 7748434233061047418900) (lf 1990771) (lf 1990771)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 1080971122617221136) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 1135002771931168814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 122606955855914) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724904574675183108148) (lf 7969939277134040809492) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1206973497100812292) (lf 981891934036115520) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325255864357) (lf 981884780365381686) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 134155384815720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975708) (lf 118753162035236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 83418980840614172431630340) (lf 918834389205827600) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532543) (lf 117661435084884) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 990889780730806280) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 97863514849330) (lf 3490073) (lf 3490073))) (node (node (lf 1269903) (lf 100061195714584) (lf 1269903) (lf 1269903)) (node (lf 48933166964745) (lf 1004421473555382284) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639378441600868452) (lf 1062926485121433612) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3490135) (lf 9003074065242245660740) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 119857706909720) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 864790090139303988) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033483997203) (lf 105015709335608) (lf 50033483997203) (lf 50033483997203)) (node (lf 2023639) (lf 972868784883023908) (lf 2023639) (lf 2023639))) (node (node (lf 1679501) (lf 131955086876784) (lf 1679501) (lf 1679501)) (node (lf 93696104730989123407855654) (lf 1080976073238118458) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564376776) (lf 801722100888010760) (lf 14564376776) (lf 14564376776)) (node (lf 2056439) (lf 134148204068900) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 9298023783451228373008) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 1080981565829988436) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 945863679390810120) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 7969885253729721565240) (lf 3457327) (lf 3457327))) (node (node (lf 1319057) (lf 1135012667535654936) (lf 1319057) (lf 1319057)) (node (lf 118760746303684) (lf 1004423673115541524) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980484301) (lf 76972793921548) (lf 16980484301) (lf 16980484301)) (node (lf 3195235) (lf 1098997064119550032) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 112162266964020) (lf 4765048839) (lf 4765048839)) (node (lf 32439284424723) (lf 1080976072835465268) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610195) (lf 1062958376529264710) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153056760913395896) (lf 972875381952888868) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 13892706439) (lf 819734300642705424) (lf 13892706439) (lf 13892706439)) (node (lf 3825655861) (lf 8855365002464456196160) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 111055640756232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056833) (lf 882796793409601574) (lf 1056833) (lf 1056833))) (node (node (lf 1269899) (lf 8855364976076177129488) (lf 1269899) (lf 1269899)) (node (lf 1026932878649893058) (lf 105014769303560) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 118753162035208) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 9002956965054864048184) (lf 3440961) (lf 3440961))) (node (node (lf 6912663591) (lf 1135020364117164056) (lf 6912663591) (lf 6912663591)) (node (lf 8043708269824413548682) (lf 122608834625572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040714415) (lf 972858889278357524) (lf 16040714415) (lf 16040714415)) (node (lf 3539313) (lf 1098997064119681112) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1812045835) (lf 981886984287633466) (lf 1812045835) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 7379562420672666271798) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045589) (lf 1004421478253002834) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 972885277557686308) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 8043564121643404345360) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 927851480038883400) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337443753328720) (lf 990883183660941320) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3178765) (lf 7969876238833885413418) (lf 3178765) (lf 3178765))) (node (node (lf 120956615032972) (lf 95663149137944) (lf 120956615032972) (lf 120956615032972)) (node (lf 118211393151111) (lf 122610311200776) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 129749620686856) (lf 16846266603) (lf 16846266603)) (node (lf 3457353) (lf 972885277557784644) (lf 3457353) (lf 3457353))) (node (node (lf 7046897701) (lf 9297978763947629002798) (lf 7046897701) (lf 7046897701)) (node (lf 1062962225558880396) (lf 134155384815652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7718199347) (lf 828743700665794580) (lf 7718199347) (lf 7718199347)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 95662008287256) (lf 1138823) (lf 1138823)) (node (lf 1941645) (lf 7379517383576880857140) (lf 1941645) (lf 1941645)) (node (lf 7583965263) (lf 1004413779524010034) (lf 7583965263) (lf 7583965263)) (node (lf 16443662517) (lf 972858890352525332) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731940491) (lf 1135014321366990912) (lf 9731940491) (lf 9731940491)) (node (lf 7852171285) (lf 8855419040162426601526) (lf 7852171285) (lf 7852171285)) (node (lf 1777753) (lf 747674506507681800) (lf 1777753) (lf 1777753)) (node (lf 1056891) (lf 134148203872292) (lf 1056891) (lf 1056891))) (node (node (lf 98966046916740) (lf 7084387473004291375120) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581247) (lf 1080981572004216918) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 891813885987192840) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 8117540267814424346674) (lf 3178789) (lf 3178789))) (node (node (lf 1564823) (lf 900822184887795736) (lf 1564823) (lf 1564823)) (node (lf 44535120437257) (lf 1099000914021089292) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 9002758782482003574796) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473755) (lf 1098987168515031110) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 878300895061114926) (lf 2483134469) (lf 2483134469)) (node (lf 1433745) (lf 9298023803242437673012) (lf 1433745) (lf 1433745)) (node (lf 102158438020456222141603906) (lf 1004413780731969604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 1098969576328445988) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 1135020366734786638) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 918844288031850560) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388745191374922) (lf 945837291111350280) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2023663) (lf 9002776811174164250662) (lf 2023663) (lf 2023663))) (node (node (lf 48929945329673) (lf 8043681215233716191248) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 1135039055815114836) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1062957271447273480) (lf 7852564549) (lf 7852564549)) (node (lf 3309875) (lf 7969903268128231079992) (lf 3309875) (lf 3309875))) (node (node (lf 319523) (lf 963880277192015896) (lf 319523) (lf 319523)) (node (lf 14497161414) (lf 1099000914557960212) (lf 14497161414) (lf 14497161414)) (node (lf 7584211047) (lf 972854492306014220) (lf 7584211047) (lf 7584211047)) (node (lf 3178861) (lf 129749620686928) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355901063) (lf 878307492667850806) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 8855364995867386429492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995624981) (lf 1004421477716131914) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 1098976173398310948) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 112159849906192) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543157) (lf 1080969471202066496) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 120952453365768) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105585) (lf 945847188192903206) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 1080943082922999824) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878448541828) (lf 122607894986760) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365720617126) (lf 134148203872264) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 9002983986652628320312) (lf 3547567) (lf 3547567))) (node (node (lf 819750800901554310) (lf 138546787287064) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 14965932068) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722695761) (lf 1098959680723779604) (lf 62129722695761) (lf 62129722695761)) (lf 3342709))) (node (node (node (lf 9597722763) (lf 112163071459363) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 9298023804341949300790) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1062972121699680338) (lf 1761367) (lf 1761367)) (node (lf 8389566573) (lf 1098986069003108388) (lf 8389566573) (lf 8389566573))) (node (node (lf 14161191059) (lf 6862999522521609830416) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078634) (lf 9298086864632337252424) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585337443484827680) (lf 828755793682972680) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3326221) (lf 972870983906623530) (lf 3326221) (lf 3326221))) (node (node (lf 270351) (lf 819754091852234776) (lf 270351) (lf 270351)) (node (lf 8486430125394151096454) (lf 129757338238984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 7231790286609372577804) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 7969939303522319876164) (lf 3293515) (lf 3293515))) (node (node (lf 1333122668064702472) (lf 918839888777314350) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1695823) (lf 1004413778718703654) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 7748515297854340235284) (lf 16443662515) (lf 16443662515)) (lf 878297594512916496))))) (node (node (node (node (node (lf 286725) (lf 837759150552727568) (lf 286725) (lf 286725)) (node (lf 10994736881380318601250) (lf 8855337970971087274030) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920481182758518798) (lf 105014501376038) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16309182643) (lf 891794097059708948) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 927848738507571264) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 112162400534582) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713690646) (lf 1062972122102333528) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 139105067245789) (lf 111056043720740) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161436819) (lf 810727103401459728) (lf 14161436819) (lf 14161436819)) (node (lf 8389091381) (lf 8043744296414825070664) (lf 8389091381) (lf 8389091381)) (node (lf 942187) (lf 93465468026888) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 1098971775352242218) (lf 3522833) (lf 3522833))) (node (node (lf 10551816850932691550222) (lf 98961684070424) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 48933166964805) (lf 122604942032908) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930667) (lf 828739301008506892) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277139) (lf 972885278631592004) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335435) (lf 107215269134360) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 7379535397975390371892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843385361) (lf 122607492726834) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 765703198936973348) (lf 2023543) (lf 2023543))) (node (node (lf 9731940485) (lf 963880284506996808) (lf 9731940485) (lf 9731940485)) (node (lf 134702591025301) (lf 8855301948771138011194) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401625) (lf 972854491231649800) (lf 5973401625) (lf 5973401625)) (node (lf 974959) (lf 1098993765584617508) (lf 974959) (lf 974959))) (node (node (lf 5838659603) (lf 7379562399781945344016) (lf 5838659603) (lf 5838659603)) (node (lf 11806492703664705568800) (lf 1080977167783460942) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 990893079265738760) (lf 1990819) (lf 1990819)) (node (lf 3375401) (lf 882806687403638840) (lf 3375401) (lf 3375401))) (node (node (lf 1318945) (lf 900825483422728216) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 1004400583371014164) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177957) (lf 828739304229896204) (lf 16175177957) (lf 16175177957)) (node (lf 3408225) (lf 972892974139195472) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 900827139535339566) (lf 10000375941) (lf 10000375941)) (node (lf 1974417) (lf 8043681235024925491252) (lf 1974417) (lf 1974417)) (node (lf 1089990970954113218) (lf 107764958167108) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577667257) (lf 972870983906312228) (lf 16577667257) (lf 16577667257))) (node (node (lf 9731956875) (lf 1080981571400237142) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 9298059838636526469184) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1098959680723648520) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445859000902036996286) (lf 828753596270444582) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054252200188107210772) (lf 963882480107700240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953940559313576148996) (lf 122604941836296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1098987168514752520) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 990893079265935416) (lf 3522871) (lf 3522871))) (node (node (lf 1466531) (lf 117661435084824) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 105015306240036) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 801722100888141844) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 990907373722501202) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1140924421) (lf 1135007172595253302) (lf 1140924421) (lf 1140924421)) (node (lf 133603213615283) (lf 1135006070466052148) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672078421) (lf 1099000918181838922) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599019) (lf 101162049536036) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956877) (lf 1080943082922508304) (lf 9731956877) (lf 9731956877)) (node (lf 12416639157) (lf 9298140903429819285568) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 801731996492808200) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 1062940778773151782) (lf 3219847) (lf 3219847))) (node (node (lf 14832378005) (lf 9298239956233342550032) (lf 14832378005) (lf 14832378005)) (node (lf 98531217821735768159698950) (lf 111063492804616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 1098993765584617480) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293509) (lf 891820483728162884) (lf 3293509) (lf 3293509))) (node (node (lf 3825524773) (lf 1135039055815114776) (lf 3825524773) (lf 3825524773)) (node (lf 130305886871693) (lf 120959097602084) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194349) (lf 765693307493105684) (lf 16175194349) (lf 16175194349)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 878307490117713936) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 963865983540953134) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 1004410480452206634) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936101522781798484) (lf 990873288056635412) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1155085) (lf 981890277923356707) (lf 1155085) (lf 1155085)) (node (lf 3825639445) (lf 927841584434233398) (lf 3825639445) (lf 3825639445)) (node (lf 119311441649815) (lf 129755190755432) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527069) (lf 1062960569982205988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 46730922074117) (lf 9297969740255699828752) (lf 46730922074117) (lf 46730922074117)) (node (lf 173731159212090) (lf 9298239987019668127816) (lf 173731159212090) (lf 173731159212090)) (node (lf 1925349) (lf 909824986230177800) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 7969876243231931924530) (lf 3375385) (lf 3375385))) (node (node (lf 1564833) (lf 864791188308672536) (lf 1564833) (lf 1564833)) (node (lf 57729796874311) (lf 1004413776973873164) (lf 57729796874311) (lf 57729796874311)) (node (lf 1639371844329750628) (lf 945832893064970252) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424597) (lf 9003002007648207601732) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 13086916632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 7379562419573154644020) (lf 16040452267) (lf 16040452267)) (node (lf 63227757764691) (lf 122607895183416) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986667575) (lf 909818389160312868) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758505101) (lf 1135017065582231619) (lf 13758505101) (lf 13758505101)) (node (lf 134152768102548) (lf 8855337977568157040698) (lf 134152768102548) (lf 134152768102548)) (node (lf 48933972287513) (lf 81366276538376) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105583) (lf 120953259130916) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 7896071233846752313360) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 9298140911126400680014) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 891820483057057800) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 882806689014251576) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 963875879145439256) (lf 4362346513) (lf 4362346513)) (node (lf 99135754527527676485877768) (lf 122605479264276) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127590605) (lf 9002893890470824935436) (lf 139104127590605) (lf 139104127590605)) (node (lf 3514795) (lf 990910671452045392) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 32439284441139) (lf 112162266316852) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1004421477447696454) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248755897) (lf 882803388063301668) (lf 17248755897) (lf 17248755897))) (node (node (lf 11745222795) (lf 1135039058432458864) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 1080976073640771648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 101158828146696) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 7748515307749944885286) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107127827) (lf 927820693713305616) (lf 6107127827) (lf 6107127827)) (node (lf 112713432342661) (lf 14965571592) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 111057654333448) (lf 7047274535) (lf 7047274535)) (node (lf 3326269) (lf 7969939296925250109496) (lf 3326269) (lf 3326269))) (node (node (lf 1368103) (lf 113255335444504) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 107764957872164) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 909808493555646484) (lf 16040943791) (lf 16040943791)) (node (lf 3457393) (lf 8707854113463434182744) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4899086345) (lf 112162669617210) (lf 4899086345) (lf 4899086345)) (node (lf 6863008549520194945170) (lf 9298239976024551850036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610133) (lf 12818645072) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315707) (lf 909834881834975268) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 7379481334988652527632) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 963882483865796680) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 91264834125832) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 7969822195638356869162) (lf 3293443) (lf 3293443))) (node (node (lf 990879889287708812) (lf 900815587817930776) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127008023060679) (lf 122609640030216) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 1098997064119549960) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 909834882237677636) (lf 3293511) (lf 3293511))) (node (node (lf 7046897703) (lf 8855247898978539700270) (lf 7046897703) (lf 7046897703)) (node (lf 130306960629901) (lf 129755190755364) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679251) (lf 7969795161945964691476) (lf 7852679251) (lf 7852679251)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 1134996725959720976) (lf 1204357) (lf 1204357)) (node (lf 1400973) (lf 9298239972726016966702) (lf 1400973) (lf 1400973)) (node (lf 1071978770998018190) (lf 1004403883919212594) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676543674628493180980) (lf 8117513229723985657876) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 147335631970314) (lf 1080969474624847936) (lf 147335631970314) (lf 147335631970314)) (node (lf 64325255864341) (lf 1080963973643927606) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1099008066416705644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606910172) (lf 120952453726244) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10182981059645083369476) (lf 819734302656217104) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516155) (lf 119860458373204) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 97863514603528) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 1098976173398556722) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 1080963973643681816) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 1004423672578670604) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 1098955282677268492) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359067) (lf 972886377069412422) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 131954482479128) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 7896071253637961613364) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 122607895380024) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023607) (lf 990883183660941348) (lf 2023607) (lf 2023607))) (node (node (lf 1171471) (lf 138552156643452) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1135019268766662714) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 828743699054886920) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 1099008059235991588) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 918844284810625040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 1135024762163740756) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 972885277557686280) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 891813888269008952) (lf 3506479) (lf 3506479))) (node (node (lf 1581217) (lf 112163608395800) (lf 1581217) (lf 1581217)) (node (lf 118760746303684) (lf 105013293416468) (lf 118760746303684) (lf 118760746303684)) (node (lf 9298240007368016167116) (lf 945832894541742092) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3228003) (lf 120953259130960) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208351879) (lf 1080962877555081268) (lf 11208351879) (lf 11208351879)) (node (lf 63225610002451) (lf 1135019268364009524) (lf 63225610002451) (lf 63225610002451)) (node (lf 48933972369429) (lf 1099000917913403462) (lf 48933972369429) (lf 48933972369429)) (node (lf 135256306548920) (lf 990889780730806308) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 13892968591) (lf 837748699420622864) (lf 13892968591) (lf 13892968591)) (node (lf 4362543159) (lf 9298086860234290741312) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 5369004040) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 9002893904764476096550) (lf 2105597) (lf 2105597))) (node (node (lf 1532059) (lf 9298086833846011674640) (lf 1532059) (lf 1532059)) (node (lf 918844288368394372) (lf 122606955347976) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 120952453726216) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 8117540271112959230008) (lf 3473729) (lf 3473729))) (node (node (lf 100617059360903) (lf 117653516222488) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634004080183119200394) (lf 111063492804644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 990873288056274964) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178869) (lf 1098999263142936668) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2885787659) (lf 1080966176089964602) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 918839889314185270) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 1004423677276291154) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 990899676335603748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 8855220860888101011472) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 7896134315027861192776) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585317652275527712) (lf 91266444738568) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3244301) (lf 882798992432857130) (lf 3244301) (lf 3244301))) (node (node (lf 120957017686156) (lf 963865983540641816) (lf 120957017686156) (lf 120957017686156)) (node (lf 127008023044231) (lf 12818645000) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 134148204068872) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 990899676335702084) (lf 3162443) (lf 3162443))) (node (node (lf 7046733833) (lf 837765193840148526) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097464460) (lf 1004400584578973734) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577896691) (lf 828743702276407316) (lf 16577896691) (lf 16577896691)) (lf 109964249595939)))) (node (node (node (node (lf 1204359) (lf 98966985670680) (lf 1204359) (lf 1204359)) (node (lf 15839084684) (lf 918834391621746740) (lf 15839084684) (lf 15839084684)) (node (lf 5436465169) (lf 1004418177570586674) (lf 5436465169) (lf 5436465169)) (node (lf 16980549861) (lf 9002983966861419020308) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940491) (lf 112163608395811) (lf 9731940491) (lf 9731940491)) (node (lf 64324987297813) (lf 9298239977124063477814) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 828739301008310280) (lf 5973401685) (lf 5973401685)) (node (lf 1056887) (lf 972892974139195428) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 7379535378184181071888) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1135026966556016730) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 909828284765110280) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 9002983983354093436978) (lf 3227941) (lf 3227941))) (node (node (lf 1826967) (lf 112162668757016) (lf 1826967) (lf 1826967)) (node (lf 57730333745221) (lf 105013292859412) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980484331) (lf 7231952416195958210572) (lf 16980484331) (lf 16980484331)) (node (lf 3490139) (lf 945866977925791818) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 819750800632234030) (lf 4630618117) (lf 4630618117)) (node (lf 1974447) (lf 918844287226544180) (lf 1974447) (lf 1974447)) (node (lf 102158438002440724053245970) (lf 122608700489796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 828755793682972708) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 117653516222499) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 7600959383852160712768) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388745191374874) (lf 972858889278226440) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2023647) (lf 7231925408891845099558) (lf 2023647) (lf 2023647))) (node (node (lf 48932092846101) (lf 8855337954478412857360) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 9298239994716249522262) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1098986069003108360) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 8117477220718175928376) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 1080973869248479256) (lf 352291) (lf 352291)) (node (lf 14497161412) (lf 105014500835364) (lf 14497161412) (lf 14497161412)) (node (lf 7584211023) (lf 990868890815528972) (lf 7584211023) (lf 7584211023)) (node (lf 3244397) (lf 134148204068944) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13356032135) (lf 900827140072210486) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 9298086853637220974644) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 1004423676739420234) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 882806686598234148) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389073414974177288) (lf 927820693310210064) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737953542169) (lf 1135012667535818816) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 6979616776) (lf 8389369941) (lf 8389369941)) (node (lf 2105537) (lf 9002956955159259398182) (lf 2105537) (lf 2105537))) (node (node (lf 10403094669) (lf 1134986279256752144) (lf 10403094669) (lf 10403094669)) (node (lf 1630279) (lf 107764957872136) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 972892974139195400) (lf 7584161895) (lf 7584161895)) (node (lf 3178821) (lf 990893080071340088) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981531652258) (lf 1080981565829988376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130305886871749) (lf 115461539381284) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577312605488510992464) (lf 7231871355800711905300) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3252619))) (node (node (node (lf 10403029131) (lf 112163072270400) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 900819986669961270) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 1099000918718709842) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566557) (lf 108857020432420) (lf 8389566557) (lf 8389566557))) (node (node (lf 12013723795) (lf 7084360451406527102992) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 963880277192114248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 882798990016725000) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 93465468338218) (lf 3375377) (lf 3375377))) (node (node (lf 221207) (lf 837768490630152216) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 134153237331976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 7748299120674179547148) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 8117513256112264724548) (lf 3359055) (lf 3359055))) (node (node (lf 1400875) (lf 864786791604420654) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 122606687223846) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 7969876226739257507860) (lf 16577880275) (lf 16577880275)) (lf 810737552788455440))))))
set_option maxRecDepth 524288 in
private def p29486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde21bdc33b06f50f5e19e83d687b30cf41ec444d867e1132249c4ed09251256276849489ab13ac26a44d189d61342267c4eb099d134e27584d29fdf0cf47f750d3867643da867c33f219d14a629490d2a04713b48114177838e05da81ac3212069443e025873aa21b051c885c7a90e231f8438851099ff20eea883c5dd1cc107862ad81e08e531f8439447958e8a1ebc3ca47418fc21d02882c20d05f5440e0ab816c9bcb18541a487670fb5377e6ef8de48e4f41d4393510182da43fe0ac84e8a1fb1c2c3ed50fb8ab2194a3ddc5450f7543e62cb85a30a5543de02f855b070143d606980cf005d0d261988348a1e7146c011906ea1e31b5427c4e15a1ce17aa53aca7508aa11bc2358dfc94eb29d4231845f1bfd29d670a84771ef91f2653a82e30f913b3e33484e50d2929d64d382db14e9112e19f844a9bbf377c6f084771d9d377e231845f1bbd43be2318f7ea1db11dc2318f80a1d70544331842d097d43a633582fca1cf171c2e2852aa1cb02ac0ba50e395ba2b842168ae4a1c338147c584571f05437e7108f8f08c23f2286ec6ad0d6a1a4286dc3310086045485683488897181c22550d982aa028c0b64edf89da18f41b784989bcb379476f84611dad435e5de8c7f08c2312a225c1070895435619e85830a55434e28d802303c540ae024902a85ff0c7c17f435d87ba0d72868c0fd0899433e27584ed088d43362ac85550d8d096e0e0825aa197115c2308d36a1930cfc07e844aa18f19ac17f432d8db60cb2862c33f08951f264c882d7134d1cc63e48730a18702f41144301863e0c02860c31f0cd60c0285fc15702e508160df80770409173e2e985cf0a550d161988344a17b42f47c383971ed142f61d1838b1f3542ee1d18533069142e635a86ab0cb1402619a8571201242ca85bc03f216142d618f85f90bfa0bf2859c1bf00f6082a858c539069542be29c856f066206fc03b803f04161cac1a547678f461d9a385c7a30e1542b63b4870d8ea21c326b9cd611ae6117c69c50aba15611d422e8d66a15735842318d72a153145c28c86769ff3156c7fc46bb8d761adc35a81d905a2066c11c50a78d761adc0ed8238a14b1b6c34b50a38b820c6c05e8226a1431b4421484fa8d37028c34d8057005d427e1988539068d427629b80372085426e03b87bea13314dc33e8592a12f14ec2b781bf00ee07341049095a02a1c72849c5f108de03bc08a825b0e721c22848d0710dae1b1a847c33b09de13b41c0508d827a11bc08a508b80f6082239cc7e30e71422606680ea889f041c22742b786320ada843c49f094e271282cc31520b1421601c8346a1070cec02c80d7070107860e1805f04660782840c2bb1ff141fe24f84a713b941f604183d4a0f705640aa83d4a0f313b4800802f02a6069283bc429083a250a83ac7f10e6141ce0c781a101d541c633386650a5541be0e181e0a0db020c1eb4ff983863fe2835c31d065941a633484e50d2d419e2e085e2a0cb17040e88228882b13bc06b8414a0c7020c1ec506189ca1a6282fc1b320b213ec82ec7590f5b1ebc3d6505b86320b5c82cc1b3064d415e18f86730b8a1b1a82ac4eb063e19d4363505380960d620bbc607020e09ca0bac175031205da824c50b2092164a828c2e305b629da7aece6305363d72827c3ff1e89196e33586c68caf196c3568656a09b1b64348504ba0721c7a3dfc03301ba0252375c7630bba1bac3df858ea0931ef43f187b2839b06ec01e81cca08f1774822c56d0b1d410e0dd90418536073281fc56f0b1d40f61a3859320771d8c81cc7df0f7d40de14d902f8cfa185a395d02f0e551bb637687d90c2d40d63208135059940ce2b2858ea06306ec0e6502f8fc61d7a1adc029002a0d6a816c5250a2240ae1f5835ca053181433a8274a04f118c0788116a04b14fc14f81cca047190409a84968eef1ddc3f186f4a03f01241ac4595867a407a2c8c5950a021642810c56d0b25407e2c1808b07ad407607c80f7034910562ea84149fbf13bc2ea841886af0ce41ab469b82be059405181a501ee3f7a34cc6990d561a6a7efc1c3005e057c0b28fdea01f071c1528ff280130024001900ea03713bc20a476f8f461dba3e4c7f10f9140663f187768ed70ce41ae46e38dc61daa80bc0fb02391cee19c873aa02b1f8c39550138eda1de2805c56f2015001e00380030ade08223c3c6ed0f0d00060048001202315341b147bb87d20d72373c6e70f751db6373876ca01f15b41e3500d86720d6a805c7bd0b2540261e386f18de21cba803c5930efb1ddc3f187bc8e77151c1ae46f18de21df2396c73b0fbe1cb2802c0e520071eac381c7d10e0540060978133005d3ffe098812d005d3ff6334815909a13fee05e80e29ff3017c0f14ff7810a08b410a4ff5854203ec1394f4f9e9e11442328f289e9f3cac22c8f4e9fe703ec2fe82729fe3062c0c981729fdf05540ac83d89e133fbc78482851e993fbe148827b1e2d3fb60c6819502e53fae7b0829b1cc93d5623884591ea93fa61c483a3073e350a7f3c1c30a3209ac0f24fe39fc609ec1468e509e1b3c34148827b051a3972786cf0d050a0a6c7264f0d9cd60a047864fe5885224da7f1cf09050239827f0c0571fbf016c0d24fdb80923f6a7eecfdd1fbe00cc01b8d7a9fbf3f74657803d19313f7601a803b0082326a7edc3e106b9) (ReplayFast.packedGroup 6 0x24e257dc93f083e2bea300c6050c01477e6fa8f4d053e39828eec5c1084e178a202c1b1017e101427e51db815a06d40b951d982ba19d426851d7835a01b4212916ca3ab031c064802ea3a7445419351d18b6a1a5a8e7c6cd09b613ea8c0c1b1083e46028e6c1b1084a13f28e5c62f02560ae28e4cfff005e098416651c78b7e17828e2c135093545060d69140a38706b40a5410582a605b2080c105020206928e0c565075d2a260908123151146fe18f8157034946f60ab8300a2f301b48bc51bb8baa035c20b511d82aa034488e51b980960472863c157218d46de36581b10852137c8b1517d82ae45f28dac1b101c61bfc38186f30f5604e427e51b384360c0238ac7150e8946c613a90290c0e13428d7c6b520520b32202c4050f031e043d551ad816a05b28d3c12b234d46ae07d826ea35304d424c51a7862e18bc12782b70e8f1d1c35451a5867e0cf426751a382ae05c28d0c19509a5467e04a919d8dfa1da28cdcfed01d5466625690e8a32f02d485f519580921eea339c67304260c028aec31f22b9464e3888755064d46462d585eaa31f3fe41de518da03a04728c5cd5919ae07ac67751898f321e9a8c3d11520b146160d4918380d6038a8c0c0bf01c145fe89d8348a2fb0834860517b82a6055401751798242052a8bbc15902e545d625f84550d0545ce2fd90c8a2e306941628238a163159403790b0a2df055c860516d89fa442c0a6516b8d5a1ad434b51698dfa1f128b3c0b50b6a42fc0b9869702aa45963338215043d458e8a590a0a2c319ac34b515f8c721b1a8aec66f05fe180630086c6a2b7170c1135159836e42fa8abc7590f5a13f28aac03f0131454e2c08214a2a319cc180514f8e3a40c282fc0bd0b82417a8a6c6bd0471452e3d587cf0e061e9483a80bd0b82419c3f181f101c545262a3900ca28f01b40715145a22217828a1c1b100da12c48a0c4fd227f442c0a5513d80920d5a89dc7250ed144e680184fca26f41d437f51359ffe0b3a899c67509a902a62d3852a813f02a404f802e890f18bc0958486a22716fc889513182a21302897c5cb0bd544b62a28354a257048c0a5512982b2134a893c55b06fd44960ca80eaa247197c260512183ee356a88fc53b21ee412c2c9511d879e023288dc3cb082944661e5911782ba19d426946a186d2104a2f2c369082e1af424c45df8bca1a842ef51158e0a1d62889c0bf08091f563ad87d4a223430c27e51058e2a1d62870c4fb21871eb43e950bb8b8608a2858c0e30e0e178a3c3c7870ec9424e32f84bea11b4284845d00301c542163778718a00b10a480290a0a0bf03842f087078e0e1f5282dc5c9082d410e2e485eaa07b0da424c5037817e038a812ccaf08c6338a808c1070c0e09d234dc0470d354026198903c9ff7070484947f594ea43823f9c03521191fc629f9036862b0c5482f47ef863e44123f4c03921751f9e03d900886bb0cf41ae47e38636430a3f0c33121611f7e19890848fb315c484547d1866640423d7c04120491e8e29f90428f3f1b5482d4327862a0c9a113c31b044d081e0df8206841706fc1054209837e08223aec1af1ff50d96199836485730c6415c4229863608a2111c31b04450f1e19a83c6856b0c6415a42b386320aca112c31b044909760e0825c868f0cc41a3434386620d0a1a5c331069510fe19b843e86c70ccc1b1436786660d9a21ec3370879110e19b84428e2f1d7438b475b8eba1d6a3a3c75d0e8d1c1e3ae8706830f1ebc0c347838f5e1e0a3a8c7af0f3d1c163d787048e2b1ebc38a40118ea200423a7c7510e9d1c963a887248dfb1d4437e46ef8f461bba37dc7a30df51e263d187888f9f1f443e747818fa21e023bac7d10ee91cd63e887348f1f1f843c747938fc21e4a3b9c7e10ee51f1e3f487e68f331fa43cc478d8fd21e323dac7f10f691bce3f886f28f2f1fc43cb477f8fe21dfa39fc7f10e7d1ee63e387d88e971f1c3a5477b8fbe1dea3a4c7df0e911bde3ef86f68e371f8c38d46e18fc61b823c2c7e30f091aa63fa86a88f6f1fcc35447b58fde1aa2285c7b70a151ece3da850a8e371ecc28547198f72142a0c3c719030d1c5e38d81868de71c5c0c340118de60042377c6ef00211ba637480108dcb1b9400846e18dc20042820c1bb0a6e4102878c04b0ed50f2619a83c888830cdc22047bb86721eea874c1b321e1435618f90e8865b0c74196502b867240aa868c1c521a9431e18f90c6a1670cfc86850818ab64202850c1b12141416636a9058a14f15c485940d381a6429a83dc33d20f541f619e907c889f181c2275063867a418a87bc53b039940a60e39028a0db0cf4836502d809240b2829c33920a5407e19c901e9ffb13947fe4239864608e220cc4ef08313f6e19e8fda86b30ce41ac44cd89d613321aac33906a90f6e19e83da87ab0cf41ea43d3867a0f4a7fac1c71fe93fce0e38ff2882713bc209441189de104220bc4ef082d0b2e19082ca859f0c8416742d186420b42223c33f088d0bf618f82fc85f70c7c17d41e38386078a0efc1c303bd07960e181e49fef07147fb426f838e09ba139c1c704e5112619f844883bb070c0ee437f86760dfa24dc4ed093512662768498892f13b424b42c986420b22166c321059909de0e3827684e3071c1384275838e09d210ac1c504290e0619d838086fb0cec1be43798676)) (q (ReplayFast.packedGroup 6 0x152e2a58bea96ff41cc1254b718a660d1c3b08b5b8dce159a2a5c31f06462d4419081df0a2e077400e82150a9614cc0ce9223241e0d1c3b086e70ed21bf45e18b5b0bb2159a5adc323063a092c06d80af246a2e125aacb5124460e8c1c58c50969317ec8624a278cf6402250cc681243d1cae2fd852a84af1cac1a3419da44a0674128c2510a6a14cc5e74251988e15045f5419da44a2d441288c19143206749118c51188e2ddc1c58053008a0c8419181dd03be493400e85170a96309418f8323042a304c818871d05e2405437190a706c631841fe83d6833b2d449128a19033a094460c8257144d2aae28b85b6944f07d40fb8b5a84af2d449128a2724460c7c190832303ba077c926801d0a2e085412b81f716fe2d8c5ac8b550c9a0a9c1c48b7107762d2423682f11555095e9128256944f289c12b4a7387461f7a522c54b03bd289e022833103760c7c190832303ee07740ef924d14e6007428b8b59042a17c45aa90310e3a1b8c38d85712065289607d82768e63478439887e294332f3c9118bd317d60c841918b4d03ba077c926801d003e145c28c8bc7063e0c8c10a8bc30382014c1c4854d06621f7c3af86e306c60d941fe847d07ae43145eb8bdf0ae2489a0cec251033a30645e791e324462f4c5f5838914322f9c3268b4d173e2f8c1dd813d13052866128819d1832488c5e98bcf17d60e245e583b923e106760ce91e284b303f4129c0130239067662a819d04a23064911825318a207dc9118b6284a7094c1c4825884a7094c50c8b7703ea479c5ad4a1981de07dc0f98c35144a436c2368a18944b04f450cc64d190506761288c19244631541298a27144a0e2c0fb8bb7033a193461a8a190432304a0cec19d0d8212641dd8c83148a11fc8b98c78944b488c0fb8c5094330c7c190831d05e2289450c82d912fd289e9118b7716c631541299223063e0c84191838903ea07740ef8b5b003a145c326821507762d541788a2698ab095c6234c1984f2490c62a8bcf0502306262ac27923c648cc13c9243178e09ec5e58be705062e7a5f3c54324462f4c5a6805300722fac1c4854d033a1b04326849917c631543478be708ca0d243af86e306ca11fc8b98bdea46f00fc1a3919d23f948ce13c828104a53156190832324961892608c013003e0472129d243248a3092128c25104a609e430591e284a7094c38ccc47179e095e0fb8b5e84a7094491192470be248cc12b8bd303ee488c62a8253246e2d9c2b792311821095e919825717de07dc5bd4257a4660e242a685f103820cc418f8321064648f45a68053007207740ef801d0a2e08545e1856f04ae1c645eb876f24760f5a91ec5f1063e0c8419181f703ba077c91b801d0a2e15bc10a8b54a467488c6288beb191e2ddc1c5923d173248cc87b5247a48e49346125247a48e493618f8321064649340ee52498e46324e3b3834684a3488c18f83210646094464992472492493600f8277249714640ef524986420c8c0ee5247978e49160fb8b58a4870c7c1908323248309c41378519247f007c0f2520f87120e8c5b14c93863e0c846238c5117d6324c6128045241e17f413882a518f209e45db846120621c8c3b3834904b30e146374251a4460c7c1908323038209646238c5117d6323c1988b77071648f45cc87df0ebe1da439290f704a207740ef801d0a2e152c10a871b0ade304a91ed22318a20e2c029804506420c8c91e8c6103be0c7c19185170a96095c6098081042948f691186c503420c8419181df0a2e105c836523b87fa0d8a91ac0770129096612c923516be2dec1298045244640cc5b186e3071248e63af8346a46f094c1988a7303821ecc3b69033a4460c8419181dd03be013c00e851716c62d9c1eb838907fa1f42129c045066229cc0e0856d04a6094438c850b0ece40e4819834694e7488c2a68b6284a7011491190310e461d9c1a3838916c5094618f832104a609445395235969a0966911831f06420c8c0fb81dd03be2f3c5e98bef009e007428b854b00720e8c10a8bc304ae2f5c1eb83fd0fa21b8c3af87de84af15bc19881c1063e0c8403d83470ebe1c6c370825904ae29ca919c7230ece1f7a918c31f064648be2c1808b042948965a883210646489428681dea45b15bc38d522b8ae20f1a914c0170ed548969128b508fe743f43f952178a620a2c90b46e58eda1b9290bc5f1242d489e2fa871aa44b0c84191876b00260772911c3210646156c02f81e4a44315dc831521f8a7640c48259020a3d70d2c8f58768a43b1c74391871f20321bec81c83c7012a10842c74c07860a26725dfc5dd0b1d2d466038bbf03ee2d4290dc07b0ae20f2290cc0790131485e2378614a42b151c81552138d661b04329521187da1daa907c31f06424836083860704ed482e2bb85b6a41301243b552078e421ee4308435987da0d62902c003000a082c396825ca4071c8c37d8094a40317f413851ffa2d202628fec077013147ee37b871e8f2b1e548e551f98a8a0fa41aa51f7872e15340298364a3eb122486451f381fa04728f8c321063a28744c182d9145d47be30a87b90e4147b630a87dd23d71c9481851e98bf642ca8f3c32123cb0c7417651e38d660c84360831d05da194a8f0c5c10bc146b60c6819523592a865508a2f060a289a550c30706122a8257dc73f0ea524e657d8429083a) (ReplayFast.packedGroup 6 0x1ac43108694822b045487ed0fd0c2d47ae26f89d8a3cf13644ee4989991213ac4c484d9130d478e2fe8624a2b703148ad51c58d861ac48e291e323c231c28f1c5ad0bd5478627684ef13a210744ef51c589da271a893d00709f544960228beca06707a45f6502f88ee118464a8de718f5409636884292142401e86185e28def1bdc3744fe78d621afc3284e2385760bb26e6cdcd1735381e27684eb1bad379e2fd90ce9baf03f42244dcd968e07dc5c34d81867e113a6bdc4eb09de33162bb83d2996719d40ae83009933017c8934c8f8dba196232dc6d90cb531e60c4912498df0aec7f3827298c33184144828b195d318665a829f1999315603c856d2439306629b8c18988f0aec1374c258dba19445f9c6bd0bd5003621f800d06c92f6e33484cc97af12e458b4b9f8a32078a386c6350925110e0dd87ae886b160c1ec43538dba17aa1a8c049009600c400a80130a1a14b428785470a8a0d4c1a8870d086a118c5cf8bd71af24094656829921ee1c7c81c84430a0e2efc6ae4443a1ee1c7c81c871d0f0a03c46ae90471aa20f641eb84b7088611f41bf91bb03d641bc67d4bd780260054018843508c62e7c5eb846317b52f5e0098015006210d422e845708c62e7c6128eb71d623ab45f98bf50a1e14b42868c471d220f6426381f903e239ac5eb8e3c988f311c37e87c5208e3a72623c0790f7e3a72612c013002a00c421a846303ee2e7a609c0dd01352e7e2868fd91d6a370c6bb8299173d025603c8094973f004c0f48ee920de088411590971e0d10d628684351c4638946ec8cc31b020a6c0f48de320de088411590971bcd1e263c586dd0d8d10d62868435198a32bc6638c99053607ac658906f044208ac84b8cb2886b14b42868789086a2e7c5f7c1f71bb92e7e287850d08aa116c0fb8dcf1baa375c1ec84c717422e7c0fc81f11b9237145ebc1e320de08cc161864f0d8d2f4e274889f82b213523c5c635096910d621a81f71bb510d60fb843520321ef48238dd0886b15b403c8337168a0f241fe842d086a0df46e6854d072e014c1b2889f0dc91e260fb8d7a8e1b1c343c4878b17a607dc6e84b4580f2311a3c5ccc5195e331c64c85ef053643dc39087b90fe11e26296803100261e2c3c48bd7183233823c4cc2503ee17bc078852d0a1a2f4c62a828b168a1e245f78c1298ab2f4c7284c518a9a0e5c0298362988f15b41e34b458fb62d12004c54d072e0022612c50d03ee07e40f88c251cd22f9c71d4c258a5a306614e854b0fb61c2c8134c13887e11f41bf8e7e97df0e5c5764be78576078a5efc66b0d251e2e3c58cad17b707dc6cb478b8f163adc0fb8d788f1700c45ed8ce3053203c43c58ce297b72f4c0fb8e9c97a70ea45764bc3857609ca386c50d00262f0c3868fd91d6a370c14c80f100621e2e87b87230e16045a386c031002614b4286829d17ae337c2f780f117a610fc3c5870d204d2f4e5eb847d06fe3a0c5e98e9897af17bc0dd829f23de1eba5e1ce231c4a37646618d8105362f0c23e837f1c0e38445e9c39115d92f0e2f790f70e3a1c8c3c286fb087e003c3df8e10976f19048e24b9980f215b480383c68e9340c418887490e3d2dee01e80371941074e07a828104ba074c81841d58a82011481841d38e721c720dec1bd03a607548424b6b81ea17d42204b678d1e2d8e2a1862496bf003c12e4b598a8201148f547c18ade164a3b7c7b90f811d363b7874c96ab08743494b5183ce30d23c3c787087d2d162f786148fa317f415182708a97118c2f7902e8a030f9c910425186460c741254001800209442a58b5103ee49345ac419da096163a004c05309fd00060ce800100120fb436286b30bd60c8c18e8a4480132edc0ce907306460c742d6824a800300045af825103ee152a000c0010a96094429a8009050240c2004c54b04a214d45a892230e461d9c90783468003152c022803d006e2d145af819d07da152c01b803d008a09440ce8b5124462d7c5a28b6316f600241f08b6b00022d9a27fc3ff06c509465a8854b033a2ddc01b84ff04a2140464783ed17ad14065bb84ff04a214046238b550ec640e43e8819d06460c742c785d9148b02bc12545018fa213fc5a8922318a22ddc029819d07c231bc630839107fe2914609807b0a020f1a522c21709fd14065a8832106461de43b68a4506c509462a5819d04a214ec1f68c8e89ff2ddc5cc8bc3191e2f4c28084fe97a72f0c647854b16ee00dc0ce8b5117a60864609857118c20f7c5ebcc19188e40c489d8b5489ff2d449118c5100a6067427f825107be31bc630839107fe01e45e3836297a72f0c6478b990a962ddc01b8b5117a640c4926828118492f4e5a8922318a2067438e872320321d9c5aa8c4707be31bc63083ff179f01e41e34b558a9600dc5aa8346978716145db47d18ade15b4609923118c1152e3e8854a970b0bc49024009872e0e3c5b5400187fe002480980008fa302d40ce454b8a962e140198b4c8a97152c0ce8b5124460c7c190832303ba077c027801d0a2e08545f58bd3169a2f0c5e7839717be2e1403b8be707be2f6c5eb83ff0ae21f425f3c31f06462d4419081df0a2e077400e82150a962f0c0ce804f17d6488c5e98bcf169a0e5c5db8bdf87c20fb45ed8bd717de15b41ff807b0fa31f445e3d013078d2ede36286b30bd62dfe191831d16fd))) (q (q (ReplayFast.packedGroup 6 0x303c19a85ef0ae21c6a623c6b109da1afc1a38651070612d261cc6f3189207d40f582791872311c6064c4985361bca61bc4ed09de2f445fa8be117b22f141988533007e17bc22f834b037e15c43af871b184f153c2a68bd59782434c5ea4c158bfa0a945b34b5b83661b54193905d21d11de638b8093175a01e460a8779175214cc01f8389068e1d7c80c8baf07fe2d141e38bbb0ae208645d24779812630245d783ff071e309c1f48bbb0a5e17745a28b5b0ef1309e5d78b4b011e068c0c884ef01ba03ac4a14c1d87462d2a60ac09309de13b45d1cbab21a62e8c0f88b4a981313b4277854f0a9a2e8c8698baa95f313ac277838f07fe2be225dc3ff01ba12ea006c5070a0a00325f6cbf5177307dc5c04b9b883e02fc0d8913901c52de627684ef0a9e15345fd90d318752dae5e88b6183ee2d825a1c4ed09de30348698c56965303ec13a49e58ed2254e37e8098927b430c2f048bf89e231a23bdc4b90346064427584ef164a1dec20f80eb12b51dee27584ed1666024c2778c6b08fe31348698bff03e22db238bc08f032206640b946f38a6a0732354c4b916d5183e2fe80fb054a09d21f3c28117fa30b460e80c38576403a060c3e31af5024e63883e7190a024c2788c888127030c1f38c85012603046248de718f613b4277870918c6154462990d30de5154623f83ff0aa117ce90a81910332443c0b6455189da13bc21fc4ad16450f9e1f3809281832fb42a080450126379c63d80c108a632143268c370c1e0a34200d249206103062009125018110062a08bec8183024c06083e78c9a30dc9198b7882a30f9483e413980aa15441b140c18c1e0d2464287690dfa1d7c3c280931bce31ec0618b430d6213b435f84eb09de129c59188bf166619644a98b3709b63224274815107ce318c0608bb9054e1dec49e8c270bea10fa060c65f0d9a129c0d68785066e03c409c843f018217cc38b87b10d5210048e749538186129c3c280931bce31ec310893d087e17d4613877b09da06440cc817109ce2c523bdc77b012524f60498de718f603c407a8bb9184e1dee7f982bb0de730248198b788c1f13b41c1920f096a3212087c5ef21fa409a049c0931892183c30a8c89021e325436186b90d6213bc63886e919221a442f5867b1652107459e46e980921514908461580921eec91d460f9736024c624810f192a1ae40d186b103222de43078c63240a31c407583dd07be03746448c910d2219ec4af460f8c1e2de45cd80931892043c0d1819118e203ac06e83ff18a61ba430a8c890d861ac44a2841d07d217ac4ae461589ae12e430a8c7a8dd313ac7f383b3083624f230ac1910332381c0b7460f96f22e6c0498c49021e068c0c884ef18e203ac06e894e821f0ce464a80c309da13ac3078bb9021e118c2378475021a31ec6428c89089e433c22484b5238a309c288902d002e0ecc64881c106ba2e6c6388c5316f2318c199805300f20ffc374877b1689183e64a81a309da06447038c7b08b611546448c85244a12d491d83b3173631c40758c5316f2037425d83ff0e12318a25dc4ed09d613bc4a8842d12a5024e64a921d224a024a1f7c29d0c290f9e81783e682a312ec0a88c63205e0f8c1f28c15192242bc5cd43e787ca30548fe8b9a8127325437985ef012614f41a587650f721da437e860f07ce0fbc33e8c9087df19e464489e507de0f8c5cd921918c50f9e27584ef097219ec6318c911af60f9c2bb83db173601cc04c46f3992a14f41a587650f7213b42758c7b067e113c613908f0be214f43794093992a14f41a587650f7213b4275809318f60cfc2278c270be2381c5dc86f38516185221ec123035a129c36680f3a21a13e2049cc950a7a0d2c3af87850bde11040788bb901e603b400780c3087a048c5b58c270ed21bf45a186b10d7e13ac2778b17164a06b4253865305a60a840a3811d0e1e02cc3798b9b017e024a90ec47708be48745dc523b8d721ac427583eb0d2613a259dc4b90cf62cea919c1f317d948c6275868f07de13a2913c3ed221d48961f492218a8a43c28e2c4ed09d611dc2318c4918f61eec00b8448a11f381c5dc502f89d613bc4eac08b0b060f6a4c4c5fd04e91c261ee9204818747140d1819109d61c2463d80c3173631c40758b7901ba239421688e081871c2463d898901860fac0b589d5189211845dc4709818626247038bb90e122e6c1f589d5205e3122384c4eb219e147c27784ed089200941ed8c63066a146400f908f18a6381c5dc85fb192a112c613828b038203b401d807902261c24370805316f1275606189890d861ac41f78c710bd6275290ece0718f5483e1d08b788187030c33c898913cb13ac27440c3818627944c491c50d721ac427584e9139227142168c7b219e17ec349520589d613bc1ea83d3002a143c3b551e7883a272a061c98909ce030a4eac4ef139e10744ed40c393ca31c427789d50d861ac420e85eb13cd030606080c30dc127964c489e509d627248f391c51c0e27142168c7aa3cf479c4e68bb923ce26243478c9523d646546248477138947ae0c8819902d9479e4c489e589ce262463883ef0346064427789d5083e03ac47449899312322427584db23d5262664484eb1312479c4f251f189da13ac6c04989a3de06440cc898923e205cc0238bed0502405c61351f1832206640b851ef8d72) (ReplayFast.packedGroup 6 0x14d404a810b16f213b427584770712435c606833f089e11248678c2901da007c28c85ed050e1cf412d82b103c51cf6649873c96df025425d8bd108ee2fd25a1c01f173d12ee25d80951bce31045a18c3103f22dba5a1cde708da193463a44bb812a2de4230845718860d7c27681a3877212d204ac0950a22151c86781a317ea118c5f041a396f2025428890cf0a8e2ea42a2923b0e1212ec23181a2897714d45c98c5b18d2315c63e41a398ce2e745a18c96812b2de40d184ed032213ac2778ba520561c2404a8de70892005c3dd8b6501d612ec0fb8b8717b22fc45d18bdc8977042c7ee8b4f168e2da45c08b7d16da06ec29a8c550f5d02560858fdd0e1212ec5b78b4708c62e042f983e9012a2df225dc709034606440fb8b8717b22f8407584bb17b92e965d38ba508ba2f840fb8b6e97532ea4646846318ed2ea623a845d18fd2e9e6f38ba508ea2fb25d2cbe916eb07dc5ba4ba381ba0ffc2ee895496f32de45c64b83853a2e0a5d0c13d13752e3627684ef17a92e2e15d8273003e2f9a2a7d00f17ed0f9e2a6854f160e07dc1f34b838cfe043a5bcc1f7160d2d9636186b10bd52cbe35f86b10cb12c1e27684ef16ca434c5a94af99c0e300252dc2a1202d289e0f581f716a51aa6150858b81f61406023811c87cf13b42778c2687cb0f1c039809309d6381c1f28be1170e1404913923117b22f445f4853308b20d0c3af87850d522f241e3860f00e62e1c35c819923650f961e383e507ce162c91886b903320a045138c228b1701cc6e643e787ca024c1e3807309d637342808a5b0b160f9a52dce070d7206641408c1f144f46cc307458b8972162c04984ed09d613bc51383bf160e296c8698af903ee2dca57cc4f103d62ffa52dc4b914b611fc2788c4c94b731ac57c8c4e8103011c35c819901f6183c01780810601289e1f283c700e6373402382790c9a047407d86eb851a0a0460b458b87ca0f1c70380730096443c1ef9227171e2e4c2c582790c9a2e3408e827d01f62e2a1f2c3c700e6024c1f28dcd1c0e13ac2809227246230f46208c4509721bac2758501187a13b42778c3f07fe30ec86981eb17f51bae27584ef14b6188459284df165d0f961e38e0700e6024c27684eb09de0d046e6850103ea07ac0fb92310dd6289c86983e5185630c46168c2f07fe116425c8b24944f2fe45ff864d09e2300a3bdc45917ad1bae2758501180a0f94619458b972a11443bd43e5854e2db427784ed21a62d941dc8b6907fe29021e3c07301262e0c5d083e5078e2eea285c2bb04e10f1e29a858b0dd22ea402283470ebe40642758501175a13b4277850b0a0e086c5d2807b175e0f1c1ff8ba28b170e0c60e8ba906b3151402483588a1713ac2808bad066a14d40dd8c090ebe1c6c2b8821b17490f960498ba10a6a01cc5c184eb09de2eac3758bbd0a162eb483e8bb107ca2ebc5d48bb507360114513450b8dd62ef45d38bab01262e8429a81bb181201cc5c183350a1640e45bc8c1d175218545da8baf0cf617742c54b79974206ec37580930a6a2ebc5d58c09177a2e9c19a87b30dce3122375c0731706024c3758c1d16f2151c5d446eb97561baa5d9c4eb09de020c1ed4bab8ada15bc5d6902f17492de61c18c1d17522c2e024900c8dd72de42c28ba100e62e0c04986c30d6213ac27786eb175248545da8bb1175a12e42f58baf0bba2cb458583ff09e22eac1d98bb2976313ac27783e120f91bae29a8045175e1bac1a34ba789da13ac2f785f1176236045d34bbf8a9a41225dcc3930712310a3bcc1b120091c5e0df852f2459030663284b918f901ce3bc807301821c5a5bccde7176101ce5bc80730ef2024c8178bc50ade14bc5ee8bbf0f861bec84d8b4e96f301cc5f8495385760772039c779205e01cc047821e80e700f4049853500e61da461c8b7880e713ac3bc84ef0aee0f6c039803d12a52de6275877909de15dc1ed802500e600546bd83df01262ea45bc86fb0e461bcc13c811c96f300f404c47bf87fe04e21a5c9e506951de63bc8b79186e312c03c8c470126314c5dc87be968714bc6398b4318af411c1ff87bd20322d125dcc1f720822e023dfcb791896311c61b809317ba1efc04a47798e2e1de45bc8c37012614bc6238c4b00f2314c5dc80990dfa1f148238bdc98a71c8c37d80989773024c61b8c4b0ada2ee40478c5307e92ee629784eb09d219e45dc87c50b25314e61b90f704f2024c2978c470376312c2b68079066a17cc2a384e701322ee431286f50f8a17b42c7855f0e35312e5ec809303ee2da2624c5dd0acd1efe03c852f208e45a43df40958a5e2da45b690470f7a1f0c80c86fb168a107c04a4c47807a00cc5a74c3796fa024c0fb8bf098371ac435f865296f31c5c3bc922501262de461b8c1b0a662f4261bc03f17a1306e38b877916f2306c3b486fd013201e45ec4c1b96f248940498c3917a12de661b92251c0e024c29a803d16f22ee43b48c39187a306c03c8281013247ec3794c39868e303e1d1839b16d92ee601e86fd0e4a0264379807907cf07d40f583e696f3024c5dc803d012614d45bc8c470ed21c946244b79812614d40dd8c37244a30f46208b7918360cd42fa82890de61c7438d85710432303a61bd22501261ae40cc91f101f6305410c8301186e06ec29a803d18721c743918767188e30f46258c4116f2)) (q (ReplayFast.packedGroup 6 0x40441684bcd979a2f541d3839919a12f5673883a119ad2f3666d8e95073a39d25e4c05f20dd2f1620d8ad49757016c5d54bc198c2338a5ddc41f15a92a6e091812115352ee66b58fe91a6d2ed66a38d77071234fa5d9c05d091e0dfa5d8c64d0a912ebe6e2828b1c512eb6258914097570b040f14ba9806a33425d3d10d09f92e960888146813703ec13940978136000c04b4ba382ae0bfa11bc2370bad2e860da816c973f045c0078098972f144428682bb17ce007c13b469b83861a6a087c463021d074e2fa81d2972b06b48b64b3b8a72402231cc63916752be62588af8818313640604b8388ba2e0a2a5c29d0a952e4e0198c12972312c48eb4405883e1012398c5c10e612e3e0d49178971310948a1483385163fea3b6c42510651d863b687608cb70c7c32d4b818a7240825bec31b20c92d962a08b6496f701145bd4331866242da3ecc1bf0fb12dce066905a96df13ac7fe4b65808a0d1a539c53314e5013e231804e96bb01dc5a9c56f04112d4626183d89677149c2929001005e0dc424c4b2f89b24662596c1b523352cae32091a892ab0834659493992aa24e2592c15909a12c8e149829719c52be603882db23852bde02e837a951f15ec1ed4955884a108c20d895492a3138c22649438aa60df245fc059034922e6212841b128522962128423129520ce2148af0906320c425584b111c120c646d84ad12751fa63f48b05095a27023f4c4ab096227723d9c7b31bde0a046ea47b385320a0c72a47af836a03240d247658f5e1ecc3b683970ec91ece3d787611a660e3c69d47af8f661db43d787648f671d8469747af8eda0ea47b3479585ce077a3c3ce9907223a0a3b2c7651ef11db61ce876c8ee31dc4791829f1be11dc614482871c491db61d1838b1f311d961d483911ed51d863b08d59071235023b0c39b070a351239ec00103d62d42384c60104e91b9e0d581468d7f070c19d855b20e1185641888330a5517ce66d82811a25159e2c1808b09ce13941ec45518b9a14aa18ac6d50629153e05f84210b7e101a25dc6af0d6e1a4223fc6d70ca1113e0da80ad211110de0db906a87df16fc81243e592a210744b040c1893e43ac8c484f6812b1ec43ad9058810311242889228809f010414f810e801b2de40c88199009e003404080c1172a01cc085809502de1b0c35884ef0e1217cc1f48c5d190e17ac1f78c6a818302040068de716f21b0c35884ef01820f945c98c7700e61c242f983e9012a316c63e85eb18d20fbe1ff85dd164d0f960608b7907260204006847f07de042c03983e5172e2d943848b8f172215448f043ef96f2013c1c9847f06be13b41e38095077a2bfa060c08109ae06440cc816f021601cc2788b90810300342a38de701022de490a80c124110fb626d89cc833f151c90440c197621b0c35884ed09de0fb42f580c118da31dc62f8c8b0bba0ffc23f8b2a81831b0c35885eb033e030445f84ed08fe114425c8b350bba31620cfc8bf09da13ac23f84511665020600692151762379c0278b7909d613bc62e8c8118ea12e43748b65190e31ac2ee83ff165900360278b7906660f9c5dc8b6b0a66020403983c707ca381c006819f172a2f946438c75184206ec02285f507de1c6c91c43ef8ad215b45d98c5c833f003404083c71c0e013c5bc8bb907ca2dac5bc8bb90666067c5e48be107de11fc2fa80f508a61e1a0cfc533008a0d1c3b086e7033d0fbe5a78be108a61fa20cfc53307ce159c0cf85dd16da0f160fb8bdc801b013c04083c7001a403c15d8b2e810302540278b7917720d7c27683bb01020f142538afe878b013c5b9804f03ee2f92040c04f16f20d7c1dd8095177226ea027c081009d067e5f881f716f9013e326804e810307d40fc8b4e809f2f340fb8b5c80232c9c20f895c801b0034601801100e60f1c5c48bc11c0e3004027819f181a117c22d8bfb0c2a3012027c00d180600441e3807317122f040408e07180214d45bc804f181a17bc1e28bfb07122dbc6f243c5981a381c60086b90d6213ac5d886150dd22ff46028c0b0d222cea0cfc64d03ea2fe2040c08105363032040c19f0d7e19345fc82cf04fa153a008c011181a013e0068c030c9a2fe40fa8bc0802302545bc801117f60e245b7853306921d943dc804f180217bc1f74011809e30045c0809502162de45a98bff006a02045fe80110a5e302c37491ea8103042c0c881990e122ec40b7401180a60ccc1f384ed09d613bc1ff88b916462c9462884370ee21db400883c50f65013e04a800d16f2067c27686bf09d613bc19f842b089e0b445ff8de7219e112460d851f004a0b4c1ed8bfd07fe2c8c547862f02561e54242400d96f20e4c25d800d17f6013c04a8ba116a5013e27684ef00e60f1c5c48e07176230045fe847f0e7a2bda006c4bb16f20e4c1f3853316de1ebc03983c717122f040dd8af9066613b423f8453114a229c1a4875f0dc61e1400683650e36013c2f785f5181a02045fb47af96de14cc25d8b79072613b404a83490eca1ee43d78c0108fe2bfa3d7c4ed09d61eba5c0c4ed09d603c40778c011b022fda5b7c04517811ebe19f844f1bce2fdc90b8c0c897712ec5bc835f093a0ed225dc7af171212ec6028b61a42a18523d7c0730216023c8f5473d87fe2ffa25dc4f117fd096e0dd87af212a1f6204ac4bb16de02545b08b6f0082) (ReplayFast.packedGroup 6 0x1cda006c00d0125475e0c9819b0119474687f8ba0a39b15141f485b6a3670cec8d951c58da21b345744e178aca177a617cc2f1c2e3cbc1c28f36809f14fc027454b8a6e152a60cc03b183108de2be8236a31715048c54c678cde319a615c66918552fe63208bf89793156c5e450b1884e42c28b8c32322e1459e2739166a137426c60941e783ce07d40f78e3483cf3aac0f38ee2a367154c2955127a0760d0a1e9c57b07a54386211841b16253b961b48b2a9da71fd453a846d08a6386a6d4c4631b513b367e684611c49370e6e191271bb9370e22f84771ba536767c981eb1dad365e6ce8d9703d6370a71bce711d9a07ac7bc4d999b3236240f58dac98173b4c73b81eb1f192d561238b54927b1b4449e8c0a99eb33d471b81f703d23b92773c55503bd300660089db093e277a600c4ad1801313e53d82db13652d565aa8c4e99f31b4487085e08fab1f5484a42378aaa08da64bcd6b19e607ac66d4c5b98b63b9c75981e91ae9316e62d8ce103d633e262dc1f71c75313e0da902f18f203ac8448ba102e6032c62d8c97189d309e0d68c26a11f26e44df4f9d87460e2c7ce4e4ba11e2bc23eac7d520f9391603d922a9c83392c720845f1c89359e23884591acd33d667a8cdd03d635c26cdcd9303d2366a64ecc9d03d632aa6c2cd9303e2361271bceaf03e238da8d4cb19083a2c42892cddf03d244928bfc1d50a8201148bf4e8d8a7a3ad2717ce8d03e238ba71dce3b03e23aca5aac62116a944ee0ea913b16c92d5635b86af16a9466615782bb0559451634992150d2d38e629a8fd883db07b47158cdf199207bc6674e2b9c5607d40f38cf69c57451469441ed9c5607e40f681f31c7138ae7658e2b03e2399a765c1f703d23b2a8c5c5390a663aca8bcc5350a7615047c8516d8aaa41ba8abc555046641ba8a2c1eb19d1450e8a18cb9197a117c6635143a28611dc2308d66a28734fc2318d34a24f11847534e2d9cf238b40f88cd09a0f341c0f58ce48c2f17bc30b51259bbe07c475a90ed1bb144367398dcb08c639f2885cb03083a2bd2764cd251cc607a476450fd934e12b456050e99aaa07dc74a50c38da2449a763d0c31e9207c476350d785c626da867d0c319df33bc66b50c383da07cc71850bd9e923b1c0f88d209def17348318c8a9db731348c54cef83ce33ba75dcf271a420e8c7a44e498c4211fa713ce4903e207dc7134e499c9207a475d4c4d989a07c40fb8e30989b3a640f48eda9847308c67f8d0707363402611cc2307523bda09dcdd50276398a4a1c943189a007c22646118bde184277dc6071df542de0208cb8a15f1adc3578696a1371b448034f25959e108c55e4c4f8232313a70bcc2f07360e3c792444982021122626c6bd0aa631346404bc59c2e117c7004abf978a2afc5624bc588462f1284ac6d3064d423e20e8aeaa0fb1b4c2f05065a2ae416277bc39d1ded2afe20e8abea0931b448a250478f26120a819c6210ca540be0c5819b01d5409e19d8339076d409605783f4994f08348de46c38d8a1b0c2be8215194e02140d24aa3860e2a8a804c90508362402802c41f157d3ff68088bb69f330c247cc4ffb8d6e1abc27391d09fe73b7c29547438e6a1d0a7f4c2991c253f9e2b985b69f3706cc27e4f99860e2a9a7cbc5b10a553dae3e386829e2f044430684789df7041c2264e6d917224da639c6b70d7a097c63982fe9c0f10a45674de586ea01826e6c6b70d5e1a4a6c0c41b12ad35ee1b680609a8f04640b649b9884626e25fec6c50d8603fc5fe4ca78112321a64bc51d0a46175a64acf1705023a72649c121056532462a98380991b17f41394c8b819a104a644cc8919160ea41c78d42991735ac1c88f9a991335547cb83971f61291e52584db148d321e2be8214990b35547ba83a31f6132062a983789503048c0908a809873312c61c4c5b8a36316a63fc57b07ad01fe03f807d034931f6009801501b131ee02c837c98ef0e041de4c7383260b32638c3a3194d31b60908a7898d7136c52949b9883a26e2633c267174531960e891ca81e71b34079402180420df2631c1b1083e13f2630c5190a3e175a25dc4e70b5212ea62fc2cd059604c48374c5b8a42175a079c1ad095a044426f80f298af442c27c4c5386d2124a628c1c3038e0b2a627c6c50d86058408d91d5034915462e88550989b125c249813306f9312e19f833b092531260e3833f0c0e14aa623c34107e9311614e8eac98833a0c1c58e78987704f46e24c39a002126261bc0d90349306e24c8c1b092530ce86284d495f3048457c4c31835a04846134c2f9e923ccc1c48f26985b056427184d29857139489446f78dee0262614c025003e0362613d10d09ed308e77f83a31de5308609a82d0981304ac2424bc18d5e1af417586528ee30ba4329428b8ee230241458eb4829b05345e04c1f9c4a0e6c702428b85160a7c72c47478da2305a18cc3190c5e1d1c8e54c1d8d9a137c27c4c1b825e113260bc1212281304e36884fc981b04840a34c0b8da213d2604c7711bb12ee685e8bb8980b0e8c1cb8e6c9807335c73883a31d3130062538b3497ff407409b4bad8daa2eb25fec10303492fee0ae815b08992fe609a82ce97ef117c77d4bf1896247325f6c3951f3105366308cc7050e34620a4c14d02f605225f2ca5d083e24325eec05b03c52f5e1f5835697ab)))) (q (q (q (ReplayFast.packedGroup 6 0x2252242c23f2679049e093843109094cf699c8887113216fc40780bf06720cec99e889d0d964cfc85883b910f54cf6407933511324ce44438421017e4cf299fc1a9104d4cf699e88950362038c38187ab21421364445533d867a0cfc33484cd09c2220a99cc5d526714cee435865f2266225299cc33b067a035c20c53378326062c0b85335901e01ac413533386764cc619c8764a65f0cec19e85c908313f467e18f8508be3f428d2c15923494cb62e484109fbf035c7ef532b84be4ae2994c29b1ca94c9e2539250a1f718dc16590fb18bd4c963018446a4f712cc93d53239e9a0a3474e4df3a6460a6c6f95323a64637741428dc6a6470a0c14e8e5c89931b1c26492eaa6431a3434486c6a63f0f8c80d531d8dae12d432c531b898a19da395c33b06de1cac94a45738ae615d43634c3780fe30da98cc543262f17ec31253158b66168429553139f6a38347d08e9504b63bf2988c637261f1b5c32c530d882a4af2985c76320721642984c12f2529462e2fd844ca2f31af4357865887a303441e84e7ba2f2462c73d852f1cf14c1e30d861f0a554b3e36f92cea60b26d4183899aa6071b6c5ef4e019c0a119c7005301807e0d1a893d1270b214bfe31b82d0a5fb380c2378f92a5f737641418e5896bf010c1a349ada5aa26b2105c2f116be082a1e8c3d120354be61f1920aa5ef1a3c95252f5883e274a979c5c919214bc636b86930d6a11fa1a8c35706a20d52977c41d146547062118c130f521dcc8e051118aca1b4421184b12221470621191c098431904610443b80a60cdc37186e1087647da95ed2bd21a54bb62bf84c707b14bae2ff844ca5d3151c31252e78bf64b96261844c9be70a641408df2a22b445406f4ffd9ffa40d2971c50f0a3e1892970c171242a05b296fc0b502e5457e276915ea5bb180413b52db8a2216da8f3c23120dd05f686382ff0cde1892072c0cd0bca0da481783b707c2322a06fc0df02fa03928c4d1e713851e360c982fe88f713e423d878d0f4d130627d918909814b5696a824513b54b5e28685190c494b564e292db09ae4b5c96a89dd0d9610a40d890a1229608ec4ba52dba4b2261c96a89dd036e465c18389a0a5b31b7c21b52a38dbe4a8a96bc24311c14b560db86db0476459c4e252d382b21394834821d02e54b462738698a26f074405e85c10fc644dc07152cf85d218dc32c52cd896213f2803c5c10da2490c2149006a59713142234c558a763152964cefb176d4b1e441887f005d4b160a491938356464a2bbc57707b12ffe5ff81a4a587071410f523987e648e41fd4fd99df647a4155453d8a7214cc29e8fd89d1b14cc746509f807e427a960c03d240640c262ac03d18a94afe29085130b6d48ae0e2922aa57b408c7fc52bb96562f245fc52b98c6e0b3295bd17b02d94ad601d809897d30c7c19082a104dd2dd65ba8be8a56745a48fe52b1837e01dc370519fa33e1f7a5bacb75012537b69588df308be37b2958c47708c23c6a957c54524154176921905d21291e6626c8b2f231243aa26ec4dd21d5162e8638157217e162c0b847918f321e422e9c3230ba61b1a956c1b5015605ca955c0b507f54aa61d9929aa54f4a3c20b52a58a8616da951c2e9086d4a661b49298a54317e42fd8b24a53b0574899844b25394a7e0ae929d8cea0bfa81ec635096640f294dc54706a917462e88373082d4a6624a849303361af420b5297836a4222013c0270a554a5631a8496a5271abc32852918822104c35e928f8336126a8d0c41108261adc8d0528d815a0fca62acc5521ed44ce0ae91328cdb19b4338852aa517172480d46178a7e116c33f829b0c2d4a260668416a50f012c806528584562f22941c23d17914a061de8354a4ff179c36347a3807a1e8a93ec5c906a549ee36e92798c6a194293bc40b18f549d63de90209fe70ce41a68ff2a423139c90843c98ada0f22736c6d109f5163633e85370b192bae736841f15d549ce30d861f0aa149be19086370d8d02a62cd80a8886b022c21a526d80be49ba7f0c6350ca531067f081e4980b49b46028c40a4e3260c0358900a4df156c1be526d99be33441c48cd2a4d701c403788d2a4d318f424c52678c0209c28f6c53f23d917fe30185ff0d8d499622d8e729d43117c7505263936e01ac49b45f78bf217dc36352618cbe1374341525f8232046c87a50bb818a42ea832c6d30366108c832525d8c6618c4295525185c649427cbc59f1f2d496e1af91baa4b31b7c1758436a1f31b7487c86310c36194a92bc5bf084217828e9c1af23a5495631a8369207a066c20b5253835e01ac8e9d1d301c5494603591c3220a4162927c369077944468889066a49719a433286b5096611fc30f8c1b06de41c2924c6db05d640ca921c6d12485491e36b8690a48b0da48dd5243836210a427e4027804e0f62641c61b08fd2f8e0008be303d6320a91ec635093148ee2e080bd216148e62bb83daa467155c36352279542489a918c3f707e61514806522d88b211c47e6522b838608e28a6d14d05a148a62398e1e86f701641bd4aa5860e0c2455251fba3f647f2913cac706062ac290ec5fb088d3b367668f9280431474010521786f20dfc02c901aa42316d434c4d47831a06540558ba11a8e046c8ea520f80960d5a902c6b70d5617aa5eac1351656408c5e48bd4a3e3188434c51e18f06) (ReplayFast.packedGroup 6 0x20dc317812b23861c3c388873f0eaa0ae40e8884b0f3e1212016cc0906c200b4999885e805b008c02a83610a36078c44e9333115600b467481d1047e211a016c4a10046006c28d81e30a4a00b43268521090a00a442382eb03a209cc4298cfb19920a24673452181b61d72289c89d0942025202acc090a264ccc02a4513927a148441443858dba19421b0c36105ce0ba419d833f176e1284604801b0c9a0e1430a88590a2622aa30ac339067618543b288528c2b091c01481ab113a128419c833b0c2a1d54388893d0296052409188a7180a0a7c5da46158052227482c451380e20ce419d8c0505362ed21c2cc0906720cec3b28828812b1b5404a4361913a128445d836111862d6c26b84d9234a232a1b0c8bb048e0d8445490f326720cec19f8bb718120e1428980710a4301bc3fc4513913a0ce419d88c11a350e1641488a702460e121b0c33b067e2edc44e85250a26148428d811f03364cbc60483850c2a1fe4416882900de0d821c2c1ab070a24f6038806b10210e1644e84a106720cec19e8d1b1a3a347c0a587130e060e1445083ff206e204243dc89d06760cf443d8bac86c30d8468e48c1870a347245dc8bb00510e161c28d20911b18bc446489d86764cc449e487b991621ea3aec811035e128444e86d509fa23043d588a10e064ce43ae8846927b24f44148c0986720cec1dc4bdb8dae40ca45dc6df090a22ea5d3c18b20d524f616982e325b200a2460c0bf083e422c63148bba0d6062c87988a98c6e0b3a44ec4251105226636684f8912b06ac84a488d885a3022314c62923ed025604a8f9a911706b45d34887883a4122441c811083e10a44509353115521ee20d8423117521b609186e690d706c4845485d84be0aa2428c5650846419a422c2430051053e0a79092905f06241804827816a05d23d3cf6b0f4d203e16a8c6489530cec19e841d1916228207ac5f501e912864078827095220a4250882e8953128c25488a2904f1274813480f893a4d04460849d0a4a144c290851b0c2a12bc81388a68fef01ac89b472d83321b1a12ec637059503d607a82f104ba1cb4853478d82ae0bea294c29b0532387a21cc4292295006e19c833b1772006a1a4c25f05960b2435a878c8037006c2948139992e04e477181e91d5504e60fb81f11c69006e09c801b1ad607d466d401b80360b9c692413980360b9c813813906760cf479e8f351d9243cc99c904f114104e60f981f91d55015612388aa80370ce400d8d371cea0ce40fb8f868037409c4298525005a006c02a885f04e63954127886d1caa0a1409c8eac80ab409c00d885300aa409c170882880ab398c19f8e9f067a3a2c429805506062d6c25c88a880ab0ba4014401ba04e214c02a8281003501568138055069207dc0f981e91eb20aec771401b887200b400d811c86931494016801b04e60d2408e8439867e3c646f7846111450d261408852865f136c21e41398a4a144c863862480ab409c4298525005a015413985f280ab336c4138d250a82203c81388530be6409c19d833f176e229c19e8d4b1abe350c3fb8525005a0cbc15d827519e60bbc02a88a9087210b41a4875f0dc61b841e18138904f0cfc6af902710a61494016833b04fa344c1398275176e0bbc45388a9085a228a407c039008a336a3f2c5390b1e40ec3ef47cb83560b8c84a46279c3e11847e244e18d6a1a4a014c7cb0c4e227401680230052006c3f292c709c200a419c84e7015a48e2270c4e117b51f9619d833d19151f2e242824b0c4e2274011801b005a00a496384e70c4e2274011801b005a00a496385a926ad1f1e24e8ed28f6f02f4070c1b101c1189e31387b709ae136c99e46278c4e161419c833d0f8e203c05583f511051f1e214841f11324d4c44347b78d9a1edc40781b109f61eac3818485108a02f499a80e28f6f189c2c2802d004600a419c801b067a02ac1fa92c68c4f222c41391a5112a136c49e93550d9a4cec24288450636189c3db87b50f5a1d443f284fb09ea1a0c0bc8455097d189e41391a5112a136c49e87cb11321b3499d8627189613d43d287a70f2e1f1c341860b0c1a4ccc428887b10d649ec446482791064d543e588990d9a4cec242884506360cec19f84d709c6225444591750d06182c3068851251a1ea43d287110f2e1ed4435888d176e49ec42e933f104d21ae36e84850c5e137442e886b05ce097c87d528d89ae4cec36691750d06222c49e8339067e13d423584551ee545d644584d7127a4d54366933b090a211418d87ed0fca1eb43da84f50c4e312e24e849f1896223249ec8830f96226419c833d26a6221c20f880f015a16b41fa47cb91064a3426b935b26a2121442285c10d9a4cec27188951116178467c893d0fa61f2c0bc87510f8e45d2946c5d90cf2469444a84db26b64d4419c833d1f724a3495f535186760cf420e9350a6b7121442285c1101e4d660d8842919f14d5e19c833d07e14cee19e833f0cc24cea9aac485108a0cec19e85b90b861044443535386760cf499653519916221a242c23d09094d3e20e8cf8a69b12d43c5849aa697048c6cdc4a7228122a619e833f10da44cc4544d859b0a07dc6cd5003a00642829a4cc5b268f1a0467a432d836e0cb29a2c9391db5121611d848497b70cf419f8bdaa09316fc824534389664d0631a8c4aa67f2be443d533da34a)) (q (ReplayFast.packedGroup 6 0x1e8600d90788f3f006c838479d80363ffa3ccc01b200100be00d802e8a57006c2954787895a2e92015c1230daa366a00cc02b003204723a1c6d923211cce3c38cde8e5b389c6838cca824b04941fa466389a248e20f7c00117d607bc5e5462d8c6a12cc647462b8bce17a4313c1970e5917860e381c325fd00b6233802c8a4f06b49664525835a4442291c1b320b9147645c8aea8a3712cc92a4187830e38aa289c2e726550f6e36a8f9a87a3180c96543358a823a3218dc3df255d0bce3188c82856b1b548e242038b9a0f42100c0fb17d1071600d8221095243d20dccef72511061e0f98eca825303546bd412587f6138c1ed40278ff204940138513038a02ac10f85b5048e090c0e390d510fe21bc181885516aa1fec066901a804f006c28981c50156087c2da85270a2a148c28e8fef004e139495641258ff204a428981250db2107c0c388b10b56410a0c3c51b024904a6092851b1025049631381250952071c0e2851321aa06dc36d822122ce21ba092c62724b2189c2f0812502524a8c43141298952071c0e18128824b189c2f084a9038e070c0928525100604a612781d11c523b0c0fb8ce6824b12a411085130c4e06dc36d85e122ce144c36d81b725a604949518860824b006c25480bd0a4e147428a8523004e144c19682d3049e198c12784a90636071c0dc81c3038a07445be8eb91c523b0439987370406080417981cb03920cd43a08187056a04a4092862d0c564212331c4a9017a144c19682d302f607445be87430565178625487ff017a215c2898627065a0b4c29285e1109d08a636882288c4f12a4110824a8bc32df439987410952074440f85e105e2324a2f0c4a9038607140e8806b19c9144e3ce86270bc20f0428987f50cc6226c43c8247102220a44678585119a23140d984a90b8213643e38cf9117a108c64588ad06d223243cc88388cc7189c3ce85130fea20a412388110b0a198c400879f0952225c2e0882d19f1198e182887509b6198a3cfc1b3035a20923cec7f509520884125851b0c4f144c3fa879d10fd178628985e10fea12a4110862709ae1e7c12592ad02b21e8418288168f4321e426d88748f3f146c3cec79f116d189e2f081c50c4e146c3ce821f100e1e7e182886e8f3b22dc18288148c4f17843fa84a90442092c28a8523038a02ac10f85b71052189c331c79d10e5189e1828303119a216c182866322621e843ad879f0c4e219a3cec82105c612b45ad45e18fea12a428a8523038a226c43486610d9a200440d821f0b0a202c12385b7112e1704414889122621e743e785e1105b107422788849053056427192ac901712a4110880b0495206e05a887e902f233426c88c4902b02d44374811895208840e28a45043d202e2d6887e900f16b445b47fda14e405493a45f5807e47f20e9c5f5170a074a3fac2430952071c0e182450fea205c46781b108521b448a59243107201ac25391371192308443347f5848a1fd40e381c524b2215c183878d10ed1fd63fe92590fe9201605a87268ffb12a436681c3036210a48a590a1239e135c3fe808f268e417a3fec4a9017a17040e2821f0b0a17843e98705230a20d4393c1b722ed07ee0e88b7d0e4e07ea3fac1c7038a1ffc183878d100d189e17381c703860972254c4a9047e1fd43fc84a90c4e1fee458841d11691fe60e18eda8feb12a411d87f50952189c0e280b50a26087c2c285b50ff21fec4058807060a205a3fdc1c3085206c486787fb0ffa221444d85bf19f2200626f88888ffb1f5418285bf11791fee43888690b7e1f523fcc89710ee0c1446747f5847a12a23e3c1b3269d1e460d790948ebb361464e8c9a8ea7066c11c462f85c6494a313c0d70baa48aa30ac79121d5170e2df841d20f912a625488490a3702d42d692c28953146c42184a9109a0c1428988408953071430a84a90b85185628d824a8b87087c2da88488a4b0ba40e381c305960b243568ba68a37206c292851b05d220fa28dc5131082170c41d82430ff601ac0e381c3049e146c67381eb1a2d170e17585258a4a496441d45258a262104183832d109914860d4806b0285146e3fd81c7103601ac6664513838e07143c644a9815e08f442444a1835a12b427e4485891232621c6c01b0dba38521c4c4a710d90e1e32186490d8d0d862148906867f1af4949433d8c66157219cca750fea1f1c313424197720ce41208399070e350219dc1f11c650ce61208d2f071a34ca120c395074e0e847b3402d88d611547bf402988ce11942288f82804731e40b6401b981200b444e8241090a00a4879801b05d642f200dc241090a0ce4604801b004612844298801107a15948034339908a090660482408493126c25a42418046227425090650482144a016c02d0482008a016c4230045006e999802d0942006c19c833b034509062548882805b128400d8023113a0cec19e833f176e12cc948885f1146228441481210da210740164229836210a482f4055a24a450a016c1111115008e6048521005a01541b0802326660cec42f881116e609044508847018a170c0e8822920ea1d4c3cf40238052008c1248810804700a424280230a36078c19c833b049220143fe81d119da33dc1c48cea8a431484455802d102a0d844328055106e0484292887b005114960168243102914861b0886500aa22742509343118e) (ReplayFast.packedGroup 6 0x30fe19f9179109e0bb261ecd6d1f120e8c7e94c37877e12cc6484bdb8c6e0b9c5ed4c0f8dae216a604c4ff03c5300e239888497ff221423b90de97eb04240174be98aea19bc2954be1a2be18f42954bd99fc212d25e8c3c5135a129c56c436f86de15725e5c41f15910f1625683c4978b136426f8ae689db13b426c84db12bd2ef60d688d8975b006c41a4ba786462094841446188c211dc6dc4ba5820243125cfcd7d1b06117c6bf446988da11bc2348f8e973b34847a483971e6518fe31f863b0a552e3636b8221095219145c4c5d300352e1e2bf83c696fb191432583c696f3009409b4b758c023fd25b9c6470c9e0f1a5b6c79915ed2dae36e884f16d3202c3294b619b7a31c46d54b4f969e1ad45ed4b57839e000430082c70ae614aa434c1cf000206943ce8868969f18845a5c6d70d252d1e0f188170f3a069258fc41b12552c5e0ca8b07831a05c257fc6b50d56194a575cc0315d633441d48e7895d70e6c1ce8cde94eb05a40b181a494bb196c82a84e8948b0d845324a27852637424e8cff90771273e40584ea935f13fc0f249a1991e195c2a1880a8d4703ec01744818f521e943c987970902120c35189a09347197c44c87a90f4a1e4c3cb8483134305fc25f493d8a8e4c5a467c79909352336046802e91971adc30485ce852f00ec38586fb173d0a4e14982971d392326340867f1f81231e91a92b10de9230e3008272916b22d420d88c2918b0a6c1408f1a918722d42118a5c8997132c31348c18d02164245fcfa71e263bf407a8fa0917b3a6c3408e969177401449348b7884a3602269c66d09a50be617c8214850f383474a82871e2522d6524841d14810f6e21183da916312c4456c425012922ae3ff80ea914f32cc77d48a3835a01c48e048a1a1a215e41fa489d838a08e244dc05b00ae06922e6c19520f63fbc2e68416912f041c3038bc28d6300e43584891804a0472444c15f0349221644288891c3611c46fe488988b2116c7024885978a3882441c66b0d2921fe04481a48ee318dc3b8487b817e16fc8584675836e440a0a0c3d707aa15fc268413f8c6a12cc32c413b827604fc0a0813d1b9104fe667813f195d04ee09d8cda801b003433a4825801a20922d2c00d0b490e1e006838690f300349334877801a30da2b9c00d0ae5132600684c890eb00349754873801a4c82438c00d17fd21be006918c90db003496e45d3801a174a224c00d08911c26006870880ff003403f45ff801a17fa2fbc00d0bed21a60068c4090b7003493747af801a1eba32dc00d0cb51e2600687888c03003430047f5801a46fa080c00d02011b1e00691708d3700348ae44ff801a4332277c00d0d3513ae00687f48803003482b43e7801a40721e3c00d0d8d069600681a4878b127c4d7421b801a19d41be4191848e14720a8d0f7007a480a049c247120101ce4f08305134501464d689dd060a2682006c00d00a22e1c049807280a3216c00680510127042c8f54051878e0036028800d16d9014600683c501250036028815116d22f640c88b7516c230f41ce819116ea2d840a88c3d0a8200e4006840082a306445ba84eb09de0542028c19116ea2d84049821b169e01445e8421b8a6a2dac6078045068e1d7c0fb821b20322c1c1ff8e45042e2d5a028cc0f07ce29cc028875f0dc607dc10d84ff17192196115821e90c3127c25689bc90bf2bfc25389ba90b707dc049477b80d6241a38bc5ef0e2d1bae00792b4801b06445ba800d169e0a645a5816b078f01cc5a3400d812600341e38bf505322ef40c88b7502d601cc5ce43c783222dd414d829d078e01cc0b58b86801b07c400646b985c20b744d341d385e2074a1a2c0f10086045c85683448d6303748cf421b839e289c0f88b4e8333107c56941918436135c0c8819925bd13b64ad84df12c9086e26b86b90d6213ac27788650d2e1a54662821b09e2379c434885a843713ac27786b90d62135c4328697198a1a546f3886910be135c0c8819902e21ae435888650d2a1a5c0b9821b2182183c88784ed22e6218427584ef198a193443386eb0ef52186430886490d306440cc86e9244205ba433ca5309b2293a432c4eb10b11dee2758be117a21dec5ec4863a10e271c2568b1490c3135c8f7485f988631d43bd8c5c90b73164634877b187d216642c84df09b22c7a1f6c3ed1391216658d84db162d215e6358a5680a301440298b788e7b0d5c1aa80130a1a0df20f7c73d03dd21563668b888b5f1b7c5d392b88b4b17a493f45998b321694295459d8b3a16bc405443f894e107421f4853893a214c20e89db093e4a544ef4853893a273c24f929513a1213e311861d0a5521365e48b2a909703ec152811c90931b442f14847a4364064805467580ba22fa0aec15d0cea476422582fe908b035401748438306052a420c0b101461e6241fc0ad174120f65e4841524d920ee21481b1211920e611f922e906f19a434948358d7a1abc32940a1814203aa416c04b23e520962a992328c2b1854446401b80364c1a410c01b2629207e00d8f968cdb006c336481b80364ada40bc01b22f5205600d8d469027006c9254811803643e2405c01b24b9201e00d925e9007006c89a4801803649ca054c01b0151154600d85508fff006c8ea47fb803647222e7c01b0b9d027e00d809e8ff3006c873469b80361a6a3fac01b2121))) (q (q (ReplayFast.packedGroup 6 0x44ec1ff425ba276096a0ccc1991259207e5ff841d0852255a008c81f0021278624f84ad13c1444e0908a92a2231adc11c4b558c6a2d5436b8813078d43ee2598b2a95a72b4c25689aa90a73a7c6ea84631d5910fe600843f10a543e6259923c992f325c72850f5a2763a4c22f8e9ca11f423c27550f3895a315a70acacb16360c24527494f8cee2df240fc41d129d154e40f85531c2941fe1428e4ea00f167c8034ed79dae3e4c0f58e7c9ee3240c5188985264e29427b7cf0f1efa3dc407a8ef4966f41fc59b4dfb886a105212dcf7b1ede3bcc12d8dfaa1df0dac1e6852a96672cdc26d8b32a1d7236420f89aa96db064c5b650e7882a434a870d07908524bd23a3ca450e8d3b0e14c81d498c34c345e44c0384ea31843844bff92ce107c59840ff81fe3b0a442cbff110a11d460150df8c6e194286ac4a7141d433e4c584a714d1423e0ec833c931f423c4c747478e8e4b52866cebb20c92d465a8851f25c91d1e510874714c9132e2658100931f26141718a30863f32342fe8103820603fc18f82708af715ec1ec42d585c20b7416a898ea18322a413950b18dae194a856c1d91041429e1718986a11f0b8416e89a8970f189463085f68af715ec5c349b9a11e26e420d89d2a0ef15449444b1396b628d22bfc57b0afe2dca4a5d0771296107c5894e4ba1c2392a526ca4d083a29525f2cbe5085210744825091836a440a765c2850536394262bc149035a315a35cc6b91d9628ba846ca59083a2992843d2e32549421642d8c08a0fb0bcc2e78e14a0f3239c20e88dea0e3104c20891bb031a066c36150678e22148282fc5810afa2df282ec85b05d9415e16e82e11359253e214894ea0a3237421489caa09f0c8431b8572a093295421489029557143455550338b622da2813c6d716d1407636b8694a017105c2ca4c4186423102466c8171199266617182d71331207e179881ea00f16c470a50058dae31a21eacc7f07ae0f543388b7ca0032d544394fff89ca05d23fdc6370ff5228628b850f0a3e228275dc4b11d7538767c38e1d08ee3f527f0c1571c5d3f4e35a86ab0ca13e5e7cb922e9f8b10d494f922e9f831264249812f25cd3e6e35e86b70c1215427cbd29f13a929e622c8fc4932b265453c82db13593e264a2842916313e0e89d84711d59385636b8e149eff00442148b5b12593b7e0c7816c9a87192c6a146398c723b7c4104f6b9eea44ec74a4f698e960c2a7b3c6b7082d3cd685484fe909b408c77d884c9e67147c96d4df185320a046f84f1b857618047004f1994a2048c4c246f18fb21bc490d4f13853644ea5b6c18b02d91ac61ce86b08f0f06b43c3481b804e206a451c4b1114500860108b6c8cdf14ec3e040a1818e0282133c66f04cd2f5e0248bd691071b6c44145af85d216ba2ccc0270b31351e210911297ab18146a344c389860f7428783d9004a144422644ff839e13fa395c559078d1426395923c82fb055c0be443b8a1210ea3e3c5bf0f8d19063208bd48ff731443fd4efd979624a2700c5a7004e02a43fc855c94ef27f40e88a769bf30a6414d8df89bff2c4420f894488d337fc2348e009bff3e147c584751bfd3b4677a8f711da23da403d8f7487ff391c1ff8e9485270a4c8ef4ef79e4e37d423b8f4c9d8341447604e5785360a1472b4ed389562182765c2e3130531c61668c510f390b2663881c30591300e22e8c031f053b2686484d4900731444014ec382060692133c26705f93b064d482d713253aee25589c4932b0b8c16b89948fff009c3ff4eb98dba194a53eca7d1369099613282fa9d1b1e6424b4e7989be2b42732c1ad135138ce25884ab135938be044821497ff437c5ff90ef1109040608088749c571b343d384fa95df2bbc25284b1138d2bbe57789b69c4318d49874be197c20f1a5fecbfd04dd387e7288e931d0e03d47214e1b8b963b9a70ac80b18d21a141e34e0d8bf60ab2702c67d1ab931960ac8c64898b13142744dfd97920ee26f7cbc903d9379e17180949b7b046408d802e98cb065c313815718c936e60da80ad01d5366e8ed80ad18f1361681788a89a4b398c7ac81f71a49360e2e285c7109e20d26c0c1cf03be13fe00084fe9aff309430f838c951f17ac8218a8e9afb131c274484d909a30826bdc39719ad35e60c9808d0f3935b640b88709a97005c6194d438c8a350a6a3c2f7020609da461c30102b6230c17e4ad996f2069253ec2db14f927766938f5f03ee3992197cad9135a2b7c1978ada82df31e40b749d993b2136c4ee4d438ae6213a62ecc7920e6422462e4d2f9596218c5ad463d83a242ea1b7c63d06dd0c7e18f81a49a27009c00d86928437003461b821a9a0f1b642f586b722891b1636285ea99ef3aec676cced07520e747974bf38d5a2fca676cd1b073634a2673ce2f19a92f1e1d48cd28f7f0e3c1c88cde8ae334f46bc845f1ac90ffe71a8e811d1601ee2b8807b07fe2f1c3df4aef894e2bba672cb5b1461325e2f88e9c99270bd45b94c8f9d5607e466d4c8b83da07bc27f81de9347136c4d14c838bee18041564c75862a2b2a513c09515790a4e5138293052a384a638c63f059931ae31f82d08cab1af4357865498d3202c3284c658ae619da5bcc01d16f13176006838098b340d464c47718dbe1dc2625c89b03b905be0da816e988748fc1394c418c7e0f1a61bcc370771) (ReplayFast.packedGroup 6 0xad44458d9b17ab092c7c380109117222c04a8c6c972b08740ba46958cd621e20c4c64f0062062470a86950cd628865278acb06062aca461cb191596148c4a244d1857641bc6088df2831300c4176849d0432087416985b50b66220c11e8149146a291404a4149847a191c24e82d302923e1c67a8a210312062c0c6817505a208e40858d990d6e134418088c282930c8424e802705a60aec11981d91be6395c5b9810b0cda2764276806b02921c443aa87a920b2490c56e4a219f0e33d40ba90bf02e6056408588c380a2004427682b500d62e52441cb2d049500c617580308ab3077c6258ee70ab2146463244cb88b63dca129cbc903be312c773855903260654265849a83972f5477d415382ea42fc5944031806208ec1958243004e161417481cb0e62054c12988578b621dee2cf8c6884a72aac0ef8c9c82a7087419482e9048608ec0e5803106560c74013877b0b621a5435b879f10ae312c0ee817502a6094a42bc33d24662f9476d477b9556077c67a817302b2215a398ca2113da2914532890703a21b4439841cb85d208ec1948219043a072c3bd8df302e6054c08e801303ba1dec75e41cb85d20cac10c821d03960c743288fd3067e18c431a901d118609c45f08e570e4e45120e5c2e9006208ec19582430652086410e82d303961a54441866504e237cc0b98153023a004c0ee8f891db5072e2c28f890395327609c915d19e900c62d085b3065600c40138c68806316d411d82430652086410e80309817004c8b64bd5996640420e5c49d25aa05d408590bf02e605648d58153023a004c0ee81cb19ea01c4276814903521c4c38187cf01c6385c05e8a12948f077c6258bd509fd00c6174849d064a0c741698e470e8e1dec0ba817302b23fb40a9811d002600c40ee8cf518162bac4428a4709661122605cc0b184649ac64e91fd0df21bec3a5872306161e8c1788d18910b39549328e3c8ef7229c44290bf23551d1e3a3877b25a9391e0ba90bf02e605648d58153023a004c0ee8e471d7b33d474f8e3d050a11c47274e3d99c63ad40f88e3c9d3f0a0414d8f231d1707dc68c4e5588e211647534e47a5aa072c5758281053601c468c41cb99ea13b40e5806b1b3b338c1428ccc9b333bec4aa90109b2f376414e8eb486873a7c7238e8b01ea39520e5c29b0392072c6ce83430ed21bf46cb91fd1d7a07ac7834c0ba276302c6ce8d990f4619fc765c7210e960c4a64acecb1929395e72b8eb105023c825f0cbe1050a4ca25f0cf1f05023ab2360c6b50d7a1b045f04103820609ca7bed1bb1ff23e1a7b6cf871ff23f7a780cdaf1be605dc19c8b03085224ea779c45b1ef9229e453920c9c1b3bec706844c9d9b1b4421484ed18ad3abe2a18645210e15cc2a94e038852127c25688e29b5f3fa474e829d1ba1364e171899f060a273264dcc9b03f2364a6d4d1af113d21de0e7800102d2058c44d816902c621da1a3c3470b1d2ed60f981f91d5d2e7e76690ed1c32117c7014397976a3e747b683971f25135633684d488c32e7c2308da91b5d043e01a810e8d371a6c8cf91508d271e7c3494bf79de62fdc780487f810a21fa8a8c69b22a136b607d870896c32d846d68cab073e32826d6c3a1075636b26c4cd890fbe326a925c42511fd48fe00f80d901fd323e3198c8e975b009c2e285c7175948e636e80270c36187c3fc85eaa46b360c2f5523386d60dcc25a495792ae194a845c06d0362422c293522b95fa107c4a047a78d9a1e9c44c5227a53e13a26f2c1331bc9486e2448c80a40706c444c419d8ade06728fbccbf08ee35ba8f7c29b1e61379606a8de4868f40ec1a34d79833635e21f8c40b07e147ae01c8045199d477e2cd89a0a3b33cbc68d81f71cbd475611f8bc8a39302c40518802833b14ec0ce9030a38b34b414f8cb684ff17fc223427d84fa0a5413f8ccc84fb346413e8ce2a33f084c2954a25855628941574f5d823213ba53ec05f10052186009837e90bf218442f4999933229f21bcd26d06f1361e8cf8f5c86e345e41a9406186e2018257bcc9f1b4e07dc6c3407b99aa01ec66546f189721bc21bccbf906f22bdc2ab82ce9f0f17548e24c8f8c6a0dfa642cc85191e35ac1cd8d36991f0ea41ce8f869437349464781f514353a0666d83971d01471606b8238a2a34544295486d8c7e0b2a2bcc5790dbe41ac827882f905e21b28dfc5330a723d8a630cc61077918660ca82388c2703fc13b45038c32140c3094bdd9e9234840fb8e60943707cc6b5497d8a8e0eea16ac2d51436260416b897c94370b8c16d8a1a892b3fe45ee923c8927408c7fc8493092a15645ee51a5a57607745e481df026649a28cfc28d05223ab28c8c0ff04e946361398177261145ee18e867502da300c0ca85cd082545de2a88410a2eb21b413b85111fcd4406880817495472a8c568517186060c2455b4735a376092a111c0bd03a2088c39a8712a11f18dc847494f8c9617dc4a75145a28a27628aec46508ce3b5a8a2c4a71665423e2e7908ea26b2d6c55e513195d2136c5725125958e136c561510d96b62b027b8caa1244e292a586c4d909be2c3278dcf1b1be63c6678c8f709fd30a6c7f44ed18bd6410c63f4dc39b8644326e9c45508de374a6f0cde11f9a115c7124de188aa11bc70c4bff88aa11bc6f04385804e0e1461289578c6218cc05443ff9da2)) (q (ReplayFast.packedGroup 6 0x864018821b15562c6c1258323004e2ac45d58b339f0e4d1258dc027162706d455cc81501d52ace6e1914303ee2e7a53cc64704360b9c0188027043208742da8ab314f213940b0811b0e9a12d455c824b06463e1c5588cc5157702343cc4ab9843a2ae253ccab314f1086e173821907723fe453c82e707723fe455d8031004e086410e821b07c6058408c811b0e9a059c6dc808d005e092c191800c84372aac87f81190236059c455824b06463e1c10d889c960335240f48ed881eb39bc7208e7301ea393a26acaab24161352552c21909d232cc55582e7004e073c5d581e300022a9400f917505592aee01385b10b3e202c55d8e48959b14fc9039030957700c401385b10b3e202c55982e7043208742598abb07722ae412583231f0e0e0402e8ab114f12aee36b86890ba6092c55cd07320010ce615688a706712ac60b38ab0954b43fc0b38aa49567073c000900110e608cc1254ab182c22a963a681a4951b3de47d5845f1f7d2a167fc81e118811d3640a880704950c463a6831094f30ab4453805494db0cd45368e4520321d7c9808d8894db3a2422f8e9094cf46ac7fa8a638c0a46f2515c4d915990bde0d282f72321266e3ce82d0922319a499248c7866a14fc29a8f92915f10843ea48839e6a41ba0c4c1891caa220a445c1f700e5221667a8073005a07dc44245ff8bfe43222dccd611a2a341407a8d4c805b48b42dc4029805200b2441d2651cf916e67c0845b1f2509266b9818903ee051a0c4ceb11d4239da0a3cfd71f1a117c7e340739ace34d422d8d3e80cb3db4125403184320874018814700e601940c485b9039605d408580fb04921e5416982ed13b2408c0d34795a0522c92124c21d02ea080407d82190491186653384db14c516e610c878d031201940a3803105da18dc23f84f388d213c65528adf06062aea234ca3514560c145334029805211a42388ef288d300a453c8f8a88cb136426f8a6c8313051c039806500620b4c1768189057632721e2c2390495092636b901d22de1adc3844189843206243c684d909be09241e28be108ca119c2568ef91e220bc44d243c5947a29bc536898d105212b4291890e8493295c4e684ad17c1062631b847e80cb087403282a102e901960328073028e00c410c821d0b0a0b4c156810b03123fb43c682e704920f145e88c01228a13c4279905902b21f543ab92ad0b721f3c1258e170472442442f43c5843a3fc403981470c6a12647fc84f11db50e2626d8b0084ab2c6c5658305156509261698249056a014444581a702b24ab412588c322360042124c21d1fe20864169863509323fe45ea41a7865e2ccc82c9105071101a64dd806b12750196039814700ca0a84234847108ca48a2032c27900e60ab40c482e7034e137c4f08031028e01cc15a84df193a08643c6810b043a0b4c7fc83bb177227045588f83115e2b1c54292c500d201940358ef51b563c3c12a88c6834f051c10e81a680e701cc0a3803104320b4c12482ed0c6e0f1472b81cb057a0aec24b86190f2a2f441848b368f2b35a475481e91dc1186610c81cb092e16d469743c5946a2c4c4c38315094e12c48468a611dca290a124c073028e00c410c821d05a609e40ba82a10f1a06240288249094e0b9c1e28bd1166e0c1455c43c59fe248f47fc8cf480e708640a3802d02a600c410e82d3031201cc0e58e57049212b417ec97f131a0c144c04073831208740ba8219028e00b40a9803105a609e415082e7049212b424f81a700e60f12124cd691b763c147c28ea916b63c7403b854105e24b04035899a834f3fc491e8ff91939054e6598efb02a500b67e8802d1f1e114c7e441898b3e16c40a380272009054e17e82fb0c062fea0a3c21d1fe205d40a385b1006208643278647203a3b3c35b8665216631b480e8665004e1e7c17381530d76220a0a3c24903121274169814716b6216426f815916424ab4291894c828f051c10e82491e66062401882191cf20b9c0d345599f523eec22f8f76834f0ad40ba810b093a0b4c0a98e57130228f421e8c57146e01c42598a2e82a73fb40ba82bb02a62ca40da91bd2222092a0a3c249031200c4176821d02ea042c24e82d3028e2d6c82c81b309be1d5454689cd0e2230320a3c2b50c8e193c10e817502163ccc555849d05a639e467a8795047a08cc6328173034e26a427c87a90e22315c0a3806b02422442124c21d1fda36e401385b3049200c410e81750c32391c0e780010312092c0ec82331042127401382d30c9e0b9c5b985ff0cda15645ad809509b2137c2768b4188522d022accbc51ae6395c4c0806b11fd0926018821d0c32073c000864f0ab2191c327817505da04647fc81cf00023fc41244ebd82b2133a723c2a11c45186610e8fed031200c410c8cf509be36e41258f87103e3b6a133c02704ce0bec2e78618948f493452343f3847a37f20c4c18900620b9c32383f3203a19a433286b7043208740ba8ff1216631b66368ff90936068a636cfed0472220a1f9c18905ce12740188219043a0b4c1f98aab02ea042c150878d17aa1e5411e88c297ab014415a888b165a2f521f9c6470c9e06241738031043208741698b95054231b40e7800102323fc41f98559847a06d42ac43f3839e00047fc8249849608cc1f983b9099209226ccc2b500a2222c8dd801098db042c24e878d00a2) (q (ReplayFast.packedGroup 6 0xefc10c834316c642d47b84343854e05d2102c6450c964a945bf857280ab008432683bf0c96009c10e82d30b6a167c342801b171a13fc1028055048624dc3b68eda840b16d401086210c9a192c01384491d5e090202ac5b50b0a2af45788a03036617043ea8e4b0eda200449b9073200d00c61a1913b1edd00860108205006201541d383a488c3090c17644498e322f8c1d0839f16ed0d161cb829b180901560188055040a008410c844904860cac11d83450bae3c045338be124f2217a1a2c32b004e215a19ac9eb130629244808a1d01eb06a43fb407b9d3e38f202dcdaf05360a6460f40318892090c194831d004208141d3864f00aa086410e84b504a600c4611805b00f6299c33a91ad17fa21e203dcaeb118e2dec3ae8e9f1771016e4528eda8063015425a8021040a0e9c23084490652193c18e825300f612240188243064a127410c821d1db6134449c83e306ea138c02d82d31db624e41fe810b14ce03d44dd893b160601ac766407b806201541218021040a0e9c10c821d0eca3b6c3ae893909a20f8c94881cb0bae3a7c1a2807b19ce0cd403c86b08baf290c52489eb120246dc52544d189d228fc5798cb3060e2aa2255c42912011186102802123ca00c434686890b3e16d401082050c8e0154013821916e61124194824308c21344344840f0b62167c8d984b5091218248b78bfc88c33b9c25a876509ca45bc51f846103964a3c5fe44618eca37cc64a889107b23a7c931807a8893008410282ec80ab08140108055074f08ec176405580aa0efa1a2ced7050a22ba197c4ad1309015624e8383040a00840188219043a0b4c25982ed063a0ca412183b917920cbc082867502da09bc0ca81591be6112402a8746865f193c176831d064a16144488a6702c2003443880d9081e0ff420585ff01ea1cc464a875d1d3e339c71e8079050a22bc66683350d6103d619780f5118e2dec818913b0e4224547b4432f9d3e390471e8a6d20fd0c2e72c8e2903e23332102c205068a0c2c013821914f23f4c64291bd00a312c42558050840b0d1411d830b040a0084013821914f23f4c197434585d20d1418583a5990a1d945e48edb07330e9c1cc83a51a750d1618582050042086431b8fd308fe0cbe8de8f70861f0c3c51f430b861608f411d8205093a00c426b821905a612d4327904f0bae1d9424483450df20cbc7c3805508c10cbe119883d065e216a37cc13506421be44a44345847a009c2d885b50d120d122ebc031040a0c2c11e823b093a008410c82d30bae2ccc15d878d1ee125260b3816103491be611880d72689175e11d84d70b6a44d2185c205061612d2187cabd06122bca185c2e9043a092c94b821900620084102849d0c9e413c1858bc9061d13463448873104a175a187c49d09ae0b4c76d8b5b157d0c2e26b82d30eca2edc0a981cb1242308427f84d116b628ba102c3bf061608f411d8321004200c426b8219043a0b4c24e864f0c8e12cc1dc830f0df23e1c230820500aa072c1e882d110b604c4648420585a6135c24e83211f0e11841dc84b30c9e08841c1816102ce3b6c006881f17ca30dc18385ff040911867bf8eda840b118476d881f0eba183471e8ed716ca1d7c80a82051c4e3422230cbe508c11be6119823121a62dcc80d832f898e0f8c274430f80620c2c11e83b90c9e413c259849d0476008426b802704320b4c2d885b50d12303c5d38a850baa3244009801f026204748a681cb00aa3dfc63a430b877e0c84010803109ae086410e82d3093a0ba432786470966092c18583b918f240bc5e482d1036a4a5c3d78ba118ba30dc08580fb104a21cc814832e8617092c06d849d07060c8426b82d3077240bc5e482d10eba072c02a80fb252e300c17780970df21bf43a5876906162d6c187860d1c7a2d9476b430b8eba025c37c874b16b60c2a448c015112124863448603263500861758020922b22bc1788e2719fd22be6868ebf03d2393a12dcceb03d634ea03dccd300f6096a230d0f51c6d03d67208a6d01e9096e67d8ceb1e26332210dc9151242252430a894680b7013440d40218062086410e85850042086c02d83e304b6118413c82d3049610545528ac116062bd449d81af0b7e22ba552cb6115d6308c5bd8bd491871bec8fe446180b60ffe0138aa480b7086c010821900b63f4c8de825480b7016c1258027043629e212dc3bf04370084018849d04b6086c1f184d7004e0b4c552910d04961d9420a883d26890d164528a851db5096e0108031043208741c1805b07fe086c1f184e3093a135c01382d30496088419184151efe096c0858b9f065f2d6c197425b84f20ab412d8efb1ba239c41a28e9287ff016c01085b505a61274461433999aa03746c5421b80b6127401082d31185016e013821d1625008613c8031004e086410e82e70436118419c81610232046c3a68c0d04960c8c53c8ab118820f8c0468b9f082a00bc010805b07fd3106555833f17562272606c03104320b9c230833902ce009c08d8119043a22aa1ffc24110be0ffa53cc3230b62167c83e446184360b9c13c8031004e086410e8a7907c612d4552824b0646105449c8b9f1fba0ab44538dc308c22fdc5eac8c7177347ec8184b9f82c2046c3a68abb15612a9640a8db894f329e432782e7006208645dc82ad114e450c5cf81f1154a377a5dcca79043a) (ReplayFast.packedGroup 6 0x8fc5424495804e421c125859f0d0a2e22148cfeb05220a34758411f823e166c01385a70bd22da208fd2d9004e047c234c59f0b62409a08fc11f172a047c125821d04323ccc5558ff11fda11a45948f0d2572135432a8239092a3c6226ac4b31e3111a657f91bc823f195c125821d0432009c24e84b309d243fc4aa811f15822db4824846917ba0b5495c81cb09aa1514559411f9e66092c9128b291e1a41240f68a7904622bfc41a832310b61b2408f8ac11e31047e26b810b12922ca408f8f0d177213d43d48711036225fc4c0806b028925fe928897e978712b426848cd82ea3fb408c88cc96834a9432486430ae5186626c84df16811196232861882ab355c0aa8e96977323fc487830511f919c6347854325f24bdc2748aab21fe3ccc338857318662ee40c781048d1b167c34690329307009c4c147fb85ce1fea428c6d110a10296052911c846b015c11a46a3815642420e3c1c70d4510e63688438968f070c5a34bb98cda3b22434c1c310d12d5e0e38b5683a70a040e94509896614225d3c6d71a2528ae5158aca973f16ec2de871a8ea73fb4437817489a7134c28890c88c7f405c78642cf84c618fc16785cf0ea5280e696845b1a450db61b68a029577064c0cd8aba971b328c5bfc1f71b69094e18e832b0476094a583c0fb160d2d867aa8f30966713c40c48f5523dd2c4e146818909e12c1e04d8a6304dd222e6bc82cc84930624124888b005929e653c83b895fb37ec7c3463b8a3218ec62f44ef839e0004277497f931a0c144bf4af594ae28c41828a2895832b041468291051e3772560cdf91cd60a746e446c18d5a1b024f2c03f13c92ac60d888fe9197232c1489322950b37f40f649639bde0eea480c24912022ed44ee48cba6460a6c730430197d20c02039c0731ae522766508ca508be32b23ddcdbf1b2207dc654463980d64502294c529188a375222bd12d00410f9636983270c5e1d540c190668293374c75384571bb900ae010802b011b15141aa900d07d2012c413402b80422a1418d821d07ca12cc015817507d247343dd90ff09d23ccc2ba8d4a80570f942598021076612740468a850636086410e854505a648940259017105a3fb475e841304960bb40158be5103e052426f8e568057325470f802b0c7202545e243e580420f941f488270042151401383e50b420d3c0468a85063620b41768c6114cd0f9601085450ed6005c54285b70aea43c47998fe7011a0c6c10c821d237a1c6413a901b1be62f94527824b04420cbc989408d85ce02341568021150a0f941f4882687cb008418d8219043a15142db8575156205d2046c21900422a1418d82e700ca092c13c80270a8a0b4c08592250542023424e83b309661e342698ebd113a207c1f2801109be16e40358b5b21d5227670f891b0c72258c22d8d988c7316e40aac1f71f6d02360108545004e43c42d0880b0542012c9128219150a0c6c125821d02323fc47f6808d0c72134c4658c61113902360aa808c956313a4453889e950b2a141254aa59c0e24a2542c5b5043a00842a28a8521e205d2542c5b5004215142cf802710160c8c43985d5129608cc76d49eba4420082255c9eb0956292222ec45d08ea116c7054a799ff23b6a06ac41517920352231cdd11d26118c74e4a6d88ba3ea42318e0e88bb384c7d6845d1f750f961f2907889a7375c0ac84d287cb207c27683e4846b08d40ee43e5887a0f924b2ce9d12c73574492c1f71f7d246e6a98e9303ee3eaa30ac92512c6246c30a896488f7137c23d4a678c7e1ac251fcfaf1f6a116c7d34a1d978614645f34a0381a2105a4f5c423084a24321d2c3a51265154e2cf85b1004e154a02ac0550baf175c1cd839d1aed03e607c8174918b231472982851d4d0d86917907080b3016406c402b946a241c5328a6106c2261c035802a9377105c2e68b06934b046c3cc89489307201c38c492185320a046f549159cb20a1475a49019a7245fc66e48c7823635b2457d19d14e5229687383b881f3047407c817290f300e40218cae87130e2458245ff889617fc15648579556350a422c0a3016200ba3fbc1cf00023d723eac2bb24811db64f6830313ed0356209841101aa45b2269d0c91bae146426947318912112a38cc195031a05b2358c891023a1e7407d82d085ef32141cc82f7073e0eac69942f787323de41d08d58857f0af415f82f70c4e0692344c6890d611be614e8dd88d630a6c357cd7703d23ba2344c29b0cef07dc0f58cfa80f701ec74f82851b3a38a40f88e588baf34fc1d48f9289a34c141818309134911260f58cb0874f0a0c6e843a5883a10a44954343961e107457e426796b628ea068c0d1108908164528fe515e101567df8f7b07463572028cdaf16523252018c6af0ab9008610c80210c9a0efc02a8031048608ec17582e925ae2d8c0ef90b5074a175c09c8edb0fd20c1c48f8429155d00c610e802100aa08142d0864d0a8608640188c8504ce2d8c85a805084cf193412084490c96009c15182a70c3a213c412824105ce3fe41a1826707490d0e33b84e302e900c601080550c9a08640188b63216a0efc7b84031868608740108055040a168432686450c96150c01382a3054e213c026827925f20efc0138219043a0e9c018885f252a475c74643a7804e086410e81531242174c589824a8687087401080550c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26562f88acc932307c461d43958caa0e5466f497f878e0b0c4d746958dae373434a8b4a92c7258c748829d1b9d258e14d82991c11255e2868511188524860568023836a008a480c5450041117666f813d1bb104de22e8a6c80bb017409b4395872a3a0a466c48b174904ae54089bd02562642222c445215122fe86392268fff1ffc4a4446788ca33d2228c45108ce3eb2145c657261e18920a6c14d051607dc0f88baf1c791a3e5218a3514c2129404a468d804e1524349418980e607cc0c446278a761b1a2c0c1f503e634ea17cc68f0d19022604486270b020be2452c0790791221604f80ea90bb4b2481a48579aa2117c6a4482f8386017c01747958a8e4a1a180c02706011dee177860e8a7b14f43bd8f930a6e3e423bdc52f0a623e523a9cd9d05020a6c68c474d9aba335c1448d108df3091c37c4295985e301414a83968e5737c497d4239993208e47c38c808df3422472546c78ce23acc29b8eb48ce314d4298852f1d6d074e7828f1d1f9e3aa47e1856f03a5198e34486f91c79195674083ab0726334a1d3c921074e3942278c1b309e104260cd810901a118ae8b88aa28c0b1b3427e45d39262136c49a4579862a28d21d2c3a508522eea2bac4db178a2b6a2a9c1ab035e2382278c1b11779125e0a084ce892b296420f890688d31af461082d102624bca19dc33b19b10f7e04a892c86db004c00f836c86df2aec91e433d8036202c2e943238766104a143c287117d0b3e7a38f2708b23d0a018c6ad006107be5e184f083b73fc424b418f902e2fd208fc1df1dce42a43954085842a38bc0428ad8819f293c26f8a56805700ac08f80cf0b5a00841a783e90b6a16842d9821d02ea0a9c5b1818f063a0ca43a9418f804e0a9c325824b064617dc1198a6705d900ae08f80cf0b5a008401582eb07d20874194831d069e1d4a08fc0cf023e063c12281db063a0bac84385530779076e067818f048a00842a2832b023e009c3bd818f048a033c0108329043a4884880418f831e047c06781db047e16ac2cd83bd1792179c01381ef109e0dbc136c863027107be32582ed16c617e442d41db8c8a192c013824b092a0c8c7248856831f033c01585a7023e05ce2cd80270bd231a208fc0cf0c9a033c08f8245004215143b5801700260ecc910832b065208ec10e82eb05d2077476d904922f601ea08fc0cf0c9a047a0a3c9e52601047e08f80cf0056179c11f85a70bd2087432382e7028e48843b583b3055a004c0ee8e010c0a18043158ede828f047c06782e70056179c2d585a7043a051c150817507721274169802709ae13a487f816d031e07bc5b941478966033c17386470056179c2f4849d043a076c0a385ff032e063c0b94147819e00ac11f83b9179216ac10c878d04d900b6016814684db221412a41db819e00ac11f85ab0b4e0b4c27484d70772009c0ed81ef8cda0dac0d38a7883b716940008b5b14ed047e067802b0bce166c2d5823f0b4e17a424e821905da0c8431b84b3023e48841d98f1a823f009c2f385e905da18dc19082d307722f2408f81cb0c0214ac1b58f1903b6221470a41db89ae297402881a796b63bf208fc07b1e31033e0d381ef069e0f7c1f485a1019e047c013861d109e49642d68543043a0864013824b0b9e05d412580270e9a23340ed823883df07bc11d8a8483df07b410c811f019e069c2d685a1004e213c12581ef055209b44e841ef854a07bc148c9d103d907be0ec825c834f033c2a1811f043a009c31081a70bd208fc2cd82450bce477c5b58a85076648843b5833d0026005427f81dd10ba05d424e84d725da1c6494582591dfa364c5ad41a7819e150c08f81a703de18849058415129609665ee82591ab207d466b425983f207cc74c41ef8552188495285750a863f9c125831d0af22d0400b876b12c5069e08f80cf0c42443c0d3831d04762d044b141a7823e033c310910f04960c8c5a083be819f047c10e8219004e0abc155810b01f6069c2da85ad0cae2bfc0f7849d0966092c225826d019e0c6c91283b3099a329c0ca8259132a366212cc4ed04b22f7450180dd15ed096626f8998832b27745da8d7103ea3372067c0270432047c15581a70b5a0abc07d81ef049609b432b84b3089620d457f821d04b227447c38239032a033c331426d8b6616841678263215909662d6824b0432009c1f188a50e9a08e20d3c02708d2069c2f48956834f086408f82ab055e03ec0f7824b106a2bfc91080271e66096415582af01f607bc32b84b308962bfc085827907062c9412489011456276417181a684b30aac15790ff237a1d340b386c7144907be41a8aff24261b7c3b8882f20d5047e96c821903de047c2da8b630bfa16b42d085b3043a0964136824b22f23fc47f682c9231e08e2136c3e9077d096612583230c922d8c2fb823303d907be32b84b3023e16b4125821d04320e0c0f7817515fe20d42da8ff11fda329c11c82591e1a0a440e580fb23722c4c599425995fe009c2d985a1101616d432a851904da2c1c0f182590c1109b695c826d03961e548dc8465120119562da88212192076459282d508ca27720f7c11f0b5a092c1f183e9114a07b208fc1ef023e150c01391df210e167c405930e83df047c10e802709661924321865503de19c40ba41ef8b56179c5b181ef0bed195608f86430c92443c96c849509ab) (ReplayFast.packedGroup 6 0x457c2ea8bc8847332647c3837b047118461d18d528597434c16546018c022d847b046018c023d4422f8f2c8c033d5422d8f288beb05ac34c42518bea02ac12845f58d660874362459f842e456411d8214869700fc1a54593a08a01e48ff459182ae2c1c17d458b9a5a0a2468541038c02040a2b5c281227515a68838e668abb3d2c6d18f4d1bea30647a1443584c618ea161c6b50d5a13fc161439d9a8a07cc79b439b95e62af4184913a866319fc281431d9e463a2c72e42bf97e63ae20cbc539073a0d1a04cc0991aee34fc1cf8d6e813302641d083a31fa902667c983ab1f15006e109800b8262002c7b18e6903ee34aa005c00b0262013c0cb8d9f1e5e14bc33c82bf0036036c04b86fd0f8a026215fcd9f1dd60afc53b401b842604c4005801a813302642c842bf8066346a00dc04f1e5e0cb400d8e5f03d63b14115824a832f04c4027800b1e5e0c741968213016a006c04c8a55159e0c0c0cb8ab481331774793400b82620c7419682130cf2002c05580b501320afc00d824b042e45f419885dd1cc2011459d856f1dd90cc652a8acf06062ad215fc131009e33da04cc00b016202d40558131042646fc18e80991bee0afc1c1801b040a3d2215fcb5f0ed21c947618e6681330cb40b5816523e63d7c2c58f5308b22882005c131042646fc15f855d009e19e41cd8da7007e0cf47a08a771de2159c85781751ebe0cc43af87690ec61b8c37e90390132025c2c98591001614142b585690b3e0fec21a459f893a2dbc83492a123ea1b2420283631e6d15a609884271e910cc661a833108b23d4c8f48669070d0e6e109821f0262084c8df86790ad2164c3e1876714e60e6c19e8c9e87370afc2ae8131042646fc02786790736159c2c1808b215e3fb40ba83fb0b3e2dbc1ec45698262084c8df82bf0aba0c7402786790ad215b42fa839b0ace42bc7f6817507f62244308859f16dd0e6e6d08f390736177498593008c230fec1ec8f3e8beb15b42b482bf0aba04c418e8213009e19e426b90af1fda05d41fd88910b3e2dbc1ec8f3b1e7211642fa459f885617ec2cf91f52015167e61591e91e750afe2ae81310426013c33c859f1eb63cac7ac85391c4218446d282bf02ea45cc4ee85f51e89184602781310b3e3cac1098f5b0a723d6410b8e631dde01142b788551e8917d629c839b0bba449a2d8d1150f21167e109859f22d64c3a2cfc4e7261e18d4431455d8426138485842bf8cf20cf479e8567057e3bba19ec079170245a48aa423791224362098c131063a0cb416a4131863a084c01386d70c6e194c30f861b026219ac33386870f3e0cf40ec823711222ca463880b115450cf631b91c91fe222a211bd0e500362762098c6d70c6e194c30d861f042641a49888321063a013c01383c70ff2173c2a8833d263a04c411b916f0aba4ae44c4801f22d91576162821f0162028c6384131915204c461b433d8966217490d85f4863b084c5a742f9804e21045b642138b56084c027802104ff0cb42cf85b1004e1b5c8138685067a092a109c1b50156466c2d5804f0042009c17c404f809e16d4910804f168200ac087c0ab0045013e027810f0343151c5894197842e45ba087c10f009e151c01389af02ea2db40cb876b0d161a1c10f8015002e09fc0d0831d0426431c29584ff0c421934860431d832e05d4345821f04fe1a1c01383870b9e321a0d0c04f021e065c0ba868b135e087c2a3876b002a009c38c929b0ace06847ff80172316004c3438b6d077a209494a838084ff17f42fb90c7045e321a0d0c547203610542a88c870bfa431a087c04f0a8e009c887804b016a139c7fd900d22d63fb47f8884b218e0fdc10f8583245e08ac08783b30342275417990ee8343151c025900d221e139c5b792a11fe645ca087c4170aba275495090d0809f1a64908810f21e2143c025804f043e373456c827f033606847fb90c701f61ffc599427f8d32043c025816704fe0c741f39259023909fe6e686992422013c10f856720362b64087816701d6252c125822b1db5043e34c9211009e087c2b38dcd0e32043c80d8ad904fe36ba087cdcd009e484410f87190d32159c80d8ad9021e09fe011894a821f37340279211032e1384830810f0dae11fc13f88750966005c1ab410f8c22013c33c810e8c231b1c338853b1f79043e48d810f0c22249665d8ca31aba30646ad404f8d3248448308dcd0cf202ac0b58b13227a40b4296850f20c6341c97883b30822252c6d784b3088e246c08786111976013c6ae4611806e40c439087b90c222492087ce9d19ae043c6e84b418b6a44b24ddc9bb20d90f1610b83c489c31ab42704b33845a3fdc981824a832f065c76f4b13816a48221b3c6e306cd006e0138ad91b9a17142e3801a95b31b642f54aa382ea087c448821490c30d541ab850d10c12a0646681a48beb0de45db42bf857e17d253bd1fd057f45a43e0404d82360132081c2bf020529b6288850d171521562ee839b068d1c5e19b871687b712c41ed4185841a3df20bfc6cd10aa2e440c1817f030a46d2533c4b314b9166632985eb0c6218cc2cc4a5d85d24aea52bcb5b1589289675d8aec86933b041a4898e909f009c4274a0385c2470a4f2c1b31cc9233e31a88ce93bb3d3c7968f5108a63d5a4ecd2d9049526f6247805c935f139c0ba4999992609da161c2c303bd)) (q (ReplayFast.packedGroup 6 0x23cc36a88b1140a00ac93e8a0d017e107c317478385e635fa2e1c3990775107650a84db14210f6e1228a1281cb091c4c4823d12ea284c17188950eb21eb407283db1409039611e8989048e284c4ba82e301ca170c04a40e5847a1e0c4c4832501ca0bb44ba8247142612a424e84a7141e469444c8a0d083a096244cd03d1bca40bc097809e8f0708f43c18bc91312091c4ba82e3142622543ac87ad0da606ac44c90fb21aa13f23c1c0e51312091c11e897505c6284c44a87590f061eb436981ab113213f418a849d094e135c5078ee5184243ec3209023141a0d7c77d85bf08060f0488b4899847a091c50985c3883a28242278a0c81cb2624123823d12ea0b8c50988950eae1f3c3ac87830f5a0f6c5028a09015e40bc44c849d094e283c91e80e506be28342df841d0806170c18a83c10b0a135c1fb4899847a2624123897505c6284c44a87590f5a06ac5a38a15141202bc63c889909ae4ab25a3c23d1312091c4ba82e3142622543ac87ad07b6281425486211176283c2538b5b09ae084c34c4b1f85ba429a437c66d10dd2626121823d13fd211e855867113123302000c001108d268600089a09113000444446138002184a333c0010ccd231e00088c690ff000443f469580021a52081c00102052666000899892ff00044bf411f8002047a042c0010109269600089a48bff00042ff494980022522585c001200d2a060008dac94eb000453a494f8002253a4e7c001232115ee000857a81ff000407f48bb80022d522bfc0010afd226e000905e87ab00041ea487380024212080c001020121c60008c8290df0004604482580022df23d7c00116e51c260008c4a8d6300044e7466d8002226a2fbc001168d0036000800c8bd30004412438780020e1a2b9c0010ae5132600084c88baf000443945ad800221c22d3c00110dd1696000870880ff000403f459b800217da2acc0010f5d13ae00084ea87cf00041f343c780020f1a0d2c0010349132e1168c7c871f0eac5f64073871e2e72016c02d00aa01cc1d483a3099615622bbc001150113162628b1f1175131621288ba873700040af8dbd02ca00321ccc3bd16150c3e0008c03004a48fa124c1a9228d05ce0008c1101b221ba054c283050a19c202dc0010b56091c01585ad004e08742f385e9073605cc0ba871900b6320c05481912516105c6be882480b708740b987190736179c11f85ab048e00ac2d385ad048a016c20b819080b72f241aa817509ae07b4169830f07320bdc575864d00b633920b9c0010736179c11f821d0432091c01585a70b3616b40138245098a202c2d281912516105c5e481ed02e60bb47f78891003215dc9768017196646c47f88c6a82e70004123802b0b4e16b4829823f098a179c2cd821d0bd20e6c0c88417179207b49458027101609e408c82a705ce13240b989bd129248cc29585ed0cda175c5758b7b049247b2336c24915d91316123802b0b4e16b4829839b0bce08fc10e82190b56166c0c68fed03221ac400085ab0b5a13a4123802b0b4e166c013880b02e6169425a84c50cda0dcc953439b96c6091c01585ad048a2a8c1cd4b6797923b6a358c00102c217a42f38027182a17dc2748b671016013415385a503da131c3588c4a96c7091c01585a70b5a0d521cdc5ab048e00ac2d68edb19ae34cc8ea876107352d8603589a8832306447254b5f805647e401047a1800206dc05887a084d3005c1348c7096a300045c341738b4e05ca5a6c3cb08311f0620583f488d711ac23686708e930a640208748839b0a040e642578a72095c3ec428f8f8200aa13dc28d04f60a3c6e34b418baa092a59dc1b705d91b9e8c986e689870f742614001967600040f481f117d52cee0008b7703d62d320e1c1c30ff2172c31d8e1a9343150c4d087f9070d2cce25983bc96271b748974b0795da26dc2569134956b03442094aa3a4c601bc03888dc822b373456c403588de04f401a811494ef15b403c909922d24ad23b7c76f0a0529ce091911294ab06dc0b64a418a720d2a3e0c24700411ce633e85370ade1f043de820ba02a1ce41054a2185e21ff2105c5f1041527761ee8fc4908f0b0462547f3908e374401a8cd68987130c3b58015002e2d42043c08701a20f5a002c0052061045607785f10229152e078829d0fe6152a466d309204609ca444c169119a29d2128c251111108061008b74920314e4822473389be1cca132c05723cd04c6169813082b7056c132488b8b4e240221cc1b108710c86190908e8d633144445401980321ac2028c27900a10d1e29c83468d37009c34d4693804e1a4a4ecc65f09b612f2402c62b15e91efe27188048127290445a841f01251cce0d684ad11310e4639983910f7e2f1a1c8cd7b1cfd0e3e1c78f37072234a21c7c38f075234724c4c45b1979246e4c78bdb1d81106e24e8ce48687106c1a1487585c62afa20dc41b08462cc21acc35900412126015927c8e0f038c3838848908f00dc0208cba8fff0bac125478991b610a44df476383e23712367c85f027103860d8913901c11b262148ac48d8f1b7c12546c58d8a3a642998e708d8b14d42a08f788d671acc36986cf16411ace56786cb15a11a2e25b83c88cff12e44234671998e2fbc71246678b921e2217ec4d105f91236212900886f7150c02f855b06fe12341be9223038619242b9852b0bf2) (ReplayFast.packedGroup 6 0x5449548fad076605441a8920f06aa14341ab801306fe122470592a90766054489e8351241e0d54286835700260dfc2448e931fba4104390874b0cfa0a6c5d98017002a1444296873d0b0a36c453b8f9f0e920c4c93b840905de0c9412a8fa902861ebc2ae82af04e909562c284d708ea1a6412a462d8fe21f74392909d08863302248c041053228620a8c3b3255244f41aa835706a2483c7ee850d00260dfc244849102a2363c66c8ea301ba17745788247126d12461d9835700260d54286837f0912483c89e8fdd06a24aa4248815182a207dc2ee81eb197a0a646789285033a340a0a8cdb71c32358c7e680dd053e07a40a88edd00ee4a14781449199b20ea4751427584ea18b222ad13309224152228c4511f5211547dd4361a3760d8208fc70902b2047a383c1b10e0d1c36108824a8ddb4acc81f46bf996e37dc0fb8dc88d7706dc8d146978c1a19c2343c42318250ae60e887e30d4e0ae22fbc5f7051a47122fbcccf164632ba2abc55b00be17da165d0350702155c16546859f7219f47dd4617804e42c430b84e08cff084c8b5466389be2712320d0bb1385185e40885970b46146434290268baf202c2eb45fb848e21222e7c02b06a9114e22990cb1a6a11b46af4453997232fc2298cbc897300ac10f4441a21e17f415284e725d1001614d853f0bde185c25c87d70fba1e1439280050881163600e8a7c8af71c342fd8c1a828341ec0a045678776151c2e144a98cfa1dbc2c6425182ca0942246c1d70ff5090632682408677316c3968cf526921a2433189630cfe0cea23bc99b05d90e8623b83a1073e35d223bcf91075634f21e9cdd508ee3ab21bbc7210a0e1bb219ec037216d0c3e07d84ee850f123404941dba07619ba017c213005d074e01387f882031cec00b8b4881a7088425485ce805f00bc326801a805f00bc8b782170dae41a401790c71df6188430d88cd22c2139c26b866b004e187c069900f182243c49518c0f100204c464883bf04822c1a069c6d720d200bc8638efb0c42186c466916109ce45bc2b381570cd6009c30f86791742006c41288f310021fe42f49281077e0bdc069402f805e006a069c85f01a500be32280270c36187c31086d7005e04042e7823b078e13ac176868703b21e82080c02f0c420404448821f11360852080c02f009e040432686d720d2009c30d861f0cf205d44d78687104a20043fc83d30046034e4a58fb31b663e8419e8f74805f040432686450dae41a4013861b0c3e18840178c1b0c823fe409c402f8146191436b9069016a15ec10b878b0c42187c05581010c9a009c30d921d005e1a5c412816b02d220042e7894b061e0a1a017c6d720d2487402786210c3e39ec05a82170f1602ac080864d004e1a1c3cf802f06ee4a8c90081d310ce17cc1df82f724c500be35b8217014602c405580270476034c176802f03b21aec07d8b17078904063268645004e187c310810103b61a1c3cf86bf04760bb40ec87a1016a09b23d0c1751fe2183c16846bf83b61b5c0808377036e459c43143778d0e18841bb824b0f1605d4448916486ef18840da80ab046e45920edc6d702021a5c27388628203193432286d720d2009c30d81011002306c4a1804f077d0406326861b0dae41a43228c1b0c42187c013864116760bb41e384eb0d0e0dcc1bb8243047608dc06c81010f42076a320cc1b026a190481185cf1df60f1c35f82d091e7226c5d3432f99ca0cbc527482995fe21ca3c5c21d24711a1634289a08f070aec6c0477d820637ca3b6c3b322911d5e07e84ee899318d432484c909351c4e3bb92188de70a64379469f968a1df4480465b855a0abc17386128c5b4ae416a45278c5a218a252c637100510de42f8f6a851706d405580270516090c55c82d48517090c223898f088e18dc21b823d179202ac0da82d31052008c075902f11223044132885d059a071c28685190096068c145444781562c6a21bc2d30156361220ec4b1094a275a1edc9c105c62b1a16bc7f5139d0ade1238c4f048e0b8c16b899681030204223424fa40a41320b6c2171fc205b20a1c6b725da406a072c97501ca050c36f80e504930b4c21b414385c627fa072c0e511e6050c2128a0500561db20a1c0e511e625d40a18a0500da12c46aa814301ca2814479897500da05fc50a875713fe12c40a592431426149c34f81a90f1609244f98121171e1c3c389873f0e060adc81b8a0d0b92196c4fb9249049e27b2124c2e91a41052e03681a90f521eac38887030296060c12441438eae27fc07288f312ea06a40a1849d0966283c1ed84f70f521c44035912a87b70f6c504414394121d5c4ff814307b706dc36f91670f7e10720a1c0e511e625d40d48a090f0613ec3d587030f521c443ab89ff254627cc090806b07b6023c9a58a0f028640dc08589888f0712a436886cd142628542d4878287b725d407288f30eae27fc035877907b52626506889996da40f244ac5c90a351db607288f30852107c509927d14191d5e07288f312ea06a482c87590f5a1d5c4f6876d061228540ab82130dae431c335801b0ce62d2c83491610bfa3bec5d3864d104a135c36a88cd0b8e428460084f88eaf225450986d320b21d5c3e787590f5a03944798975035210a445890a1140a135c01591f1142a0c148e7868113ee284450492572232283244ac97501ca))) (q (q (ReplayFast.packedGroup 6 0xcb416980d31396043c17482431546264c46e823b12e202f40fd410f83ca043c4cf41e58cd600bc1098b4a821f00bc09886d701a620ac4e2810f24b226a476789c909b22d6c18a886311764142087c10f130a090c18189a8821f237436b821301a620ac834802f20a227245a581b11026271406089c681a7091408782d301a6091c46e89a9035e271429381e5139a30743d2830520ea267c11f834912e217ec0e7864083cb246c087c0d313521b5412388dd20b21d643d6810f18c6270c2e481e500562b620f2c9a9021e04045ad410f893a26a482c87590f5a218c06989a90daa091c46e81af1056043c08084fb083e22544e1410f8c6a49ec36e881305e6187c3fc83c68203198c4e640d381a6091c46e89b7135200541698ebb1159034e11f89b7048e1d9417b8aa3179207b436e864d00aa016c2f59043243622e46a98d3308be271200ac25906ae151400a865722f2443c1a9810f22f2252c50d851b10c500561ab84b3028601f412c81e50a8a07b4013836d0a8e443c39d861d0c9204040098015071a13348178c7920ee034c1c3823d0c42077483785132152474424b40d381a645b2266c94b0aa246ec20b824b031a41aa1b6c3570286009c0f682590a8a20d457f8353099a252c1b691bb0d8e21ca266c1ed00fa13342868265036a03aa266d0f1021d079612c863900fa13340f29297048e29348c491a902220b8435f41e580fa40bc02590f1202e30442c5850d2572032c0f281ec899b096426690490a3a012c887863e8a3b09642668f8920a2412408886ad0d7d13361ab8639096615145f986dd24fa0d4c9028eb9175a1cec080851d002a3b44266885903291ab612c905105c2412231cc6570c72286c0f6849310c518e649e8e210201173e0fb8e1086af4a6c90783570026173c36b86df15820abc067898f065d173e41a882903d915162a285cf043a31e49108ba08c5b349423686be8677489419d45ff884624622f7c4251589097662c825c8b9b0d341da45b9841a087a275c40f004e166c27586248b4b009c55a4599805e4b8a2c5c1b50b4d15de36e85988abb151c2fe81d28a5b005400e88911035147639d893d002a31fc5e94515808a06721bec37d09660e02285c205265a1472283c5cb0b9230a224ac5190a2241bc635440d97923b9c20b43d788222ad407d8f9a879b0f348bb43558476085425c433b8056087419d835198f2476a19dc24713d50c8e57e822b1ef90b5e35686b50d7a46f42d242bf8a0e2b3204fc09f205d09ce5308a45130e299448386d1094e18e2128c58b199d06e6128821e81ff011443c4043808601045d4408181f60a848dc407d80921cec07f807d0106020499b922121e217d42868bab03710206040808300fa012439d86e90d3206e642c8cf48103020c03e80ab01fe012439d814324121ba4040850d0a1e1a641329063082606e40b2919903be2c4c4a5885902a906e60d287f502be2e5c15640ff84b20124374873b057e009c02492090a1e01f483181430e7602041578119156a03fc4a541a784de298c13940ff813a03a401380490e760204157815f1b7a19b40f64081810601f4024814324121ba4286850f0a22418c0408165042e03fc80b85a702c7099403d4137992a296c46540ff8bea03fc433815481ff127407f82470372293207fd0b32092481499691bd1652058a040c07d227a050c07f8b33010103fe04180ff00fa48242879063227a020c58b83230dd21a6499b85110a5a050c24e8137034e0b5c10b8a4d048e058e2328a4d02c616e20d3c69901d211945268495108e058e5da8162826f2c5c99b8ac11be60b5c0748217129648148de850b067503fe6d78137149d021e13c877d1581020e03e804f09d101f6055808702d640ac28a850d205a012439d84d7227a050c24e808300fa03fc0d3826503da0b4c0b141a79296104455a86b7113e041c6f982ad2091058e122932d034d03fe07f8b33218a007c084906f1db503fe44f86b70822066c07f810984623b6a07fc8771db501f60248087010601f410b8cb309ca058c0b5902b0a2a143c816873b25da0f5c261840d021203fc13887af25462b0457a40ff8f5e0aba068c4291641020e041808702d6012439d902d02d2085c6598a7501fe22248158515113e03441a840ff855e0ab407f82bd04ed0d46051879d05da2bfa041c351010e40ac287814301060f5c82d873486a3021c53a8049042e32cc0b1816902d640ac28a850f0a1a40b439d814301a2020c1eb879d048a08ec20b861310d22f046f990491db50346043902d111201240b18169205614348ca913d0646227c902894b014608ec4348eda810f0d5487885150a22143c2868143227a4884887804902b217d40b2855d01460d443ab80fd0aee03440439129240a252c76d435182b22c9424b86b7240a46ec1b681c71b7a41bc03d83508abb056407380e9013a15dc5928f67092d0d56055913d02860d548d08217196608740248ebd185644a435586b70c06481439d894b00a22ccc0aa85ff019d0d560a180830b9a2c5c0b881b71fb6143c1eb89bb20b62d021a8c0cf20920552189ccf51756065213acfa91d2e3eec2f7862c84ab0a746ed415185320a6c3384143876644b40a8814304aa3f2c6b281f71d4909561d9835082a30ecc244886082870ecc1aa850d06ae004c1bf848906a2) (ReplayFast.packedGroup 6 0x4045ad42658486251411d80e5017a027c57682451632109c2b2806f0b821c1a04fc0a704ca415c0d6809f07e62514035824504762c647c480e50da244dc9a58a8714ce2c521f9c243013d09965279259013f029c56581ab05c641643ac8705013e251403583f304ca135c2fd8b191f12148c0cb886302164cdc81e4265814e2b2c0d582e320b21d64382894500d60fcc3d686d509f617ec7c4409f814e2b2c1718acb013e099463a409f848e22cc8d4826516b6127404f886284cb135c132440d884240da1f9c945162237fc81b406980d201c403788e080af077402b840c82bf1b7c0af43f1963a10a44a341038652040a1ecc1b70d76003485f43c58162028c3fd43878db606dc1c3439b89b6480a1c3c23b22cd0df631886088677004c00e81d710050c6e2df86d108090bee139802a8523109421188e6851f14ec71c427384e607b4147928307720fa4132428f8a8a09cc147824704262aac1dc829105f60e048698013003a129217dc3b925062fe2148c27305210a3e109827303da091c06a831b07e509ce147833b12421514147426581562cb2127cc9b03ea07cc65541c581f646e20d1c4e3223105c63578e3c82bf202c32c4137836e0564393800d02e1039e01786d709ce19442ce90dc813b00bc127407f805e478a02ecf9907b100a633f802f08fd00360068165008e296c02e92590b5e1b7c8f985a7023a30449848029005e4b5c32281e300fe0efc17b86ce80ff1e542a3856709d60e02014c165008e017492c85a70dbe039c00691f3023a4c240af8a5b0b5e02740b580290dd217d47e9886f164a119a014c2d305ee00a496a8a7304e62f8464a885f0022218c01583f1076d01760d1804714b60034013815f02ca04dc28685170c6631a40e2805d00fe09941cd855b08ed099628c90c90a1a05940af802702d60ef4018839905ee19b4014885f1b7a2f84521405d833603dc2d382e705f601743368030838b009c420802702ca011c0e24137801a009c0b28047026e21040e2d23d00fe4a541cd91f2826f02ac04e824b001a068c19f816502be02740238a5b004e05ac16981c501ae420c1de8939192a04da0e2c1a517560f1209bc1c5100e03f409b868e8347059402382a7005e4b5c32285a705da099400c413788a228fa04ec04702ca02742d3811d070e08741a9409d801a0a9c10e8c24801b0034073800d004e02740b5815f23b601f409b80470b160e6c0d1400d82be0594326821d016a01f42a480a30bea193c0238a5b026e009c0b584b50a4e0e6c00691f30b4e1334648849706fa05cc3d787ef21511336013836b08163e6c06b869b099a142a293c137096a02d428ec07d0771142e441846682ab08c45e441378a16009c05186a90966193405580b500fa12740b5804705a6233c1cd851d040a055409b85af04761d1c01683348a3b011c05180270a16233c1cd811d0c9e210410e816502be06941c385ea8a17009c0518841043a02ac05a816502be069402380fd23e61d5c0e2864f0ffe3b44285415582d6081403e864d093a009c02382d301460d642fa851d073604dc06781548a3b05543b288c912822b1c2918b0e8a17122c24490f90a163b6a289c8350aed141e10f805b0041134e3848157023d13362698ebc88cf01ec2334439a45e0fe21f6c3330a622efa1f2cc05051a30ba1ecca3b060a28b2142c2850e710f1e01386dd043a48d20cbc2e3032d020e1f58082826710a43db406182660182000c19300010e563198658867b004c2c64269808a0cf2012c02504d10e1e1238506869308ec5e442fb918e169a0bfc42502fd0bce2998854851707dc4c842538652094a0cbc1ab07c900e601c819684bf12741ca4229879603520fcc613055904be2b48e68820304040f281908203064410285c90e860402087c6d90b561a42080c101084a2bcc26f8aec8203253426f894481a749ac93840cd8d9a2fc204fc0cd0bca04bc099809e814f034c05381f92311029e08789cd069226a40538305133e08344b8810113ca034c4e583151cda10e414588dc83f3034c82881e5836a033405580ea814f043c4e6866303f206d40f280a7069226a406989cb0f8e42244e141f983ca0d244f289a9021e273406989cb20a2040467c8315061217044c282f312e10406087810083cb034c4e5810f139a07944e191890b7e08a446e80bf0cc60d244f289a901a6272c18a90c303f220ea114c0d303ca462408789cd069226a41458663062907960f280cd036a029c07541e5821e273406983491352414418483050d0226144cf831502ae0bec12f8ec0814f023c053810f139a034c05581e501460d244d48309060a26144cf8157196619cc17d83d904be01920f2c8dd021e273406989cb138646043409002814f0d244d4810f139a034c4e580a71386198c3e340a7811e034c4e580a712e208a405588dc814f035c2ea8f8703ca06d4053809d0aae4a220f2cf8701ae07941b6c0b10fee05942d341e581a641441b6898503ca0d244f289a9021e27344e483ed0cbe0c5471582d30c160aba0f2c3491352043c4e6895503c90db61a489a9021e0c244e643498486043c4e680d311ba272c11d8971236e2712179cec1021e2734182899f03f7055c12f87ee83cb0c144cf410f821e26dc0f289a901a6272c00d82d32199079606989cb03ca159408789b683cb)) (q (ReplayFast.packedGroup 6 0x1dc74c8fbd1e2a00dc33e899480ef259464a8edb03ee325c0108e9b0cfa39440dd82851c8608ac94283911cfe014c2a683ed0ada3a1c9178f9705de0ff41888362809338146ad403584b203a4298816919ae1fcc1108edb0456390c01a807700923a4c13c83a7210229b424c83eb07c23a5c3788e8680ef390c0df80211d3637446c68b5d00ee1cbc37d80491d260cdc07886ef00c60242024c279112e0e9a01acedb0456390c0108e9b0fe6088401a8d8d16ba230c39740359c86008474d8e990a5e00d41f583e11d0e1f6480a87bd117a408201ac0491d323b6c03e81310e76335c6e8813d00423a6c29787f31d3a020c158867d114e00d20b4c7f301d214c40b4820685e30aec78a41699db608ac1108168840f173c65d416984ee00841ad856f0a763b6c19a81691aba0a64818871d202a081c17882ef1a220aec3e8416980420d6c0fb8fbf0532151c29d9031212e1c745c690150fb23f6c0b4435ba2423ef219ac4430e3e40e42b7909885630ac415d88331ca109de77f81f71a0103a629880e91db6096416182770656085c52a80890afa3f8213bc259250a09dc01383bd066a0aec4a981df1dce007c28c8998866b008419a801d20de0774286851905820e3443f81b504950cd61ad833504950d6e10b8022866b00849028ba30042321c1a9427784b2008476d82770a1a143c288854720de077c10b8daf2332007415d82e9042a1a8c125920505fe00840698bfb094909de12c8edb00420d6c806801320de45b40ee8517042a0ba41a986a3049503a6074825884eb3b1c67790bc8107374429b87f31d26118c2a58b83183209d474a80831b1903a60748530841715bc10540359ba200d472840e980423b6c19a82bb12a6077c00f851904ee087c07486ab237912661f9901e81d30d6415d8ee7004202742f580e904950d6615d83290656291a19ac3350042087c041882700f90cd676d8bc9077a0cd4010821f0092452461243359db604c41d38021066a092c055821e866b2f241de82c304860ca4000849905d60ba486780d306b20cd2105c5f1170a082c8a745319a663de40fb8e708a4f351c3c090a08a4711ac6e5846f1cf9093e1278af68a3b044434b431d81520c7414e8de88a1709a481844e5899a19c414d8cae899b0a6414e8ce2894b24946a9449b814e0b8416d8a1e825b062c0cd812d1109010e0218dca81c302fc20f80e0892f009c3cc44778ef6342a22bc21719f907e617281f88837412c81843b7816a027a197c4e3104d099692d88a2826f01ac50140f5864a26b436f824924b203d448386d104764b6495180e520ae008448b85c10a4a24ec09b8109005e2f7c5a584b3124619748d38958826f03d41248325135a06dc11d80e50a4a24ec951891703a2170492c890720ae06b4368895f013e1efc05a84ed12b6197c18c8959060e248c881859103fe089439b87ad09f600441b48b3281eb0c944d68249065e009c11d802b01ca02f496c82d3254610a436881a900d603d48a5934b10762a4c26b8265026e2a648e78a94865f092419289ad065e10a411d92a301ca03d453f432f864a26b436881a9065d0d662b28d58865f48ec11d80e48493276c19789db0dbe0edc59e83591606106c4ae806d049205fa1dbc359083600a21acc9db013e106c4ae81a906b2115c56e83b7167a1efc59c91cf0f561c0c11d80e508cf02f48c143b78836119a1acc41b076e0d6456e43b7883625741db842516050ede11d80e508ee2cf420d8011013e02d43df8b3913b6125c24e8c0125b20bac31a903d06d2314c5b6882d076d125e20d895d07361e9483a87a90e82106c4ae92a325b22a5c1698121057111de20d895d013e1094581846789ce02d4015804f07f50cbe56e841b065d115e20d835888a31c54407441b813e090c20d8b3d084f00bc908441b87fe2b741848a6487d30da41e591a086b3276c197c95d00d60b8c0d78325065e41643ac870506b20fa492882e312ba0cbc0d7806b20b21d643828359064a048c59a924504950fa6125924518010d664ae8b27002240da1a8c69d0d4a178a197c8b116050cb61508a80864707c475541bb83760704728429399ae3a640f88e30813b0aec523402185f6027402d802106b2222c9438b5f02e905a674381f71f4904c68748fb0813b091c139809d06b200841f48350813b09cc123845680a3262c16d8a228053084c005c02f001613842fa86d717be0274014802708fe42c45a586990cca12d402881310ffe260c4d2820f043d04c601792d10d32135c6e6849d0262042c36b8bdf150205a42d780a71862287a0b4c13109ae139c197400b8016042601792f0801700a4005832d05d212d41298eda80170424169800a8213109c26b8029005e042415782930af2013c77b4109805e00a46d7842709ce135c084841b0c8e109c272809d09ce00bc36b8bdf00522f6c3ff82ad096a2db4191920d0936087c4ea883d1db50426014809d084e139c26b802f0dae2f7c5eb81690d1a146420d87ff0212196a213c02f0d310276013809d005e119c2f38114813b016c04e4029805e114401484e7084d00a601381910b9211dc04e821d0b46165c0148fed0d62174425a447783221724013846795b2168c2cb85d688a3484410244278b5202721f9c51d07790996409802f248d027e04f82651596029c1718a25012a) (q (ReplayFast.packedGroup 6 0x63a00cc023069e03ac1ff8db9003246b2075c07307fe1182063c023069e01cc1ff80ad18f2366c41f83dd23e6318423080198c6e0062040c07305a6036c123843f16b501266dc80cb089e01cc123802f0c9a192c029834d07fe2d42011c1e5036a02ac8178c7901d6156401380c70092014c0118dbd105a43c494a850d18ed0126055802703ca008c039864d205e31e42ac81b501d6012406380db048e01cc6de808121e229342868162809301cc3278647036a03ac06380cb205e31e42ac80211bfa30dc3d780231b7a090c024821f05ea0cb2057c41b0cdd014e1df82f700e6091c029807304860b4c06d8247015e26e455f81ab212a1d643d680db0322091c0968427068504b612380db13721ccc88540af815e4a5a080c3c113b102be039824305a6036c0578100812739ac0fb8f6480e701cc94181ec80e704b41218073012504b60ae8237015e08f4817824301260e0c12f88a9025a08d441a8c0b229108d606d8247046a4a244dc415d8486024c0ae833d04bf036c21182b682bb090c0ae8092846f090c0498383048e036c79280a706ae0cf411b82d904bd08de121809307060d5c0aecced01b5024e055815d0586024a0aec1e502ba4a140f6415d8126111c199823d18f205740da870903d9057611e8c79205e09cc95c815d036a15640118237204a012c0e3415da1f648bc4ea815d07ba0ee2199c23d0126005454242c384e6087a049c0db012602bc161810182022c1a161c0db048e435c7924093848e036c01381b500364a5c0758343157e20541848092846b036c123928910e9088e32680148383011433d847103b506fe0108001043d02263848ee70111000611582c304960b94194832b046a3b9c000415380b6481208ac05b0f160452084c1a9134d0416082805325b104160828053049226fc2568d25037e137c58786d7005e2f62082c05325b226fc1718ac480a7041458789bf00a60084169824905d618840844105937e014c1698249095a137c1758a5680a7014c4df864d020a2b140a98a48820b292401082d30492090c4df800b161e4a8c541812101e5014e52489bf00a60414562815382a60c24587415380420b4c12481098d32135c0df410580a629244df80210486041460892a31fa60cfc36f8873040201ea082c2490a3a002c5874053937e292401081c1158a090c0db893f00a600340828aaf02ae4b84124821702a601ac2294105860e04245874053937e07045628243127e06dc1248a490222088c52a810516da05648c5805300d632fa111c9bf03822b14111838715e1088e121893f0492292408882d3161e0c1c9518aaf150608ec2c88121140e07fc111852083832924184802f161d014e12484a3252a2c22004c03303ee3a147478e5b0666014c03c800903821b9221dc87f22a61b0c3d7408381061bd219ec765025b18dc19e8c51250604b44544389961a0e220edc1db0fc11076273882686e3016c1b843ed95ae107c49a43d38362461c81b43a380b6410a1adc05b06a50a26769841d10bd09de0c880c2840f016c06190430321030e02d820701863a6410f8277051a0a647a4800d1c2109de061805b040e3ef477f8e990bb2145401a40c3840e3a6410b80c2840f08fc1d18289040e0fb41d1835b0bb200d413b8edb006e01141e94289806a0d041d182891db50fb610b83ec871f0e3c64443ed8746030e0618034874700d421d81a519ae00cc1ad85d907460fb221dc43b006a0d04575443b99ae10ec3f9835b042e390c2b785d9068e00d221dc03706b6085c721856f0bb21f94298435b80b63a6c02d9120818708fc1a080c31db6081c144cbc90eca0a6489d40c384b20a241a081a501860bdc32680548187150402d89651db60d6c061909f0ed21c940e68f1503ee3442144c23f16ce182c02d83530b8a171c1a085490eca10ec624913b05121d340fb8f1488770d04305805b17e63ae42a4835303a61b74902823f06fa1e0c76d43ed868e14145b843d38ade2f243b283468793016c589439380b6087a0d2cca316fe3632000c001011206920b9c89102e50e3e1c78d41072635621d3c02103d9056e0ad844485230a443c44391884a17fa1b1c2fb011900ae0158204866f0b648e54335916e48aa13dc27b0d7e0a641418e4c851f14fc147431da376015a0a4c14910a50bc60a88dc2815302a46f6831c85a306ec16881f705e10b461688d3f197211bc69b42f19c3a11ac97e42d188d647da0ddc52307a639d206dc0910a620b4417880ab01b607dc0dd8d8c85e30244362853105a202ac1218db51d32313412c92830eca1f7c89d876904f21c9417681cd05e10b4616880348623008412c42d199ae0d0412182591db64a0c3b2856b2276344413c8e228563151c2cc889102fa0852142c5390a663ef212fc4231515082e25689b4837f12b452b41bb915e025a0c4cbc515bd05a66ca81f71b81053e4f08b36827b12b404f41318c6a15ea078c65504be3aaa074c1890c0102461a08034810715b42a683330a5e1c6c029833320321b8421d814f079101de464868480930bb481782d0806b00d4298803784b2020412c8edb004200dc3ca82a7221e193441683bd18c24a141f0821e806f259464a8021006e335c6ac8d5b1a2214d4024820b1a0101264b28d110be200840248cd7192a085c651803d159900de4b28c950042) (ReplayFast.packedGroup 6 0x3d45a58aff0652139c48884e108fe127434c84d70cd61b5c41b86790152084c608889102c216b490892ed0476029c10d80d907fa01ac44e85711732215c6984311805200bc17d8b4b02a600bc01482fb16962bfc270847f009e06bc0179211049600a417d8b4b15fe138423f82ed0cca1b5c349832124660dd429a8eda8327064c00c40858afa0212180c61b0c3e074c3a14289848a03d213ec05b151d0136058804c84df016c1c641af80422ec2084c1af02110946061824a8473161431340a58a1e0292109c2130be9087617d8352843300ac852420380b617aa068c51f0929014e068805282ff09f4128400588b600120adcb61010103562fd8666816701b40bf40a58a3e0f32046c53b21ee0ddc88f40558a620154546845f0c2100ae11c82030056008410c821d05f6168404680b3074e056c0528657247a156c42740a58056080c10c821d04720bec04680b302b60e9c05280d506f64d320adc57707c63fc206ac2fb043a08e41d3802b0b42029442785550c9213fc1bd861d011a02cc10c82130406122c0ad8951099248c2052c239074e496401585b30b420864109805b0042035457f91bd014a31241ba920c814b00ac10c82fb0472023405983a700420abc08c8289040615fc052826e851320bc052926c84df016c010846104b108e601585b50061080e01082fb096a0a2450d40b38166013206ac021055600c617d80278062007c01080d5005616842d984a5106a2bfc32986df0406009c06b91bb263e156c242831d0a2e0df4135808d01d213ca013c0d5004200ac2d085b3094a194c36f80268407016c12582191f0d035601081ed003e00c402d86490c8615cc952820307c60352101c01f06f6087400f93191fe24d320c9c42d013900c6188805b05f61182013c05b0495007e11c8021003e150c01585a1004d007e00f85b50405007e02d824b00b60864010801f05f6152200fc203003e008481a854305f616842b482c91932064c0cd826f05f6016c010803122f2105c230838f1ee109be2a1801f0042168421b85688063144428c826e803f00c400f8c8d047109be10c8300803f0bec1d3801f00620774137805b004208342a4c36f04b100c617d8030886f016c1ba8516806300c411cc0210cad00c6015805b004217f410c90b922f2216c967851706ea2fe4018823904950dd60ec824a86df3df423042f9885221ac921402b80b6008401582588407008432b82fb225a150c02d802122f20bec1028549241616dc555821d0432421c13c82f7040610dc1b7923d02360be2101d217040649b41d34203a036080c1ba858d0e310f7e3648234863b3fe418e414b89e2108c832868707be052c4d642718c6a1262137c26f168609c2290c5c50a41168e2f7815c87db00346d74269938201ac0f240ff9ff20fca021c0ff04d2010a0dfcc6f0fa902be02080ae801300240df400180120002005c00900150cd600483ec80570024015429180120a420b9c0090669057e004817280b3002402c40d38012034a013c02702bd03d600480f487e300241f843df80120f7a13fc00904fd00a6004802881cf009c073439180120e421ebc02707ad0f3601383cc892b009c24a435580120d522cec0090e19165e01388448973002425c428780120a1a265c00909951646004894480d30024034458d804e36f2262c0090989162e00487fe86df009c1b7457f804e233a2a9c0090aa515ee00485d289e3002427843a580120e922bcc009156115de0138aba8ad7002430a4569804e21b22acc009154912ae00484aa840b002410245578012412210dc0090435154600490e08a9b0024701454b804e1b02032c00900c915260138b0a8a8b0024925454180122a8a0ccc00903310c8601383208a7f002440f45358012252a299c00917c9004600480108a57009c7464523804e360a290c027187d13b600484ec871b009c1c64509804e142228bc02710411456013881689cf009c40944a5804e202a251c027100d12660138c3888d7009c2a84463801220c2230c0091271036600480d884970024125445380122382227c00911cd111e004880c888b0024404443f8012241a213c00911f9106e004890e87ff002447f43d1801223ea1abc00912110d0e00488d2867b002448e43338012247a17ac00911ad0b0e013852a856f002447a4273801223aa133c00911f1097e00488f0848f002447642438012237a11ec009125508de00488e8846b002449341e5801225020dac00911b5063e004891282df00244774169801224b20b1c00912c105760048932825b002448240ed80122432075c00911a1036e00489028197002447140c980122352063c009123102b600489668157002447b40a18012236204ec009125d0206004892880e7002449a405380122532024c0091215008e00488e4803324c4004c0090486036c1238019089e2afc213834307fe0c2445a4019801206d406d80ab0df10026011844f015a06d405080730042002409283f50afe014a004c0231b36008c06d83ff069e01cc06381b5014202b46dc80c9096640bc02480eb0bc2193c0658019013a455c4bf812d23e622ac07682e90766127422784d707ba138c004815d01024bba0aec07305a6091c1334009a05e036c1238e9f0ea6231448a80090bba0204871400980e6008406d800902d104b6817816f07a2))))) (q (q (q (ReplayFast.packedGroup 6 0x73400a81530c9a06741de401d800600540a98171069a03640c882ed03a600741358ba2803b000c00a815301b2064425d85cb0b8e076c16980c30bf6035402d84b91072321c1fb801d09ae41bc5ad8c5b01a219f419a40d980064844173801502e20d341378c6701aa016c10f883907ee135c0cc927b079208742e2821516f23fdc4a48fdd02a630b400e85ed038609e40ed800301aa016c1fb84d70186176406c875d01a208e433e85930ad62b3419c419983b6005416980c30bf62d6c0cc41db893a0e140018015093a0ef40a98171069a06740e6c61d04dd06760c882ed0aba07842344173893a05240f58de082e3000c02d80d5002a0fec27183f50bf61b7410e827d003a30da087c10f18b50056122801482b709041cb413d8ea619342f9401586b6005429185c70b8a02a435b85cb0386213c0ad805b18b6030c0b9810f8cfa034671e867702e10056054815b01860a1c262830902e5000e36e83a304ee034400182e705d61b7400a849d02a60ef410185e90a41034612283c901a2043c00186dd002a1274176813d033a2cac42684550b9209da0cec1cd01a3067400182ed0c6e1b740878401002a127486f802f027a24f4899802f09d24b5c42c831301a10736577801481a3151c16185fd0ed6004c068419d802a12741df410f80061b7400a849d05da437c0178804802b0914040800305a604f40a980a916b6135c08740038006005426a40038006030a09ec15b0279000e12285410102029c171800283231b7482e413d81aa16541c940bb8176038a092c87103f104562668cae81ab04f406a83bf0399035605a811507e6054c06180d5032104560e6838323aa085c1228125016a054c09e811500b6176462d872d001a46f4021862b0339073605a86dd040d070e36e82e71b0106762b78347033a38b20bfc4d716b504f609e807d816a01f209ec0b50279056e2e4835a827b067c1c240d980b6036462d412586e21b741e48153078e085c09281ed150a2f246c084b51ffa32cc42e41258dba080c41a855d0a8e070c0f6410fa2522162008c461024a0a9c326810f077a4af40088138824b07b429a802b024a04f4448412583da118429a802b02b616640bf91b90a0204920bfc599182203ec07b817f0772151c164802f25ae078a0bfc2cb1ff1056e0f68535005604f692c8113849608ac05a821e802300442568550821f20b41df410d8e161bec3758112811b152c24c40058cf60a7c002403b80063482002c4750119000e09e8d2d021a346c1b18d2b021e347c2b6803b1a4e1a0466784910536426435f8005243e1ef46918003203220b43458fd8827b043468d83631a56043c68f803b1a4e04f435f8491199d04f60868d1b06c600ec087813d1a5634a42978d1f1a4e1a0410b8cfd144211dc3fe413d87ee443c0ba410f8076349c0868d1b06c634ac08786bf009604f41f08c9f1a5214bc2ee88c10f8a1c940ad8d2d1096342c0e68cce82b7043468d83631a5600ec69385dd11821f1439287a3199d04f608680151a35043e694803b1a4e043468d83631a56177400a83e1193e23043e287250de6333a01dc10d1a360d8c695810f242a327c694852f0bba056c35f803b0b2604f20adc10d1a36043c2a3804b06ba347c2208d0b242a327c1b18d2b199e0a0462a410f821a346c08783eb0029043e087810d1a36012c0ad8279202e05fa0adcccf193e043468d83631a56315409ecd1f07ba0052087c6bf1a5a043468d83631a56043c64f813d1a3e130c60c8d22827b327c0868d1b06c629dc695410f8d7e043468d83631a5634b429b821719fa333c2fb867d015d0436086802b1a5504361a0810d027a349c66791eb0d02043c0ed8456821f056c09e8d2708b2348c3ab810e827b0d0409e83410219056e1a0810d199e346c35f813d1a4e11cc14c8b58827b346c0b586bf199e0a6467b913a821f33a469481eb199d04360f6810d1a521774690410d993e346c667810d19fa00fc29c9285021e163c2828d29185e2dc2087cd1b0f861d9c6178b64821b00fc29c86ec81eb07dc76a40d9847e0772066c7010dfe1d0483a82b8810303340ad80a7010206c406c80f5159240dc38187ab027a020406c81b11826181427b8acf15a2135c180810f0cd228aa07ac081014e17ec56780d902b606c407a8c1305f21ea43d58183017602e43888703028a037c01d887d1102027c08686f681eb04f405340cd82b6029c04081b1157a109425880a915a21b340668b9b0f562b2438180e3017a27f40618abd04ca2b3a06ccbcb0bf61562060ca3513020ffc0608a3b01b2108405f86d109421eac381918481b3030451d83ff085228cc128857901b2030451d85d5130228c428d911b237628dc51c835f0246129c60987a90f26120c2168a3481b328bc0608a3b0aca0ffc5178981018228ec0548a3d0d9603643ba87cf23ba27a41ff806d23760d7c51a84af075d03661ff8a2f018228ec0548a3d0d961eac5f840c1818228bc06183ff083e10a451985fb147503062a280c2815300bc05480c10c2e09fc5a740c1815200bc01084e10052392424e86d7009e1a3434c84d71b9a0b9c17582d30e860ee41b58a7916b60e92054c04f01520c44122802901ea00bc17d8b4b09ce19ac36b88372422155c0538a5114a628a40d680c0815300a417d802f0a7a0c443b88695048a) (ReplayFast.packedGroup 6 0x35408184b7050e00cc2788447088a05740398955067a0c5c33080812236025c188823d0dea13f42df88870dc640643d2909b0f6a16242c388a50efe157c38d8629080500ce01984b7050e01ac0e18125019303244d54125836216fc20288870e262292081c28702062e6c06a8125019208fa092c10301aa0a1c5cd81b124860be43d481830e220204271911b13560dd40a2410380e6035404084e322360c440b484df1aad03b624f888c81d70dac211834681b70da41b840d390ca0352067c32b0205032e15a851d0591032688d8080818b081451340c1874230f205dc2ab1e1a0092050c2a904f60092031c05706560ca403140879ff20ee41ae4063810e0494012405795820abc0124011815208dc008806308a5004600880238f7e029a008c011015208da008c45300c6008c05d80110cbe028413586d10dbe08ec96c92a301d60b4c06485c103a20c64065863509661944098835f06d2090c31e80c523c2101a008c26b014e19e4050802b0022009416485dd08a61834031823b25b2033c95180eb0192074406080571dd1030696b81df0c8a1934771854d03360da47e040bb804602ec22982c909b6197c050826b0da20044012860d24c21fb43a881010196153421687a702f2424a05dc0230022009405d860d08a502ee26d865f014209ac36886831c561fb43f581790f5a1d443e784f52126127421580c101964a6405d40c1893e114a050c0a1005208da050c0a10fa61eb4148826b0da2118c27a84df08a5028605081b504d608ec42880ea8143004401280a100520c2411b4011814e030411b921100221072060c45324b2018a05dd1c70485018e050826b0d960c1417a802b09e2137c02880630592090c27d87a520ea087c0ff820d22b603aa031c0a1060a0bd4184802501aa07ec0c24051816a029a024d0470f350096031843f004a03540318288804b08ec0608051004a018c02480a9163e261c03583d303562962012c05121421ec43ad823b01821e44054802b004a13cc031c0d3018202ec0318051009200ac05480db04e6106c18a8305004a109a06dc0bb00a2012406980c1036639b43d8875b00c6036c3e5896881b702ec028804901a603040d98e6d0f621d6c3c880a90056009417182fc804b0b4c653820d05aa1ad4012833b0b2e087a069c23b0176018c028827312d2428425687ab0e060144368804900d646140c192d905a64502067c0b5036e465c41380f9009608ec21c821e817702ec26f8051005602a4067841b08ca02d40ac83c107960c6c52f406380c6135c26c826901a60864334838714a5034e1348063019e1efc23240bb895a137c054898c80c7088406a80510da2012403192d906864a8c16984a1095a0f4460b87a90f4a036c0e88c3101a61d0483a80b5239642ec0858357113204b2031c0510da201240d8916280bb018c05d405180ba0304951821b01da01ac05481db0362099402881210492068e39984ad227d03669748a8480bb02a40ed80ed048a0a6c17782cb064a01740d1821b01b2092459784ad0f4a1e5c080821302464942122c377018203b41bd80bd047609121bdc0a903b61b3410d80ed0362460c38187ab09420922066c12101990dde10d833f849212b46f34327885a12020d5c0cf223611920acc4e302b205d4267882d07f1065e369806b032e06ac31785b108da02e41a54049885210fc02480a908350126193804905de0b2c14d83cb067e066e81e819b0d410cfe193804905960a6c1e587bf01820c1494e8426864f0a6c17783270e6612b43d487a50f261e5c19f810106ae223495183d0820312cc81e929906d2066c215810108250cfe19387330f621d6c3e580c08403403c19f820086eb042c413405185c201421b8d1bb04a10c9e1a18429043509a611080d483cb09a419389c1020a079421481b10fd2304c17c87a903061c440a28b0502224964525432787b607940828429158e1fa404a41ab83560c9c3aa87111086474a1b7ccdf0bba3382008c2a70035000e00180108227000c089436b80060f7a1aec00306dd002600180088003000c000410580060412148c00305210146001805086b7000c1f842498006092202ec00300b90d4e0018390868f000c2d140538006014a19cc0030b390cd60018b508643000c35943138006162a188c00307490c06001861885df000c255420580060812165c0030aad0b26001855080cb000c03242c3800644c215ac0030a7d0a7e00185348537000c299428780060ad213fc003180109f60018a9a84ef000c230426f8006438a135c003089d09960018a228497000c5004245800627ba120c00312f108fe0018ad48473000c548421d8006274a0b1c00302c50576001815c81db000c076421b8006262a109c00314d1081e0018a7a8407000c55341f98006277a0f5c003132d078e0018ae4818f000c06340ad800602b2055c003015507860018a8a83bb000c4fd41db800629ba0e9c00313c507360018a9c8387000c4d9419d80062b820ccc00313cd06460018ae882e7000c59f417180062cc20a9c003153d03f60018a1681b3000c53540d58006092a061c2ef2419005606880150271016e17b917e803b169407e83d6802b05cc5ff40038006054c00e86dd0792322a001c01d000600540b8834d07920874289826f0aba18ea00ec245000600540b8834d003a)) (q (ReplayFast.packedGroup 6 0x29c054801d25b24a8c1698a89005a0d6c21e8052805b309c053400b8006005c25a848f129212240b5889100360094005864d005a011c13b8c94808f00ac29e840b081e035c1fa87af117e081404f91530a62069402a923717ed00b601580030c9e005c25a848f129205ac0b081670036405c10f81af099608b421d840f06e61a6a005c003002e12d42478949091200ac005816b00364b64016837904ba102c07d83f51b5213a2016c16b00560094016900f0136232c28c80df040900b6012802d081649dc13b92d71e1100b601583f5117e2012001c017000612d4244802b003600949558205013e002c023864d00ee00b40f2404780564aac04f80a7040a4b6416782df0101000e1c1801b00564aac00b88910006027c023836909120a7c0a08531034a0a140a380791f4611647cf4047912200ac24e810b0152007411d81b725b20f649518fed1fe202140dc401d814e0204190898f0dce048c1ad80948007005c0128047042e05940068501202e169c0758fe301ee000c96c92b90816019200dc341006a006c00b83b302860d8c0e2804b0eda01f4012827707ee0f2c14892110ea6395c1c4806d09d9006e00b81c500961db41d98143004a0f7441e807a802f006c00e80170c9e003432682fb004a087c432822f041a0cb403d401d80360034326801705f6035410f81b70202012c0e2815f01f20d844ee88bf069a0072080c3b9002d02168a980850f5d03b696c80d48037005c00d83b88127085c2cb81a705ae0cea045c0db03da13bc25c401b802e0bec03e81c5043e02ec06d82b0802f005c41681012371005e01280170212006c010800d068a141c34c81e501da0c241fc80330b06022c2cf401b80360424012829503ca045401d80930c1a01a208ad2d90d710426012849d0c9a00bc96c801907ca00c618481e4802f009400b83450c9a0f9200bc16b002e193401792d90062009e06a80db043d005e0b580170036009c081c21f25b2036c06a4017802e05ac01085070016040c4a4822d01aa4d3417481768207079460880fb143a009415e82ed0512183406840178206005c08480bb004a12d409a82ed04a601ea084c16b0176141c0b08167129208b4084934d0876254430182fe821300942a08752820747cc08e810181ee4d32076c1e506120c1c5549159006503ae02390170175038636f80d481bf1f0463d4093812600ea06ec1511b5e03241d4811481b708ac0f640c982a2365a05fc27704b101be0378071002102de2c091d8813b03741b7407383ae0b34130859710c9017600884a702c5012601583fa806700ac00c80a9050e01cc02e804900662b7c26d865f016e020405a842901c100ce03980190152017402484d921421eac3e787030f4a1e5c3bf84ad085206c41438bd1136a02dc41180db15a6153c29383ef230240dc019925680bb006402480730152006401584290102027405f8adb016a138c5e880b700ba0fa437f8ad30efe03ac6a340bf803202a404e8073085206c414384df09f61eac381805d8032017405bce3321f9017600c8bd100e610a406d8ad3017e16fc8c289ad09be4d6403981b1085202a414384fb0f4a1dfc02e801917a211f41c180db15a6351c8c083ef0a9e22942af901306c902761058ade80e700640b484ad0021012612484ad03850066054801880670f0c0338082803300cc05b80c9062200640d884290322078c16181c30736197c03582490f521e9438887930f1e1e5c080819d04de120407684dd225612f478b835f040e080c16983c1004a31cc208401987fa0a1c0ae8073003215ec32f81690092091c2e084f109f21e9483a8797020202740c984dd097a424c3f38181044d012600c865f082a46ec92283c106be02740c989a3097a05ec02440c9816e00cc143802b019201cc00c857b09ea1e943cb8081016a037c075c3c1188e00d206fc65f0706448c0bc8074819300cc0648ae701be490c05b818901d62b5c1b880db15be0d7c1938ae281d7490c3d58703017e46144da40c9806615d406f92430f561f3c06480b7070600cc0758081016a040c05c8035028e0692081d2430f561c0c8c289b081d70a1c05b8081005602d432f80e183620e0c03a40838106486206fc0b7070600cc143802b02ba06440f182c30362038205bc081020603ac01980b7058615ec5e292430aca01bc3d487ab05f21dcc38187cf01720ec406f8a411c2d02de08180eb00660a1c27a87a90f561dcc3c987030f9e02dc0f18ae70032223c4498565019206c4037887b00ba037c84d82f923820ec435385bd017200fc1a591550dee1bd40938366816f13c40758103016e02d407581a481bf01bc06f40b7850e13d43d587030f4a1e5c3d48773021205740c8806f0cbe40dc071823f016e060405e80b9098212fc12583c10baa10641af83af075a158c34f834b08be38aa084c28709ea1eac3e787a50f2e159470b909b0b7e0424223844500e6025c06486f520322e7c5a289d9086605a2084c565213616ec2df84f50f561f3c1a887a90ee601bc17c83b1030202e426091550eee2f3a081c0eb00660a1c0158235021207948928ac301c3197c04080b500e903262b085890bbd01d601a81a5050a051c03a8079098100ce01981250192020427180b502d2137c3dd40c981aa040c0358033050e03840644125820601cc03589b48067) (ReplayFast.packedGroup 6 0x1c4005805d0c0e03a2038c2af001609e405b8187032a07548bf8ff90e420e5c3dc833080ab098c157827900aa017600580b7032a03a423891f5072e44ea02ac27916b202da028c0990cfa0302009c0ed01aa0cac028801300060172009c0ed00a20154009802500db0a64023406784b607a407a405da59e0802023c04703ee112202ac28901a9004e01288970576255c03f82f101f6405c00981be80a30c4c0764049a27602da01fc025051a0a6435f40278e62450a00ec0d5003a0064011804909ae00fc02a80270a4a074402e805111420ca40b6800b077d0176174818e80ab014402484d7003a006401185c10da207fc11287370f5a13e424e801d0032008c02484d7007e0efc23140518056087a01fc6d10852458a013c023002210a400c80270e6e1c1409980a7011e024401180110852006400e86d12296428426b8048804f008c00880190056428c0ff8051043d008e06a80270046006496c82d301520bac32682e9004a000c02a827d049214743c3817308a2054a013c02301aa009c06a8023007e0094175827f1a4900fe01f80d50046006496c8055815206640fc82e903d6203c3a287ad04fe007460e8248807f0354011803f00ba058c0548027024602b469282eb00aa009201fc0d50046006400e806b0152009c01d82eb05d2009413e807704fe04dc387871120ea1cfc3d482b902a6078401f9202804f1b7c1698395259e077c13f81e68047008c0138067067e00ca033c06d004e008c00c801d01522974038807505d60094033807788ce1c0c3d580cd02a6473c0e687bf03c101c636f863505a61962036c0270046006400e849d0966092408280711bce00cc05492a300da0b6c0638153017a1b34845406d8152006401d82eb0c9a0094001851d015a054c0668466804f008c03684b30492081413b8105084a035405480ad0e661ea43888af9018e04d417488a91792009a036c023003201b413b810500e212c406a8a5d06a60c740e88cf280db01b4927829e80db01b403a82d30046035418980a914ba0094033c0ad00ce031a03ac63501c21962036c063004601ac20f806d00764aec16d823880db107c011806305a6035418980a914ba00940b8823900cf048402ac0f30491008e01182910592018c053402384a2019c0828055043a12cc00c801d015229740cc81eb0c7a1cdc3d691cf0046074a033c019002202f400e806f01c61c0c3d580d5064a02a40cc8e330c09015631a84b3207a0da494c818b01aa02a436f906b0ca20bac49e83ba807f0e1c3df83010491009e114885c80370b6419b8afb0f21006606a80a9003601b407e84290da225ec013803f00760ba44fa8019182d00fe054801b12f60b4c16d82e113ea0154012401b81aa0204120801b01521b7c036832501ca137c85087a50efe00fc037896f00ce127424f808512ee25cc31a813f0a9e1944175835f12fa0cd2033c081007e01b4033824101ca137c85087ab0e061e943cb877f00ea206403b897323020c6c1f7854f00f2020a03bc081007e01bc4b7824100da035407284df21421ea43c984290036018c01a897706820ee41af8bc9090e09d4174896a807f035403b80d5064a006c040801d048201b407284df21421eac381840d12e602143bc808f00760bac1948025060e25b401f810b22050216072849f1c6625dc031896e807f00ec06a82eb004a1834045808105d225ac00e824100da137c85087ab0e0610344b9883b01721de43d4878f0e8201d42c485870d96207423d8479007e10ac0428977239610bc21881bc811719340018670810b090494c896f0aca35aa040c06d01aa01ac040803b05d6009407281110d9a137c879408181aa01de16992d880ab035436f906b031a062c00d8771259e10d42d788a90c4612741308bc900aa4d3422680bf08d62d3203ac06d010206a400d80d500564b6492c87bf016a0b4c174802500ee0c1c0ee89f90d9610a405984db0cbe01d2040c0d500564b6492c82e9004a01dc183896c80ef06dc0ab870918b501b606a80a904ce006c03684db0f7e0ada036c011015601dc211806c80c712cc0cd83cf00c501de008801d015601dc861856500db01b40b7407780ee020405585db1ab102060158d5a80ef01bc0b7801100db0394256805480cb4964012406386d20ed405285cd069e023202ac0d524b201540318065004a09ec2fe80a901b101960018a1a80c700946c3800300ad015606a80551792018c00183bc80c70d6401287b300b319346f9405581aa0ca4015801b0272000c05a867516da46b4326821f0d86018a023cdd91bc607a4661402d82a20522013c26700d625ea00ec1b1035a004200dc25f01aa029c03581a9015249649518a0b093627c409081a301c9006625680e4802f0d7406a400b89ae127400b801900160b4c5ad400b8006046400b80d50116002a00bd2590005002e00580d5002e000c08d84a3129212d424b8135091e083c3b0835d0069002e00592d8802f002c96c80d5001600ac26b849d096a005c5fc903504560c3c10f401780321f245ad400b89ae000c24e82d305d62d6c00c40038006005c0128167001625241f389bd0036193416082bd00f5006e0018017001625240b5816707ce26f4951802b004d002e005800302d62244015801b002e042c00e8059045a087a00ec02b09ae1274205836907ea))) (q (q (ReplayFast.packedGroup 6 0x4a013c2790006006a00fc00504aa3ada00dc0050192139406881f1053a3712005c0050e560c2c141800a802f016400ac359046208cc067400f80060bb415d805880030094175800080171d8c6574001800a000416980330016003c32680a9021e07940378cdf0aca066445880ac801f001400580d50002127401282d310ca01f408982e71ff23014062400b81aa00cc000849d004a0b4c0078015043e083c32680a9021e005c005858d1fe204a415a8eda802f05fc0ba4015842e02d47c38013853e3b6a007c00101aa0094432807d05ce2742004c0050139001e0028007064638d2003c005001100060128007001e0bac1538001021e04e406a820f045a02a42c687e9015204e4030814e801f001c006821e800f00941758005001e0094003821700021d7462d80d5067208341178013179a38b484f875f203202a44a78825096e229467384c702e9004e06a822f041a0ce415180010272085c054894f065e007a007c02505d600940038001021e316c00280d5041a00cc012800101a20ab410b875d05a605d426b82e7241a052428187db0df6003c0028caf18323362007cb9306290026145845c800f0094175821f016a00140198025000e0a8c0048e7b179a010c169800f19c2337c66d8ccd195e332c66880ef0ade11b486d82f30492065c2c8400f800a0354173821f0442010c5e680a3001e3fe47168e3b0e5a3e1c12b83d519cd003e1dd85408013001c10f80b50a8e482410f4007800e001400481bb077e01a2004c025043e02d40044007800a00941568ce119be336c6578ce3199611bc33e856f0952140c2af87d70fb61f7480a87170e161d3c66c80070442035419282e501860c32003c56f0412001c007400980120884189400980320d0417380351efa0a7a002c02b0012001413c8014800b009400d800903da00bc3fb8009004e07b45e4839d0026005c88780b703aa1c8c37d8045000a093c10f92191f8a44ec1c58d4e805f2194118836c8037002400280a08027002400280ba80130014004802500261934156800b005e034462d8cf50036085c03e872d0382019a00dc025008e006a017c0050c9a0ab417587f701a5006e0128017000a00bc11182ad021e013c0298036802700240128013007a006c17b802e80370bac01980a905ce085c00281cf1ff2003402680a30f1a0ab4138860b02b60eec08281e5060a29c44ce833300362ab201ec0130012009410f8001004a011c017d13b00cd004e0048025002e0014009819f001a0ab2009c009004a0c4c1758017000a087c432833918b61d7409c803d21ee1c7c81c8013003f0ab45b68547253614244314013854e0122004c0170026003410f81c9000a0024140910f003e08ec194832b007e3f1432285af0112005c88780a7000a316c3ae8067213e1da437e8097243201ac687401f802e004c004800d043e00cc06a8303061208340178ab6802f02d408180170626087c432820d045e0844054827918b61d7401e90f70e3e40e402482a7065e253a00bc041003e0efc00b401f804a005c002834d043e02a4004864b0c4a17e42cd822f01aa16bc1588d8100d9005e05a801f020500560028025002e009c0f98014804f07d40fb803a803f087c00f8001004e02a418981e5041a08bc108810f2692138c4a7401f804e02a40f2801f043e007411d820d1541004e0028df103ee004a00fc025003e0014028879503ee37c2028c0090049009e10f80270002011e13c875d18b600f487b87230e3e40e402482a70c9a011c09c8297095e0432024cc5b01a2043c15f9098804f009c17b8041804a001432680031be500fe002806f050204f468b839f1a19009e012806f003f00143a987950025005e146803a802b0a047854013800a0a641408cb480133a7c002c0130bfa00140044013800a004c0e2800502a20092004c013005e4ba2002c013000a01f400a80090546151c11d81ed17920e62004c013002a002415080050dd20a3c13c821704760d640238c5b021e02bc39640098012001200ac01505460a84002821701aa0884009807d0dd209e400f82bb2102085c03e8341006a0ef400b401f81a2011c62d81390e5a11bc02084430e3a1c8c80a870b16a6003e0078116802b004c00281a1001307b41878056800b09e400283250056005415082a300123f741479031021e3b2a00ad2d9000b007c1508fdd04f20a8c010828f20621c843dc80d5043e083c106822f01a603440238c5b021e1d7460c800514ee33d400982a301a20a8413c82e70a06483400a8b010f5e0f74976401f81aa004c0f6836310c9004e013801f002608ec012802100260bb415d82990d12011c307800d0b71009e01f8027003e0a8415182d1002608ec01980211cf609e428587210f720b4c12680550492154c84a87550e8201248bf8067039e420424983bb02560acc53f4049813201442814027803e0a8401f849d002608ec01982a3004e0154559804880ab041c70689552419012613c82d322fe019c04a8001010d009e15082a305a601bc24e8049004e1d92024c14b049100fe173801f8026012401f80fb0006007c32b860f041a024c10f404984f201541528049016e016c50d862d08da07d40f98cc2809309e402e80b7030e3fe43b0804880bb004c0c38055058a0b1c0ec82330c92188c5ab807280ab195c02a82af04f2) (ReplayFast.packedGroup 4 0x85400e88be801704e413c800b063e17f48d6918d15dd0026003800303ca0ba4195832907b24d2411d811e80070004004801304f2000c32680dc801f02a40184009800a004c003800104f22f3407880290022003c2a3800880270004003802903ca0c24019401191223044943804b105a323c286852b06fd003e27280c9075614a2003c00f0002001c3268026800f000413c800f0006005c003400f8002001c00780110ace0d241df8279001a151c03f800a8023003c0068007000209e46f980150035003e1df8007000209e4194852d001e16642a3807f02fa0d52007c279065214b4007801b1822012c0e3807a801f0ca413c80151be6012c2d381550779001e003864d000a00040038011001e01f413c8003096605342258dc3076d003e13c800e8023000413c800700061274169817502fe00ca003c007016a001c00683bf000209e40cf82171be6007c06481cb005a09242ee83ec800f0efc000827900260d3c1a680e7077a001c4168a5b1822047407b930900224b5c32586450c4a0e042cd840909d625241fb401184f20d3c608851501ce3f4c01740078026000406980e7069a001c004c27923c61ecc0be81ee800f00143ae82930272001c13f824900c6032a003c00500120dbc0038010805f2f8417f81ee8027034c1de826d06d2)) (q (ReplayFast.packedGroup 3 0x252008c2fb000209a40f6801d014602c4089801501fd001617d800104d202a485c80050022004c268401185f6000402b826903da007400885c31ff2017c00d401981b6006200ec8650031006e1e28024802f00640fd8024802b00642468024800b001409d4013994e0062008c6230049003611880188017001466b4009800a00ec25c8e3f1cd204bc03e856f00724762001c2dd00650006002800100060b4c03780090aca07f439487cd0476214400c40098476008a000c0a9000e000c0f282e906560ca411d84d3021e1934001800703ca000413c832906560ba411d84d3021e0024005800d040216643ca852d043e) (q (ReplayFast.packedGroup 2 0x1c00080050066000c01d806f001d001e0328005000e09a4000802b001200ec2a0811303d9002600280a903ca00cc3e482e3002e301a003c033000201bc01d82e3000a0a44005400180420002002c00525b20bec003400585f6000413481ed001a00741b682fb000209a400c8033000a127400880030012) (ReplayFast.packedGroup 0 0x125b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29486 : (runProg 6 (evenMask 217) (s29486,get4 s29486 0) p29486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h48 h68 h76 h78 h82 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3996,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,Z5461,Z1037,Z1037⟩,⟨Z1980,Z6272,Z1980,Z1980⟩,⟨(R u113 Z2953 113),Z7133,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4519 u38 38),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1293 30),Z5611,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2210 u47 47),Z6676,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u30 Z3197 30),(R Z7260 u82 82),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u65 Z447 65),Z4816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1497 u94 94),(R Z5769 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2510 49),(R (R Z6786 u68 68) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3394,(R Z7473 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z732 15),(R Z4968 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,(R Z6028 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6898 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,(R Z7756 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4074 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z5514 u106 106),Z1129,Z1129⟩,⟨Z2040,Z6432,Z2040,Z2040⟩,⟨(R u124 Z3004 124),Z7169,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z277,Z4560,Z277,Z277⟩,⟨Z1317,Z5653,Z1317,Z1317⟩,⟨Z2244,(R Z6721 u68 68),Z2244,Z2244⟩,⟨(R u63 Z3234 63),(R Z7279 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4840 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5815 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z6822 u68 68) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,Z7629,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4995 u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1833,(R Z6104 u82 82),Z1833,Z1833⟩,⟨(R u86 Z2789 86),Z6974,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3741,(R Z7798 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1218 88),Z5543,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2108,Z6548,Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z7192 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4652 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1375,(R Z5710 u106 106),Z1375,Z1375⟩,⟨(R Z2319 u47 47),(R Z6744 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3259 127),Z7324,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z585,Z4867,Z585,Z585⟩,⟨Z1712,Z5867,Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R (R Z6849 u68 68) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,(R Z7664 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5020 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z6172 u82 82),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R Z7034 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3814,(R Z7832 u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4434 u38 38),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1264,(R Z5566 u106 106),Z1264,Z1264⟩,⟨Z2145,(R Z6618 u116 116),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4744 u76 76) u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u20 Z1408 20),Z5740,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2382,(R (R Z6762 u68 68) u82 82),Z2382,Z2382⟩,⟨Z3317,Z7388,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z704 78),Z4891,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1770,(R Z5992 u68 68),Z1770,Z1770⟩,⟨(R u20 Z2660 20),(R Z6870 u68 68),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3633,Z7684,Z3633,Z3633⟩⟩,⟨⟨(R Z966 u84 84),(R Z5046 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z6212 u82 82),Z1957,Z1957⟩,⟨(R Z2883 u24 24),Z7062,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4005,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u22 22),(R (R Z5474 u38 38) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,(R Z6284 u116 116),Z2015,Z2015⟩,⟨Z2961,Z7151,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R Z4526 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1297,(R Z5619 u38 38),Z1297,Z1297⟩,⟨Z2217,(R Z6692 u116 116),Z2217,Z2217⟩,⟨Z3211,(R Z7266 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z455,Z4820,Z455,Z455⟩,⟨(R u30 Z1513 30),Z5776,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2522 49),(R Z6792 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3412,(R Z7571 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),(R Z4974 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1821,Z6040,Z1821,Z1821⟩,⟨Z2764,(R Z6907 u82 82),Z2764,Z2764⟩,⟨Z3704,Z7761,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4084 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z5523 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2050 48),Z6448,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3030 63),(R Z7175 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4572,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5663 u38 38),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2251,(R Z6727 u68 68),Z2251,Z2251⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7283 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4850 u38 38),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u88 Z1649 88),(R Z5822 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2539 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3510,Z7646,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5003 u38 38) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1837,Z6132,Z1837,Z1837⟩,⟨Z2793,Z6995,Z2793,Z2793⟩,⟨Z3760,(R Z7819 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4334 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1228 88),Z5548,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2131 u106 106),(R Z6560 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3109 124),(R (R Z7199 u82 82) u116 116),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4690,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,(R Z5717 u38 38),Z1388,Z1388⟩,⟨Z2338,(R (R Z6748 u68 68) u82 82),Z2338,Z2338⟩,⟨Z3264,Z7338,Z3264,Z3264⟩⟩,⟨⟨Z589,(R Z4871 u38 38),Z589,Z589⟩,⟨Z1736,(R Z5958 u68 68),Z1736,Z1736⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6857 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3601,(R (R Z7670 u104 104) u116 116),Z3601,Z3601⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5024 u38 38) u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1896 u38 38),(R Z6184 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z7041 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3826,Z7839,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4470,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1273,Z5574,Z1273,Z1273⟩,⟨Z2149,(R Z6632 u104 104),Z2149,Z2149⟩,⟨(R u127 Z3153 127),(R Z7236 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4750 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u124 Z1427 124),Z5751,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6767 u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3321,(R Z7396 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z712 78),(R Z4952 u76 76),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1796,(R Z6000 u68 68),Z1796,Z1796⟩,⟨Z2700,(R Z6874 u68 68),Z2700,Z2700⟩,⟨Z3641,Z7736,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z973 20),Z5420,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1967,(R Z6220 u82 82),Z1967,Z1967⟩,⟨(R u88 Z2900 88),Z7097,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1053 86),(R Z5489 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2024 u104 104),Z6314,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2987 u60 60),(R (R Z7155 u104 104) u116 116),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4534,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u30 Z1301 30),Z5629,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2229,(R Z6704 u116 116),Z2229,Z2229⟩,⟨Z3224,(R Z7271 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z475,Z4827,Z475,Z475⟩,⟨(R u30 (R (R Z1525 u14 14) u22 22) 30),(R (R Z5789 u38 38) u106 106),(R u30 (R (R Z1525 u14 14) u22 22) 30),(R u30 (R (R Z1525 u14 14) u22 22) 30)⟩,⟨(R u113 Z2527 113),(R (R Z6811 u68 68) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,Z7596,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z746 79),(R Z4981 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1825,(R Z6076 u104 104),Z1825,Z1825⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6913 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3718,(R Z7766 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,(R Z4098 u76 76),Z35,Z35⟩,⟨(R u88 Z1161 88),(R Z5533 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2087,Z6472,Z2087,Z2087⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7181 u82 82) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R Z4590 u38 38),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1341,Z5671,Z1341,Z1341⟩,⟨(R u48 Z2260 48),(R Z6732 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3251 127),(R Z7289 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4854,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5836,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6840 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,Z7651,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5007 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1844,Z6148,Z1844,Z1844⟩,⟨(R u86 Z2797 86),(R Z7016 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3764,(R (R Z7824 u104 104) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4380,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1239,(R Z5553 u38 38),Z1239,Z1239⟩,⟨Z2137,(R Z6590 u116 116),Z2137,Z2137⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z7220 u82 82) u104 104),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4736 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,(R Z5724 u38 38),Z1393,Z1393⟩,⟨Z2344,(R (R Z6754 u68 68) u82 82),Z2344,Z2344⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7357,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4877,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1754,(R Z5966 u68 68),Z1754,Z1754⟩,⟨(R u49 Z2610 49),(R Z6862 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z7674,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z922 20),(R Z5030 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1913,(R Z6196 u82 82),Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R (R Z7046 u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3830,Z7845,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4482,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1283,Z5588,Z1283,Z1283⟩,⟨Z2153,(R (R Z6644 u104 104) u116 116),Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4804 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1452 30),(R Z5758 u38 38),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u48 Z2465 48),(R Z6773 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3326,(R Z7431 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4957 u38 38) u76 76),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1800,(R Z6010 u68 68),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,Z7743,Z3651,Z3651⟩⟩,⟨⟨(R u20 Z980 20),(R Z5434 u38 38),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1971 u104 104),(R Z6228 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7104 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4061 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5509,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2029,Z6410,Z2029,Z2029⟩,⟨(R Z2991 u60 60),(R Z7160 u116 116),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z4544,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u30 Z1305 30),(R Z5637 u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2240,(R Z6713 u68 68),Z2240,Z2240⟩,⟨(R Z3228 u94 94),(R (R (R Z7275 u82 82) u104 104) u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u78 Z491 78),Z4835,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5799 u38 38) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6817 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z7618,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z4990 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1829,(R Z6090 u116 116),Z1829,Z1829⟩,⟨Z2782,Z6922,Z2782,Z2782⟩,⟨Z3735,(R (R Z7779 u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4118 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,Z5537,Z1181,Z1181⟩,⟨Z2096,Z6492,Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4621 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1366,(R Z5687 u106 106),Z1366,Z1366⟩,⟨Z2300,(R Z6738 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z7294,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z569,Z4860,Z569,Z569⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5844 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6844 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,(R Z7660 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z811,(R Z5013 u76 76),Z811,Z811⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6160 u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2806,Z7026,Z2806,Z2806⟩,⟨Z3773,(R Z7828 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4412,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R Z5559 u106 106),Z1254,Z1254⟩,⟨Z2141,(R Z6604 u104 104),Z2141,Z2141⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R Z7224 u82 82) u116 116),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨Z349,(R Z4740 u76 76),Z349,Z349⟩,⟨Z1400,(R Z5732 u106 106),Z1400,Z1400⟩,⟨(R u48 Z2349 48),(R (R Z6758 u68 68) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3292 127),Z7371,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4883 u106 106),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1761,(R Z5978 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2635 113),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R Z7679 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z961,(R (R Z5037 u76 76) u106 106),Z961,Z961⟩,⟨Z1922,(R Z6204 u82 82),Z1922,Z1922⟩,⟨Z2859,(R (R Z7050 u82 82) u116 116),Z2859,Z2859⟩,⟨Z3847,(R Z7852 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4510,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R Z5601 u106 106),Z1288,Z1288⟩,⟨Z2159,(R Z6662 u116 116),Z2159,Z2159⟩,⟨Z3177,(R (R Z7254 u82 82) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z4812,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,Z5763,Z1493,Z1493⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6777 u68 68),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3376,Z7452,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z726 15),(R Z4963 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1812,(R (R Z6020 u68 68) u116 116),Z1812,Z1812⟩,⟨(R u113 Z2733 113),(R Z6883 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3663,(R (R Z7751 u104 104) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z990 20),Z5449,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1975,Z6248,Z1975,Z1975⟩,⟨(R u113 Z2943 113),Z7117,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,(R Z5464 u38 38),Z1038,Z1038⟩,⟨(R Z1998 u47 47),Z6276,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2955 113),(R Z7134 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4520 u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1294 30),Z5614,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2211 u47 47),(R Z6678 u116 116),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3198,(R (R Z7262 u82 82) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z449 65),(R Z4817 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1501 30),(R Z5771 u106 106),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2511 49),(R Z6787 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R Z7476 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z735 15),(R Z4969 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1818,Z6032,Z1818,Z1818⟩,⟨(R u113 Z2745 113),Z6900,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,Z7758,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4077 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1150 u24 24),Z5518,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 Z2047 48),Z6436,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u124 Z3006 124),(R Z7170 u116 116),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),(R Z4564 u106 106),(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1318,(R Z5654 u38 38),Z1318,Z1318⟩,⟨Z2246,(R (R Z6724 u68 68) u104 104),Z2246,Z2246⟩,⟨(R u63 Z3237 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4842 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6823 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R Z7631 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z755 79),(R Z4996 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1834,Z6108,Z1834,Z1834⟩,⟨Z2790,(R Z6975 u104 104),Z2790,Z2790⟩,⟨Z3756,(R Z7799 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5544 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2109,Z6552,Z2109,Z2109⟩,⟨(R u124 Z3100 124),(R (R Z7195 u82 82) u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4664 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1376,Z5712,Z1376,Z1376⟩,⟨Z2326,(R (R Z6745 u68 68) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R Z7329 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z586,(R Z4868 u38 38),Z586,Z586⟩,⟨(R Z1733 u38 38),(R Z5942 u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2572 113),(R Z6851 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3577,(R Z7667 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5021 u38 38) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R Z6174 u82 82),Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R Z7035 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3816,Z7833,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4458,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1265,(R Z5567 u106 106),Z1265,Z1265⟩,⟨Z2146,(R Z6620 u116 116),Z2146,Z2146⟩,⟨(R u63 Z3140 63),(R Z7233 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4745 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u20 Z1411 20),Z5742,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u78 Z2383 78),(R (R Z6763 u68 68) u82 82),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3318,(R Z7389 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z706 78),Z4893,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1788,(R Z5994 u68 68),Z1788,Z1788⟩,⟨(R u20 Z2663 20),(R (R Z6871 u68 68) u116 116),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3635,(R Z7685 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z967 u84 84),(R Z5048 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1958,(R Z6214 u82 82),Z1958,Z1958⟩,⟨(R Z2884 u24 24),(R Z7065 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1048 u22 22),(R Z5480 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,Z6288,Z2016,Z2016⟩,⟨Z2965,(R Z7152 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4528 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,(R Z5622 u38 38),Z1298,Z1298⟩,⟨Z2219,Z6696,Z2219,Z2219⟩,⟨Z3215,(R Z7267 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z459,Z4821,Z459,Z459⟩,⟨(R u30 (R (R Z1521 u14 14) u22 22) 30),Z5780,(R u30 (R (R Z1521 u14 14) u22 22) 30),(R u30 (R (R Z1521 u14 14) u22 22) 30)⟩,⟨(R u49 Z2524 49),(R Z6806 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z7575 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),(R Z4976 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨(R Z2774 u38 38),(R Z6909 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3706,Z7762,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4086 u38 38) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),(R Z5525 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z7176 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4580,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5665 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u48 Z2253 48),(R (R Z6728 u68 68) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3248 127),(R (R Z7284 u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4851,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u88 Z1650 88),Z5825,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2540 113),(R Z6827 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,Z7647,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z764 15),(R Z5004 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1838,Z6136,Z1838,Z1838⟩,⟨(R u86 Z2794 86),Z6996,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3761,(R (R Z7820 u104 104) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4360,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5550,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2133 u106 106),Z6568,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3110 124),(R Z7201 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4700,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,(R (R Z5718 u38 38) u106 106),Z1389,Z1389⟩,⟨Z2340,(R (R Z6749 u68 68) u82 82),Z2340,Z2340⟩,⟨(R u63 Z3266 63),(R Z7340 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z590,(R Z4873 u38 38),Z590,Z590⟩,⟨(R Z1737 u38 38),(R Z5960 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,(R Z6858 u68 68),Z2594,Z2594⟩,⟨Z3602,(R Z7671 u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5026 u38 38) u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1899,(R Z6186 u82 82),Z1899,Z1899⟩,⟨(R u127 Z2841 127),(R Z7043 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3827,(R Z7840 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4472,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1274,Z5578,Z1274,Z1274⟩,⟨Z2150,(R Z6636 u104 104),Z2150,Z2150⟩,⟨(R u127 Z3154 127),(R Z7237 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4799,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u124 Z1433 124),(R Z5753 u38 38),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6769 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3322,Z7424,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z715 78),(R Z4953 u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1797,(R (R Z6002 u68 68) u104 104),Z1797,Z1797⟩,⟨(R u49 Z2701 49),(R (R Z6875 u68 68) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3642,(R Z7738 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z974 20),Z5421,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1968,(R (R Z6222 u82 82) u116 116),Z1968,Z1968⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7100 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4014 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1058 86),(R Z5491 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2025 u104 104),(R Z6338 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2988 u60 60),(R Z7157 u104 104),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4535,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1302,(R Z5632 u106 106),Z1302,Z1302⟩,⟨Z2236,(R Z6706 u116 116),Z2236,Z2236⟩,⟨(R Z3225 u94 94),(R (R Z7272 u82 82) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z480 u14 14),Z4828,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u30 (R (R Z1526 u14 14) u22 22) 30),(R Z5793 u38 38),(R u30 (R (R Z1526 u14 14) u22 22) 30),(R u30 (R (R Z1526 u14 14) u22 22) 30)⟩,⟨(R u113 Z2528 113),(R Z6813 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3436,(R Z7613 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4982 u38 38) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1826,Z6080,Z1826,Z1826⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6914 u82 82) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3719,(R Z7767 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4100 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),Z5534,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2089,Z6480,Z2089,Z2089⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7182 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4594 u38 38) u106 106),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1362,(R (R Z5673 u38 38) u106 106),Z1362,Z1362⟩,⟨(R u124 Z2276 124),(R Z6733 u68 68),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3252 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4856,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6841 u68 68) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3539,(R Z7653 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5009 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1846,Z6152,Z1846,Z1846⟩,⟨(R u86 Z2798 86),(R Z7017 u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3765,(R Z7825 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4384,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1242,(R Z5554 u38 38),Z1242,Z1242⟩,⟨Z2138,(R Z6592 u116 116),Z2138,Z2138⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7221 u82 82),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4737 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z5725 u106 106),Z1394,Z1394⟩,⟨Z2345,(R (R Z6755 u68 68) u82 82),Z2345,Z2345⟩,⟨(R u63 Z3273 63),Z7358,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4878,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1757,(R Z5968 u68 68),Z1757,Z1757⟩,⟨(R u113 Z2632 113),(R (R Z6863 u68 68) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z7675 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z925 20),(R Z5033 u76 76),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1918,(R Z6198 u82 82),Z1918,Z1918⟩,⟨(R u127 Z2850 127),(R Z7047 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3831,(R Z7846 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z194,(R Z4486 u106 106),Z194,Z194⟩,⟨Z1285,(R Z5589 u38 38),Z1285,Z1285⟩,⟨Z2154,(R Z6652 u104 104),Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R Z7251 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4806 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 Z1455 30),(R Z5760 u38 38),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u48 Z2467 48),(R Z6774 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3327,(R Z7446 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R Z4958 u76 76),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1808,(R Z6012 u68 68),Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R Z6880 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3654,(R Z7748 u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u20 Z984 20),(R Z5436 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1972 u104 104),(R Z6230 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2926 49),Z7106,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4062 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1112 86),Z5510,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u48 Z2035 48),Z6412,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u124 Z2992 124),Z7162,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R (R Z273 u14 14) u22 22) u38 38),Z4550,(R (R (R Z273 u14 14) u22 22) u38 38),(R (R (R Z273 u14 14) u22 22) u38 38)⟩,⟨(R u30 Z1306 30),Z5640,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2241,(R (R Z6714 u68 68) u82 82),Z2241,Z2241⟩,⟨(R Z3229 u94 94),(R (R Z7276 u82 82) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u78 Z502 78),Z4837,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5801 u38 38) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6819 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,Z7622,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),(R Z4991 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1830,(R Z6092 u116 116),Z1830,Z1830⟩,⟨(R u86 Z2783 86),(R Z6929 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3737,(R Z7788 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4314,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5539,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2099,Z6536,Z2099,Z2099⟩,⟨(R u127 Z3057 127),(R Z7186 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4640,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,(R Z5692 u106 106),Z1369,Z1369⟩,⟨Z2313,(R (R Z6741 u68 68) u104 104),Z2313,Z2313⟩,⟨(R u127 Z3256 127),(R Z7304 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,(R Z4861 u106 106),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z6845 u68 68) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3557,Z7661,Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5014 u76 76) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6164,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2808 63),Z7027,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3794,(R Z7829 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4418,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,Z5561,Z1259,Z1259⟩,⟨Z2142,Z6608,Z2142,Z2142⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z7225 u82 82),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨Z353,(R Z4741 u76 76),Z353,Z353⟩,⟨(R u20 Z1402 20),(R Z5733 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 Z2351 48),(R (R Z6759 u68 68) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3294 127),(R (R Z7380 u104 104) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4884 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u106 106),(R Z5982 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2636 113),(R (R Z6867 u68 68) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,Z7680,Z3619,Z3619⟩⟩,⟨⟨Z962,(R (R Z5039 u76 76) u106 106),Z962,Z962⟩,⟨Z1923,(R (R Z6206 u82 82) u104 104),Z1923,Z1923⟩,⟨Z2860,(R Z7051 u82 82),Z2860,Z2860⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4516,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1289 30),Z5605,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2162,(R Z6664 u116 116),Z2162,Z2162⟩,⟨Z3194,(R Z7255 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z440 65),Z4813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1494 u94 94),Z5765,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6778 u68 68),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3378,(R Z7468 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),(R Z4965 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1813,(R Z6022 u68 68),Z1813,Z1813⟩,⟨(R u113 Z2738 113),(R Z6884 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,(R Z7753 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5451,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1976 u104 104),Z6256,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7130 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u22 22),(R Z5466 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2001 u47 47),Z6280,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2956 113),Z7136,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4522,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1295 30),Z5616,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R Z2212 u47 47),(R Z6680 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3208,(R Z7263 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z450 65),Z4818,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1504 30),(R Z5773 u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2514 49),(R Z6789 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z7479,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4970 u38 38) u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1819,(R Z6034 u82 82),Z1819,Z1819⟩,⟨Z2753,(R Z6901 u82 82),Z2753,Z2753⟩,⟨Z3697,Z7759,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4078 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),Z5521,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 Z2048 48),(R Z6438 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3016 u106 106),(R Z7171 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u78 Z282 78),Z4566,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1324,(R Z5656 u106 106),Z1324,Z1324⟩,⟨(R u48 Z2247 48),(R Z6725 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3238 63),(R Z7281 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4848,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,(R Z5818 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R Z6824 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z7643,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z757 79),(R Z5001 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1835,Z6112,Z1835,Z1835⟩,⟨Z2791,Z6977,Z2791,Z2791⟩,⟨Z3758,(R (R Z7800 u104 104) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5545,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2122,Z6556,Z2122,Z2122⟩,⟨(R u124 Z3101 124),(R Z7196 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4670 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,Z5714,Z1381,Z1381⟩,⟨Z2327,(R Z6746 u68 68),Z2327,Z2327⟩,⟨(R u127 Z3261 127),Z7333,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z587,(R (R Z4869 u38 38) u106 106),Z587,Z587⟩,⟨(R Z1734 u38 38),(R Z5954 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2573 113),(R (R Z6853 u68 68) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,(R Z7668 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1891,(R Z6176 u82 82),Z1891,Z1891⟩,⟨(R u127 Z2834 127),(R Z7037 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3817,Z7836,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4460,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1267,(R Z5569 u106 106),Z1267,Z1267⟩,⟨Z2147,Z6624,Z2147,Z2147⟩,⟨(R u127 Z3151 127),(R Z7234 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4746 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1421,Z5744,Z1421,Z1421⟩,⟨(R u78 Z2384 78),(R Z6764 u68 68),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3319,(R Z7392 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z708 78),Z4897,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1789,(R Z5996 u68 68),Z1789,Z1789⟩,⟨(R u20 Z2666 20),(R Z6872 u68 68),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3637,(R Z7686 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z969,(R Z5050 u76 76),Z969,Z969⟩,⟨Z1959,(R Z6216 u82 82),Z1959,Z1959⟩,⟨(R Z2885 u24 24),Z7067,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1051 86),(R Z5481 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2019,Z6292,Z2019,Z2019⟩,⟨Z2984,(R Z7153 u104 104),Z2984,Z2984⟩⟩,⟨⟨Z244,Z4532,Z244,Z244⟩,⟨(R u30 Z1299 30),(R Z5624 u38 38),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2223,Z6700,Z2223,Z2223⟩,⟨Z3217,(R (R Z7269 u82 82) u116 116),Z3217,Z3217⟩⟩,⟨⟨Z463,Z4823,Z463,Z463⟩,⟨(R u30 (R Z1522 u22 22) 30),Z5782,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u113 Z2525 113),(R Z6808 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,Z7577,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),(R Z4978 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1823,Z6056,Z1823,Z1823⟩,⟨(R Z2775 u22 22),(R (R Z6910 u82 82) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3708,(R Z7763 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),Z5529,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6464,Z2084,Z2084⟩,⟨(R u63 Z3036 63),(R Z7178 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u78 Z288 78),Z4586,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5666,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u48 Z2255 48),(R Z6730 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3249 127),(R Z7286 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4852 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1655 u94 94),Z5829,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2541,(R Z6828 u68 68),Z2541,Z2541⟩,⟨Z3521,Z7648,Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z5005 u76 76) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1840,Z6140,Z1840,Z1840⟩,⟨(R u86 Z2795 86),(R Z6998 u116 116),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3762,(R Z7822 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4366,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1235,(R Z5551 u38 38),Z1235,Z1235⟩,⟨(R Z2134 u106 106),(R Z6576 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3113 124),(R Z7215 u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4706,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,(R Z5720 u38 38),Z1390,Z1390⟩,⟨Z2342,(R (R Z6751 u68 68) u82 82),Z2342,Z2342⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7355 u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z591,(R Z4875 u38 38),Z591,Z591⟩,⟨Z1750,(R (R Z5962 u68 68) u82 82),Z1750,Z1750⟩,⟨(R u49 Z2597 49),(R Z6859 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3603,(R Z7672 u104 104),Z3603,Z3603⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5028 u38 38) u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1900,(R Z6188 u82 82),Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R Z7044 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3828,(R Z7841 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z159,Z4476,Z159,Z159⟩,⟨Z1277,Z5580,Z1277,Z1277⟩,⟨Z2151,(R Z6640 u104 104),Z2151,Z2151⟩,⟨(R u127 Z3162 127),(R Z7248 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4802,Z406,Z406⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5754 u38 38) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6770 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z7427 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R Z4954 u76 76),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1798,(R (R Z6004 u68 68) u104 104),Z1798,Z1798⟩,⟨(R u49 Z2706 49),(R Z6876 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,Z7740,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z978 20),(R Z5424 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1969,(R (R Z6224 u82 82) u116 116),Z1969,Z1969⟩,⟨Z2912,Z7101,Z2912,Z2912⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4040,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,(R Z5493 u106 106),Z1075,Z1075⟩,⟨(R Z2027 u104 104),(R Z6340 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u60 60),Z7158,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4536,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1303,(R Z5633 u106 106),Z1303,Z1303⟩,⟨Z2237,(R Z6708 u116 116),Z2237,Z2237⟩,⟨(R Z3226 u94 94),(R (R Z7273 u82 82) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z483,(R Z4829 u38 38),Z483,Z483⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5796 u38 38) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6814 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R (R Z7615 u104 104) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4984 u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1827,Z6084,Z1827,Z1827⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6915 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3722,Z7768,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4102 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R Z5535 u106 106),Z1167,Z1167⟩,⟨Z2090,(R Z6482 u116 116),Z2090,Z2090⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7183 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R Z4610 u38 38),(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨Z1363,(R Z5677 u38 38),Z1363,Z1363⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6735 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4858,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6842 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3540,Z7655,Z3540,Z3540⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5011 u76 76),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6156,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u86 Z2799 86),(R (R Z7019 u104 104) u116 116),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3767,(R Z7826 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4386 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1247,(R Z5556 u38 38),Z1247,Z1247⟩,⟨Z2139,Z6594,Z2139,Z2139⟩,⟨(R u124 Z3120 124),(R Z7222 u82 82),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4738 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1396 20),Z5729,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2347,(R (R Z6756 u68 68) u82 82),Z2347,Z2347⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7359 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4880,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1759 u106 106),(R Z5970 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z6864 u68 68) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z7677,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z926 20),(R Z5035 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1919,(R Z6200 u82 82),Z1919,Z1919⟩,⟨(R u127 Z2852 127),(R Z7048 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3832,(R Z7847 u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4494,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,Z5598,Z1286,Z1286⟩,⟨Z2155,Z6656,Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R Z7252 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4808,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,(R Z5761 u106 106),Z1491,Z1491⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6775 u68 68),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3372,Z7448,Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4959 u76 76) u106 106),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1809,(R Z6016 u68 68),Z1809,Z1809⟩,⟨(R u113 Z2731 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3656,(R Z7749 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z985 20),Z5442,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1973 u104 104),(R Z6232 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7111 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4063 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5511,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u48 Z2038 48),Z6420,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u124 Z2995 124),(R Z7164 u116 116),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u78 Z275 78),Z4552,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u30 Z1307 30),Z5644,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2242,(R Z6715 u68 68),Z2242,Z2242⟩,⟨(R u63 Z3232 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4838,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5804 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6820 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z7623,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z752 79),(R Z4992 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1831,Z6100,Z1831,Z1831⟩,⟨Z2787,Z6931,Z2787,Z2787⟩,⟨Z3738,(R Z7795 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5541,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2104,Z6540,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7187 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4646,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R Z5708 u38 38),Z1370,Z1370⟩,⟨(R Z2316 u47 47),(R Z6742 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3257 127),Z7306,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z580,Z4863,Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5851 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6846 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3560,Z7662,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6168,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2811 63),(R Z7028 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3810,(R (R Z7830 u104 104) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4428,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,Z5563,Z1260,Z1260⟩,⟨Z2143,Z6612,Z2143,Z2143⟩,⟨Z3124,(R Z7226 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z366,(R (R Z4742 u38 38) u76 76),Z366,Z366⟩,⟨(R u20 Z1405 20),(R Z5735 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2354,(R (R Z6760 u68 68) u82 82),Z2354,Z2354⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7385 u116 116),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4886 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),(R Z5984 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2645 u116 116),(R (R Z6868 u68 68) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3620,Z7681,Z3620,Z3620⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5041 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R (R Z6208 u82 82) u104 104),Z1955,Z1955⟩,⟨Z2871,(R Z7052 u82 82),Z2871,Z2871⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4517 u38 38),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,Z5607,Z1290,Z1290⟩,⟨Z2189,Z6668,Z2189,Z2189⟩,⟨(R u30 Z3195 30),(R Z7256 u82 82),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u65 Z441 65),Z4814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u94 94),Z5767,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6781 u68 68),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3380,(R Z7469 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z728 15),(R Z4966 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1814,(R Z6024 u68 68),Z1814,Z1814⟩,⟨(R u113 Z2739 113),Z6891,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,Z7754,Z3668,Z3668⟩⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R Z5455 u38 38),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1977,Z6264,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z7131,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1045 u22 22),Z5470,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2002 u47 47),(R Z6282 u116 116),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2958 113),(R Z7142 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4524,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1296,(R (R Z5618 u38 38) u106 106),Z1296,Z1296⟩,⟨(R Z2214 u47 47),Z6684,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3209,(R (R Z7265 u82 82) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),(R Z4819 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1507 30),Z5774,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2518 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R Z7487 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4972 u76 76) u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1820,(R Z6036 u82 82),Z1820,Z1820⟩,⟨Z2755,(R Z6905 u82 82),Z2755,Z2755⟩,⟨Z3703,(R Z7760 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4080 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),Z5522,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2049,(R Z6440 u116 116),Z2049,Z2049⟩,⟨Z3018,(R Z7173 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z284 78),Z4568,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1330,Z5660,Z1330,Z1330⟩,⟨(R u48 Z2249 48),(R Z6726 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3241 63),(R Z7282 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4849,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1631 u24 24),(R Z5820 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),(R Z6825 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3508,(R Z7645 u104 104),Z3508,Z3508⟩⟩,⟨⟨Z758,(R Z5002 u76 76),Z758,Z758⟩,⟨Z1836,Z6120,Z1836,Z1836⟩,⟨(R u86 Z2792 86),(R Z6979 u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3759,(R Z7818 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4332,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5546,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6558 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3107 124),(R Z7197 u82 82),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4684,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,Z5716,Z1382,Z1382⟩,⟨Z2329,(R Z6747 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3263 127),(R Z7336 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z588,(R Z4870 u38 38),Z588,Z588⟩,⟨(R Z1735 u38 38),(R Z5956 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2575 113),(R Z6855 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3579,(R Z7669 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5023 u38 38) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),(R Z6182 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7040 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3823,(R Z7837 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4466,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1268,(R Z5571 u106 106),Z1268,Z1268⟩,⟨Z2148,Z6628,Z2148,Z2148⟩,⟨(R u127 Z3152 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4748 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u124 Z1424 124),Z5746,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u78 Z2394 78),(R Z6766 u68 68),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3320,(R Z7395 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z710 78),Z4902,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1791,(R Z5998 u68 68),Z1791,Z1791⟩,⟨(R Z2668 u60 60),(R Z6873 u68 68),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3639,(R Z7734 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z972 20),(R Z5055 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1960,(R Z6218 u82 82),Z1960,Z1960⟩,⟨(R u88 Z2889 88),(R Z7079 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4008,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1052 86),(R Z5488 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2022,Z6312,Z2022,Z2022⟩,⟨(R Z2986 u60 60),(R Z7154 u104 104),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z247,Z4533,Z247,Z247⟩,⟨(R u30 Z1300 30),(R Z5625 u106 106),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2224,(R Z6702 u116 116),Z2224,Z2224⟩,⟨Z3220,(R Z7270 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z474,Z4825,Z474,Z474⟩,⟨(R u30 (R (R Z1524 u14 14) u22 22) 30),Z5787,(R u30 (R (R Z1524 u14 14) u22 22) 30),(R u30 (R (R Z1524 u14 14) u22 22) 30)⟩,⟨(R u113 Z2526 113),(R Z6810 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,Z7592,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z745 79),(R Z4980 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1824,Z6072,Z1824,Z1824⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6911 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3710,Z7765,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4096 u76 76) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),Z5532,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2086,(R Z6468 u104 104),Z2086,Z2086⟩,⟨(R u63 Z3037 63),(R Z7180 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z289 86),Z4587,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5669,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2257,(R (R Z6731 u68 68) u82 82),Z2257,Z2257⟩,⟨(R u127 Z3250 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4853,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,Z5831,Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z6839 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,(R Z7649 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z766 15),(R Z5006 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1843,(R Z6144 u104 104),Z1843,Z1843⟩,⟨Z2796,Z7000,Z2796,Z2796⟩,⟨Z3763,(R Z7823 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4370,Z88,Z88⟩,⟨Z1236,(R (R Z5552 u38 38) u106 106),Z1236,Z1236⟩,⟨Z2135,Z6584,Z2135,Z2135⟩,⟨(R u124 Z3116 124),(R Z7217 u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4726,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,(R Z5722 u38 38),Z1392,Z1392⟩,⟨Z2343,(R (R Z6752 u68 68) u82 82),Z2343,Z2343⟩,⟨(R u63 Z3268 63),Z7356,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4876 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1751,(R (R Z5964 u68 68) u82 82),Z1751,Z1751⟩,⟨(R u49 Z2598 49),(R (R Z6860 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3604,Z7673,Z3604,Z3604⟩⟩,⟨⟨Z917,(R (R Z5029 u76 76) u106 106),Z917,Z917⟩,⟨Z1901,(R Z6194 u82 82),Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R Z7045 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3829,Z7844,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4478 u38 38),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1282,Z5585,Z1282,Z1282⟩,⟨Z2152,(R (R Z6642 u104 104) u116 116),Z2152,Z2152⟩,⟨(R u127 Z3163 127),(R Z7249 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4803,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z5755 u38 38),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6772 u68 68) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7429,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z719 78),(R Z4956 u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1799,(R Z6008 u68 68),Z1799,Z1799⟩,⟨(R u49 Z2707 49),(R Z6877 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,(R Z7741 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z979 20),Z5428,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1970,(R Z6226 u82 82),Z1970,Z1970⟩,⟨(R u49 Z2920 49),Z7102,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5507,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2028 u104 104),Z6404,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2990,Z7159,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),Z4542,(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨Z1304,(R Z5635 u106 106),Z1304,Z1304⟩,⟨Z2238,Z6712,Z2238,Z2238⟩,⟨(R Z3227 u94 94),(R (R Z7274 u82 82) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4831 u106 106),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5797 u38 38) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7617 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),(R Z4988 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,Z6088,Z1828,Z1828⟩,⟨Z2781,(R Z6916 u82 82),Z2781,Z2781⟩,⟨Z3733,(R Z7777 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4112 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1168,Z5536,Z1168,Z1168⟩,⟨Z2095,(R Z6484 u116 116),Z2095,Z2095⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7184 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z300,(R Z4618 u38 38),Z300,Z300⟩,⟨Z1364,(R Z5679 u38 38),Z1364,Z1364⟩,⟨Z2295,(R Z6736 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7292 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4859 u38 38),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5842 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6843 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,(R Z7657 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R (R Z5012 u38 38) u76 76),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6158 u116 116),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2800,(R Z7024 u116 116),Z2800,Z2800⟩,⟨Z3769,(R (R Z7827 u104 104) u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4410,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1251,(R Z5558 u38 38),Z1251,Z1251⟩,⟨Z2140,Z6600,Z2140,Z2140⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7223 u82 82),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4739 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1399 20),Z5731,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2348,(R (R (R Z6757 u68 68) u82 82) u104 104),Z2348,Z2348⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7361,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4882,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1760 u106 106),(R Z5972 u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2634 113),(R (R Z6865 u68 68) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,Z7678,Z3617,Z3617⟩⟩,⟨⟨Z960,(R (R Z5036 u76 76) u106 106),Z960,Z960⟩,⟨Z1920,(R Z6202 u82 82),Z1920,Z1920⟩,⟨Z2855,(R Z7049 u82 82),Z2855,Z2855⟩,⟨Z3842,(R Z7850 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4502,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R Z5599 u38 38),Z1287,Z1287⟩,⟨Z2156,Z6660,Z2156,Z2156⟩,⟨Z3175,(R Z7253 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),Z4810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,Z5762,Z1492,Z1492⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R Z6776 u68 68) u116 116),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3375,(R Z7450 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R Z4960 u76 76),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1811,(R (R Z6018 u68 68) u116 116),Z1811,Z1811⟩,⟨(R u113 Z2732 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,(R Z7750 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z986 20),(R Z5447 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1974 u104 104),Z6244,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7115 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4066 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5512 u38 38),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u48 Z2039 48),Z6428,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u124 Z3002 124),Z7166,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4553 u38 38),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1308,Z5651,Z1308,Z1308⟩,⟨(R u48 Z2243 48),(R Z6719 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3233 63),(R Z7278 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4839,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5810 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6821 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z7626,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4993 u38 38) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1832,(R Z6102 u82 82),Z1832,Z1832⟩,⟨(R u86 Z2788 86),Z6972,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3739,(R Z7797 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5542 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2107,(R Z6544 u104 104),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z7190 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4649 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,Z5709,Z1371,Z1371⟩,⟨(R Z2318 u47 47),(R Z6743 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3258 127),Z7322,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z581,Z4865,Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5861,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6847 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,Z7663,Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5018 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6170 u82 82),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2814 63),(R Z7031 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3813,(R (R Z7831 u104 104) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,Z5565,Z1262,Z1262⟩,⟨Z2144,Z6616,Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R Z7228 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4743 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1406,(R Z5737 u106 106),Z1406,Z1406⟩,⟨(R u48 Z2360 48),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7387,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4888 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1765,(R Z5990 u68 68),Z1765,Z1765⟩,⟨(R u20 Z2654 20),(R Z6869 u68 68),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3632,(R Z7682 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z965 u84 84),(R Z5044 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1956,(R Z6210 u82 82),Z1956,Z1956⟩,⟨(R Z2882 u24 24),Z7058,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4518 u38 38),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,(R Z5610 u106 106),Z1292,Z1292⟩,⟨Z2191,Z6672,Z2191,Z2191⟩,⟨(R u30 Z3196 30),(R (R Z7258 u82 82) u104 104),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u65 Z446 65),Z4815,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u94 94),(R Z5768 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2509 49),(R Z6783 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R (R Z7471 u104 104) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z731 15),(R Z4967 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,(R Z6026 u68 68),Z1815,Z1815⟩,⟨(R u113 Z2743 113),Z6895,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,Z7755,Z3680,Z3680⟩⟩,⟨⟨Z1023,(R Z5457 u106 106),Z1023,Z1023⟩,⟨Z1978,(R Z6268 u104 104),Z1978,Z1978⟩,⟨(R u113 Z2952 113),Z7132,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29486 ok29486)
