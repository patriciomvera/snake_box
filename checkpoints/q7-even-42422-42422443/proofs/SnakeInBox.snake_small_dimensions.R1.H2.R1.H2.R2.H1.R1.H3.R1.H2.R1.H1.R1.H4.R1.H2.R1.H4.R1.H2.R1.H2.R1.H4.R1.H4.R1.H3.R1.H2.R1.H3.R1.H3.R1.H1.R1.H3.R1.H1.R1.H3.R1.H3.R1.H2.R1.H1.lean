import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s25168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 1515687) (lf 8855401037858544992332) (lf 1515687) (lf 1515687)) (node (lf 51132458639373) (lf 111057654505546) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 6936741474914936373286) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 1135012670153392192) (lf 13624270987) (lf 13624270987)) (node (lf 16443220117) (lf 122609640030216) (lf 16443220117) (lf 16443220117)) (node (lf 64327672078421) (lf 846777889042399240) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315055288) (lf 990895278289092668) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46731190542357) (lf 105558753935384) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559227) (lf 1098959680724262932) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029609626) (lf 6936804511016068513804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034801)) (node (node (lf 121508719763613) (lf 105565330604086) (lf 121508719763613) (lf 121508719763613)) (node (lf 1646665) (lf 122607492431922) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 909808495569223700) (lf 7449944167) (lf 7449944167)) (lf 3326265))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 499755) (lf 1117010363385823316) (lf 499755) (lf 499755)) (node (lf 1071978770998051014) (lf 122610311299164) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389332) (lf 9002956955159259398182) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 702640716170477700) (lf 14362894422) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010591510958326464662) (lf 1004393985764278284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 6979878920) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084829) (lf 120953259130948) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12282159251) (lf 1117010363385823256) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 6375899172) (lf 1581247) (lf 1581247)) (node (lf 139103053766861) (lf 1098955282677530636) (lf 139103053766861) (lf 139103053766861)) (lf 3318163)) (node (node (lf 778267) (lf 8043645209526441345082) (lf 778267) (lf 778267)) (node (lf 5973286921) (lf 105015709335608) (lf 5973286921) (lf 5973286921)) (node (lf 13282160193960349040712) (lf 1098969576328445988) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227973))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 138554572243056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513252360850833424) (lf 76972793364488) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16712130775) (lf 7969840210036866383914) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 100065222246416) (lf 13892706443) (lf 13892706443)) (node (lf 1581241) (lf 972854491702034444) (lf 1581241) (lf 1581241)) (node (lf 48934106505241) (lf 7748299120674179547148) (lf 48934106505241) (lf 48934106505241)) (lf 1153060609606975708)) (node (node (lf 6107144219) (lf 7379562406379015110684) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 12818645028) (lf 565315) (lf 565315)) (node (lf 942181) (lf 945837291111481364) (lf 942181) (lf 942181)) (lf 3522841)) (node (node (lf 1564815) (lf 112163071557696) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 111057050353732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1126030764498567338) (lf 891813885987192868) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 10940022812) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550856883) (lf 12818087944) (lf 12550856883) (lf 12550856883)) (node (lf 1089990970954113218) (lf 118753161674760) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950943288) (lf 7453331383668640809016) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1812111379) (lf 138548129792016) (lf 1812111379) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 81370236354580) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626206978123) (lf 6936723446222775697420) (lf 67626206978123) (lf 67626206978123)) (lf 2105567)) (node (node (lf 51129505521677) (lf 105564793733166) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768226848834) (lf 1099000915765919782) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 9002776801278559600660) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 352291) (lf 963880277192114248) (lf 352291) (lf 352291)) (node (lf 5167996997) (lf 1004418178912763974) (lf 5167996997) (lf 5167996997)) (node (lf 16175194343) (lf 120952453627940) (lf 16175194343) (lf 16175194343)) (lf 3440987)))) (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 3154468875) (lf 136353133035596) (lf 3154468875) (lf 3154468875)) (node (lf 14765629642) (lf 1004421478253002834) (lf 14765629642) (lf 14765629642)) (node (lf 16846332147) (lf 7969822193439333613606) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 13691543628) (lf 1155085) (lf 1155085)) (node (lf 134153036513428) (lf 122610311200776) (lf 134153036513428) (lf 134153036513428)) (node (lf 64327403610133) (lf 990893079265738760) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255266875) (lf 972880880585080892) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981046450943836164) (lf 918844280247222296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 122606686879780) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 8117396131735627300876) (lf 68725718605909) (lf 68725718605909)) (lf 17249050865)) (node (node (lf 121508719730829) (lf 112162400469046) (lf 121508719730829) (lf 121508719730829)) (node (lf 5973286983) (lf 972875382422962226) (lf 5973286983) (lf 5973286983)) (node (lf 7449927719) (lf 9002956945263654748180) (lf 7449927719) (lf 7449927719)) (lf 3473723))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 303117) (lf 16643981396) (lf 303117) (lf 303117)) (node (lf 8781650092016033906830) (lf 134153237332072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 7748434245155675324458) (lf 16712114419) (lf 16712114419))) (node (node (lf 918820095354028164) (lf 1135026963804553306) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 860288693293219852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1098987168514752520) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067549) (lf 1098987168515031110) (lf 8658067549) (lf 8658067549))) (node (node (lf 14429905047) (lf 16643981336) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 122608834625572) (lf 1581121) (lf 1581121)) (node (lf 138553297944780) (lf 909804097522712588) (lf 138553297944780) (lf 138553297944780)) (lf 3211529)) (node (node (lf 86441664369572614215221262) (lf 9150485882748046737466) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14497161414) (lf 105015977476156) (lf 14497161414) (lf 14497161414)) (node (lf 1925227) (lf 891806189405683748) (lf 1925227) (lf 1925227)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 1116982327450206224) (lf 4764803079) (lf 4764803079)) (node (lf 1433745) (lf 12818571300) (lf 1433745) (lf 1433745)) (node (lf 1513271052548505616) (lf 81368424022024) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16577781975) (lf 972870983906525226) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 9150449830861283524624) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 122604942589964) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 765688905285795852) (lf 66526426865689) (lf 66526426865689)) (lf 1139548161054572732)) (node (node (lf 10537361555) (lf 109961632350236) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 134148203995172) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1098959680723779604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473693)) (node (node (lf 2214830097) (lf 12885590080) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 118753631862852) (lf 113813212455051) (lf 113813212455051)) (node (lf 1024113) (lf 1098979471933243428) (lf 1024113) (lf 1024113)) (lf 3342673))) (node (node (node (lf 9740205143287027277828) (lf 864791194952532022) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816619585683) (lf 122607492284424) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 91264028819464) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 945857082321043512) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570453523) (lf 1116978477548142616) (lf 5570453523) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 909808494965243924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 6789167508031340363788) (lf 121510733439179) (lf 121510733439179)) (lf 2056415)) (node (node (lf 85837127663781805736280076) (lf 131953073193006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 93464864260138) (lf 118211393167559) (lf 118211393167559)) (node (lf 860261) (lf 828743699860488212) (lf 860261) (lf 860261)) (lf 3309863)) (node (node (lf 1466531) (lf 117661166649416) (lf 1466531) (lf 1466531)) (node (lf 5167996997) (lf 1004423676470984774) (lf 5167996997) (lf 5167996997)) (node (lf 16040943791) (lf 108858631045156) (lf 16040943791) (lf 16040943791)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 13825114190) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14765629580) (lf 115455701016658) (lf 14765629580) (lf 14765629580)) (node (lf 16577880243) (lf 7969840207837843128358) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000833945388945089052676) (lf 13826023502) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 134153237331976) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 891816085010481160) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 111057654333508) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 1117002666804314136) (lf 85771907383428) (lf 85771907383428)) (node (lf 139101174472861) (lf 105015306240036) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605853) (lf 7969840193544191967244) (lf 68725718605853) (lf 68725718605853)) (lf 17248952513)) (node (node (lf 8117414157133615939724) (lf 1116992771199762486) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259986953) (lf 122607492726834) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1098959680724336660) (lf 16040911015) (lf 16040911015)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 131955757547606) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583948873) (lf 76968229961736) (lf 7583948873) (lf 7583948873)) (node (lf 16712114405) (lf 7305739408983605051434) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 16912769148) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 76972189843468) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061571222) (lf 120953259130888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329235005) (lf 1098993765584797778) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48929945329673) (lf 7084369465202851627036) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 115461539381284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1826911) (lf 972854492306014220) (lf 1826911) (lf 1826911)) (lf 3457297)) (node (node (lf 1564833) (lf 12482936890) (lf 1564833) (lf 1564833)) (node (lf 1769673) (lf 990895278490615868) (lf 1769673) (lf 1769673)) (node (lf 7449960523) (lf 93465468026916) (lf 7449960523) (lf 7449960523)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 119857706909720) (lf 11208351879) (lf 11208351879)) (node (lf 1974417) (lf 122610042732607) (lf 1974417) (lf 1974417)) (node (lf 50033618214931) (lf 91262015537160) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 909820590197129258) (lf 2039929) (lf 2039929))) (node (node (lf 18143082815497) (lf 9664364560) (lf 18143082815497) (lf 18143082815497)) (node (lf 94905178124558541550600218) (lf 81370236092436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354006221000) (lf 76970377641996) (lf 136354006221000) (lf 136354006221000)) (lf 1056863)) (node (node (lf 12550627475) (lf 117658213859356) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943860034904130) (lf 1004403883113906214) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 747678908983590932) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 4362346513) (lf 136352327729216) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 12818645060) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594113032268) (lf 972880879511109668) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3277139))) (node (node (node (lf 5033287691) (lf 900822184887869498) (lf 5033287691) (lf 5033287691)) (node (lf 12416606357) (lf 6375899144) (lf 12416606357) (lf 12416606357)) (node (lf 48933972369429) (lf 93463052107784) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956283609) (lf 7969885253729721565240) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161191059) (lf 918834384642424856) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311931) (lf 1004418175557320724) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733373595) (lf 7969759128750899150860) (lf 121510733373595) (lf 121510733373595)) (lf 2023615)) (node (node (lf 103914386186381) (lf 7527109351664846848054) (lf 103914386186381) (lf 103914386186381)) (node (lf 118210990497927) (lf 972870984376451114) (lf 118210990497927) (lf 118210990497927)) (node (lf 958565) (lf 7453331363877431509012) (lf 958565) (lf 958565)) (lf 3457327)) (node (node (lf 10847144907794593103878) (lf 131954818023496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996941) (lf 1099000917913403462) (lf 5167996941) (lf 5167996941)) (node (lf 8855513644349823500462) (lf 990907372917112868) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 4093992997) (lf 131955220676686) (lf 4093992997) (lf 4093992997)) (node (lf 100949364644899552838074382) (lf 118754235899992) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 972868784883269670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720901) (lf 1335380) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617327796375) (lf 105012755988492) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 111055641018376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 1098993765584617540) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 688152) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 105015977410596) (lf 532543) (lf 532543)) (node (lf 68725718491165) (lf 945832893065232396) (lf 68725718491165) (lf 68725718491165)) (lf 3219847)) (node (node (lf 270351) (lf 136351656640566) (lf 270351) (lf 270351)) (node (lf 57730333745221) (lf 945860937456959544) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 91264028819492) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 131956025983066) (lf 11745452175) (lf 11745452175)) (node (lf 5167980561) (lf 846753699786227720) (lf 5167980561) (lf 5167980561)) (node (lf 8121147447) (lf 9002839863767970807850) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 981863889643962384) (lf 9731956875) (lf 9731956875)) (node (lf 12953526455) (lf 1004413776973873164) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 6124985642184786214924) (lf 48934106603593) (lf 48934106603593)) (lf 139105067049149)) (node (node (lf 84628054252200188107210772) (lf 7379535384781250838556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559201) (lf 120959097602084) (lf 12953559201) (lf 12953559201)) (node (lf 1827035) (lf 765693303332306964) (lf 1827035) (lf 1827035)) (lf 3326229)) (node (node (lf 1564827) (lf 136351925076026) (lf 1564827) (lf 1564827)) (node (lf 58829174300683) (lf 1099000917242314812) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 97863514603556) (lf 16040943787) (lf 16040943787)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 11289668611578869858322) (lf 76972189384712) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102158438020455122562727954) (lf 4563697672) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077753) (lf 909824988243640370) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715085) (lf 8855419019271705673744) (lf 10805715085) (lf 10805715085)) (node (lf 103916399583387) (lf 765693306889125908) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354006221000) (lf 990868890009763852) (lf 136354006221000) (lf 136354006221000)) (lf 115457138689183988937637950)) (node (node (lf 14698373275) (lf 138548935098396) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943859833552900) (lf 1004413778718703654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 765693305077186580) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 105563922071696) (lf 112163608428616) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634004080183119200394) (lf 134155384815684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 108856349327396) (lf 7584210991) (lf 7584210991)) (lf 3490135))) (node (node (node (lf 10403029131) (lf 105564055699520) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 122608834625544) (lf 16443138197) (lf 16443138197)) (node (lf 64327135158341) (lf 828760191729549320) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284696) (lf 8117513249515194957880) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161240211) (lf 981886979388424216) (lf 14161240211) (lf 14161240211)) (node (lf 4362575901) (lf 105013293416468) (lf 4362575901) (lf 4362575901)) (node (lf 138003407790235) (lf 6936777489418304241676) (lf 138003407790235) (lf 138003407790235)) (lf 2105473)) (node (node (lf 103914654638229) (lf 9150422830154240180278) (lf 103914654638229) (lf 103914654638229)) (node (lf 7896134315035445444742) (lf 105014769811498) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564517) (lf 972858889278619668) (lf 7852564517) (lf 7852564517)) (lf 3326259)) (node (node (lf 15503581351) (lf 13690896460) (lf 15503581351) (lf 15503581351)) (node (lf 761933) (lf 1004421477716131914) (lf 761933) (lf 761933)) (node (lf 8657969257) (lf 118754235842596) (lf 8657969257) (lf 8657969257)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 1507494) (lf 119860458373196) (lf 1507494) (lf 1507494)) (node (lf 5167947789) (lf 122609103339594) (lf 5167947789) (lf 5167947789)) (node (lf 8255332403) (lf 765703203097755686) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 13423108168) (lf 11476885643) (lf 11476885643)) (node (lf 103366442500244) (lf 118753631862792) (lf 103366442500244) (lf 103366442500244)) (node (lf 51133264076821) (lf 101159633616904) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410180837560) (lf 103361072889916) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182728842672787832836) (lf 981890277923356696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115557187741) (lf 1099000914557960212) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956382669815962) (lf 828739301813977100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034753)) (node (node (lf 103914386137229) (lf 9150449851752004452406) (lf 103914386137229) (lf 103914386137229)) (node (lf 4899528773) (lf 1004411580500721714) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 7969939277134040809492) (lf 7986815079) (lf 7986815079)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 352269) (lf 14630469716) (lf 352269) (lf 352269)) (node (lf 999912930287337614) (lf 1098999268176199772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724918087124272316500) (lf 990883184466690086) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7526974222789667537028) (lf 14631067738) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 1004396184787566604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 134148203773960) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615677) (lf 1098999263142838340) (lf 8389615677) (lf 8389615677))) (node (node (lf 14429642899) (lf 14630469656) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 14965833764) (lf 1564859) (lf 1564859)) (node (lf 121510733389981) (lf 7969885229540465754124) (lf 121510733389981) (lf 121510733389981)) (lf 3326211)) (node (node (lf 188431) (lf 105565599039546) (lf 188431) (lf 188431)) (node (lf 7047028745) (lf 122607895380024) (lf 7047028745) (lf 7047028745)) (node (lf 13282196222757368004680) (lf 828755793682972708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 9663963152) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 9298276037806919712880) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716463577138528272) (lf 81366276538376) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712130743) (lf 8117414162626811232298) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 102264245534736) (lf 11745222791) (lf 11745222791)) (node (lf 16711688377) (lf 1004421473555382284) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882073) (lf 666609717644263436) (lf 66526426882073) (lf 66526426882073)) (lf 1153060609606975676)) (node (node (lf 6107127827) (lf 7600923335263932383260) (lf 6107127827) (lf 6107127827)) (node (lf 581699) (lf 6980100132) (lf 581699) (lf 581699)) (node (lf 876647) (lf 972858889278357524) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 1826959) (lf 9150503900445091135552) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 122609103093828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584178253) (lf 972878680487821348) (lf 7584178253) (lf 7584178253)) (lf 3244369))) (node (node (node (lf 9740205138888510980100) (lf 1080953531236483100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 14965571592) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 120952453365768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950812216) (lf 7969840217733447778360) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422724115) (lf 819740897712504856) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 122605479165972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398212635) (lf 747674508521160716) (lf 51133398212635) (lf 51133398212635)) (lf 2105535)) (node (node (lf 85835946946058649289785356) (lf 109962840309806) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98530627489893313900199942) (lf 860290894329774122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 7969795161945964691476) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 417827) (lf 13422461000) (lf 417827) (lf 417827)) (node (lf 6241755211) (lf 972886377539240006) (lf 6241755211) (lf 6241755211)) (node (lf 16175194319) (lf 6979878948) (lf 16175194319) (lf 16175194319)) (lf 3490139)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 7181033515) (lf 138552156323916) (lf 7181033515) (lf 7181033515)) (node (lf 120960038027404) (lf 990907379560972370) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662547) (lf 828753597881057318) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946296333) (lf 1080976071694614604) (lf 1946296333) (lf 1946296333)) (node (lf 134153036562580) (lf 12818645000) (lf 134153036562580) (lf 134153036562580)) (node (lf 64327672045637) (lf 101162049536008) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 972886377069330500) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046451145187332) (lf 109956800512024) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 139100906021021) (lf 105014769303588) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398294557) (lf 828739304229896204) (lf 51133398294557) (lf 51133398294557)) (lf 17249050817)) (node (node (lf 6936696433977169445004) (lf 9150503894947532996662) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047028807) (lf 1004421476105519154) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 9002983966861419020308) (lf 7986798631) (lf 7986798631)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 499725) (lf 16912449620) (lf 499725) (lf 499725)) (node (lf 5302231113) (lf 134148204068959) (lf 5302231113) (lf 5302231113)) (node (lf 16980549875) (lf 801734199140040746) (lf 16980549875) (lf 16980549875))) (node (node (lf 918820095555379332) (lf 16107462768) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1515577) (lf 1004403881369075724) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1098989367538040840) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658067517) (lf 9002984000946279481426) (lf 8658067517) (lf 8658067517))) (node (node (lf 963870385950048390) (lf 16912449560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806208975238779568160) (lf 111063492804644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 121510666272924) (lf 945832894541742092) (lf 121510666272924) (lf 121510666272924)) (lf 3293449)) (node (node (lf 1319067) (lf 112162668904506) (lf 1319067) (lf 1319067)) (node (lf 1646790) (lf 103360468910140) (lf 1646790) (lf 1646790)) (node (lf 909419) (lf 945849385739436068) (lf 909419) (lf 909419)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 1116999919636250640) (lf 2617368583) (lf 2617368583)) (node (lf 1974447) (lf 14965833791) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 945837291111350280) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 990885382684442666) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 109960827043856) (lf 1187857) (lf 1187857)) (node (lf 33539064487979) (lf 1098983321835044876) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426767385) (lf 801717702841630732) (lf 66526426767385) (lf 66526426767385)) (lf 1153060609204125884)) (node (node (lf 10537361547) (lf 112160655638556) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 134155384815652) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 6936723450620822208532) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 4362346525) (lf 117660629778496) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 122610042732612) (lf 129207314784459) (lf 129207314784459)) (node (lf 925773) (lf 103358656905252) (lf 925773) (lf 925773)) (lf 3162451))) (node (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 122607894986760) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076883) (lf 91266444738568) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905775554777) (lf 972878680487919672) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 864786790262095896) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1004413777510744084) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 6936741460621285212172) (lf 138003542139091) (lf 138003542139091)) (lf 2056383)) (node (node (lf 86322065875085) (lf 136351119769646) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 122606955561002) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852597349) (lf 8117396136133673811988) (lf 7852597349) (lf 7852597349)) (lf 3391789)) (node (node (lf 1315106069256880132) (lf 9150548940839411433544) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336231399437) (lf 108864469794886) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 972888576092618788) (lf 16040911055) (lf 16040911055)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 8043744299713359953998) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 122609640210514) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 846767996390572070) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 1135020366734786638) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855654) (lf 134148203995144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 972880879511109640) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 972892974139195460) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 13690830872) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 122607492284452) (lf 16980091037) (lf 16980091037)) (node (lf 68725718556749) (lf 846753702739410956) (lf 68725718556749) (lf 68725718556749)) (lf 1157563659344281792)) (node (node (lf 8117414155484147122316) (lf 1135007169977679926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973286981) (lf 1098983324385181746) (lf 5973286981) (lf 5973286981)) (node (lf 16577781959) (lf 765703198936973348) (lf 16577781959) (lf 16577781959)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 136353804124246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302198289) (lf 747674506507681800) (lf 5302198289) (lf 5302198289)) (node (lf 16980549861) (lf 7969822195638356869162) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 1135039058432458864) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023577) (lf 122604942295052) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002144061472918) (lf 1098999263142838280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389369917)) (node (node (lf 48932092846101) (lf 7527091322972686172188) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 122609640030244) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778331) (lf 990868890815528972) (lf 778331) (lf 778331)) (lf 3490065)) (node (node (lf 1826977) (lf 117660227125306) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 105015977771068) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 1098971775351734308) (lf 8255266891) (lf 8255266891)) (lf 3195211))) (node (node (node (lf 13355835527) (lf 1335320) (lf 13355835527) (lf 13355835527)) (node (lf 16174817425) (lf 14966128703) (lf 16174817425) (lf 16174817425)) (node (lf 63228026183699) (lf 93461307228168) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528440393833) (lf 990885383489945642) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1140957193) (lf 8043744265628499492880) (lf 1140957193) (lf 1140957193)) (node (lf 103916399648939) (lf 122605478903828) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564376776) (lf 891789696731217932) (lf 14564376776) (lf 14564376776)) (lf 1007727)) (node (node (lf 14698111123) (lf 119857237147676) (lf 14698111123) (lf 14698111123)) (node (lf 97926090784102505085681668) (lf 91265841004582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 9002758786880050085908) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 10805813393) (lf 138551351017536) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 6980100164) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 990895278289027108) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (node (lf 16443187379) (lf 14965833736) (lf 16443187379) (lf 16443187379)) (node (lf 51132995625029) (lf 891806189405683720) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283577) (lf 891813888269008952) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 100061195714584) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 972858889748545556) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 8117333081340843999244) (lf 138003542139035) (lf 138003542139035)) (lf 1958111)) (node (node (lf 121506572230797) (lf 837769591886659638) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 990896932791222314) (lf 127008023109831) (lf 127008023109831)) (node (lf 827461) (lf 7969840197942238478356) (lf 827461) (lf 827461)) (lf 3506479)) (node (node (lf 10847144912192639614982) (lf 136352864600136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241755205) (lf 945866978798223434) (lf 6241755205) (lf 6241755205)) (node (lf 1974385) (lf 115455700910116) (lf 1974385) (lf 1974385)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 2885984269) (lf 136353267253326) (lf 2885984269) (lf 2885984269)) (node (lf 131405532717255) (lf 122610042863704) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 990883183661187110) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 1597524) (lf 112709673787525) (lf 112709673787525)) (node (lf 135801968418983) (lf 76972189581324) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215052822) (lf 115454224400392) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 990910671452045380) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175955) (lf 136347495596056) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 103360468844580) (lf 516155) (lf 516155)) (node (lf 12839492372788973043788) (lf 972854491232108556) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3260675)) (node (node (lf 778273) (lf 138550679928886) (lf 778273) (lf 778273)) (node (lf 48933166948361) (lf 1004418177973239864) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 891803990382395428) (lf 66527500755017) (lf 66527500755017)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 1335363) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (node (lf 7583932433) (lf 76970377445384) (lf 7583932433) (lf 7583932433)) (node (lf 7986667575) (lf 846770192997908522) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 9663873040) (lf 9731956871) (lf 9731956871)) (node (lf 1515703) (lf 945860934504169484) (lf 1515703) (lf 1515703)) (node (lf 66526426882133) (lf 6272559594774731063308) (lf 66526426882133) (lf 66526426882133)) (lf 141304224719069)) (node (node (lf 84628054252200188107210760) (lf 102265050841116) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17248559293) (lf 120952655151140) (lf 17248559293) (lf 17248559293)) (node (lf 1827031) (lf 828743699055018004) (lf 1827031) (lf 1827031)) (lf 3408153)) (node (node (lf 1826971) (lf 138550948364346) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 108864469516356) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 1098976173398310948) (lf 16846250187) (lf 16846250187)) (lf 3342667))) (node (node (node (lf 891803995751956615) (lf 927831143905607708) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11289920815357227327522) (lf 122604941836296) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438020456222074355730) (lf 108856349065224) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528305946681) (lf 1098976173398753330) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 87970662170764) (lf 9150566924451595370512) (lf 87970662170764) (lf 87970662170764)) (node (lf 138001394393259) (lf 1004400583371014164) (lf 138001394393259) (lf 138001394393259)) (node (lf 16644776136) (lf 76972793561100) (lf 16644776136) (lf 16644776136)) (lf 2105595)) (node (node (lf 8043618171440365453450) (lf 9150666010240467468316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 1004418176765280294) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 7969759133148945661972) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 1335331) (lf 8855355999663247949896) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 909835989198389318) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 111055641018404) (lf 7449731119) (lf 7449731119)) (lf 3178841))) (node (node (node (lf 11476770955) (lf 981890282822516800) (lf 11476770955) (lf 11476770955)) (node (lf 12685090965) (lf 122609103093768) (lf 12685090965) (lf 12685090965)) (node (lf 46734814781461) (lf 97861098684424) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 972878681561825336) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161436819) (lf 12482723864) (lf 14161436819) (lf 14161436819)) (node (lf 8389140541) (lf 81370840555540) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956933029675210) (lf 7748434228663000907788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067577)) (node (node (lf 121506840682645) (lf 9297996782744185028662) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 122606955855914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 990873288056537108) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 12282290311) (lf 1080976068271833164) (lf 12282290311) (lf 12282290311)) (node (lf 6241755149) (lf 990902975072010314) (lf 6241755149) (lf 6241755149)) (node (lf 17181843694) (lf 1098997064119549988) (lf 17181843694) (lf 17181843694)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 8855419052257054507084) (lf 1400875) (lf 1400875)) (node (lf 6241755149) (lf 1099000918181838922) (lf 6241755149) (lf 6241755149)) (node (lf 7718199347) (lf 801731997700866086) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 13423370312) (lf 13624369291) (lf 13624369291)) (node (lf 134153036562610) (lf 122610042732552) (lf 134153036562610) (lf 134153036562610)) (node (lf 64327403610181) (lf 891813885987192840) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615707) (lf 891816087292264508) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046451145187346) (lf 12885426200) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 139101174472891) (lf 91263693275172) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810525) (lf 7453313345080875483148) (lf 1810525) (lf 1810525)) (lf 8657969217)) (node (node (lf 121506572181645) (lf 9298023804341949300790) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 1004413779524010034) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 8117513229723985657876) (lf 7047274567) (lf 7047274567)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4093943821) (lf 1117012562409111636) (lf 4093943821) (lf 4093943821)) (node (lf 1071978770998050958) (lf 1098999263142862940) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781798484) (lf 1098969576328986662) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 918813498284261508) (lf 1080983768276009050) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 860285394758287372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 972886377069330440) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067573) (lf 134148204068932) (lf 8658067573) (lf 8658067573))) (node (node (lf 12282159239) (lf 1135026961187029016) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 108864469516324) (lf 1564855) (lf 1564855)) (node (lf 139103053766813) (lf 891789699013197836) (lf 139103053766813) (lf 139103053766813)) (lf 3350935)) (node (node (lf 778263) (lf 9150449853951027707962) (lf 778263) (lf 778263)) (node (lf 57730333745161) (lf 1098983324787834936) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860044872) (lf 846770192460890148) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293509))) (node (node (node (lf 1543577607) (lf 10939924496) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 122605479125012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052682756112) (lf 765693303332175880) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16577880279) (lf 846770195413827626) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 9150422809263519252496) (lf 13892706439) (lf 13892706439)) (node (lf 2039993) (lf 105012756545548) (lf 2039993) (lf 2039993)) (node (lf 66526426865737) (lf 9002677717688710758412) (lf 66526426865737) (lf 66526426865737)) (lf 9445872513900345000124)) (node (node (lf 3959644171) (lf 105563585773596) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 14966128676) (lf 614467) (lf 614467)) (node (lf 942183) (lf 990873288056274964) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 8191210140627507527822) (lf 9298077853035035983936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 115455096930372) (lf 120410416455883) (lf 120410416455883)) (node (lf 1024107) (lf 990893079265738788) (lf 1024107) (lf 1024107)) (lf 3260753))) (node (node (node (lf 9740205143286557491204) (lf 1134996726765027356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 122606686879752) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771729391762) (lf 6979616776) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643491687329514818043960) (lf 846777891995222072) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570207763) (lf 864776894657298456) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 891794096455729172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 7969741114352389636108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439)) (node (node (lf 85837127537679366701088780) (lf 112161863598126) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 846770194809847850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 9002812830075578630164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 1368227) (lf 1117002666804412488) (lf 1368227) (lf 1368227)) (node (lf 630859) (lf 1004421477447696454) (lf 630859) (lf 630859)) (node (lf 16175194287) (lf 134148203773988) (lf 16175194287) (lf 16175194287)) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3178869) (lf 286739) (lf 286739)) (node (lf 129204361715851) (lf 9150666036628746534988) (lf 129204361715851) (lf 129204361715851)) (node (lf 13758972044) (lf 1004423677276291154) (lf 13758972044) (lf 13758972044)) (node (lf 16443662515) (lf 846767993974652966) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167521805) (lf 981897979403911246) (lf 5167521805) (lf 5167521805)) (node (lf 1499191) (lf 6980100104) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1098979471933243400) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 108858631045188) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312403) (lf 963880277192015896) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 93464864047140) (lf 12953559197) (lf 12953559197)) (node (lf 68725718605901) (lf 846753700323491852) (lf 68725718605901) (lf 68725718605901)) (lf 17249018097)) (node (node (lf 8117288054694580748428) (lf 113261912113206) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899528713) (lf 105015306682418) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 990873288862040084) (lf 6912794663) (lf 6912794663)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 1351112876378849292) (lf 119861129461846) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 7583948877) (lf 134155384815720) (lf 7583948877) (lf 7583948877)) (node (lf 139104933028069) (lf 6936804527508742930474) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 860290892316508172) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571270) (lf 1098993765584617480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566557) (lf 990907373722501202) (lf 8389566557) (lf 8389566557))) (node (node (lf 13745439023113) (lf 95667980976156) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601592) (lf 111057050353700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138553297944732) (lf 9002956940865608237068) (lf 138553297944732) (lf 138553297944732)) (lf 3326217)) (node (node (lf 1319063) (lf 9298077849736501100602) (lf 1319063) (lf 1319063)) (node (lf 14497161414) (lf 1004413780195098684) (lf 14497161414) (lf 14497161414)) (node (lf 876619) (lf 972870983906312228) (lf 876619) (lf 876619)) (lf 3227975))) (node (node (node (lf 4764917767) (lf 100066497314840) (lf 4764917767) (lf 4764917767)) (node (lf 1581201) (lf 12818571332) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 81370839941128) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 93465468239914) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 112159850332176) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439015923739) (lf 1098955282677751820) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495457864) (lf 828739301008506892) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1056891)) (node (node (lf 12550643867) (lf 113260167282716) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 860280998456541222) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 747678906567671828) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 2214797329) (lf 119859653066816) (lf 2214797329) (lf 2214797329)) (node (lf 120410282221707) (lf 120952655151172) (lf 120410282221707) (lf 120410282221707)) (node (lf 1024101) (lf 909830483788398628) (lf 1024101) (lf 1024101)) (lf 3195219))) (node (node (node (lf 5033271307) (lf 1135007172595253302) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 105015977410568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369477) (lf 828755793682972680) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554745) (lf 990893079265837112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 11677319192) (lf 10403094675) (lf 10403094675)) (node (lf 4362575931) (lf 945860935041040404) (lf 4362575931) (lf 4362575931)) (node (lf 121510733439131) (lf 765688907030675468) (lf 121510733439131) (lf 121510733439131)) (lf 2023663)) (node (node (lf 103914386186389) (lf 7084387493895012302902) (lf 103914386186389) (lf 103914386186389)) (node (lf 113812943986823) (lf 891817740988891178) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258181) (lf 828743702276407316) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (node (lf 6241755211) (lf 108858631249990) (lf 6241755211) (lf 6241755211)) (node (lf 16040911023) (lf 990902974870536228) (lf 16040911023) (lf 16040911023)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 117661569302606) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302214727) (lf 1098993770618060882) (lf 5302214727) (lf 5302214727)) (node (lf 16846315699) (lf 9002857875967457067046) (lf 16846315699) (lf 16846315699))) (node (node (lf 112709673787531) (lf 119857706909780) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 134155384815624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 103361072824328) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 990907372917112900) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 1117004865827602456) (lf 1677910035) (lf 1677910035)) (node (lf 1135012671898730652) (lf 105015708942372) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51132995575837) (lf 9002857861673805905932) (lf 51132995575837) (lf 51132995575837)) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 119858981978166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047028805) (lf 122607895085112) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 801731996492808228) (lf 16577781927) (lf 16577781927)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 138552827412566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948817) (lf 765688905285599240) (lf 7583948817) (lf 7583948817)) (node (lf 1135043461982863588) (lf 8117396148228301717546) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723143) (lf 1135043456478969976) (lf 5301723143) (lf 5301723143)) (node (lf 1405158271937331224) (lf 1004411577950584844) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9076798001593970114710) (lf 134148204068872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 48932092846089) (lf 100066027552796) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559225) (lf 118760074313764) (lf 12953559225) (lf 12953559225)) (node (lf 778327) (lf 1098955282677825548) (lf 778327) (lf 778327)) (lf 3277077)) (node (node (lf 1269911) (lf 119859250413626) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 122608163815484) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 97861098684452) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 138549404860440) (lf 11208417415) (lf 11208417415)) (node (lf 131954281660560) (lf 12818645087) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222141603906) (lf 101158828146696) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 9002857882564526833714) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10035172900632860393480) (lf 117657408552976) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399648923) (lf 1004393986301149204) (lf 103916399648923) (lf 103916399648923)) (node (lf 16644776150) (lf 945832893064970252) (lf 16644776150) (lf 16644776150)) (lf 1007711)) (node (node (lf 12550627467) (lf 131951865233436) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 122606687125542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 6789167512429386874900) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 12953329821) (lf 9150666030031676768320) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478226456770) (lf 14966128708) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211051) (lf 103361072824356) (lf 7584211051) (lf 7584211051)) (lf 3342675))) (node (node (node (lf 5033517067) (lf 1135009371618508858) (lf 5033517067) (lf 5033517067)) (node (lf 12685041813) (lf 108864469516296) (lf 12685041813) (lf 12685041813)) (node (lf 64327672045651) (lf 972870983906312200) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641107641) (lf 7969903268128231079992) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161207443) (lf 12214255640) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 1004421474092253204) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 765688909446594572) (lf 138003407855819) (lf 138003407855819)) (lf 1958079)) (node (node (lf 121508719730843) (lf 102266795671606) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393151111) (lf 990885382885965866) (lf 118211393151111) (lf 118211393151111)) (node (lf 827429) (lf 846758100785922068) (lf 827429) (lf 827429)) (lf 3162419)) (node (node (lf 12282355879) (lf 138551887888456) (lf 12282355879) (lf 12282355879)) (node (lf 630853) (lf 1004418179181199434) (lf 630853) (lf 630853)) (node (lf 7584211049) (lf 1098993765584617508) (lf 7584211049) (lf 7584211049)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 352293) (lf 138552290541646) (lf 352293) (lf 352293)) (node (lf 113813078204559) (lf 1099000919121363032) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159701) (lf 1098969576328691750) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 112710479126669) (lf 138549404860500) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968418967) (lf 122604942032908) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 118753161936904) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 118754235842628) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 138546787287064) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 122608163455012) (lf 516151) (lf 516151)) (node (lf 12839352759550854397980) (lf 990868890010025996) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3285391)) (node (node (lf 221207) (lf 7379562422871689527354) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 972882535221231672) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 972868784883023908) (lf 66528037642313) (lf 66528037642313)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 138549404860483) (lf 10000375941) (lf 10000375941)) (node (lf 11745419407) (lf 138553095848026) (lf 11745419407) (lf 11745419407)) (node (lf 7583899665) (lf 891789696731021320) (lf 7583899665) (lf 7583899665)) (node (lf 16712130803) (lf 7453331375972059414570) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 85771570872336) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 1004418175020449804) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603545) (lf 6567707499954620760076) (lf 48934106603545) (lf 48934106603545)) (lf 141304224522429)) (node (node (lf 1269787) (lf 8855274910680699322396) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 122610311200804) (lf 12953526433) (lf 12953526433)) (node (lf 1827023) (lf 846758097832935444) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 1237135) (lf 7527172407557188288576) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 108858027065412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 846777889042399268) (lf 16846250155) (lf 16846250155)) (lf 3490127))) (node (node (node (lf 13745036271623) (lf 89620667334684) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920813158002606098) (lf 105013292728328) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 133605361377491) (lf 111055640756232) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621024313) (lf 846777889579302968) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (node (lf 138001394393243) (lf 846758100181942292) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 1098955282677268492) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 1286173) (lf 7084369475098456277038) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 1004421475300212774) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 8117333085738890510356) (lf 1925315) (lf 1925315)) (lf 3227941)) (node (node (lf 303139) (lf 9150503904843137646664) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 1004413780866187334) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 115454224400420) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211609))) (node (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 16443220153) (lf 115461539381256) (lf 16443220153) (lf 16443220153)) (node (lf 64327135158293) (lf 97863514603528) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812229816) (lf 909830483788464188) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7748434236364146507923) (lf 1135009369000722456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 122605479460884) (lf 68723839311901) (lf 68723839311901)) (node (lf 8191345281055680184474) (lf 801717706465624076) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067569)) (node (node (lf 103914654638221) (lf 7527136373262611120182) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466154191170060422) (lf 1098983323848310826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1999077) (lf 81370840334356) (lf 1999077) (lf 1999077)) (lf 3424567)) (node (node (lf 15503646887) (lf 8043744298613848326220) (lf 15503646887) (lf 15503646887)) (node (lf 630797) (lf 1004423676739420234) (lf 630797) (lf 630797)) (node (lf 1990771) (lf 120953259130916) (lf 1990771) (lf 1990771)) (lf 3260777))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (node (lf 3959808043) (lf 131955086458956) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 972892974609006674) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 9002812839971183280166) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 1080973872671359048) (lf 13624500363) (lf 13624500363)) (node (lf 134152768077972) (lf 120952655151112) (lf 134152768077972) (lf 134152768077972)) (node (lf 48933972254741) (lf 972878680487821320) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615675) (lf 8117477222917199183932) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981044251920580612) (lf 1135012667535654936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685107357) (lf 105014500835364) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294605) (lf 7969822179145682452492) (lf 51133398294605) (lf 51133398294605)) (lf 17249050873)) (node (node (lf 121508719730837) (lf 109963377180726) (lf 121508719730837) (lf 121508719730837)) (node (lf 40136939708425) (lf 1004418177570586674) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 945837292588253204) (lf 7047274535) (lf 7047274535)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 499749) (lf 16107044948) (lf 499749) (lf 499749)) (node (lf 1071978770998018190) (lf 1099000919389798492) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028083) (lf 6936777505910978658346) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918820095555379338) (lf 1117012565295038554) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9076653869361651826838) (lf 1004400582834143244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 108858631045128) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558109) (lf 972886378143219782) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14429642887) (lf 16107044888) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 108858027065380) (lf 1564847) (lf 1564847)) (node (lf 139103053652125) (lf 7969903243938975268876) (lf 139103053652125) (lf 139103053652125)) (lf 3178761)) (node (node (lf 778255) (lf 109963645616186) (lf 778255) (lf 778255)) (node (lf 14497161414) (lf 1099000916973879352) (lf 14497161414) (lf 14497161414)) (node (lf 13282196226605860028488) (lf 93463052107812) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (node (lf 1581231) (lf 105013293342740) (lf 1581231) (lf 1581231)) (node (lf 1513271052682723344) (lf 846758097832804360) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577880247) (lf 891806189405896746) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 105562780467216) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 76972794044428) (lf 16711688377) (lf 16711688377)) (node (lf 48933972287513) (lf 747674506507878412) (lf 48933972287513) (lf 48933972287513)) (lf 1153060609606779068)) (node (node (lf 6107389979) (lf 9150449837458353291292) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 134153237332004) (lf 680003) (lf 680003)) (node (lf 876579) (lf 81370840072212) (lf 876579) (lf 876579)) (lf 3440925)) (node (node (lf 2214830105) (lf 113262583201856) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 122609640030276) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389533773) (lf 101162049536036) (lf 8389533773) (lf 8389533773)) (lf 3293521))) (node (node (node (lf 9740205143287027277830) (lf 11678277678) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16308986035) (lf 105014769303560) (lf 16308986035) (lf 16308986035)) (node (lf 1089990970752647314) (lf 134148203511816) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445145505848) (lf 909828284765208632) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422773267) (lf 10469212184) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150619963546) (lf 1004411578487455764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 747674510937079820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056431)) (node (node (lf 85837127663781805736280084) (lf 11677630510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 105014769516586) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 6936804515414115024916) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 1400995) (lf 8043744296414825070664) (lf 1400995) (lf 1400995)) (node (lf 5167996941) (lf 990900776048754758) (lf 5167996941) (lf 5167996941)) (node (lf 16040943823) (lf 972886377069330468) (lf 16040943823) (lf 16040943823)) (lf 3244381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 9298276018015710412876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960038027404) (lf 115461539561554) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880275) (lf 7453331373773036159014) (lf 16577880275) (lf 16577880275))) (node (node (lf 5167620109) (lf 13825761358) (lf 5167620109) (lf 5167620109)) (node (lf 31339772796967) (lf 14966128648) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 103358656905224) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 1098987168514752580) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312389) (lf 13422362648) (lf 10537312389) (lf 10537312389)) (node (lf 16980123837) (lf 122606955348004) (lf 16980123837) (lf 16980123837)) (node (lf 51133398229021) (lf 7453331359479384997900) (lf 51133398229021) (lf 51133398229021)) (lf 17249018049)) (node (node (lf 8117414157133615939732) (lf 12214501430) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745223) (lf 97863514972210) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 9003001981259928535060) (lf 16040911047) (lf 16040911047)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 8855419057754612645974) (lf 1433647) (lf 1433647)) (node (lf 5302231057) (lf 666609712007053320) (lf 5302231057) (lf 5302231057)) (node (lf 16980582645) (lf 828755794488393770) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154255887) (lf 16644595832) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 105012756250636) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 118754235842568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566525) (lf 9003002015344788996178) (lf 8389566525) (lf 8389566525))) (node (node (lf 31337759285257) (lf 6863008536317934354460) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 122609103093796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138553297830044) (lf 8117540246923703418892) (lf 138553297830044) (lf 138553297830044)) (lf 3326221)) (node (node (lf 1319055) (lf 113262180548666) (lf 1319055) (lf 1319055)) (node (lf 14497161414) (lf 1004418178241675324) (lf 14497161414) (lf 14497161414)) (node (lf 876587) (lf 990885382684229668) (lf 876587) (lf 876587)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 105564055535640) (lf 4765048839) (lf 4765048839)) (node (lf 1974465) (lf 122609640030271) (lf 1974465) (lf 1974465)) (node (lf 63228026216531) (lf 1098959680723648520) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 891806191687614506) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973577) (lf 113259361976336) (lf 1140973577) (lf 1140973577)) (node (lf 94905178124558541550665754) (lf 105013292859412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043081) (lf 846753699786424332) (lf 136903762043081) (lf 136903762043081)) (lf 1056887)) (node (node (lf 14698127515) (lf 10469670940) (lf 14698127515) (lf 14698127515)) (node (lf 46734412161093) (lf 1004400584578973734) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 7748380189865518874644) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 4362346521) (lf 131954281152576) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 122610311200836) (lf 129207314800843) (lf 129207314800843)) (node (lf 1024077) (lf 945859281344233508) (lf 1024077) (lf 1024077)) (lf 3227987))) (node (node (node (lf 2885804043) (lf 864793393975787578) (lf 2885804043) (lf 2885804043)) (node (lf 12685090995) (lf 12818350088) (lf 12685090995) (lf 12685090995)) (node (lf 64327403610195) (lf 846770192460890120) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775325369) (lf 101162049634360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 837769590141796376) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026781) (lf 945837291984273428) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139083) (lf 7305676342096147333132) (lf 138003542139083) (lf 138003542139083)) (lf 2023647)) (node (node (lf 121506572230805) (lf 7379535399074901999670) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 972882534281707562) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 846758098370002964) (lf 7047258149) (lf 7047258149)) (lf 3408175)) (node (node (lf 10846928735012479320070) (lf 8855419050058031251528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458688525) (lf 122608834904134) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 111057654333476) (lf 16040714415) (lf 16040714415)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 119860592590926) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 1099000918718709842) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 945847186716393510) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479093899) (lf 688163) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407757334) (lf 860268902083624972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 108856349327368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250203) (lf 115455700910148) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 13825064984) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 122607894986788) (lf 1564735) (lf 1564735)) (node (lf 68725718556701) (lf 909804095509397516) (lf 68725718556701) (lf 68725718556701)) (lf 3187075)) (node (node (lf 270363) (lf 131953610063926) (lf 270363) (lf 270363)) (node (lf 4899512329) (lf 1004411580903374904) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 846767993437601828) (lf 15503777959) (lf 15503777959)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 9298276023513268551766) (lf 11745452199) (lf 11745452199)) (node (lf 7583932489) (lf 828739301008310280) (lf 7583932489) (lf 7583932489)) (node (lf 8121147479) (lf 828755796904312874) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 79170474541072) (lf 5301985295) (lf 5301985295)) (node (lf 1405189058262908952) (lf 909804096918732812) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1777753) (lf 666609713080860684) (lf 1777753) (lf 1777753)) (lf 139105067245789)) (node (node (lf 84628054144109948558278664) (lf 9150404801462079504412) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 141300197728441) (lf 122610042732580) (lf 141300197728441) (lf 141300197728441)) (node (lf 778319) (lf 747678904554389524) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 1269903) (lf 131953878499386) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 1098983325056270396) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 972875381952888868) (lf 16040943819) (lf 16040943819)) (lf 3260747))) (node (node (node (lf 13355901063) (lf 837759151358033948) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 105012755791880) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 103358119837704) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077785) (lf 97863514751026) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956877) (lf 119856431841296) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 860280997248581652) (lf 138001394393267) (lf 138001394393267)) (node (lf 136354006221000) (lf 972854491231846412) (lf 136354006221000) (lf 136354006221000)) (lf 974943)) (node (node (lf 14698111115) (lf 136349911810076) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115941660810297348) (lf 1004411579695415334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 6936741465019331723284) (lf 1892547) (lf 1892547)) (lf 3522847)) (node (node (lf 12953329809) (lf 9298276011418640646208) (lf 12953329809) (lf 12953329809)) (node (lf 8043708269824413548682) (lf 134148203995204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 1098981670956531748) (lf 7584211047) (lf 7584211047)) (lf 3424599))) (node (node (node (lf 9597722763) (lf 927847087293972544) (lf 9597722763) (lf 9597722763)) (node (lf 16443220147) (lf 108858027065352) (lf 16443220147) (lf 16443220147)) (node (lf 51132995624981) (lf 93465468026888) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956054201) (lf 909828286778523704) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 864793387331960856) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 1004423673115541524) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855771) (lf 9002776796880513089548) (lf 138003407855771) (lf 138003407855771)) (lf 9445859000902036996286)) (node (node (lf 88521223348365) (lf 8855274924974350483510) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 1004423674591936554) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 945837291111743508) (lf 7852564549) (lf 7852564549)) (lf 3195187)) (node (node (lf 11745419399) (lf 113263388508236) (lf 11745419399) (lf 11745419399)) (node (lf 5167947789) (lf 972888576562495562) (lf 5167947789) (lf 5167947789)) (node (lf 925801) (lf 990910671452045348) (lf 925801) (lf 925801)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 4093992973) (lf 14362001492) (lf 4093992973) (lf 4093992973)) (node (lf 131405532684431) (lf 120953259155548) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 909818391173873702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479093893) (lf 14362632278) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 860278797688422412) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 120952453627912) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615733) (lf 1098997064119550020) (lf 8389615733) (lf 8389615733))) (node (node (lf 5838921751) (lf 14362001432) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 12818350116) (lf 516143) (lf 516143)) (node (lf 12839492372788972978204) (lf 76972793823244) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3293443)) (node (node (lf 221199) (lf 7527136375461634375738) (lf 221199) (lf 221199)) (node (lf 7047159881) (lf 1004421476508172344) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487820872) (lf 91266444738596) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3195205))) (node (node (node (lf 9933258885) (lf 734172510832263184) (lf 9933258885) (lf 9933258885)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052682756168) (lf 972854491231649800) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16712130791) (lf 7748479281151949111338) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 819734302656217104) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 972882532268441612) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 666609715228344332) (lf 66526426882121) (lf 66526426882121)) (lf 139104664395965)) (node (node (lf 3959660571) (lf 9150422815860589019164) (lf 3959660571) (lf 3959660571)) (node (lf 9445602264933595545760) (lf 6979837988) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 843877) (lf 81368424153108) (lf 843877) (lf 843877)) (lf 3490073)) (node (node (lf 1826967) (lf 109964048269376) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 122608834625604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 101159633616932) (lf 15772246187) (lf 15772246187)) (lf 3178833))) (node (node (node (lf 40133852209157) (lf 981874339434151964) (lf 40133852209157) (lf 40133852209157)) (node (lf 11289920815357025861650) (lf 122605478772744) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120410953375891) (lf 115454224138248) (lf 120410953375891) (lf 120410953375891)) (node (lf 66527500640313) (lf 7305757431078695960632) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1543675923) (lf 136349106503696) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 105013293121556) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398278219) (lf 6272640659568023879692) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 51129237069837) (lf 100067235512366) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834057990151) (lf 1004423674323501094) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925283) (lf 765693307493105684) (lf 1925283) (lf 1925283)) (lf 3260709)) (node (node (lf 319523) (lf 113263120072776) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 945864779774967878) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 118753161936932) (lf 16175194347) (lf 16175194347)) (lf 3277145))) (node (node (node (lf 11476787339) (lf 1080969474624847936) (lf 11476787339) (lf 11476787339)) (node (lf 16443187349) (lf 115455096930312) (lf 16443187349) (lf 16443187349)) (node (lf 51133264076869) (lf 1098976173398310920) (lf 51133264076869) (lf 51133264076869)) (node (lf 1121531563521802424) (lf 972880879511175228) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 918839882200645656) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 1098983322371915796) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 9002812825677532119052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067521)) (node (node (lf 121506840682637) (lf 864791189650931766) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 97862910771250) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1098959680724041748) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 8486322024707295297670) (lf 117661435084876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241755205) (lf 111063493050442) (lf 6241755205) (lf 6241755205)) (node (lf 7852679251) (lf 134148204068900) (lf 7852679251) (lf 7852679251)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p25168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20ac3c2476b90561daa3f8c8310fe11c8e41887228f0720c43c1477b90621dea404c80910211fa640487e88fbf20243ef477f90121dfa3f3c8170fcd1f0e40b87c28f6b205c3da45dd904a17723eec8250fb91f0641287c08fdf208c3f7471590461c523e5c8230f951b6641c86d8900f20cc36c47f5906e1b623f9c8350db11fc641786d88bbb201c2ee45498fe215223f7c7ef0a911d5e3fa85488eab1fcc2a441a98eaa06a23a9c75703511d3e3a981a88e471d3c0d4400f8e46003a38fc71f001d1c6e38d800e8e2b1c5400742cf86360b3a168c31b05a1139629984e4892f14d424b44998a6a126224dc5350935106629b84189d7710dc75d43bd868a0ef21e0c34507810eee1a283ba88b30d1c22c4df1864637c27a3c3211e8d3d5e0f38f569e930c8c7a44f53869a3d4a78ac34b1e293c6630b8f189e170d2c7854eeb86823baa787c34b1e1d3b262928ec8848b0c9c122420f83ce083a109c1e7042508460f3821089f714e427d43dd86960f721ebc34b07ad0f561a583d4884714f421144218a7a1082213c53d084d0a8e19282a2854f0c9415342a9864a0aa2230c34d08c10ba619182e885c70c8c17142e186460b820ffc1e503fd08560f382149d8b01fc7624469869a11a2231c34d08c50df61a4837c896b14ec25a44b38a7612ca258c53b09610a8619282a0854b0c94152426d83d209b210bc1e7042d0dfe1a4837e86f70d241bd437786920dda1bcc34906f10f661a583d887b70d2c1ed4467869a119a256c53b095912be29d84ae867f0c8419f45038a72140a27fc53909fd13f629c84fc8a0314e42804e9386923a4a7a7c34d1e9d3cf60f38f3c9dcf14ec7734ef1864a3bc239ec81d0e791d463a881a89edf00e41ab4f6d82123cbc1ab47d98fda1f623bec81d0ef93dae02881c49ed3188c7b3c3570f4a204a7b2c0e3134938866a78e208b2b165433d4e9380b2165c1bf40c3818602fc012435786820d5a6c1cd8308de12242428d769b07360c23e84791af1360e6c184911d2511961a684649a9f3d946a784911c2d3d9623e84791a993d8e0e582ef027e059a74ac47d1d293d86248847d1d2d1d363cd874c9be31a4c1714d639be2377469f84771bc1356e7af81011ac635cc1658d5a9ebf132425d891e9ebb17842ef85649037207440d4f5b9afe3a7c2388e989d5f363c751847b1d5d3d6636e86e50d8126961a08039020e3cbc1ab44658c2e119249fc9a5128e0bb449f4e219aa6388423d8e1c88cb03ec2324f57869616fc2b24f55807a3b72172c32305c93ace759844d14653d4e07884669ea314ec26a4f4f8a7214ec2304f4d8b2a164437b425d83c609724d2c2f305f226927a5c34d01e211927a4c69305c937c66f88d4108e635126f8c48d08f637c2783c7091e0d3d1e385833e9e8b0d342324f4380ca3d063ff872b8fd61caa173c32305cd3cfe191869305cd3cf62df808704293cee2b685a29d4f17b42f4856486a70d041a94e8b9d4e3a741c88e8a9d4f0e741c38ea69e73132c4f44f37898613044f94f35873a15b41ab4f338dca1b6c34046fd8dfa1ad2798c57306b11e963f587a48e6f1fac39b4f2f8f4e1ce63c787389e5b1c2c3634f2b8bb20c7c05782329e531bfc1974f2786820fd42b983549e4b1a3438386f69e470d2429e853b06fd3c860988489020d1dd641187749e3f17242e58a0a9e3b02f406d4f1b8aea15c46f24f1981f611a214ac31d05291ca6394879e9e2f00bc1aa426b804a3b2c13582a49e2b01f41eb4f138a763b34012814903893c463c8876d90621db23a2c82b0e891a36347868d0ac902ae2db85f0814f029c00980aa9e1f01f41ec4f0d8d22149436344258a7a031c2124f0b80fa0f6a784c03d0eca0092783c5df0ded065629c83230d361bda0c9c19303560652782c49101c604220f5c56f03d53c0e0318eef8eb61ca641287288d07080c3418dc28eef062429746838aa2153410e8eef0eee38ca33fc6830dba19fa780c7090d813b6676c85d09dff07740f54efd8d5a123c3124efb81de009277cc0a102d605dc0e24ef785b20712402c81710093bd635786249de717dc2d0471d8e3a20443124ef18c9a04a415247b18f62208c3ce4eef843a08a4719807b1a0d3bb60c281109dd715dc01c849106b13ba623e80e502113b9e326812909613b963af873590121cd2771c1190c6e3b8609d86671dbf1cfc3f6881e9dbb01ec050400387ca000a76dc34b0b7e021c1ec4ed98a86168276ac07b0eef08dc109476581da03ac0e246cb9daa1d92212c5ef084910a629e85ef08511b261108dae80131b2436d86ca8007002400187769daf14f421247a990461ec238bc7170f51001e00380010b0e07c276ac8230fed1e063d587b28e4b1c943c047d18e3a1f42769c00900023b462c283648ff3168c38cc7190ff11ee62d185450c411eae38c87aa8eef16b41df47678ece20943bb47218e421ee2767c8230ec91cc640587309d9b048c09380249d97049409080249d931a440a784fe86630c641984ec781160352762c1e50482083a761c1ad036a0642760c1af036e064275fc6e30db605341724ebd8bee399275dc43113ed3ae621c842b119d3ade21b842d13bd3ad6028805503893ace51d84bb145930be7598c2f005200b465b4c2f9d66310c0198c2e9d6700ac0188037186134be20183ff1a5d) (q (ReplayFast.packedGroup 6 0xc9c827c5bf010e085a826c7d90fe9412e01681ea96db08745b64fa19f421682824c5af0fdd245648a89c393160ab415889c29f4715bc7d181eaa08f15e477f502381c6408a822ceb913be10bc4655043864a0c9c820c59700b207fa81fc037025e408a81ec553003207fa81dc03b0af63e2c1ac50398ec63bfa81bc65109b52d3634e852e86c316141b04b0789d23c2a54fcb07153e08745a6503583120c52819c6bf062940b60ae902c92bb09cc10148eb864a0c9c190895d056223aa54fcb0720522a7a818c323064a40be07d861704d940b634e8314a0570ac4483502986460c9c8125013a0263bfa813c5f70b4d409603d820ea047041c77281eaa04301241b3501f820e40767728efea0370e142c28f3aa03317ec80bc3270642095280ac60501d2115a809c62310121d7a54fc229153d404630086229fef130c7fb500f86361a1c3f8461593e2277c21a88ca8c231854308500d836a140a805c08100ee1032804c09d03a60642803c02d0af240160328eef1dfd400e023802f00ca1ca41a9449b89360d6c1d5500182b21a6c27f4fff817202ec0124f3590463cd419942cf827e1a1c1674ffd85fe081c7cd4ff7823218dc24c4feb84ae186c1444fe981ea00927f1cecb004a098c1524f0980f6079c7844fdb8562045c31c82969e3f3c7c52085cf140d3f2e26184c9143d3e4e79b8929121e3ce625f891e9e6f3cdc79c8a329df704a40e24d2f825212d207ac0f901ea07124b5cd2f1d35236e0a683070315232646f842f14352316191814d038922be0a682e69097053c1e5850080c301847d6468b83ea0912056c0ad1fc63ff47fd8fdb0a4e3fdc45788ad0d161a4c185814d1e921b1c004860d0dbe109c76b836b078e18cc2b2468b862626e47f18ffd1ffe02b47fd868b0bde109479e8247048a274410081f505da266475e8849855a24a2345cfe31ffa3fec7ed8f931ffe237c7e581d51fd102b67ff8fe31ffa3fec7ed8f93035e030406280c712d6176405688ad115e1a2c7f58fca8d1706dc29388c8815b06bc0db80ad0a4e212442588db0d162314464c30b1df63d22345c2070d16051c119876f0f0a3fd416888c905d63fa27ffcfe3147d3ff67f18a3f1ffa3f0404e85cb14113eee10985e71f753ff60e98a1b085a2824293809d01b60c4c7604ffb947e237c21a8a1a9ff317bc06384269fef237c51f843d13e53f2e4e889b914760bb40a38fca9df706bc760818f013e3bea7fac2ed1f0b081c7c24ff382f21d927f8c2d106623fbe3c287929fdb07547f5c3111fd30b047a34fe7886e27ca7f1c2511fc53f9678882329f570c2c7d545d38f221db411985d30bf53e4e2908f929fc71c2446f8fb7143610bc50485270bf61b9c7f0c3130d8d3f7e46f8a1b086627ca7edcfdb11bd3f760a68f489fb728fc21d8a089f9726e44b5868b1f953f6602381f29f9b3f340b34fd7825212ca7e5c2071e563f2c1684fd5878a3f427e9c15303893f4636d86df0a023f3e0db8ed68e9b1d340b44fcd8e961e2a7e5c7850edd3f263a686b49f8f00f40504fc5836e14027e1c7190f3d3f060e98f1c9f7f021c1094fbd8e7a1e541994fbb8b7e3b5a7dcc59306f93dde3488f769f6f1c247594fb58d8e3ece37385fa82cb04040b24fb1866205a43a587969f5f3e241ab4f1381323c4a0a5c149029600927d6c11702753eae0a68f3e9f531b7437286c69f4f191437b46118c221bda7d2c5db04653e8e2d18fa18e321d6a7cfc13f05de05a27bfc2fd1efd3e761028f2a9f3704fc34382d09f3320443c94f97840e0b427cac7f30fae126a7c9c6911f23053c7bb4f8f83a6027478e4f8d8e32200a7c5ceff1f131d8c3d34f879d960a9a416c69b0a0518ee31d811f09351d463a287508e9b1d344164f85828e1a2c1684f83845233c27c0c20f1e7a025c20745e58bca17ea7bfc6ff06613c5e78b81369efb053c2804f7b8b2e0df27bcc1b701b53dde1e285009eeb0f142124f73878a056434d85009ee304040b34f5b8e0a0cc279ac7330f2d3cc60a081689e5304fc0b44f2180fa02a278bc7450e753c1e39f87969e0b176c11a4efd8fa21e8a77cc411081a0f142964ee3823204e238fc71f0ea93b560d487f49da3178c2134ec78aee3da2759c5e30bf520e61b484b2906f15c435a4835807a3be2135c32504d51ee62b587b890673d7c759483189863b8a417cd831eb520ae0158f20905315c477e48258af23bd2411c1c91d8d20760178f348d1f1a3c783481786323ca2405c3411e611fb61a08f168fd70d0c76841eb83ba07aa3f1c0391e091e6e0f38ed484b3078c12c433386320cca119c31f04650f0e1a283c286c30d0c1b0436786860d9a14bc31d052d07ce0ef81f283e3077c0f841ef83be07ba11ac31f04690efe1a283be85270c74149425f83c6097a12dc1e304b50cbe18c832e865b0c64196432b86320caa1aac34106a90d461a0835086b30d041ac4457868e115a1b1c34306c50d961a1836488ab0d1c22a445b868e116a273c53309cd1d4e3cd87528f331e6c3cc478d8f361e323a0c79b0e8106a63f681a88e971fb43a547bd8fda1ef23c7c7ed0fc51cce3f687328e7f1fb439f400f8f1e003a3b1c78f0ec51cbe3c7872e8e5b1e3c39647798f1e1de238fc7eb0e3d1f1e3f587c68fa71fac3e9477190161dc23ebc81d0fad204641588288f0b) (ReplayFast.packedGroup 6 0x2ce439a87a307e60d62166cb470c0215dc01c80e305d60d0454c8a490f020c5c34e862520522034409881516161dd439b87a504ba097c084810706b2045c16681c700961c8c3a183f302d1012e0ef806f0096003a273c27b04fa2b3c2488b4685972a6427382cb0f1e0c8c19088bf159e123441248bf86460c840c1831485971e3c5888781051e0c8c1928321163240a458582cb12da0bec4bd478f8f1e2c443c0828f05560c8c1928321117e2c64141828511d618bc5988979130611cc1778b39030a24da475cb1105060a1431788ee917f23ac598831312660a0445f493385560a1c479c03d01e20442475c47908e62d1c35f8b388f1f2c443c0828f0f1e0acc475832506420c8c4b69029040e2c2a3c7c651117e00f45888781051e1e3c5a3847909162cc459c80f11dd91e3e4778b3108e62ce40c2878f05022c6447982cb16162bfc497c54d0ab618d2479c323064a0c844b6897b05fa24ba3c7c323064a1afc58c90290f1e2c2a477c6eb0dc606e4078860b08ce23bc59c850120a22c2c47982810d8d23ce191832505022c6435982cb12f523be30580f108ce0c8c37a86e3064a06142748b2b05020fa458c88ef0a4218d42a68aff168217ec58585f7059625da477c323064a0c84499897d05de25c245fc2ab159e12442468b47167222fc35f8282917f0aac1918321206a0a0a3c7c2cb11dd139e2b98b110f020a3c54c8323064a0c842738acf0f1e25fc4b982b3132222fc140862f16320bc44c948bf96221e04147803d05562d1c14286010c46060c40681110eea037412e478f8f020a3c19288f289cf2c443c0828f01c600e43c78a75020e269439a87a306b20c9421c88be80e301c454c84e7168e09dc3e9478f8f02032c3c78a608fa72c6481482211615139e0389031166217fc2738a99163e11e43e99061159e0c8c192826d002a037400f8af90c4a1a741908abb10522a2a57cc03908f2204c39b87a502123bac0ae83df01511f4e2ad8aff16161f4c8378af88fa7156c57f8b0b0fa62be6567827504422c623e9c55b20622cc423c85ff0fa6204c312869d15f11f4e2ff87d295f30c8c19086af0d5a2a2e58c8825a06a2ce23e9c7a50fa60f7c77547d388f61f4c3d284591dd613741f48f0b1655170e76781f089cf01c458f856d168101c683284e7104a170c8188af9181e2e8423d80e514aa00ec77f8a8b00e12e868188c0f08f6039401d8c2904e62e8477f8a8b8ec21cdc083812f15152ea600a801f01492e6600c80a496db005400f80a295db0d5c22bcefd08ad20c600a801f01511e3e023839720d5139e2e18bd080e33bfc2ff847d01ca0d1c3c081df062e1d643b0875f0f961cdc404845708b23ba408386230c4a130c31b81190d0a14440a081c70df6199c418881f008e1e3c0d4871500e2139a55dc47d0bfe3bd2412c5c317a200ec41290391029209613a90610bfa09e48188aed15762b2c556847910492bb613a906101de09e48188aed18522ecc2fe882495ff0c8c1938b6c95db00f4576803d08f2122c7768c0a95db30542398eed184529be023806494bb11e45cc45c38f02077c2c38a6f068200ec52e90610bfa07ac3ac87610eb61fbc3d287190f02161c1ca83550b86168252eca6f20622ea45768a5d08f22bfc13990438f0240660f6820294bb00ec1a08a5d20b220727a0c03b15bf07ac3b087a515bd2ea6537803b03d61d843d28ba909222b7a5d4c03b0f0207ac8188ba9182a09cc5cc8a7d008e0e7482b4ba98ec21e9423d8adf872a0d5a537caaf14de07ac01b8adf205209d45d44a6f94de1d6c38c87610e561e042c383270642011c01683a320a53b4e26f83c0953f01247694a678e32276e2c285f7071616823f5c0631e8216823c0d01920be2a7c3f587810ade276c1ef904314ce0d543d3876320321fac0f58780a0bf2a7c83387eb16cf08745b350198fd600b401d8a6e9da710541b247818fd62a7c10e906716f1000e20a80030f023b4a3f5c7eb20be2c7a592c6f50dc640623f5cb1f168215b44ed83df153e410c53383550f3e1c643d3872d0f3a1c5c5928a61009216143f550738c163d127c4ceff1f120d5282fc03b20bd41c60c180a8842f156c10b506f81c603945889031166141b63948356a0d700bc1ab872900c541a601787a70f3e1cb438c806505623cea833c323064a0c9c81ec211207a083a4edc9db20cb41942b7856d163d41965e8857b1681276e4ed8a9ea0c70e7479d4ba996ce08645d4506186460c94077826c9dbf3b7c09c505f805e298282ec8090c453d962488f649f1700ec7c58efea0b701240325057806e04bc8024f8b8eb61c6480d4bff9f5e3bfa5f5d0571dfd2f6e024812f00c929d60978a6094cf0e141ce8a7493b7276c5e88b411516410c5f583870076299c5ff83e91f161fb25b6c07b042d299e828821d16f1276e4ed8a6716d92eee38c85a094cf0c8c10e8bbb1e7a299a5ddc6eb06461bd419283271776154c2e081ff0032083a5ddc323064e08741088a6696db29844edd04313b62eec592803b073a2db45ed83e906aa41663d390558ec607aa5b6d04320a22db24edd0430dea1b8c1c89055163e17ec1d585f707ea276a82bc02f07221d843d28f26a0ab16141c88049005a07ac3ac87610eb61c5c39587190fd71fac03184350b41414e03185a1019617cc12a50518646))) (q (ReplayFast.packedGroup 6 0x12c37086ef0cf20e645e18bd91796195c240878d09be3bd45e3478d8a722892271c4e309c23b521ccc6ef089e1b8433c8451009615b401a881512061e7438b83990f1a195c4198a85008e3de4069906a9067012c3f08bf9153e2a123f0c53b0a7a2d747498be48733012c60e8399006a15b440a8903180a1e9c39686ef0dc219e43c688330fc2155444b835b075a3cdc82d8a94912f14ec29e898317e120ce29c8c1709be288a40ac48b08fe30723f9c53b0a7a2d847498bf08f1b1e346028c1d08fe3bd429c8c1709be28923f0c53b0a723d023c6c48b145111465fe878d1dea303402586f30dc214ec29c83f10bf617dc5028a01089a27ea227c04b089e08a459e444f88a23bb41f787e10ada00d41ca8355089e1e823f2c5390a16280a3f0c2291645113e3da844e8f1b0224207471b89be2052228c229165d113e2d68b7904522cca1dbc81b0fe50e6e29d89e886bf28a429d8fca80d714ec29e8a1480972f540258eed182614e40358f9908e62bf4610835f176a1afc60a435f844e2d12035c35f203a01aa1afc57b168901ae38d839b06ae01ac3ce435d880e3c52035c04b0a76135433a8eed18260d1c29c853d1446287c508889708a2113c0358bef1d26080a035c5390a7a0d7c1ae87150fde01ac1db85a907ba300a38dc39b06ae1e740258eed18260d1c37981c30a7614e429e8c1b1446287c5088897089e12545f78e93117215fc3f783b5180622dc5bd82450416259a1cdc53b07020e6c2698c1a8097012c1ef88328097012c5ea46038fa21c6a272c53b0a72118c7a7801b0aaa3c8a025cc2d124a012a05ac6e10dde0aac779404ba03a02d429d804b0ca23d447e58c1a809730b402585ff0aee0d6482e87a280972e8c616857706b21e8c404879d0eea1e9c05a8a530a7614c429c8c13069a3c645c88a8f0c021ce42bb83410fc6038c3128623038e0504301825f04ba144427282f7022e1f843f2877d0f1a1d4c7ed804b1f3524962488479124a2bf238ec71d0f452e8e29c8a2295930cd418a4a8f9dea2bf2545ca8b0f4d22e629d853d1836260c81848b78a7214f404385bf07b91b1635f852c8cb7006405040b5a05a070c0d98539016a304c32d8ac901b62a3c06988b9089a22da32dc0b5182614e4362865b0d3a14b40c2891917aa11ec57e40b59dea02d2492cef518250e6e1cd8a8e923b0c4c361483397aa3ec41f48c028cb7196c05acafd12323e645ea40b3816602d438a465ba05a14e477a8c130cb62494226891c8cb73bd460988330c5e196a419c53b0a72135460d88331231196e77a8c130dd21b8429d86ef185a1b0c13d8ba30cf6135460d846f0cb6246a362c6c5184214e481989228d8b1b14495505f8a7614e4611490388020d62362c6c50dd21b8447cc6c704fa1b02362cc210dd21b8447c89030d8a0c4c29c88e71246142c48c5053854a0a9c132903983fa1592481cc21207214e449148f9984214e447c890320a3239c49185111255240e29d862f0c563d3c26a8c13183611ac48c48f998421ba437081b3037641445da833f031e09e417286c70a7240e448188f905e22492828c5390626248c81cc92b2067142448c5031892a2fba7d2c0b71f4940b629d891ea03b00ec5a247dd8fba1e7a7f2c0b70bb63f927d8c5390a7a3c542018ac89f33124423d8c2d1dda304a7bdcf990d693de629d8f69097e131450f4f6998360e8c5424f378ca214ec79b4f5388da3bd455e4f4181e211a277ac53b0a723ba2779c67b1ea13bb63058f4e9dd303c42314ed38a763da4697c65109a930a633a84d492e7180407183570f3a1e9c3d187750e7225ca611c34d1e3130560c3852c956b19447a84aa1956a3a4c5504c0f8d36056417346038c061a1c12f4c0b80b23dea5e8c3091e912ece386868097433f0c2d04b8d83563de25bcc06d07de3b4a5b9c6ed0bf52d9e2df83da96c70b1426d497192e2097a59cc4db16222cc638686f6965708a46a44b15829e140a588c4db0c82134a585c23704252c1e2c3804703e12ab603685ad15591f5682a87d495ff16141c8804906c92a7e2c28391153d2be634986c295bf161c7ec4ad78b0a0e442d14aaf87463bca556c3f1077d2a5e6fc82291a612a2e39c810694eb31941148c4094931b9436e89938c661b0a4c8c64d1a5d260e1d8837692f700cc0168c3a92f3089c1408aac92ef13a47a949739012097c3f182f70c4924ce2bd803b1dfd23ae475893292e31dd43ac4933859623be557902916cd23ae3e982cb00e21e0401d857b11de2a9454b80e311d624cc55448eb91d612444b848eb91d625c613e8aca91d701c455280e30af600ec30088eb1dfd1c8e391879092670a3c77f87591d9e1dd412e854503e6011c52b48ef91de0874499496d83963ec2499d02906460c8456b848d09222dcc5be8189206523be2bd803b043a2b7c8148b7891d70c8c19087610ebe1cdc4048109205a189245fcb8d0af63d02412d01d02112056074860508b11f4e16587d3155a08748148b628fa7089c165478f873a01923bcc79910410b2e54c82cb0fa51d5e2038b068e87097c3bc875689cf1c0c18bc66310421e6419942cd8e060cca165c071163e0b2c58a8b111532139c191832104f609f45678b4701c600e4300831710261cdc084815d059a0c5218bc57700720c8c19086250d3a0c540ae81890212) (q (ReplayFast.packedGroup 6 0x2efc1ce847308a62fa22cdc04d1dea1a8400685b30caa033429c8b55073a11cc5af8453830a14ac1ef845282bf14ec29e815f0b361a8423d811c8b3714ec29c8eed08c63d3c3f9801b0aaa12447918bbe82bf057c2cd87e10caa40fc32982010c05057e07280e30d661a8430b815e8ca72d5c1a48655005a15bc77f875f10121d843d2853b207e180c3aa838109b2194433a87f30ca6188a3aac35716a9166e32a802d0ade04c42cd902302be417c35080e5203d1d062b7903f0016415a2cdc48908e2166a390cfa11dfd1ace29d853901ba039423486a08cbf060c7e346538a7614e42ff86010d423c640af449b806e3bfa0afc53b0a7a1aca066c49b0b0a161c066815f092211ec2cdc7210fe5057e2c2858702be1f84329859b0fe619d47a887e08b3716142c3859b073a19522cdc0cd007216142c3815f0fc214fc2a28ed286bf00e41ab879d0eea038c12e8fdb134903362c2858702be1f84329853f009a033477a849900761a843f9847917fe14fc2a2859b2025057e1af85850b0e057c3f98657096e1bbc37086790cbe246a1afc6ef096e1b840af86790cbe0d7a0afc5850b0e057c390ceed0d41057e32f86530b0a161c29f827f019a057c01b80e5203e04c432a471b8de61b842fd46a78f4220142e8465f8b0a161c32f87f31dda1c84350465f8b0a161c23784890e361a82329c5850b0e194c3f086a70d42197c390c46d0935197e2c385850c06194c3f0865f0dde1b8434087208e5f0614295472186be246a353c6a70e373bd402646b397063a4c5a746a78ca616142c387e10c0604cc37786e10d02197c49446a18a7614f45ad8e9317c1195629d853d14f23a4c5324653819a14ec7a884d30ca2194c01d849a8ca70e0429f8eff0eb61c6481346218dc214ec377867b09a9180e29d853d172e3a4c5a845b38a7614f455045b19d9e1c9a2a3c03b17fd033629d853d0199139613c8b1289c701ec10944e184f2013224cc6751ea107ae016804720090136569804b009a12640f5802d14bd12662fb856f02be3e8222cc5390a7a01f41ee404d809a2b8a229c7ed1f862aba228c38f070a2f2a227caa3116e2ae20f0c1e10ad2412220bcc270d662ee220ac1391e0e0cba205c0e90c0a1d0a200c01f00260442006c229001a22dc1f7c223161d0fae2888a22877f3f0c79d43b5889a28421ccc255040209121b2c569155d05861ce87ec80670e74834400d84522cbc115822907e216b400680330096058402585f70ad214ec29c853d163a2ca40c38e930a5a2c24531869d0b0e0e8c2e88f8d0b4105862b48415155a299c3d940038716000a08dc5870b4103461c084d2819b161c2c2806b96123a4c594403380962bac0198ae30ada00d41f5838506aa1e7438b841515fe297a019caeb00962b9c019853d0a763a4c56a8a5f008e00a42728af103be01b41a2815f0ad216b403587f7155d01ae38a84530fdd01361ce8a5e8067297c044804b0de6070c37081b30a72036c2fd80d30bee2362006c04b0a7614c429e844f001a2bdc5758a4516060d1403683ef0ad62b8c01a848b12061e743d3879f1d9e1ea4396872f0e32033425b815f009a0f042a385b10b6601ac5738e9315aa297c023839d01a21c5479d806503e6046c32986590caa00cc09c406b96062bdc571848b0ad600d4481879d0f520fbc03684b7009a10541de404d82be122c2b5803512061e8c404879d0e2e0d14522853b0a6214e426f84e115e20d3478c8adb03c6180480886530caa1fbc2d883b50fea1f64035849709320e14026836482bf14ec29e85870b0a2b547498ae6819b2c0c57b8ae30916012c37086ef15ea19e432b8a28812314ec2694045808a196432b8b9e808b307432f8ba6801b1144227804b07323bd400683410ada00d4200804501222fd460284730bfe0d643ce80cd0fde077459740cd8a7614f42c3858516b23a4c5ee4091880200d4025856d06823bd429d85310a7a01b40b08a4f182e057c245839d103a03343ce87a70f3e1c5c76787a90e5a1cbc38c83c1077e0344270809117c23a4c5ad8587008e2b7c0f890030b46168431c85d9022e195427140918b0a012420b809082c3100401a847316f21ec41ac415f9dea2a02022c451089e0e64006804b1dea150c0b08bf5182e01b42d885b315023bd4069804481230d9c2d180650ca619548268ff6808b100424580cd006a15b41ac87a70e5e03441ce879f0e32293c298809102be418c83586530caa011476a40cd873a15b402180cc82c31144227839908160032066c0cd20d50346200803502c20344048440b880211cc044840b13f100ce3a086d8801b3bd425b804b0a762f0c5ec8bc70ad617fc23a86030ca2136424d800d00662c8a006c4df068a2de43db87210fa21d540068458893714ec29e85870b0a04765aa8e93177d00ce525804b0ca6195401984750bfe1f542d885310b661fd43ec84df08aa116408e849a8c072f6477a8bc708ea17fc025856b149612dc29886031646077431085430c461fe4407462188ea137c2ff856b068a2de43db872110121f443aa862108aa11642c085830b0a1a84353811d1f29180e5ec8ef5178e11d426f804b0dc21bbc1c0878d0cf6180c5df839114e5180e77a8bc700da14ec29e8e9306f22d5402081df14e600a430182711701180e1a2871b01d2180a1ccc451089e) (ReplayFast.packedGroup 6 0xd3430b856497e3099415246cf855e2a3a334cecd0965199633486cf0cc92fbe30f86b497d703240e24ba389662e8c2564be980fe084a5f2c503036a12d255cc2c515712f8615d8bb897bb053c291850097b714947be4bd59dbe198a5dfc2d304212ee61308ef0976b074c3294ba785760a2a5d1c12308cd2e861308bd0972f06d41544b91822e0a525c1c49d0a052e061798f2896f7140427d81531e892de674983aa96d70e741c88dd896c300ec1ac4b5f8eca04aa5aec431138d2d6e31c82b10ccd2d661b485f096af03dc0e24b5582520a9a4b8c60112e12776169828693271b9c36f8992833b06740b349bd8efa0a52484c909137a0acc4ee4b5185a60c5256dc07915b52d3e0c48408968b14843604b2996520e841c98c58965331841cb8dde963b2bf451f4b0f82b20ba2394c72900d12c260238a809607161c58386cb8d96168257ec9270992289a57bcca9196a0e146514aed8c72045c76a4ae78cea15f232dc0110cb52b6e0b880a095ab0fa462e4ab98dbe1bb4318867a956b00ac62c4aaf833a058a555c189014d2a9e0248a809547007c0504aa183ea0a9a54ac67509b52a3e31c866687db2a3c6f083ed1bb52a3e1f483ff1bd92a06017806314f31ca43f64a69880e3c3a533c7a502c129961fa83fd19a1297e03d80a494b71dec5124a53805e0e742d8c047160e16c40314a4f83a6062a003c587072a16843fb87ff1d9e1e94003835494970e547934a458c02038c12f4a3397420d521cdc0e30735289640c86628817020c1094347868e102a2b0c1d11e6909ae2b0826a80c3073403044e19ebe13824edc56913b5240e2bd89028f6f04943db47e58a2a1f924bdc03b12f50b3e17b82ce9097148c4254a0583963dfa500c5211eed27ee2918f90903b0d0440e4983817a3b42492c5391d91240e01d835482c315b40b048d989d20f6a45cc64d1fad0a5631c8294909321244f64615902a185244bc14f09fd212646b8433142d20ce37686e70c323d721bcc05706f120967458ca50706327240ac815086610f450c4815919e10c446e480f8b6e0f723fcc52308cd1fd62c7837a8fe7014c0e247d99d72233421989f68fab1f5446e843711991f5621e8439140d1ede0fd82a68f63271c21989be8f1b26342198986883302dc2ed84188d43074c05d81c48cab1a843c68655071632823c6c78d0d430e5c350478d8caa325a3aac38d1bd11ace07184708d430e8c1c68e8c8cab0e541c18ca68ca714f405e81c48b67073c09c44e58a6a28ca270c929097a28ca24cc5bf010e149c29283da892b179c2b2447f8a723f4a22cc69304c20c2417281b5054111460ea833e8773072c7cf43ad855e21221cdc60104b9000e001806b0686033429c853d08a212642b683b9001a013477a84e107362b0c59b8c091716077401d8605075a1fbc3ce835508af0f7c1f48f1517f10eb62d485ad08b22fe21cdc4e10772013477a800d093215b4001806b08a20e6c5538abd153a3d4c30280e9092a00ec576439b89c20ee40268ef5000601ac24c835b075a1394035845106860e6c5898b330b66125430280e908da115a1cdc04d0ada00ec23f879d0f4e1e7c3e5872d0e32406c1cd905b150229a424a9014873712ec1cd447f8a720d541ab83df0e5e11fa272c56d00d611441a1853b09ca3cdc80d87ff0f4a16cc01d8357097a27a22d9ca63166611b440e447f88da11fc60644e1877213822cdc0e501c62e1a1dcc3b9000601ac228835b075a278a24cc4991dda2f1a24cc49900d6000c5e584950772114429d89e109cb01ac1ad83a68933000c5e5806b009a3bd45e3849500d611441ad853b075a27a2238c037104900c60c18f54800700c4591806b08e2000c5e188b7043a2daa238c56f13b641544004453805a3bfa018c47108a600c4035856d005e12640068beb15391266017806b070a15b41dc906d17b500c603583850ada296c531800d00623bfc1dc8fae88e3114c238849904522aaa238c453153a01ac00683b9070a03342b6800d00621392229c06b070a15b4776845308e20ee401c83570f4e1d8c77f8b3288e315b429d804d1dea166c599445380d60e142b6845308e2013401c85b28c0701ec11b820e88e30e142b686530c0611c2329c3850ada16ce2d983568c070ffc1a885b394ce1e7a272c3570f3e1c6455a85a288a701ac1dc8473009a114c238c53900762cf47a881850c5e14b2229c473070a15b41a180cd08e216cc22987ef03ba078c27244538ada181413c8453162516ce29c87590f3a3bfc1aa8b3d07be1cba238c56d0b5216b422c8b2f08a72ad47c543b987723bb4229856f00d614ec238848708f6166c604447187723bb422980370ade01ac5e3847117963bfc55a875b0e3215bc066838b0b450ee6229803700d6033429d85390a7a16cc5ec847d178e118c7a780dd003e17f42ad83dd17860ee453945b388a615bc035853b0922121c60e859b9a5e3e2a1dcc56f03ba0d0c0248eff0eb21c5c38a87ef07722bfa229c453164612445a5445388a63bb4599445380d611ec2388bcb06b614ec1d584d282bf08a452d411d890611dc604406b823a14ec29e806a823b057c026811d1dea1a8208ec347023a057c2298655103a1e7c38c86550ade0334557411d8a7614f408e4453801a16cc026856f0caa033429d85390a7a3bd4350859b1d26)))) (q (q (ReplayFast.packedGroup 6 0x18cc315827d09b6080c41281e5092a3e42056c0ad04a20924126844b01b6074c2f8886b202117c626d85f10456130a435c6ed05d60c244cc87910eda3aec4b489b7143221361038fa4889702b4128824d0982112c80844c183a6036a225c0ad0a560934124825109b63f5c2f385050dce1bb4412841b1fce2e34281844b0c6618ac35f82671de61254261893f109a21aa225c5eb0bce1b9c36f86ed0d8615f417583091de62fe44cc87950f2e1f5c40d88ad0aca117473e841b1d02112c4738a1f0202247a25dc4bb0982279425e89ea9213081c6aa44ed8dda163c6018f94815b0944124824d01961bd437386f30dbe03640568559123a186c26d84c509da0c4c04c80930d8e05cc0e28ecd1d963e5425c8f8b0ca6073c4874653930e0c5c4f944ed923a325c0448f151f161fd432a84c509b61b9c36f86ed09da1b1c13e82030b2202ac48889091d6e27c2276c5050d7e14ac60784ed0ca624fa48ec0890dce1b7c376891d0d861b0478a82eb061214143fa86551f1613b64cc87970e960ee64a483b9134d02b61248c9704a209342f384ed0c6618ac1338495098a005c0f280210152080c15d859d1d0e220c0f28203055621ac0564e87839e214a435c70306661e5440d886a89db0364128824d0dce1b7c48e86c30d820bac18490272022131426d85eb0dea1bb44cc87950f2e206c3a585051e2a022474389b909da0df4412865393c625244ec8ed5121d13b6773812909da194a813c6df0dce1b0448e852a93333f5c4ad870306610eb61d68999056623d2743ce87137136166c284791af53fde2bd8b089bd30cac3ca881b115b3fdc45644cb8dce1bb46f444c58996243c48c84c51251408e382833291e30abc15988f0a03f281c1a78a26932f265c1568926a03b3aec75b89d8a0371b7c37682c51d15404e0f282028b3b273c4e88961137e268c2ce820718ee2d761cb8e4c937b273c5ae89be84cf0c244de826703d21252133c30904ce26f2808c9cf138210dc4df494390b212544a1484d85660abc426493b85f20bb449d4d678262359a745c62f0cf52d66317867c926b1c0c18b88f5131e24d47458994862f1c0c3288639075a0c5a4bac3ab07622d6426a492d9276254c7fa892c92bf23d44c7893512be25d408082f9040e355a802cca51de606b40de80db1e93025404d8eca9de70aec6529052892f0aec652812916aa2fc481c444b8dce1bb424a84230c320d6c2258496937b37c44de8f488be334c41d18c3e8abb1bd437986ed1d9a15740e284b10b1e03e42f88ef300493fde435888291cf1c0c47382b303393f9e0d68c15837a036a435c703115630544354e7f85763c8a4adcfd712b60aac4cc8f23127e3d6c51f4e7d947e3f9c504495b86560ccc382895a91f71d2c73e895691cf1d2c47d8f6311cd18de73f83b0892f18dc24b4fe9944e14545034e878e063a041dc8975134e30544db4e818e0624d44a48c1512a939f617c816892b70be44ad43e39d020fcc1f18e7c9d033a1c1f08e809faf073c0e588e685df0bbc17882fd12750bbe4dd82ef12b124de37381511f360ba2474c937055a23a24ccc3ad13313f4e51f8a1b086227ca7e1c4b71f8526e64ab83b913712d662c78b58897312e441246658ef219927b8c5171ee13f3607f81389f431c0c7d04fc38cd23e4a7dfc42f14310a5e089829693431a144d04aaf8e962aba7b5cf9b0049243637a86f3121a3dac0ff40fb81f6119a78cc2611e320b92779c0c51d9a016e1ba805a8f631ec446344cb9de6132c26489e29f630db402d4faf84ca18625f2c6e70dda2f92471c8e5055e238a7d0c6fb13a53e7e4878431122d3e6e37a86f301e62d5a341c4db0d0515662ac855f0be10cbe381832e8aaf0d242ab4f99928a268c17b89d29e7312741d54e898b1e0dfa73fc36909a9155e1a58557154f02f42114a218e06273a490c42d1299246e05d805a922339d47358e71190e15cc1f48aa6921b015479a490b8f6e3f8a261ce891cfe0e7464944c18992130c4f044bb9216243425d8910897312e426084cb098e288225ccf39123612e44904f958b1e0dda7c8c0590fe92ffe48782b313e509ae3db826a8cd32ffc3344f8d920a071c4a24f8b939e271c21689c09eff15cc540455d8dea1bcc376805b096a0d347f445578aae157279ac6f50dce1bcc36f8f349eef16dc1ec4f5f80f201dc0e24ef78dea1bcc7648be91ded3d4e029837a9e8316e41094f378106071279acf4d03fd3ca60b580a89e4709845e88f19836a0a9278ac011003202a2779ca29098e27ca76fc03d0152007c0884ed589921c0c746c2b31d193a2e1598e8a9da70acc26488169d9316e41084eb98b723efa746c2f9020214540ce4e8b85f20404285819c9bdb1b9c36f86c29bd318ac30c4dd98aaa156c2f8419d838e067419748178202073c17e8517102e06763ca87970e7a1d2c0ce4d2f822e18e45ea440b85c6102c17249bd82aa084a3a7c9bd0e9d15762ae85f0868f078c1a34ca7829a0c1c13082e4994b07940f482a2992f16e4271419d833a04e248ec6e70dbe247262ec6f50de605bc0878fff038930b628b8c27859e0bdc09f8fcc892b17ac24a4c218dea1bcc3b28110882b0ab420a4c1b82b20c5260ac59d0d9d304e01e8110981b1b7c37682c50c5219ea601c4b1095a049c1bd4bff869a0d242564bf983d2) (q (ReplayFast.packedGroup 6 0x11ec4d2447188f611c24edc02f1d8d264e4c98c49189611e462749939326124423d8cac9327328c23e8c9a92eb11ec6fa49418c02189249fc3f51efd24d66ee8d3f08fa37923fac6330fe9240637386df0d86264c3fac62b1eb91ca644184b9911210dc455447f9afa0e5c626426784ce31c41ca8c7684cf0e8c5ae40ab815632541ca8c8e81570e8c1cb8e82811f09441248267011e11fc05584b889db011c2ce40ab875202ac20644b988fe12e426287f504ce023c23f893d120220942764557843a3e0a276c55d0402094412483df01961bb42ab840d0b6e3ae480284ed1e6a01043948a811bbd24064ed8f908feb11fc25c84c504a20924133808f08fe1fd247cccd7044636b2456c0470e511fd61ef80cb081a02ac75c865512ea13b6480822318e902ae2c789db015512e636f86ed058a2d62133c08f0136025404e847f07be032c376824d0492094406b80d9192e155c13388ad0fea07944858f351842010402c83af0cd23f0c25c84ec915b1b7c3768b588feb032c047847f013a025404d824d0492094406b80d90aae099c10147298aea16760168f031dfd13b63fa84ed1efe35e40978e6a89db13b42aec5750ae6377a276c7f5115a1fb40178728899707a47b54267992e0f7c16282bb040223e4290893d076213144a082671bb213b2133c8f90762131429082ab192e1b9c36f85e704ce132c36188f50c36157449f89350b39132e26282ab05d609bc2ae84ca928320943fa8941115b392410e8dde8feb31d410e8c6089db1fd4276801b08cd15764908de910f9132e2f3855d092a22b4265461780721244763447fa03611fa07dc61701f5276e20d840c933300dc624497f8aea3bfa4bac941126f24dc11182291b4d24de676821d19a1238e14186bf050d11fe04784db08fe092412888e2925b2404114822318a5240661a821d1861238e4ba85b7081911fe1248251011e136c2ab824d0196027404a80d701b2026c4718c970112136c23f83aa91f71c5c3fb89da8ab331cc10e8c5a88ff1bd437984d50ab23b340e2813d1842136c1c084b707be1bb42c78371093a02ac0128409126e3e6c23f850511f60bac35f892d139e26644858f350bee25fc4808ea51afa2bf4737497f991631f46268c6b051e25fc7b08cb492033dfc0238d511c1638844804afd9ec224060978900933308042fb899893d715cc78d4999933227966f1821d1c9926664cc899d98ee087463249999efe011c6cf821d1c0524b649089990f2e1e443a5878302d224b247dc8fb050524d6490893491f71b9c36f86c30c361bb415d8201133a23ec4e785f7192a384c74180471efd26e6017905902c123ee4908999126a23ec3cb499d924224fc49a844b88962512471c24904a2238a4b4cc6d043a31524abce2f043a36fa4a0c573005e1fb47bf87a70092011c3b18eff1b3524f6319857c815b02b44a082f3133924e624e84d292433f5c7c6491d8566244a47ac6e70dbe1b0c4c988f491f31b9c36f88f891eb18ac24a408fa036023a473d01d13e2281c215c42b143121ae3c18ff488970bcc4d140ad85f20bb449c408f84a209242ab8251049202b40db81af037a02f406b8559011e0c4c760818b021a3172047c0ad04a202f41268f8b015a06dc05c80d70dce09247a0891d04a20934225886b011e252c17c88f50d7e257a225c6e70dbe1b1c36082eb0895023e05681b7017202f406b86e704923d0448e82511eee23a417c808f0d7e23d2435c25110d62c7447348e992422552225c27d0502112a047c08f11d1247618482e6922308a46e34909856234ba474c3e51a1d17c62f888e8815b0944124824d015a0bac1848313127a09f4140891108973b24225891d0b9628244a589ab122627e44b282b30202242248ecfe912a9112e225891d128725a4504491d923a172c57e493d86260c241758251049a23d4488c9c10b96273a47ac6df0dce1b042828251049a1bb44cc87970e96239c47a89571412023c4dc48f595fa172c4b448e7849a0944282844b8dda26643cb895b1222172c4a5891313f2040447340ad815a1b9c36f86c70896074c06d81d304a2092437a86f30132024c0b981c511c6156476684d50752015c74448e38bce25d2225c6e70dbe1b0c31589930d8e02b41288249049a14ac47188f513a23b242258f8b0826125449e8943002e008c0f4884f10f221bc26a81111ab5112e22584951f1525a648984c913f1257e2fb891f9a2608a46ea48f591ea0ec405648f5923e1b9c36f86c313261b1c31580ad09aa24f4128895b171a23d24adca09123b172c51f48f58dce1b7c3618fd713261b1c295861b096e1c0c26a891d12b623d447883330f2a206c3318639131123d618b898f1daa23d24adc6e70dda125c2db8b830755247648e8910927b1bb42f3849506d23f9c010842311b212d2471c6ed181e39fc0ac8bd11e8209cc00c88e2923f1b9c36f86c30d8e14ac282862b0c36264c05682510492093404480d9192e112c76f8c0f092a0ec47eb86ed09aa247c4ad87970e9626e248fc4b71222247417c87030dea1bcc4b68317027a3bec4af491d9242252a332c7030cca0cca488c703140e289c4938e8d12a9238e79a8202915b1bd437980f508c521ae17c82ed127917c615988e28897005c01080a8815b131412880ad13e2172c4ec40ad8dce1b7c05686c70d82) (ReplayFast.packedGroup 6 0x1c2c37b43618a6e27da1a8c44706c20d42223c5370a660f1c50b444588f230421b0c5330b96280a1a8c5b70a6e14cc51c8a170bf61c241e3852881471d3c29985f706a211bc0518361149a11141ef83e507fa2f04558807d08c22f1422384e50946167c30e8369079e27b421c88d68c3b0f7c29b85310fb23b1c50c84cf0d1e2844464861f1439167e2528a4d0a6229a4785841d09e207140bf80a689cb2f042cf8a69083614d450f8a3109ca17ec30f87091469167e29b85350a920f3c50a45498a6614d45164461893a13a446c855b08c1111e1a885f7088e061455d8ae1101a11f477e4447819614dc2a487cd0f822b34223454988aa11f4783444586c2028c237874f06a214cc29a8445156215245e0859f0f7e1f143e588090c3a2f142ff845508b62aec23e80dd18262b8230ec49d17bd167e1a885f70a6e2b3421f454986a217dc5668f7a888b1d3c1a885f70a6e15245e083bb0f661f0478184448a931d3c1a885f70a6e152421f87c70ffe29c41118b690b7e021c1b2858716162d4a2a4c74f06a22b321b0c74f06a22f34566874f07f21ab42fb856b0a6e10fc3e087c710061ffc76c40a38e9e0d442fb8537014613345e68bbd07f20d8455b843e8147028c266c38b074629da051c74f06a22ef42fb8f7b0e9e0d442b58537068616141b087af0f5a1c5c3d588090fa21f0c3fb843f088e167c1ef83fd019613345e28bc1156201f405144cd8ad62f0455884e90eae03ec5eb85a916fe18740f1854888df1d3c1a887db0a6a2f245e2839f0cae11bc3e484cc8fb71d3c2fb856b0a6e1f6c1cf86570fba3cd421f47dd8bee1f6c1cf8f7b0e9e195c1a8856b07f20ff45e08bcd15621d5c2ad89770fbe1ff42d347db8e9e2f241a8c5f70ad60e541fa8c251ef61f743df87c10e2e1e7c5fd8eeb06a23c9c3f6848b08f200d452c85b515060d4423c87ed0fb629fc1a8848b0fda12745438bdf8a6614d420384e913f91f6e23c87db17bd2fee1c5836097e70f1450a47c98f921152574c53714212ade3e187ac8b6b2adc5fd8ae917e501d629b853300ea16d41e14f838a6e14cc29a8a2d06d2285a7bfcc1907422a327bdc53707ca0eec21f87c10f653dde2e8854306c9139629b8535142a13947b5c5e31eb71c342fd4f358f8e1ffc2d34f218036044278dc5330a4627b2783cae1007a312a782c5f717a5028e55d8455014611f478249778a6a195c266848908de2b844bb8bc49e0b00f45704f0381a629c277ec7cb08a9309629b83f518491f7629a84850cae0d443ee84cc95d323cc57443bd8a6e14cc1de4c2b830a3f1a5f3c60104b52a4e2748c0107c21fb4549879c97af14cc5114b4986c62fb2580c47906ae3bf422ac5330a6a17fc22a4ae595ca0e5c1ca8a8c95cb2f4c566c3a314e12aee0c2818915c22aec5d547db891612445f388f315c91d3e3a783f517ad1f263e587da8e9f30ac5668b010e9e1f243b18b491df715a424d4ee580ee01f476b43bb8a6e14cc1dd474f8e9e14dc612c5f7087d0d8629b853506c10ef603683bc952714dc29987a9077716b41dd474f8e9e2a4a3fdc7c30ff52b365eb8b4915261d3c1fa8e7f0196034c6128acc9cff14dc4818e7f08813a0629b8e80984b1d3c60183df07e6029c0c28c248e9f0e8c61543c18b5a0f02070c02900c500ce2c380470f3a00cc7678fd881bf038406f80e30e9d3b1e82289d89d773b248278ed69d73189c31684949d6b0c9432186f696cf021c5b34e9780b23a5a758c31300113aa6320867a9d1b005c01080a49c8f3ad40ff4b6b9c8e39341c88c708eab3a345b587549d2f165c1bd4e8d98ca31641c28c5a9d0f192425946138c26183c37b4e81920610fc73fc7c30f4139f630486070ded39ae0e482ff011605a2733c69305d139260e882fb066138be086810f01852e7e05b8f04973b2e7c5ce81c48c7f18fc31e85649c271c3c1618de89c171904701c369107206f42134df584aa356606385ef1ab137a618684509bbb0da47fc406985fa25b2033c0690002019a6ecc307115d36fe087809f0325366e2c986f69ab707941224d59884a3cf41224d5583a20cc26a8cf7b0661350610e8d589a5f00dc77f8ee5020519960e886649a4f3a8423b8e969a332e0c75245d98d0e042a0ccc2211ba9042e17682070e0a176408582330332067c7f8410b8ede1db43c2879105a2065c7ad41058bf60952001c0030095001608580050209345e04e883499db0d2467642ef85de3e62687c9f5137e0bf44a44abb8ae22aea479c18511e528863808a2097e3191c5f84b9185622e425edc69117b52d563268b5490971a5c4254d0586163f723a1c1e30e85340e1fe83e51a0933b62c7856499370fd41fe83e51a2d31d61fa83fd1a0531b61148da298d70f9473344e189c228a47e589189897101c79048f9989623e262ec5b707a9312e1158221044e332247cc8f9199e087467548f9845223e245cc369117111b64178d83090e11b46c4442b9d7610aa61ac13b1e0e0caa3f3c7e70f41143e2878a22980715ec01d8f8897f311f468c4b839d6211ec6c84975970625d46a44b8388f212446a04b5d8ade0e44024859c833b04040ce48f9844608ac6d245578aae23e25acc3fd07ca349a49dc42d1435112e49d844a95fb0e741c38ea8843734446e8821b1c811c7e1878f46809f013c38f49a581ca))) (q (q (ReplayFast.packedGroup 6 0x288c60c848517a503e65f1838d1505017e051874f0a6e14cc29a84b701f2132c02f8a2d142e0d4424e8421154e108c36f85e311ae06bc51c843d13da133c4918a3b0c3e139451e89cd061e0b0419f43518996028c3a781b1982211e45e94137837a12d202fc0a30e9e017c222805f0702132c051874f17a62a342bb848b1526307a02fc13701f215f429a805f03620d342158351146a22c43d54351826e03e402f81b10856178c1a6857d08fa16d429083510e521eaa23ec939036110ae29a8ed7084206dc05e849d11aa28d44f48439140227fa0d8c05f026e03e42be873b0cce0d240d88ed70d2a06dc45886910a0506c609b80f900be1cec33383e709961d3c373841f162a140c0d5842b13ea14840d889d8885703e43738503162a04dc02f873b0cce0dd41f3842b087a11f429088e111621f1a23ec5e30a5e023c3ea442b81f21b9c281815302ae04dc2f1805f0e76199c1ba834907ce132c3a788ab148200942908a07203e10ac5e2847d15c11cee1f38535146a27a434885210a0627fc0db84371dae178c518405f89a603e43e681670afa132c09b87c9096e199c1a4873b1dae1a5405e888310e6211421c88531112017c29188608e7703e409b87cd0cce128c1a48167099615f40cd86e7162a1cec4418949134e125430c890f04ae0404616473b8afa132c09b80f90f9214143e681670cce0d2425186e7162a1cec34e852f0a060dd425b843d0fb61f1c439886100be214a3e3c15302ae06ac1a487c700491cee2f186e7033622ac4db8955092a1cec49347db8dce066c42288bd1186125445d873b8c32040439d47cd8afa03e409b834d09a6127422e8421154e178c24a8883108a10f445547c987ce24e42dac42108461b9c7e243e789f613f43738fce826f028c3a783e7026d017e28b805e87cf14dc29a8a150e9e132c1f38a1d0c3e286c26789df014616d424e83828f5f3d7459c405f8202017a2dac5050a6e14d450a874f09960f9c50e861f1436245c26789df01f212dc2da8523129a04040b3805f135d059e0ac882c80bf06840cd81a505ee059c02f8f168b6b14dc07c80a30e7e27da1f3c537099603e4051874f17b61a4409b852113ee1ebc28181530a6e253448b85b502022f0457083e7022200f455847af8a6e1d3c05180f9099604dc29089f717b6253448b85b502022f0457083e711e62ac2265c533144614dc508857d01f21d5c26584210692226434a44cb8bc61b9c376857d01f21d5c3d7889913c6226c5138495086e10f422e89f911a22f942818619017a0dd40d5815709961f1e04d8f1c8f5f14dc2998a111132288c44d83690d2a2f943d5c45d09291d5e29a8a1e80bf0e5c02f8bc107ca0eec3dd8b210e8f1d8c4bf4745861e0cfa39fcc0107c22f4a2dac3f308f20fdc1f084910b691cee12b8c268d2b108476b849d06e606dc2cf85028ccf2f94210459f8d2a1a5c2b241658bc63b5a07cc16501f2028c3a78c1f17a60fcc24589f882cb05941e280f901461d3c09bcc1f0a6e04dc508438397da0e0c5e944e58dae066c36882b30cce1de4811446f817a109a0b2c0f901461d3c2998a23183e04de2458bd281f314cc29a80f9026e28b429b853517e504de051874f026e0594274844587022a345e98c11005e15dc580416581f2152209bc0f90a6e14cc29a813702ca27f450989e7086e10e4517898311a50d4629b853513fe28544f48437087228c44c188d482cb13a409b80f902c906c61fa83fd178a2ac423e8ae1007a30820b2c0a30e9e14d46088bed17a611e41c189e0826f03e429a89ff01f20d2c29b8535026e13bc0b28a1513d2106c0d88351086e28c21a8c535113e15f429884d10c7e2cc20d8c0a314a905962a983cf06ed04de07c85330a6a279c21b8439145e094446940f986a211bc0b281b10b3e02141ed840707be1d3c2bb80a30a6e14cc29a892301f20e5c3f68b8d13da1e7446b8f830e2e01745a440f98a6611bc49181b10b3e06d425b80a30e9e066c0d286d1088a127407c8a2308ce124409b873f103e13942678a3b0e8a2d6c1558bf11329139629989ed070629da0d8c46f069615f43a785370a6614c40d681af0362228c50b84e50cae109c2518f8306e6288c248847915de05ec39d47458dae066c0d286d11dc11cee2968f2509b5195e376841b0969139623785370a66285c0d7849d084e178c51c84e5140614ac21d81d311ad139623785370a66285c0d7849d084e1d3c32b84cf09ca27b232bc6e70dbe14cc5118a3b0c3e28f429386c3011e0c3c0ec459f88de14dc2998a17088a12742cf81c10dea109a2cfc46f088a03ec250849d02ca141425b80a30e9e14cc298819b034a071404088d91446124427289ed099e248c51d861f147a149c5e88953136a167c09c82ab0c3b0ac477889948b3f1b5c29981a103361b4439d873f0e8a207c0b38f630cce0bac4e682ab1e8d13961c1839714ed111623780a30e9e11145eb446f8e9e028c1a884e9088a1d3c051835108de0fd44fc446f89d214dc1e284451421111e00b8023022110ae01e836187fa2ac21a8c0a317a505962dd85b706a213a41e583cf15d20d841fe83f50a0a14dc2988165099e277c2158a4d1671059625b80a30e9e14dc29881a1033606943688a1b0c3e2874492894d122e04040b287470e7a206c09c8b5b056626344e383250c9a) (ReplayFast.packedGroup 6 0x1c2c38489cd069628e214ac37306ea20843cc88190ef601d436d8533033606941d389cd052a0cba1d3c0750a661c442e48a3886eb017c30d86d70da2198c1cf8660852b0bac17e82f112a626d475f8ca704ae0a544ca434b80be186c36b819b0da217dc1a5437380ea152436f805f0a6628ec3388e0b06e90c5e210847d1dad07064f889f50b8e276209bc137084d01d603a831706e607047598a27074e0f144fc843708aa278a1d3c05f0a0a186c36a81a10336054c4fc85230a4210344a78a2b01120bfc1d3437380ea2f5a18bc0750a66288c0e08075062e0f9c2da8369093a06c44f14317878a01d426589f883831d5c03ac0750a6614d451681c109960c5a0e0c0750a6a070451a8533145a017c30d86d50342066c7598a3105ee171c4ff42f78a0a0f14291840d12a202241d382eb05ee26cc0ac816708ca0dca1d3c74d0df90706299853500ea28b402f85310d220e9c20d85250a4227fc20f84451dae10840e080bd08fa39f47a28b6d1935111629a83a7113e228447a441f927a14cc29a8075145a0e9c20d852113fe14cc29a8a2d079e227c450805f0c5623d42b285330a6a28b425785930bf6109c51880bd0876235220dc5330a6a28b434886c6874f14cc29a8a2d0d22017c35f83a7078a132c4ff43a796f6182c1f3438982b20dce34d82e4862f27fc1e28408832b0bfc22d407580ea06f405e8195062e14cc46b8a3b07120dcc4f643898c82133c41c4317832a14cc18b84c912450c5e2998195074e27b41b4805f0c361b5c299819b034a1b44491841b132a0ac45ea8101062e0e244a9441b932203ec15d8ef0874f065403a8533017a235c1b9c43d1d6628e21a5c3330ef219820cac34b00ea06541b983a7017a0eac1c185fb077b2764465843b13e10e9e37284a708f90dce05e81c1037a14c437b8373083a0da40a985fb0faa27621b9c4b509ea10821a8c39518050d362fb835117a506561a583c508420da41ef8195098a136c1a88bc8832b0d2c1e2842100ea06dc50081c10a62017c73e81bd0daa06840cd86d10c82065437b8697069a12c42758408869b0dcc1a483c50c3612741f3852308ba0ef21a5c075037a017c37685eb0bce107c25984b5069a182c1a584cf0706220c1de434b8dda01d40de841f09660eac26d40f98756276203ac45506960e9c03a8445093a128c07c8ed7078a276420d8bd30bf6131e2fb8a06883714c41ca8c1114aa11cc37b84ef183d03e603a84db074e1b9c03a834b088a127420d816707ce2c542f3834900be186c36a81a103361b44263852101f21176458885310c2117443940f98da2066c0d086d500be186c07c89f5121e252422e89a689cb265c4e740f980be18c467680f9072a2b32263c8891d7214ba222c423084e0f1422289d8869701d41a584cf098d0d2e27283a700ea136c1b484231da2109c1a588ab0876023c422434b8696195c27484ca86970d2c348805f036a128427f86bf11e9139626383691da20f7c78f44cd8aa2158c31a44cb87f21332263c3a700ea017c0a984c70cd6132c257c53107f212bc37b84ef099b0fd45e644cb8bc6106c1c183d113e1131e26d8074895f0fd4526445b8a2e116a22ec51705ee116e7e48f7087770fd474043a7874e0eec76b842306d2178c2f38533114627b451c8ced086e10f450188d7081a102404e893d0a590eee1dd845586d20eaa222c41b070713341c143bb80ea0e9c26d834b00be14cc45189ed0776109c1b985fb147210dc50183c7077b18c42b243bb91460d2c3188494874f01d402f861b0dae14cc0cd81a50da2182c1d3862909b50e9e25b84cf06d2248c51d8ed1132228e44ca82b117aa198c080882112a61e648118389939a0b046f440f980be182c30685fd0e7e14cc29a8c01171e3044074845b0f9e1ed41dd407580be14cc29a80f90712179c2f185ef074e17f4306860b088a0da420d89ed1472248c21b84c717ee301c5c480e908b61f3c3da8075077a2dc42718ac0874f1bb45d183690836178c299815303620d4478289ee871303e4299842706d20dd60d889ec81f303e476b8427078a0da42fd837517922f4c1cf85f713e10dd61fa837513b103e62f18389078a106c07c83a713e210ae4ec83d187ea3c121c4c15306a22f045e48bd3073e17dc7bd435186ea0d441dd8c01165a17dc7404375872a0e4c60c43518f521e743d987c1184a240c5a1415387ca0fd45e041238dbe1b7470140a382a6009202fc05f076214dc051842b13bd028e1a8805f0afa1d3c29886d102460d34051845d0856220c4f1849506ea129c1b9859f0aca0f3c2128ed712c606dc0e080bd0a021bdc465838913e210ec4ec8f1b140227d430f89f30e1e26fc6878d550f2217043b68f9c871314c4347870d13ea187c4f94375892a108421383cf037a3a1c2b240f981f20e241c98bbc8147017c0518c190a6a27a41d080a3151906c60d88bc9072e2a0a0d8c3a1072629c2091c5350246028c3a781b1143d048e1a8805f088a048c37686e708364034258412386a212bc0de8ed707a2048c02f844506ea0d24051874f182206c422a87d10f46028c3a7842b17a6220c2bb8357004e0092257c05f088a0dcc1a483510afa12c4372864508fa3b5c1e785650856220a23ec1b7083a140a222c4af095a06f437684268857017c0518f7e86a314cc02f80a30e9e)) (q (ReplayFast.packedGroup 6 0x346a2b3cf5f17d51546318857c8a930fd41f28dda8a8f1bb436f868087a703041e945358aea15cc2b48de28a3f1c2c57c44819afe12046bd451d8426083c2de82e489ff0ff467144eb87ea13aa27ac3fd07ea347a277cf670c4913ae1f28e90899710bc4e344b380720d521ecc0bd01720f6212fc60104bd001e2b68006896315b42c38a3287a70f4c76b44af8af6151a256c0bd02c911f629384108187180406143bf873a0efc0b0445f89d203ea22ec4f102b5116e2cb82011de207fa222c5bb09de0f6a215c0870b7e084a20fc61308cd106e278816f0a550f9e30584e908cd0f4610780c11d750f361568fac877b0ef45b79029157e08a459a43bd843a2cd21ddc53b1f4d0e9e308826c87070c7408b875286eb249c489842d122d0dbe0da82e486c71bfc0a0851112d90d863498f2c869f149c758434d841e01fc79b434b8c5e19fa18bc3fd07ea348217bc1cf1f7909764bc8a9884a72d7c0e241b1845633320d3c2fb05da26b20d2c5cb0b9e290a0d0c1e71ab5066e192812116ae065632182a482af098c15041538296062a091cb1f11de08a458f40f9839e074445d40c38b0e0a3c2d187f71d9e1dd40f9800b04b901d603a8b3c809f077c027407581862ff403a8bce818722dc10e8b7680eb0f846018397151101a613b8ef080bf048c02f86290a6e01a450880750a6a285409184cf0c82094c1b780c3129a03e4448888f00be186c36a85310342066c3688565122e04040a98a4715f6065450e868f0bee28620a9c9171422253430d862f04fe2874340845b0e1e0bf44e341238a6a14dc0348a1500ea030c4a680f900be1b5c0cd81a50da2286c50881570246245c29b8a11143614d450a861b0dae066c0d286d1020206c426482ab02a62bcc4c682791de1055e30d860d122e069c0d840a382ae028a129c0690a6e094c1c189de84a701a429b80c3129a14d450a805f0c361b5c0cd81a50da2094c3058607132212b4508898d122e133c50d82b10361094e03485370186253407c805f02460eba0d8c10109922f520a9c2ab05620ab450d89c70c821c3c34041238a6a14dc50a861b0dae066c0d286d1096e133c50886351436245c0808bd505560ac4159898d138e19347788f23061e09e44d782f315b9030e0348537018606c41d889de818714dc0348533142e030c29189f7142203e4448888f0a62048c75b89df14320d3c52681530ab61a5c3d7415380d20d845348152824714dc0348533142e030c29189f70a4a03e429a8a1500be133c31a855b0c12182c58a8f0f0245069e15582b11de22632091c3fd07ea2ac2061c0690a6e048c20880690a6e14cc0ae86d50342066c0d3808904a60f7c04e88cf08120bdc2ba821d044e030c4d78f3d05a22dd45b48b650f16060c3998ad901aa12341cb87ed0fce1472061c5350a6e2854448888f012e027c7668533142e212c298869b2002117c50880c3060e2ec45d5848d15b90bde29a8537142a223c2998a171122212c04b809f1d9a0f7c29882f70d36400422f8a1101862cec590848d15a1030e191809f012e345c0c180c317d222ba17bc15d0a663cf459d8b21161a088458d818315a2123401c851d0fce202a129c53700d2048e26589f681f303e403485370a66285c09184cb13ee0f3420880750702094c2fb8c1f16862f4c73f890301961e8c3f4853305ee3f1c2e48afb091a146a17bc15d0b92147a129c0f900d214dc2998a1700be048c26589f7079a104403a83811122223c29a8a15143210fc3df87c10e2e1e7c129809f052a225c22f802500820dc41b18bbd1d022c9a14ac6db1f65094e29b8a1913ee10441c08567129a0a544e3825301423f1c0138355122e2b840808a10852b14dc4a689f70822022414a863314390a5629b81a10da20bf44b685171421048e07c80750702017c2a680690a6e14cc50b861b0daa066c368850514d2048c1fe89f70a4614844a68295143a271c17e8d50852b01d41c0854d01f201a453481230a6e14cc50b894d052a286417b8a1d0a420f444fb42f780d214dc03a83810a9a03e45348123129a0a542e48a18852b094c04588ce82472b1c54d8ab10bee0eea07cc05f00d214dc2998a170c361b540d0819b0da2054c4fb8409081a148c28285210112253450e82ff0e9a1ad203ac0690a6e2b944ef406983421b4403a86db052a03e4034812303620bdc3848711137e0c5c7e881530a0a27644fd840d1292343c044896c862f017c17b80f9036201d403481230e2226fc38682950c36066c1e289d9099613a477384c50ca50bde07c81b100ea01a4091829513e20bdc1e2842a85ef03e40d8807500d2048c4f88153069904de3ea83bc80d314d403a805f0da2066c0d086d5052a01a44ff84cb0d76173c51a40698db6186c7ea83c513f6141435d840d12a228d404482f714621c4403489ca81f30a5403a86df0db6017c33880f9078a108418b849d09a903e629a834b13fe04dc24e838301f104de02f80750dba1b7c33881368697017c03a8671052a1b7c36e84cb02a613a409bc4db09aa0da409b4295852a0aac2998535145a0d2c1ba899506e73bc407d8ee6869701d41b98295069640da1bac53300ea0dcc14a82af139a1c2c1d38a3c869714cc29a8a2d05561b7c36e8369026e248c07d861c852b14cc29a8a2d052a11544f6429586e601d42998295147a) (ReplayFast.packedGroup 6 0x1f2444647db8fb6093c455480d801e0bac0d082071fca0cc23edc7db10891fce02b87f28ff30f6c2dd86c6820f031401240018002002c083407980f23ca22d3c6ed0dbe19ea2d2c09501b5167e2d3853f0b49163e2c78d9a86930d242cf40a38692028a0a9c34902a51fd61a48f1282970d240a5463f869218fa3ecc3491c5d1f3e1a48f868f8f0d243fa47b5869224023c4c3491e911dc61a48ef2892f0d2424b47578692242a24ac34909291cce1a488328dab0d247ff46cf86923f8a35ac3491e111aa61a48ea68d1b0d247ae460986923c922f8c3490d1917361a48eca8b8b0d247664025869200922b2c3490ac916464278859020221e2299c21d0452337a287ccc70446364a266c0e30c021d0a260c1cf1869039e073840c897319042678bb2895b06e436a447189aa0eba178c6ff05e1116e02c845a888f1f6476342f384760bca135c56304d5055e15e8608824304840ab43d38bce0f4a1b1c31d15d90cbe19485f085e716e477b426b8c8e09aa161c5150a1d076e2c8890c833f03147d841978e061b3a073c4110a460f72007c1a1033e081c0cb81db03ce0944422800f11123a340468cea801f003c0cb87090586039a0cbc19701ce0cbc04e80e705e63b042608196865f076c0f381a1033e081c6d281e51c02065c065857518de011c25c859c85e7039c0cf81db001e06842b1802303ce14942338899040e23e471f8e3b08f606146ab42c38a4e3ed20edc1e903ce003c6f881db05da21ca0edc87d049a076a148c0bd1dad076e0cf82ed10fa093c0cb419f83d2079c0078df110e5065e00780e71fda042a0a2c86f027e2162073c0e703d2079c0078df10342081c439410b834208bc12a40e783d2079c0078df110e6218407381e705e6032c63781e71b4a079470087b51c75039e00b802101421ad2007c02103ce005c007853304a20cbc06ac5c91155003e161887d03420a4410381e7088e0d8c47c809d065e042c35485c5011207a47138687099a20343cb87910e661db43c18fa51fea0b440cf819701ce05140f38da503b6228c41d8845111e03541e2802d008e003c71e436383ce23e41b18e8c85230a44439410b852221cc08584470342079c1038e4303ce111c0d082071b4a07a4713815d065e158c01188f90b9a06146ab80e306c63a343fc8e3b08e238fa1b1c1e7065e173c47c85c9013a0944445410b85220cbc16181a10042079c00b836310b2215c343810b10c61f1c47c43638522111c19782c30342079c3ab886f040e04fc7fe8e430f161e243a587711cd61724420887f095a0d8a3abc291065e068450287910f063ff443944ad83ce005c2568c4b11f10d8e7d28876852307a40f382e1029a1de4197829105c70b8c430429183d2079c170814d0d6a02243ab82910ef2111c12883628eaf07a40f382e1029a008400b8533814223e2171c51111450a460f481e705c204f40a682e30ef2111c19782c303420c7c01081e5002e21ec43488590a6614443e7884101421d5c045873b19c20a4467c47cf85860cbc12885c910fd1ad60f388f8888f0cbc16181e903ce0bec17f87cf0d6a2162197c2c303d2079c440832f05da0be443a86b510c90cbe1618881088e0aac15d82c510da215445a81cf0e060cbc3ca854109922272223c1e903ce0684416820710ea0b840a68446905b0b0c44081e903ca079c7008e271c5a0a3c43682bf116a0acc42a480d9aaa2112405c6ff1aaa281441f42bf83d2079415f86c885c707a40f281e705c60b843728b969007380410e8d96899b06840f281e7040e0bd470042c3858207a414282c309991f9e0d6833e8587384c0f482c3088f111c14141a190ce092c455824903411f7e37f8e488fbb1c242fd41a1908a219c0d087db886a223a1b1c7db10c622cc1b188a48fb71c142e48865115205044b647d183a2408a3e7c88105ea21ba3e6c89510ba21e444e808b06c51f2604586fc85e30bc46aa41a1818e17bc0d047c784a202823dfcdbd043a38b23bcc1590ef11eee0f481e7061237c23b3c2b91bd1195e37286dd0602195c17245418c72045c39e877d103604e45c8866301fe3faa12dc3111e5907ce023802d03e61d6477f85410a7e096c3b38fd883e73b3c3ba81f30a8a096a3dac57b072e13b23d9c2e505c21ebe2de84e28f57150c353466b93ea252428889ec8b1b123423d8e7888db360c417846d0cd5013e2c6804e8ef7142c28b8a3c8ef307a40f3869b05d11d5e0e581c910811d4e5c6818a8ea315dc1ab47119b860874719434986921c423a7c7071d151c4638888848e9b0e74727473f8e1e1c3412a473b815e1d4473543038606114234ac02f0d290abe31c82af0cc51ca60e79022833b1c0c159819c86930d241d547118692195237ec2fd06c50b3e7f782ce8daf022c4b646d583761bda368c2291ba11b2632182a28d6b053417043c381ca34ba007c00f0f760f0a1b7c26105460a84372836e82c30f8460140338066058234aca7900c919ae6c5847b1d55199e37286c288db12dc236465783560cfa329c1d506223d1a322c261050918960da81ad031d1876756847b1b1918463088e43043a374a308c2270d91182e2f184208853031c214460984c20652303c24b042517ae0a4810d031d171e4ee828a8b7f145c4a545b58ce21c4a2d1c015002605d40ad43fb8c6219fa1f9c3f307f6))))) (q (q (q (ReplayFast.packedGroup 6 0xb0e29c853d08ad072629e80cd00d6412c2b7859d0eb6032c38c85a10be618520e1c11f058a07220dfc02d1f45047e58b8a6b038606fc29d81b303760b0c5ce831909a9000e0258003023e412a18cc651005a012c0668fa3073a2e52161c6e10a761bbc25b868109c1082e2bb8f64821304d4084407381c603941f48072828f2b8c1f48aea823f3bbc0168a6e823b19f40e44109838606fc0d981bb028d03462bc8940809b17fc300804d166501ce29d8539170a308c5fa404da0be2c4a022c04d00e6011429d80b18c5e1352039c0d1039201cc0df81c3036606ec5ce811d00e6034408f80b1008a1b840d9810880e7034408f804d0006077c02580cd0162186c10583df0a620aac7bc82c3179629445428341103a15b4023802f20061e743cf906b1d9e1c640e68adf160e168408b8639015e1c045ea866301be207c40c871503521db40398f2a8587034408f80b107620fba0e4c53b09c1051e5ce8a85025e2bd208fc0b114510476058891882330724508410985661d144e440d1809a18bc02240b1816211cc23b86e9008a1b8428286c7009a0a0457140b18dd2011437085050d8e01347768bc7091a02c2019c04b0066000a058c28115e1013602285050dd21b843604045808a02c40268a2a816314e43bd80b10a122562058c5390ef6254a026c045129e14e41f5404582320114776804d0162047457a846b15e102c629c80d10162288a068c331062628aa058c045066206fc0d9827d0dde09dc1528307061a082c28281bb0232063404e82eb0a7614c429e88d1139226c45088a1f131e24640e683190dfe35540a380b1023e1c8a026c1190662011413b8eed04fa14ec025804d000603347a886510586034408442c3837e1bbc1528b1316662c5c23b828f131d042601b8fa2808b04640268045005600dc5314045882a01141da833102ba042439b88130c4209bc161882882131b8429d86ef021213541a3826f0cf51056022853b082a1cd43d1841709a60ed410583df07020d4c5ec4415882a0ed40ae8109082f00e45ec44158a7614e406e80e508c6305a1dac119009a123c2468bd8808b0ed402243ef8a7612ec25f8a1e876b1b843778678868f14ec29c80dd08c6166a161c5fd0bfe18047a78b86808b0cc4022826f0232057429d84e1183a2bd459b8b8b091e15e4359404582321b8429d86ef0cfa138460e8af5091e012c0228a288233046419885391446060c77a82c283a30c6405887df03a21c8a08ccef501fe0cc417581bf0a761bbc29c8313061a09ec13a82a5068e142451689cd1246265437f81cf097a046420a4347868e274c495899b055a2e6a198c3310a0a06cc0dd818f1dea082c80486e1076a2ebc22683ef14560bec3588417139111363708539147a0bec35889cd082f305c13f8de887df14f42848a1d11c210d438d8a40876b14ec29c853d07de285c1da8a1487df0cc40dd8505041640241a381b30322025c29c84171446234426f81c9089a1ab41f7444d837614140d9818f0dc22eb435882f505f630144d889c904fe0c0a20bc3470a72142446b84350e3628e21f7c5050de614e429e83dd1eb624bc20b43478a7614e451a8a3d089a28aa198c5050dd21b84363431f886a2842171c2ad13110b0e17182c3116e08a41f742c384520b0a171ca9d157a087426f844e85872cbc26f8b328417082c16182e285e3094422342e387f214e415cc2b914050b0e28286e90dc23f8215cca0b0a1227e2035c047009201aa119c0111731082e29c820b129e252c2838952841714e43f282c313f101a613e806883e70ae432b8f19054a1b6c3f341c9886a289a0a2c6310c521592085c57b007611e42774023880e2aaa00bc00f00460c3c0d08017045e3edc12a4023804622c206ac2330da63e5a011c8450046093c06a4023828a1a7400b800f0216072401183150ef20b8a011c00f060e141400782eb034221f4439802303a21bfc1988fd50f2221ac45141c98216051400b81c903e6148c7ea8eb3002d07ce43e88a303a21bfc00782eb06621e443c181a1060e3fd443941c9802e2184007869d062a21f400782eb03d2079c37f86d7027a0ba436d8eb2828b173c444411186fa1952074c6911689008619a8254802f1f6c00780170f760c4c4478845001e0bac0d08873040e3e943b9874b0042051442c81c9011616440b14021908a074400782eb0342203410386cd1f4a1dbc3c28f97027e218200bc7db001e005c18388b10042223a011c1a1040e02bc2e982f08043211443e887303a21bfc40640178fb6017c00782eb03420c7c2b181e90046008400b80e910b6216443285db0dfe202c3c88793062a02843b6881110ba0b243bc8b9f1f4a217c233820b0d0a14243f88837044608742c58ccb068e3352074c7db108a003c0d0856303d2008c01081e503ce005c0f9883d062a028442a889d02220b243bc808b0202119c65d8cc1197232f465b8cc3041603a430285870ade1d0a0f9c8450fb61f2400782eb105a0b243bc87cd0ee61e5c4058021002e028442281c90fb60684057805f063e07a4011887b011614440a08b9f1cd61cec427859102221d2408b8cbd196e1cc40f988228f9b072400782eb0e961f3443d808b0a223cc23e6c00f05d6079404586fd0406214416287cd1da6229a416c315001d1f26422800f062a1de442d889310ee) (q (ReplayFast.packedGroup 6 0x86c10f8cf10432335a10fc21f044a36b23c4c11709810ba63c48fe685af0c5416b82e8903f19f426a481d8a5a10420ccc199044e066410e8e448e63060c39848198dc61bd42fd46cb8b0e1b2c56f47cd8f9a08741138e00902320441d183971cdd204e36e8b729023320c1ca8c8a901b22b4708480b8aa60dfa3fac31505d3098417447f3843a08a467a47eb8fd6314c1108c568fd708741138c6e833306646d847e780ea304a16ac17105aa0c52398c2750e611f9666b82271a2105560aa83148c6b152c2aa86348fc70e5c7fb47c9872e1f223f0c3150fb709bc34d47cd9b2608846cb47c9808e24fa027c343009d1eee61b822918a91dee11382291a011de666d82231b610ed619283b48ee731841148c3e876b04a41da8ef08edf1dbc1118c6c8edf333410e8ce8855304a432682610551069e0d3899f05ea27123b2c7090d85107e48a841f11e223fa20fc41f13851d5e28082a48e931d2418a4079807a01e23a6c261062903f6137827b01f91d0e32683508cdf2ee482045a38dca1d0a279c66f06310b7616e84f30b451d2613782e88b2b165433d864303fd1d1604987f485b716f416d47438b82140234dc69b161d02a60e280a88e7705c40e283470022029239acef118150b6e16d82108e630ba418a472f87923b5a391c4a309a90e1e1c3841d00d51a4616386908d6b1ae435a471ba0ce06bc5f4855303750b5e37282d705491bee04783148def0b4c77846f387560ec42678e888ddf190c15e874e8dd312341ae464986ba124475743bb877619242b246058c0a275a370c3911a4511364c0844d13a11a6634c85648daf11ec2488d2c8da7070c07a8f448d9b32fc662847919811ad635e8072883f107c158897c89130b640b883148907121c24484831d451ace1a6837a8a03192c32385648147028c28046b189463a4a2ddc5bb00e519ce0a282868cdb19b433980728acf377c6a1848d1bed047e08f817902da159a337c2d900d517f6337867700e511361588904826704cc09a85fc870f015c226438596d60e143a68c72870b0e141c38c768d431ac43508c948d631a841c68e848d430e2c1d18c908d2318fc33d468f9dae3a5c32a4685821a1b52061c6590ad6030a33ec3ab094a0ec233cc49f0c9d188676d8c9a8c27166c372874e8c1301ec3d9820e8c0b40ac4c245ffa082397a099cc470266324a2fec12f1ae5176e6408d671cc5174e09790508b8707b43c0806b0b9a06ea2cdc62f0e0e1b0a2c8c1b7035e063a2c7c6e50db619ea2bdc57b18b20e8c6f1457b872a0e5c632453f82fe05cc035410b805e011c085410980f604247e3410b80c62a04393853f0b85042603d810902ee01540854567825601aa2b1c491095d14f631f80908a7715b45194539808e161c3f54531838a0292077c0ef0049148e06c80d700d514462ba856919b514262f886c089ef2d44143415b85aa056a277c5790935137e04a8024897f10c452044bb88622532233c467043a08a467743dd8b760f72255c4f7095911d650e843311c111ae1a4850088cf334c1118da888af36bc1118cd8889f08746e0415582aa0544012444d89563ee220fc2ad0566262a0afc15f1e29105e36a80da83e7098418081f2882b3d5c20643ef8af62d821f5c23708550efe02a805100d50ed616f806a875315dc7b743a789221f8c797875086cb05ac035435d86ba0d946c4848b1aed0d9623984751afd0d766c28d8e86a30aec3ab412d825a058a001c0030fe50d36001858e868f000c2b343318006107a129c00304a50c66001834c8587000c1d3419b8006066a0e2c0031ebd070e00186128377000c72341b380063ad20afc0030d41051e0018b38823f000c7f9411d80062312085c0030d6903d600180f48213000c41a40cd80061a3a05ac0031e990246001860880eb000c3b2407380061bda035c0030389013637d8bee809704042648908808b10947dd403380061fcc1bd400d91922822001c00302be01aa001c04d001a000c05a400d80d600341ef80331ed2300c5e540338dde013415586e100060472006c6ef009a0aac37080030cfa01ac02280750a7614e427085290a5630747b4815d0af200340848af5200e002c697400d8d3a3bd46048bcb0bfe042a001c04d000603fc0198347001a01cc1fa8ab280670f7c035804d009600cc16140738066003455940038122000c29d838109a63da2001c04500ea013403581b3037614e4001857b18060f7c294852b0d7e05740c58331028e04bc0398d2e800701ac0268ae3025e000a048c3a100d6013409a800280d7298c026806b025e0c64025406b95a6012c531804d019a03fc0068a9d068e2c8c1ef83bf006619645a5404d81222c8c0358091153a298c0e1811f06a2194433a804b001a2d2c1ce804d0922276a1a8cf51038502460af802d0386012c0668f5106a202420afc06b02bd0d461c086511f450d1e02280750a721cba18ccb230ada0e744d28b331dda417c5a5820b162501ae198831914f62f0c59783970af6012c066806b2096300c2ce875b08762eea198c04500ea14e429e835c8633012c18c8a63164600bc1cb83e10ada0d543cf871914c603341b2431985860f841a842c3819a29cc0e4d04b0eb61c641b241c3838607245e58f69150a2cdc2bd83a906b61f842768c0301a60b0c56141c9966e2a147b481c90095) (ReplayFast.packedGroup 6 0xe8c1cb8e56880b0944202471d8aee1c72202cf1d11cd100e2018d1f07fe34ca201c40508063a8227dcc0b0405130e6498dd10986203210ad0011e7a085434b84fa886310c44c647798456336a1d2c7f30ef10e3e44983a5071e316a3c4c06b01e6020a374c0f90dd20734463472f885623e2390c21d19ed1ba607c89048c93087471d463b8afe0dfa2dcc8c710d2273a2bcc63b146d10be468842f13f114364f58578831f28ac2868a22829305240c740c980ee03222bcc86511ae1c84710447788ee39a2289c8610c3e046205ac0b503fd141e468842f885e284210bc5070a2628f20afc15f0465020e041821688a7192428286e8841b15e422940bf817e083228fc3050a3d09060db8240848716e412140ef83d203ba2a0c01704a2221a158c2b10a811a3e1c0868e8d231c3c34845c383ca170a378c07d0ff118161cb893e8baf0ab43c443878de20e1a2eac5d50bae1fba08cc11911a1153e488872e829f053c2a78f4a865f1814197491186da23fa122c1f90489243655081bd0d15242e100889104a9242622a84d4920f2ea40538fab04d907d60fa82548487090c5f44903876224066ee84d4833f07ec092819e8b3314042b2849503fa0dac2cc47718a021dc2250c1fd0405127e1d59041040511ae24a8ed6829f3ba40a7846a81eb128424f80f491ff0304213472f804a03043974337866e1c4a467c8cf072a0e5c65a407f80fe014e02980c882a707540a948fd84e20e220c0c181075523de0178039188511ae7a58ee90aaa11aa42ac49d1d25041e0838854831706dc0d7818a91330e4c44c48cf99460e8c7524869886a271a216c8bb122e10d4493410790d2233c21688dc8183030408348f581e60b0a1c9c3a107260e7c650417b82f605bc03548f19992034c62948ef90120342472c1c31e9513f60a784fc8c4318844fc48bd92aa22f421a894c82ff07b43c0817f02e60efc46c4531814e043c0bb853091b305fc0b9834691af34647b08d8708f235f21c8caf715fa3a3c1c88ea48daf1c2414a86c28d9b1b3436b8bf91a41235638487b50bf522a602385871151234e0698538919308bc58148c5918a274c17f8944918b0bec17c89588b7f16fc50548c3879e14aa45bc5f10d8522d600a8aa291672fa427941678d3610ac0b348a188f222821c2c385043a1d52176c1750a5d0b8e17189c0824f274c17689ba818b094400b882d1eb5016e09380c500b50cbe197893111ca0ac44a348b197fe26fa302c2ff05f21812457c12f134922b6125842a8f7f270448e8a088f570d543d5853a81db03b43df48ab98063972447c5730d4e3c9a17ac88f120e0bd447b48a99e861682453c4cb1381113602c844c914b0fd463548a39222342a1bbce9706ed22866d5822319a90836106824481eb03d403544df8136137a44fc5f70b3d0de60c180a686ef2d541bb83790b260a9a44dcb0714a61da40468a66912317bc448425981c6096244cc899195e0e5464e489987460e5c74e487b90f6089c10e8e40912731841c88de68dc31b8461f4891818e09121eec07d07b9223e17d82ed11f922360088f20911733741118db281db08841138da281d7304c20080ed01d6148c7e3488986760ce416d903d1d923b14039829f09e52216079826c90e717244fa477b813600fa0d8c8730ef606c2440c07d081121fe03d887d84763d0243dcdad0442374243bc495052121d6387845090e734041148dbc90df075c387833e90db1314368486b892a1082199d0230666288451f47e59a3e08a46f14419942210644b346d18da21f92433c3f510cd21a621d8fbe8997132c463486787f20ff468e486592ea24d2431c56f0e43161c39048619482238421a8a1c90bf10b450846d184561b42425c5f71bc5203e407840c8f9f0dac1e38564830310947494175830205d403545a3886e1392255c17d02e201aa247c6ed0b450d7601c8f6c81e703cc425433186620d7424787ce83c318040f043d58b6e0f5207ac4ab01e9216e2db83da8b771c1c33d45b78b6e16ea42ccf9f124d19b624a846e812318b404845bd8b7a16e4336485790ae10aa10bc2df042e09b220ac5530a9a156c20a48579ff23b6a3a6c28b0e9a0a1a42ac8cd13ee10d45034817860e076225dc9490976255238dc9cf12aa249c40b8a408b4b10d44d74537892a109a084d0670211012e0e3804a83a314dc0e84153801e054a120c2410e350e9e01c83a6855f1c0c15744c98172169224bc64d092d02d60f680b481bf0c7406f419d89920672367cca50d9d1ed600787b490a3144c4ac46218a32253a241c3df0c410476812842b023a05fc204448190a2120c240485380722a2c1a948519d363a7c2478d78909f0a9465285cc8eaf1d5c0f282a08f9f11dc3748e98889b32943e743ad875a1132171c2e31225212e07b806a8dab003c36a45198a2a146451543f387e625aa198ceaf0c923a541ae40f581ea0cc2422c83d1d850eee1dd8072852f18e414b4841807a41c241fc263004920f6049809900490b8600782e1051520ee2e285228ecb1a4c3b246c78dce1b1a41cc10d021e009241bc1d3013a036a41ac703065920ce1fa83fd1a1920be291815582960552416c5df0bc205142d340b58f0202d2407c5fb1d66203a411c56b0a710b86087868484bb098417042259cbe32046de8b5d1cc9087e12e88ea8437))) (q (ReplayFast.packedGroup 6 0x29b2210c27f2085090e210824308451a0e11b82028cf32d3c2064667836a06e427945f98e1617e2266c0f3110a133414c81c48c9f09441ba8f8b0566183e4958a088bf3075c19f45d98452089c67045bb8bee371a280ca490a0115be35f85ba8abf18bc16285ba8ab708cc46c80a680bb002c02e8d2e875312441d4452588b6302a278cefb025e3bbc03344ed84aa0cd410141eb9b7607ac1148cfe83d707ac6b28dbb09da089c72a41eb9b76396c2788e0718fe0e8c023856f20ae161c82581eb037e1d643ad81311d9e1c647ec85a1172218e42fc8a5a88871fec22143f787ee034c3f1451d871a415a28ac201050d13c62788cff045236ea278c4f104020a12278c201050e13b60c18b9301d50af615e819489cb034c4054373896e0dcc27044cd804a07ec13644c38dba199a236c3f5111d113e262868287db113c71843e387c6089c1f641f783ee0952234c25508c308f4101445d853607fa218c3a3160507964af85f708621de2048c1ed0f02079404840ad815a3cfc6874431844e257a20cc40d080b10ac3b743ff9976087465b42cf859e28121f9c25109c90ab612889bd04a2216415689970862261a1eccb55083d0e3e36f86c6870f12341ff903a8387070c1dd846885e7149c0c941c184f623f205bc9df016e258a0acc5270011013e162804e80f30274075404f809e01e47f38b8d038201e40ac41c184f603f203cc079013a03ac027407980f2013c13d8fe7171a03f403c815984922e34027827104f623e4200851c81fb074c0c8810d021e1b5203cc04f01fa003c01e807901ae0364291807502b2024c41e81850b8a000c00484d509c20ebc0e041599dbe013a07ec27b009d02e603d8fba809f013c13780b901fa039c00481590012149407d82f282b3024c04c81e9058a05cc41d84d481fb02e402780fd04de05641d882c510d90566137824902b20ac6397840c82b312dc1378249011e0b0416282bb055624840ac872f052105661288f8b06ea23e42418333140e28244c487950e0a0ac207ec0b9009e09bc16280fd01360254004852101f60564179c3b1113211b44f1415983d2136c26a82f3075503f607e83b10172013c13780fd011e0b1412480d7098a0944473887b1dca3eea07ec0b9009e056407e433185f23e2a195c9bf05f225220acc26f05820b140048b6309aa14ac33e852302b2112a07ec0b9009e09bc16282bb0196002426d84d50a560e04100824901ae03644f589390cfa148c3c484f110061fac02384ed01fa24c44fc40b9809e09bc1c780b90513027407340b9809e09bc16082c501720a2410088c504a2032c261895f16390a2616088c5058a013c137838f0172026c04a81e90512131427083af05e717141b8802501ee148a144c0cb0402130a05cc289009e09bc16082ab118a12dc128895f01710a265b18201071e013c0f482c501ae036404a809b01e6009426a816786e20f6207ec8650b3a264a073c1d30ea502e61c38a26809f0b14100804f01ce0a2405c83130582013c490808f04920bac16282ab1272136c26a82f306620eac1b4835b08120ecc4e4832b0f2e1ef420c40b9809e080416280b901cf0f7c06589eb0762226426280e7180638642768c9c81cf377c6ce8b0918c102e6027824905120b0416280b91fce2e3401f893909b6135407e83ab06d2059c0e984170992157c0734167862a059c40e438784a21c6a05cc04f04920a2416082c5013a0c5405c893902cd02e616282c1009e027404d8089051214b449c84db09aa0cc41d5867d01720dc441743178b0e133205cc89d112a217437e8878809f0804124828905d60b0416282bb05560fcc05c8899076224d41898309011e1ad435c8317098a013a18bc899076224d435a80d910620c5c2378ee5052211741c3431787621b8205cc3f3051202e404782f38d6a2c4432783aa83cf156c78540b993d60fcc100824905120b0416282bb04a2032c3bb8fe7007e1c4c29781d311b63f040ba81e701721fe449b892d080a3e2c1d582f31936299418b8461095e13b46a742f3941626ac4b285d9140d079e5c68fe703ce0b6c45982f3082e154c2ad80730cf203f2027cb8d12420944065804f0aae183c21583d10a062d647c5832b1fde14520e0c251104a07021f9c2c507e60ec412889390662159e48d89f8890317dc1d243f3858a12045b18899098a0fcc4ec45159356280c7c2896489030a241c783130582248418482eb058a0aac128808916c62264262901112920cac3cb874b0772278c24085670a2a300a49fc939066227e248dc5cb144d202e2fb85388dc30944473438f84a23c7a027c04f152e0e3c11486e08abb27dc7d28964809f30bc2ab855d0856202c1148d9d1b6e37ec6a18de71bd61804071806d0b5a013a405cce5187e13b466b41a5834a283c2e48a0c87b3171448d40bb817602f440583d8927700ac411493989aa3ce426d464f8d721ad42fe87228c1f129c2c9860f0c9d1b560c386d502f524d612881c092630f946e6437d869a0df2495c93b147d12b6295886687b702141ed84ac878301b41e0492580b2080a491cde1043a392a48ec1e500b2009248ac249093d235e71a821d1b89224e6fe821d1ca5221e6068ab9092921a652e8ba4901b39b42c68d6a89f308ac62b43db89f20f6a3fcc92d126e0e741d247f38fe631f41ca8c7a8fe7) (q (ReplayFast.packedGroup 6 0x1a0c7d54015802a3eac07b8255046e257200acfa90c1a09e431281a100f6297c1078015046e09b413982a683430e3c7d4860d04e6194c26b8906817f3c340d086b704e601cc3298255017e23e413986530d06095205fc60d04e6149c05f8683120d02fe29381e90a020a6c14e80bf0a7e08e406383d7091d068630686df076e068412a827308a116ae06b85aa876f094400b868c847711bc35941a1845e0684354418d84763b220c5c1b703161afc0c6405f80be0eda021c05f0085078e02f81e281bf017c06f471b80be403a0d4c05f03511b6602f86d88e27017c3f844958c5618cc24a4497892e1352077c0ef109d18b616286128373060c0dc46278e1a094400b86270c5a1a342fd46f5858a080a36ac2fb0f611b4e25583148aef060c075406f8aee01ba363c0bd0b563f02343c687134113fe1fa84fe8d6b0a5478046b39ff20952163c2c710e91a962ec8cc68d3f005c12a86a9073108fe11f825487ff0ffc11182291a7117b67ac855e848b09542f6824489af095415d890c8947128c26b407180e21b1a34cc071110919160388bb4899b01c4266455b80e2156a311c0710e75185e038888880f301c403c40fd80e203f20e1c07103850df6038837c8bfb01c43f340f580e203d22fac07111c90bb603882ec82f701c40bd45dd80e223d22dec07111b114fe038853e8b6f01c442d40f380e203ca0bac07102e916ae03886d48b3b01c42de44ab80e212aa2b8c0710b6d0f5603883d4877701c41dd44f380e213ca29ec0710d6902a603880a8823f01c408f452380e21aca276c0710bf913a6038853c877f01c41df415f80e2057a235c0710a4500ce0388032800701c4001434d80e20d321a3c071068d094e0388252863301c418c42c380e20b0a0e2c071038906ee03881ba828f01c40a340cd80e2033203ac07100e901ce038807280d701c4035432780e21b4a17bc07102d620e40bb8002810701c403d846b0d06080c271820f0aa60bdc19381ff00aa020c0a684e902bd020e271855301d611fc041828289d311ac341807b041e138c2a9820305ee0c9c0ff80550482047217bc4e30aa601ec10787af10fa0b64183847f0366055c39f81ad037a0bda23fc07103fe06ec06c865a88d701ec497868304250f360e783cc85e30bc4473440597223fac15743f78c5618cc2b243a984ae1a6a134c01504d2213a1d3c4051a050e6e3e7846a86c741047738e9282230e0408842439ff210ac12143579ade311c69e8d75137208746ab8d75073a15cc1f485cb1ae20fac21588c91a95013e038804e864f003c321836f0c8a3c640fe86310c521a6217bc07104a201ac06d879b00f602e42a985c30376026c0948b7911cd087e10f822b0452375a10fccdd044e3452091c03d0821034632c81c881870bdc2d94071818601c41148a60818701c447580d114ad01c609183630f020c9c038821f11d603445628acb154a0e74061827b15510c9e8328781008e048c017836303da0d5c1ce83270196018c39687a7040609ec13e859d159e0ea45a34327824641941b1835707361e040f6832709d90e6e3c0839d005e17cc371808d0a710d5e1ab878086c71f4c115822916310d7e02380cb0c090d5e1fb8b40843f087c06888ea85a3038c08142cd893a41ca118c65915ad088611382211a71082e248857712e5078e1cb80438ae21804015847f0752185c352869f0f3a1e9c3cf87390085071e01c849108fd02ce2748b6680df0d5c3cf87190f46202431185451e75010e1d3820b038e1dd4522813f0736180407181e3092200e41a0882b01660b442d787ef00860b342c083628087010c0378714816718e418e811701c6078c01c83410f0e1e2c3c2877d103606a4403835f16b602cc2c085f50b5608c42ee46eb900a1c647bb46e3873a12c21c1c20714890b361c1882116b5072e0e582cc88ff1c743a842cb87460b2a211c47f0746108a1c4cb6707123cf2324c6e3044e1922371cda70442372a27cc4f918611b1e049816b0b9a148a333c3eb0749198615f86608bd306dc333453181a214c21b0c6471f5d007600e86c681ef0c141b0408381ee020a05fc5e9017d0d9601e80a102ee03441b246e18ad21eaa36ac1d30e891b1e00889108d83003c45b40eb81a203aa330c64306a1171e162882c876f0edc33045bf90be289a1c6c5bf1ce60e3464545bf87160e8c642454785f2089225fcfd3137a0acc42c447988f227d2242c10113c511e625f8a1c884731341ca8c48884316fc31043ef843a38e21dec21d1abd0c9679985470b810c8e1ef8c028393313c1918d910392352410e8d610d06171c81241c9840207246a44323965633120e4cd530b0e0722190ce571d4a29146be42cb81a6208a151ce93054508662dc82fb10c106e60c2800881a306e40c280d104f610844f580890596048c47989330ec21e945928edf00761bd4192832107be101c1f78355052221a41c082ac81a302241658421103206e40c280d10432048c24283bd08f201c43c08285202e2d8c06588f31dbe0e0453e83df1fed086604482cb176e40a410c8b7c81a302241658123084203442578397152103460448071024622fc091903b07be048c01d81b9030a411c3af8809169a03420dcc819202e108437586e30d82048c0dc90290dd60c8439880cb0646108c462809d07ea069a211c7810f92) (ReplayFast.packedGroup 6 0x33f2177c2eb05de3c6419742df85be0c62021c49100850de6128865f11020de228ccf5500b6080a287c17506290f661ec8b0689df1244277903b0ebe173c47745098626235223ac6d508e913f6125904089b3116c74944b5875e064c101447588ea27d20d4c13f035112a67c984d908ed121e13e804e88f7094448789bf12c627c44ef8fe50e511196299850e88c724bc2ce8082855f20d43ca881b055d117e2d38ea90be9101674b84250a490f9e31a81fe856b0a3415a43e18112034c49643cd839e045c7e6840486970b141a543918492410209ac92d0aae04d43b74367844e3162110c22106ad0d8e13e8362866f0cdc0b942a3854634fa19ec3090ec90bf64318e0c859b333c3468d1283d734c466b886319c9040e19e81d8814726f425d82fd08f101967db82f080731c3c05140058ec624cc01c87390206002c00284870e5a07ac594806518c107ae3b1893300721ce408180dd0016001423d83cd05a21cb40f583670eaa0b3462f839d1be50d9e01c806518ca318c62f856d07ce41cc166849318b616141b387170f3a2b5425941eb88f6124401c80ff03d60e445c1878f19590e4601c8465092612741c88065196a32cc654856d08be161465583670e2e1e741f084b2879b1234002439b805e3c9a198c05b1ea90bde4e48919056628a2142c63d0c31097644582290e41070610786f7208104ce09985da832f09741774165899e19fa0a7c33101ed044e1cd8536820b0acc08b8197055e0f347ed893b0b6503c628c8420814718fc34040778d820624284405b858a04140c1800f030a05dc051805b0126025c03e81c5029e12a4334405b820a05dc0c1800f02d609fc17b83af10720efc03b804f01e2016c30a40f1814603c40c1800f05ee04141d784c5030a118c0a781c11e7a21ea051c27f009e01dc0828183001e028c08982f7075d044e13f807703720b040c1818502ee03fc155809700fa01ec0e284fd0226242c14240a3898a028c0c1800f05ee1854121887a8147025c09b4077896a094401e8271020a060c007818502d605dc07f82ab04fe06e412782c510260a5412586090c46006403b809700fa07140b280a302260a1614289430c22085c2834669875e111a311c183001e00f417b8668896b041416284e1030609c40b5824b0c1221ea082c105058a1352082c1050cfa2d8a082cb631e7205ac235817700d6060c0078623096a1b7437687d905820412311c177038a185e0c1800f05ed115e22b821d045233ca0d7c39507ea12c20c5c1af031517a601786e2846315ac118444d846e185a1edc57107b5064e35881928023004422643d780760f5a00ec1ab0bd1006e00d801c8a0305f431144ad87be12b20b3c01102cd0cce1948332864f003c28042cb80520b2a07ec0fd149d03d607a83268c3b18746c68d7d08e6361a30ecd27091a1872354c92d0ede04bc1ff468d90c6338233bc3350fc113e60808566835b06b411484f88c4311dc24381728a33146442886208c831cd436446258dca09d4152460b80b2166a303c03512f631640148cd081ab1db43c180d48bd70c0440b407992d2089c640803180f600c403c8840810b402c042806a8b370dec267837e8ae709347c54447826e182c22343d9873a00bc2b987691d9e1e943fb83550b96046a048c70718160f640488ea88697157c588834a8b2722f4080842c8b1b247c276c2270ef1139632c806e89af0eac0c09040899b0a6c05a44a7917a0be42dc420b8072082a23bcc871cf60ec480c8e091b8608a468384771cea0874719822700f608dc731820f05a6149473888fb153d11de1f5871088b300a42b483a309c9037e06f871486c71afc0414337901a163423b4179830e14ba0b6c16d02f201aa153c03b11ed0a8e01c8037156908561c082a3042a1f52151c38105e10a8604985cd09550a7e33b8336850b229c00686111f4210bc06182171225049e17d8126842b178c14a8146810f021c10a8b6683273a4c253836282f7357410e8d4482e735b46b483f5072a34ec6018d68806b00d4017803b186105be00c860682bf3bc41bf85930545049609282ab0c5e163c189859a824b0aac26b81250a4e0c4c6df8fa90f6e1b3c04b8ec303260a9413c8158824b0c4c09284d711aa0aac32981f508b237d408341258626003c26b82ab024a057c0b9816f1fce0a820b9c1730132024c2e6846a82df0aac26b8125011e0c4c14282830d6e1aec0b78073053e03f20afc2ab09ae0494189800f011e098c0af84cd054e0a640bd82e18d6e1aec039417b974e0b840bd42a789ae0c4c00782ab024a098c0af84cd03a6305415344cd83a60c4c26182790ea5057e0b98099012620f42e6815e824b0c4c00781d30bd63ac47d4862b1e46049415382a504f2064c2c880990999049600781251089135e15586530759035609f820701a9123e78887de889b00642264269813e025c13441b3836613b405a820280a30144064426984d200921ecc6e50c820df20d6cc31044e30e2019c1b5035a06f40b2803287af00b44cc429d850e0c1c161423981a634220f4c3d909b103de474894a802b0c4c3198014817f12dc45c84c4802b18340f480150d1a1f7200ac0150d7602fa00ac0f7002a09e40c940f783aa1c2c139833e802b005412a809f012e3ea431781e9081209cc1a880f71e7a06861d680ec81ef)))) (q (q (ReplayFast.packedGroup 6 0x255c540804100920fb41c880b901e6300c2dd8a0681e7404c2cb809b012a00942e1826b01e605540af893d022502e612889f1180616ea00ec0d701b209241019013003a1e6c27980b9204a0efc2a981eb03fe0ba41784207840e035c06c8249102203b475e80b9204a07ac0ad420781ae093406c824910220bac07682050172409423d81eb8492080c24f83b516f1073612482510832131c45140ef8e9a223420080ef007a3f9c05181570629072e264877b004907161f78dc883530c6c0d4418f842e063a0d1c0650da505a62e4815a829f053c62b415b815e27c20a7cc8f007614dc525813d8e8e1e9a081c5f70eba1bac3ad406580ca1c24128865b02063acc14a85230caa02ba081c25100ca196c3848eb30fba1bcc032814f04a2029c29088d50fba1c242f28eb3052a0ec4128865b01921b14053857d116a005c26a8169066a040c49c867d0e6604f40ad806a82d315f41db893906c2127a032c14f0e1209442938189049605a40328eb30ab6207c1d88065829e149c03241698c4e1b5a0a7c251002e1f743e386b4827b025c0ec81c481f310241ee841081bf068c06784c0815f14cc09e82bd029e0804125813d01f214cc10d8329116217cc183827b185e05a41d2892d08ca0ffc2b4804703be218c4548431023614e436588f1039a082410380af0fee26a443880de82d309442158211041e0f442a9801906f61034223414f827a03e412581cb0a66086c19488b10ede06c41838211082a053a09ec0f90396086c17d8295049614cc19488b1027a14dc0b48203190203b46de904b085640943ac8e61194e1c5c54f85fe82d3072c10d82fb027a14dc04480f90a660ca445886ff065a1e4c3b5820100b60d5c0f58205045a173c601803702d107ae3f587cd005606bc324413d81f2092c0e58307030640942e78225027a00b401b81eb188908960e580f9060e0224299821b065222c437f82fb065a1e4c3b5822d03d7092c4b18207134d04f607c824b060e4094299821b065222c46018957180614cc2f982bb040209f44bf875b0e3204f443184db098a3a7209ec0f90312086c1838533065222c40e586ff05f60cb43ca877d0f22243c09e8e230d5a389209ec5f30ad216842cf85830b023f6c38d896e81f314cc10d83291162072c37f82fb065a1e4c3b5824b04a217cc120820101f2081409e8089014e3d5476e9025045a0f7c01382c90a6a300c77f87590eea05a413e826f0642218c6a68e05148a38720b4c5f305fa14da09ec1cb01f2081412082010a66086c19488b10dfe0bec19687930ed617cc09e822d044a14cc09e824104f630bc10085f302d2136c0f541698a66131209ec2511196022c4a440f984820804128821b01f214cc19488b103961bfc17d832d0f2e1d2c14a869d0be605a447c83a5125a119413d813d0ad230bc469416984820804128821b01f214cc19488b103961bfc17d832d0f2e1d2c14a869d0be6022405383df027a14dc3f587cd0bd2192209ec6770e9219ac09e816912910906299821b065222c40e586ff05f60cb43ca877d04961a7412885f30952080c24981ed04821dbc07689690112196c053831507be2f8482081ff07da15fc81087ad0f86090c209843e848725247ef89870dfa18e414983a910910906101853304360ca445884a904a207640e586ff05f60cb43ca877d04961a7421582411cc20f9415b424183da0c5416c82d317c21014120824300d63f7c14b8986857b136c43641cb857a27d4125853304360ca445885f30a8209444a4832b13e6232c4b181cb015e1e4406a89a70fba1f1c19e42bd8a1227d215bc8ab1b7908960d6802d0599086e12789be829f173c4ec40fd897a3b8a004cd050616005400440a3814602b410140bf8802083a056cfe7171a03f412880ad049a0924027827f05620dd407b814f09f20d5a056c8f9171a092402783d1085609cc17286e70521028e05183910576028c1c880ad049208942928e97181609841e880bf09b6086a112c249015a028c12683b109aa0da4158864f036102b67f380a30722055c1248225015a3a5a112cfe70146165c1c88157049201641d8859b015b0f4447c40a38756028c1008fe7171a03f412880cb001e02b443781d7097626f4156854683af221c23740ad9fce2e3407e80cb044a3c7412181d7075a02b2112c251044a12ea051c201056e3f9c5c680fd04a2003c5f8866d075612ec0518225844a0bfc17c84790bf226f2112c0cb044a1a842b640a384a212ec43782bd0dde055c4de8257014611e435082cf134d02b6112838d01590ade10083ab0afa18c432a856d089d065e2fb83f281b704f423540a9827e2e040b181010a3502461e3887680e300f403885cd015100461c0865506ee02f404880db03ae2e342ed8643002232941018c0b0d8e19041468249056e100413a8fbb0e9e065c05542b78a6a15ec32888110846126c3af877f056e221c14883eb0d51024612685db0caa0e043218ca506ee221c1c0865506ee176c05e88990c86080c6058011194a1b1c320829908d603642fe859705220f6c04886710e9917d675083a3193d176e1c084db113106be2fb81ae8b8f003c1448685106d16ce02c85970b351676114875485430264150456d849a22c2005c00b0d2914de64a8e83072e0fd46018dd48a671c3412880170b8e17ea197cdb90452) (q (ReplayFast.packedGroup 6 0x75e007850083a7003c23441cd801e07da0e5c00f0731070e00881c2834f003c485419f801e144a0cdc00f0dd1065e0078530832b003c2174193801e16e20bfc0110a9d05ee008877082cf003c2834137801e04da0b1c01111fd055e007817e818300440604155801e10b20a8c00f1169052e00887ce828b003c2de4133801e08ca090c01110d50036007800c8233003c32d4113801e132a083c00f020d044600788bc821f003c08c4109801e229a080c011077503f6007865e81ef004434840f3802213a2077c00f0211039e00881448047003c01140e5801e0d1a06dc011069103660078c2a81af003c5d440d5801e37d2065c0110f8d02f60078ada8177003c40a40b9801e185205bc00f1ff502b600885f0815300442e240a5801e0292050c00f0141029e00780a68147003c12a409d801e076204dc00f108d02660078842804b0044012409580221592048c00f11bd023e00788ca80e3003c46e404f801e2332025c00f1181011600788d0807f003c45d401d801e231a00bc00f11c1004600b800f808a0044048800f014600fc1d5801d01721352022c01109b60072008c011009e19d400e403f80220944027861b007e0114038894b140e27e400e867514121c040258099131101c601f8011009e0944047801d0cea2a5426a83690ae600fc1288011009e007454a808f0cea13541b480f70ace011476a860e808b00fc008804f04a2244c1ba8927008a0eac1b48c29003900fe008804f04fa007401f8011009e080433a8249001e025426a8a950cfa059c23584df02a2083c038409985760042049c0e51c52088c67d401d8762226400e4091890e0042047c65507560072038c7eb0c920d7c3e6401d84a200744f84045886e0076008824d003a0bc443980450656094425d82ab137a21640e790230f2e1d2c3ca873d0f22220c4f1810101fa27a40388089013602540b185c501b501c65c68011049a0bc4022832b04a212ec155804f049209cc05b896308f603541028e67134d011604e847c807f00fc008401d8022007401fc487015900762e580890022093415589d9121e26fc7c78095039e1ca44a4832b0f2e1e443a58783003a27b40a0848502c5007620980cb08821f143f48011049a27647c7832b129226fc48781cf017a13741e28f75008a258c00e85051ee6269c7fe80a8803b0ee43ed8c0e802300442e5801c802300741ef8251049a00fc0ad80110b46204201fc3ab00e218dc00e83df007e01c412682511f160dd407b860f1daa16fa01fc3ab03a6092401f80930132404c10180d70b2e01640a585c280e300fc1d5807103a6026404982490406035c820819b123901c600e83df007e0eac12482032082190c2cb8f152026093412886ef1dbe1d3431881450c520ec42cd85b50ae221da01fc0a3011e028c809803f0026007c20b81d304922e347f3801d049a02441e98c9b18ea10ac1d6807105ae24f42cc4071849a2fc41d6403f814609245c69013003a0f7c1268071011e024405e8fc11f76326c4338c75007e11141d687f5033e20fc4714091849200741ef824d0c9e0e9a047cfe7003a0f7c48a8c9b10ce0ec41d586430ade133c05d82ec80e309d448a8fe7202600741ef824d054a0654323808f00e21d5c327810f10ee0f3c256408f9fce24540ca8ef10492153410984e109aa155a038cc75003b404c06c824d003a0eb412680d9003a039c37680ef08de01c445884a3113101c607780910356023c08880e70dda11bc05e809b04920934038854f033e03cc0904111971a03bc048c0e70dda1b940478249049a01c47c78091052210ac49e87f481df039c00e80d9049a03bc326824909aa12d2077c251097d039e04782e9049a01c43db82a504c6098426f80e703a60c5437d853d0821039e04787b705d20a9413180e700e1036607780d9122903be809824d01b20074156819701b3023c0388643057e1edc174819501b2074c13180e784ea072a06cc08f057e0ba4038824d02ae1bbc18a408f9226036407389f900e2023c15f83b10942080c1d5860b021e252c0808643049209343778887052210ac07784210a5e0a040bd410f817a0a847e040e7811e00444ec40d9849a1efc00e408f849a0b8c00e4071811e036400e8071049a0b8a038c01d011e0494126800f01b2244c03880e70132024c33083510b9a193c37286ed0c8a11bc653814b034e0db402c81e9026501c60e9810f021a105c049807081b3171c0878288811f09340aa81cd0222184c0478f2303d6112c0c9408f82aa023c08881cd001e0c9c3238fa91492036408988c3052103660aa81cd049a064c2258ba104c203645c64111839a0554126801d0dde22c40eb844b1e460dbc5dc864b03f604420ebc01d049a05540e686ef015622c2089c0bd022507360aa824d003a184c1d641978492080c82081d682ab065c0aa814f049a00740e68537074622c40f5c637075502461748bf101221dc20e6c65102aa065c209814f0a6e0e8c2fb80cb0886167a0cbc155032e064e0a7801d0a6e0e8c0c9820303fa028c0e6809b012a19820e6c2f10756182c1d84193849a193c45882030492003c051809b012a0d443a1819308e1065e00e824d02aa065c29b4155849a231206cc0eb050502e61b885aa80830ed418c401d839a035c12680d90492080c29a881104a2032c103801d12d2) (ReplayFast.packedGroup 6 0xc413a8e2a818b04541138537006e019412780ff017e0c541258203043a15d40628e2b1abe098482082491c9d03fe4ce80fb8062031604184f6817f095c01b8065022a089c29b824f062a0b24062824b0406046410e802d12fe1d643ba80bf01d6357c0418286817f095c07f8259050e0a341f3403780da0f7c2f981390b5a04541138537045215d41d28d0b049e092c05f8cc309361d643ae8775100a174434e803709ee0c5413b82c9065e0964146828f19ce410462082491a4900de2ba806d027208a408a8d0b017e330c24d87610e6e00dc1d282270a6e092c16d83b302ba2f74620812f07860b4469580fb19f902fe0368139044e14dc1d980bf030e103a05fc1390b5a08a408a82270a6e0e94685824b017e093c13a832f050234d43008575068a077418a82c902861d643ba87ef17ce15fc146828f19ce22340ff41438452089c29b82811a6a083453a40bf824a0c2405f4139827201b40a188ad02ce0e94203837882cf22b40368167080e0e920b3c21d1126357c1c38e4c828715d408a8e77045208746948e51049e092c03290250062122427182c905a636042a98e5909361d643ba8259051a0a3c70f847f02fa06ea09cc2270a6d045609c814318ca059c09c811502863194017824b00ca17cc29b819909c616a42bd846d0d5e118c6ff416785d609ec13e826f1a8e37fc0f18db8828704e403683df044e14dc13d81430846300a0a1c2270a6e04e403683df04fa300c81d8491119d04e608a8de3044e087429b8e4d049609048128ca11afa0b241698e5701c6065c13e8ea4822b01b4206824b08560e92057c92f09c501b6057806d004214dc08a82271bc504560368535014e02bc02d802101ea04e4125824f022e0e0429b85f303323b6c27184eb0b5227041aa82fb0d4d01b609c8167070214d430387e500da300c66d406d82720e041aa87a1100a1e743d48341049e27040578201022e0e9476d85f3045231946cf8def03be2c24023806d0b5a0a4c55686950e2a17440a1811503a1065e4b8820c82cf04e408b83a51db613aa09cc1390be622640ad41398be6084c0ad40af827202bc2f9815b05e2178c3ee84390b9e005a09cc0af09ea08441018117015e0ec409c885504963a4c028867d02ce065c29f861c842302bc05384f4815f093c057838105e2178c4088f5b0f7d02be10880af022e080c1d883ab049e16cc3df88a2842302bc08b820300ca0ec412783ab16f216cc3df8040827317cc1d5865502b5024e15584b70336057429a8939027223e449b827b04fa09bc122809307fd04e62158483081a27044fc8989001a18e409c84e68353041c04b80b90c2e0eba09fc0b9076209fc14080b904f204fc1d541a1925e08420afc0eb012e07d209fc203124a057c26c85b30d06091c0d0412d827e04b40d44039810200e2149c3f1078101e614987bb00f23152149c173190631543dd822712d2053c1018237204a0b4c63c84ef070e32346448c55044e053c35f808312d10a462f385c08513097422b848b126d031e2f780c70d061a2a135c245126d08fe11f834a84d3007402585d7007d08fe29982c5099e08fc316830f0626027431787070dde19ec31e80a304d2223449e814b840611841d584d716f2094c0a5841a84d318b4383830f0c5e169c3778313013a0c2414381d30bb908fe31785ec8417074c11f40438416010a12ac78d0095063e0c782b884a30c443858f0c849b0a7414541e38922078a0ebc1d7014d0926024851c848b0ffc248825c84731b7475941cf877a351a047c9490116023a0b0c703147d03460688d7d1b0205846a341758d06028a094c0b705660552068c0d102e501061d5817509fa04a4778824f022e02740e7812904961dbc03f8040839f093c04e80590496039416f82d501d905d608b820307620eac33e885504060a541258175036e00e402880810a06073a0bac24b04060a540ba83eb162a073c0ab80ef023a0cdc0ca41cf914a103415c8529009e08e464441758ede12ac076413b8956046209cca090c3e282a08bc3b11ed62422082c17500d6306c296409386ba038c04940638efa2e4439e8117039e1c0c4108639063a04e409d8a8f0cc6041407180470056161c2b5860100c61c9c3ba85d50fde097c34486d884870914317824309a9091603283b1026d090e032808681eb0a9c1eb82a2810f04dc22a81068043003c10080a703120084004833501aa041a010c243001e0a7c0078021066a029c0c4817d020e17bc0d380c7084a03d40434243876204dc007c2c5001e029c0c4805b076209f412183f513f224e42294243814e062412282431bc1091600783810be60804053818900b60f5c1218e1b10c63a82121c00f076209f4053818900b60fe449f400f8576029c0c48065066a016c17582ab015e0e4c211857b001e17d41fc8a0b1382262450486ad055d003e1ca8397070e32c2004c00f001109060078330847f003c1224233801e11d2116c00f0b25014e00785188073003c0294011802200e203bc01100ed089600883f68043003c010421b801e111a10cc00f0431085e00785ea842b003c2534213801e0852107c01104d1032600780c880a3003c0284015801e0052104c00f047d081e007869e83f7004424a407f801e01fa0fbc0110ce507d6008883883d7003c3d841e9801e0d920ecc00f03e9))) (q (q (ReplayFast.packedGroup 6 0x14429a83ab16f2127c26c89250cfa010401a826104c6068c014904b0ec21d6c39587190b3e168432e82b30b02019c17a80cf1aaa1e443b6823511d900a62d98855005203ac1778dcb06ae22bc6e7402980a20514014807d012e15243df4029923a07a404f8d630329003e00c8381006217cc1008003009a003c014826f04f609f46178569005614e443180d3035e3342015c0370062412c3b087a50452292c6714029801e01340018201003200c42b483810be600a408d88010ec6412c22c8cce801f0134001820100320e0401885f3001e15a4014811b0ffe20043d2876320960e6c6e540298062365c016904b0ec21e945258e0c801f000c1008019070200c42f9827b04fa003c1ef8029039200ac01c8da11806387201cc3810bd2218c6f24029801e0f7c00c80310ad209ec1378533009a000c1c0800d0be600a408d85e90fee20043fe87750ec620248258d3f1b6a291430082c910522b240c48de08053003c1ef827d006209ec1378201070217cc01480372096300c3ac87cb075600e426a404d8a660bac1008019022e0e040068295049617cc01a8127009a135417d82f912b205346ec82e504e20eac019893901ea19f403f850d023a0652026c00d006a0a5412582eb04e624bc20581268073124c1c0849d0a1a381480a8e16806f0e046d08d971b2a09ec69b80431b3100a6015802d0052331c69b85771b2d00ce00c83b1006614cc26a403380320ec408b8381001a092c267803700661044206842b007214b433b82b0806700dc00c83b1099e00d408b8381001a092c01980398576024a019c52f01e2219c22b8205006500de00c83b1099e19f41d58035022e0034125849f040601045dc80370f7e049c4338c9b106600e417640378822103401c850f056100d600c81170702003412580310be6042408983b1075600dc30382b1082210342158039126e12c42328b790b6619f401a8217020900de00c83ab0762045c089810900060e04006824b006217cc4e48533120a135449c867d06e2057c07a803704061434497827d09c6192425887cc806f006408b824b06e203240068201208201045dc812f204a068c1104035801a274c4e489d10c3e092c01b8035062900de47c81a1043d00d60068019022e274c4e489d10c3e0a54125803504ba09f414086a9120900d617589d11392274c084842b1f022f742828687009a209c3b689a3138e21344b040339416013c247855c800714cc01980190756045c1c0800d049600c42f983f5006e015c03f80350dc206bc628820109b2018403c8bbf000610543df4061829e1abc0d680af18cd00d601a82a701de014a02bc019022e003412580310be624b43f5800387ea0eac00180eb062a03d40d78c51040219bc5bc400387560e040b8818302fa03d400180e50a7619f431d403787ea300a019c0190756045c1258c59045230ec10e8c7109c6154c019813306fe0d9c33e81d7029d00ce125842b18b200c400c8381045230ec03d90250be6102406c80f506ce053c16983630a2a218c6344019806600642f180310be6056c1d1839f052a051c3b94033803200cc2f9815b0bc61954772803107460e5401b8367015500de01885f302b60e542bd83a30a6a092c07e8423006e087463840378856138c81282d3081232642d482c90a4a1fcc1b1834518d20c5c46740338be6056c2f186551dca00c41d1839504960d9c2bd80ab043a003c1338203038213ea00cc5f302b6195400c80310be6056c1d1800d0466053c1ca824b006631c410e857a806710ac271807f0aa60dec019813a803300dc006823303d61be401885f302b60e2c1d1839f00323a5c10182ab065a1e5439e82bb04d209542198061122d00de2fd85e1006217cc0ad838b074600dc43f87eb0ab20dec7a98057027500de2ef80310be6056c1c583a3006e00662ce8c3c801b204c03287090fba033475985e1001a006201bc5e106f605bc4964019806217cc0ad83950caa24dc0b7837a801b0e043ee8065006217cc06587b5067a15a40c6800d040209bc13d8c2f04ba119449683ff023610c443182cb0fee332466587750705003600c87dd01960cf40c688130abe1c24759806500621dbc12e865900190066299803710261f7438480cd0a12032c04e80e900da1c243ee80cb01d20194206880f0032007c042867d025501b615d8373127a125c23b40378fba1c2403282ab024a0eb406586b501d200dc40782650802238a01bc7dd127a0eda018c0fb006e045408b82031d2612e405f806d0496410426c829901ba177c0188c65049e0a5440983810be6378c0628db1115a1e6c20640c5805e371c2d7822308da336c34e80c481f70eac01b40dd806e0eac018811500da00dc6e3824f022e3d6c1d687dd04060a54409824b09b20a6405f80c50cce1032062c05102ae027417781050a6d02fe01b83b1006200dc6fe81151b8e093c08b820310aa378c6f9847305ed00de01885f302b600dc2f18f5b18ca0e8426d8df8806f04541018e970be6056c3aa8031822a01b42ba82270a6e087401b803102ba025c04f818302e205f4101824b077e009406e80c5017e38da062c3bf013e025c3cd90250aa607fc2e1820f0472014205fcc771abe04bc6974031806e019410e8115044e14dc127803101f638da018c115044e14dc01b8065049e03fc10e80bf018a) (ReplayFast.packedGroup 6 0x1ac14c81db0bb9006e1008003050e0cec1238001036a05c409d8595003e006c05a857d053605ec03985e700ae02fc01b804d01a1007e0b880a70002102200dc2dd0179000601383eb0002006c6a08d3e803700f400080490a6a0fac4f283eb003e101c49183df0bee006c24d821d04ce31c43a0905709e2040c28b805c8037015462c40018092007c01e8535080e0f7c1f5800100361234449839509661e9c3b1849b18c617dc02ac12f0065006e000801f007a14d401380f5080e0f7c1f5842306aa1e7c3e081cf0bee056c1d883ab087e104c60188551ac5000601383eb0002006c0e740018a6a012400d801f07be40ec2bd802701ea0d643d3873918ca04bc00086948093007c01e8201004e03d420383df07d605cc4ab88d7102212341a9879f0f82015c20980490b7610fa024c3eb0402009c00f803d01ea20440b9840711ae255c24683df027a0d4a01ec3eb004e020c15586a9090200ca013c3eb0092007c1e4803d11f201ec013816d00aa07d2013c01f00920f241f5803d11f2009c1878ef880f70fac024801f079200f41d288f90106104c20e8467125a2bfc38b87f704620a0412e402787d6012400f83c9007a020c1558035010a11840fa8027013a01d2013c01f00920f241f5803d010a020c01a81f5074a24b41d18ff901560f1c1e283df123a009c09189370a6a0d543d387a30f3e1d8c4048719126e0e9447c86c50a5a09742be869d0d721af432c820d038622843dc403d800600f4050803504020214012817708c201d2024c041019e0fac024803504020ec45bc8461075612940b2807b00fa07a203dc095075a020a024c0cf003e000c20883eb000623e40c3825d003e0c3c296807b079600dc2a880f6803f0fac04380a7003e01241008080810f01241008087061a024a043c049014612ac05280950266035c043812a814b0c3402440a38092080400f83eb0103016c14086a880df1aa402d404984020fac3f588f901da01f4052803d0442008e097805a803f080400f807d014a00f405380d707d60a2c011817d009202ac04a8093049a1b6c6ec8287205e1a6444b81e68093007c03e80a5007a0a2c01cc30d014d007e1f588f904ba020c04083a50cb21fe44968275003e119c1a180490b0a08c40df87f70ffe1cac01c83e101c100e666481e11995007e1f5808304ba0e9432c803907d6020c040801f010a025401a80a311f209d43fc82ab08c209741d2865908be3aa42c78285023e0df430389370afa0274037814b0511028e3fc825d074a196447c83ad0e0e181c49b806f02f20a2200fc3eb11f20c3c12e8083074a196405c83eb0102091c04182ab11f20cec00f408187d60204041c2010edd020661783eb0cce09743fc893704d6139203bc02307560484020405b8052244a001c0eb007a00540ea805b061a21d4228810d1e8e1b6c36f8247000603040288202800740940b5803d00d601dc054861709aa109c0014077830a025c03e800f0c21005618082c103e601dc0a683030db60b9c12384e30aa607540dd805300ee091c0a683030db60b9c27182c7002a24bc145407781d60b0403b862d0516020c607852d010101de160828b00ee1b6c19f81ab048e080c00a828b03e618d423f40778582091c08c80a300ee080c36e84cd0cad028e08c801505ce06ac101833f0dba3c641f340818442184407685d30fd501de08c84e30406154c78c81fe802b1c2c18286931e5a1b0c03b80151a0901de182851f0232091c1608f4703561ecc79f8c9709c60b84101855308b900a6019843b007d007e7098281111a165200dc5f70175004e03b81d506221c2c128802902b2130c6f683d507b616dc00d8013003e01f4040815302c60da43b38252805301dc12883110ca60754014825b071e028c056809f00b603e40a4817e815b09fc17940a386223ea41c782510e16075437883db032101de03b8029014501de03f8077069e0192051c01500fe01dc06783130c6618ac2c880a3050501fe24c80091e7901de03f8077024a1dba03bc077015a15f203bc077015b00d46ee80b1076101de01a85ef015a0dac03b8707120503962128034803318ac00c40dd82d227d2062c0c500f1036615d8b5481ab10f404840298d6e1aec35f862f0052101c31980d501b20f1c0fd810109a23e4c36840d98082035635d86b701aa0d341d540d5844a15c431783ab0e460ec2069c5f718c900a635d86bf00523c3405386bf0d761adc319862b11f2215c1a68f5680531afc2958243005209fc09281b08053090c2958015031600a44714003800606a2067c003027d033600181748197000c10540c980060582062c0030251021e0018086817f000c11640bb8006289a05cc003034902de0018218815f000c10a40ad800608ea055c0030411028e0018206812b000c0ec40938006074a042c003039901fe00181a680f7000c0cf40798006064a038c003026d01b6001815480cf000c19940658006041a030c0030221015e001810e809f000c06a404d800602ea020c003017100e6001895a806f000c05b40358006028a019c003124d00c60018070805b000c4ea402b800628fa014c2c100062d9c0d38c5d0395006605685c10129003e0788f7d031d003605380210956129427d4003849e00641d88033001e006408b8381001a0a54409824b006217cc001820303da)) (q (ReplayFast.packedGroup 6 0x1e40368061006e104400f85050339001e0058007001e004c01a822f003a3162007c0011b31001e00580010452001c6718013006a002c1148575000e08bc1c08c3b001e1f92003c21d0aea001c00580010026080c01a822f070209ec07a8011002a39340078c70802b00d4137827b01ea00841178eff04fa1d647678775002a0b241908b07189231ec5228ca2802b0c5479e8678802309ec2ba80011a9a09bc7028eff01c609f43ac875f1c3a1dd4404860104be20a416490351c35001e005800700023834003814f0a6e15a40098035045e0e04007400b800e004c01a822f0002002c00880150a6e0f646cb40158022002c0008013040600d41178381002a0f6413e827b04de37fc6a380431b710056000827b1a6e09bc6ca804304fa3682008c00b0002004c1018007006a08bc1c082290046004400a8013006a08bc1ec8001070213fc6014015806a08bc1d28c03095e005413e83df09d6100c05986cc802314dc1ec80108047002c00080130406001c01a822f0702008c29b83d90f9a014c1ab85631c2a300c13983df07d20e2470740238002080c1c080248017000410180070702053c0058023004b0c8c0104023807608a40008c41035e30ca005c001040631940008c5104f603d40d74007802600d4117800100160d9c11383f518a2319406980068017000410182ab070212dc113800b1b3e2c146cc85f7005e292c1fa86e10a761e7c35786ab0d46160c2c087190e26289444f400b844e004c01a822f008e0074302802f07ea089c00b801307560d6c29a800104060bac01a822f070212dc0d78f2703322cfc3ce87a100a63b3c4028d4703de07c42a185450b16162400585d1004637744e982ab0fa2071c3ca82c50cca1f5c2bc4023802602da005c2ab05f61abc35586a300be0b14005401d8a6a378c4258430802f004c01a822f05d608ac00086a5035a13b41c0851103ca2c0a009c2c1000900360068fed006900360018013084a008c0324009801a10d400b80090e521e5440d877d0e7a00d40018001120212dc01b8309079a1354154898c802f003400487290f2e1d2c382819b006a000c25b801d00ca037c2d2802300c2005c09685608047004c2938408803b00046ac40098556002401a400d8062007411f800c803b007404c809b006a000c1c084b70002024415987290f2a1e643be84d501b2012c0318fda803f02ec00f803500060b1448040198032008c1628928804700d4001803f0ca200cc26a84351bba245a00cc03f006610d400c8916803f0c7c0224019806a00043418890802f005c046808b12960064030801b806a000c00085ef084a37747fc836b078e080c26a8ae701e5006600b808d0116252c0448ef900c1005613d80150b19005e1fe80890c0e005c53a8019000208a40d78c50803308a462c4017811200d40018607070208bc00080170fca16c41148d98802f00d41178003070214d43f6810b0f3e1f0401a8003070200041148d9f0bee1122007c5f71605002606280c70759000e0078899048e037400180710002005c0478009009e010200bc527011d000e0388041137e000444884251eea056c06e807f00061c044f6832b129205044b6850b13c500560088b071d9e1d648258dcb1136333a008c0010bb2365a007d0370005003600b85c90061000e0008203058a000a005c02d0b92275a001c00301aa00aa002c0010405000e4f986f50003000c0028001081900160058005046e00d4180844c800b0004005806504020014001842500de00d419d904100e20da402c805b026a003426a82810b4d00362128ed7037a18940d984d48017000c47c8065000a08dc820803503e60f42002c0010756086a001c003001600e400582470006003c000867904ee102408c800500d2116c0ff854b0aaa01da002c00f00061b14002854b0aaa165c03b40058006003c005801504ee113419a80050aee000426a84d303ee2de434b8290801700d411e8003000a000400580a70956003433e8180801b003421482f08017000c01a81f9046e02ac0078001002219e400540118006000433c8035046e000c00782770d360004362840880170c543198018800b0ec41008005046e033400a9024800b08040078001000a0c941fd80e70022032a002c0030402003c0008281000a002c0b988b1070a039474b400b801e000c1008005012602ac140853500021a3c458896912ae11dc31081310052002c42940058006003c13b8247061e14941c280dc8007080400d80150c06003c00d80030506183429a801506521924076822100460f7c3f5801f025e1fb43d38725000a05740a882b504d9008e00d8003044203b401187ea803f1fac324839d0331006e01a8237010a000407687eb084a0194036812f02be0882007c20100360a2c0018035046e024c04a8085000203ac145800302ee06e40c28075003e03b41f18611083e163c007401f813e025c012401b8aee007c100801b012a00d40008425004e0eb42d983ab0081009e0008425046e05cc0e289570922015a00fc01b006a000421283b10081006e100824700060cec19c8287003606dc0de8051003e009c2f3857d02f5009e186820100060a1c123833b0672006c0db801f053601cc0fe8001014e1c7c2be80db0a5a102200fc01503b60c340a882c280370804001828706720cec00a82470036) (ReplayFast.packedGroup 2 0x5058200041d88002800300045b14003800600d2000c00104060b1400980070016022400680a70012006c05740098556066c00684b70032007c00d807900c202fc03380090192030c55787968017002c11f80068017001c0068013000a005c01a890100ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25168 : (runProg 6 (evenMask 217) (s25168,get4 s25168 0) p25168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h98 h104 h106 h112 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5804,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1942,(R Z6619 u116 116),Z1942,Z1942⟩,⟨(R u49 Z2921 49),Z7296,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4550,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1333 90),(R Z6008 u68 68),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2148,(R Z6818 u68 68),Z2148,Z2148⟩,⟨(R Z3122 u116 116),(R Z7693 u98 98),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z472,(R (R Z5005 u76 76) u106 106),Z472,Z472⟩,⟨(R u90 Z1527 90),Z6167,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2345,Z6971,Z2345,Z2345⟩,(R u63 Z3269 63)⟩,⟨⟨Z713,(R (R Z5604 u48 48) u112 112),Z713,Z713⟩,⟨Z1818,(R Z6412 u98 98),Z1818,Z1818⟩,⟨(R u49 Z2595 49),(R Z7149 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u54 (R u22 Z1085 22) 54),(R Z5841 u106 106),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨(R Z2024 u104 104),(R Z6692 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2986,Z7387,Z2986,Z2986⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4680 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1388,Z6040,Z1388,Z1388⟩,⟨Z2219,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2219,Z2219⟩,⟨Z3183,(R (R Z7763 u98 98) u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z550 79),(R Z5045 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6195 u82 82) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2382,(R Z7000 u98 98),Z2382,Z2382⟩,Z3326⟩,⟨⟨(R u15 Z734 15),Z5658,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1836 40),(R Z6482 u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2670 u20 20),(R Z7187 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨Z1167,(R (R Z5870 u48 48) u112 112),Z1167,Z1167⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R Z6728 u68 68) u116 116),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u127 Z3050 127),Z7439,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4834 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z6083,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2251,Z6895,Z2251,Z2251⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z622 15),Z5138,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6222 u82 82) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),(R Z7047 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3439⟩,⟨⟨(R u79 Z754 79),(R (R Z5721 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R Z6539 u98 98),Z1896,Z1896⟩,⟨(R Z2750 u118 118),(R Z7229 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3690⟩⟩,⟨⟨⟨Z159,(R (R Z4174 u48 48) u112 112),Z159,Z159⟩,⟨(R u90 Z1262 90),(R (R Z5962 u68 68) u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2130 u106 106),(R (R Z6759 u68 68) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3093,Z7635,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4900 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1494,(R Z6131 u98 98),Z1494,Z1494⟩,⟨Z2303,Z6921,Z2303,Z2303⟩,(R u127 Z3251 127)⟩,⟨⟨Z686,(R (R Z5460 u48 48) u112 112),Z686,Z686⟩,⟨Z1786,Z6292,Z1786,Z1786⟩,⟨(R u113 Z2537 113),Z7081,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5768 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1925 40),Z6580,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2837 127),(R (R Z7253 u82 82) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1026 22),(R (R Z5812 u48 48) u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z6656,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),Z7338,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,(R (R Z4606 u48 48) u112 112),Z247,Z247⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z6016 u68 68),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2152,(R Z6825 u68 68),Z2152,Z2152⟩,⟨(R u63 Z3139 63),(R Z7724 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z5012 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1533 90),(R Z6172 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2354,Z6978,Z2354,Z2354⟩,(R u127 Z3292 127)⟩,⟨⟨Z717,(R (R Z5621 u48 48) u112 112),Z717,Z717⟩,⟨(R u40 Z1823 40),Z6431,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2607 49),Z7162,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z2029,(R Z6706 u116 116),Z2029,Z2029⟩,⟨(R u90 Z2995 90),Z7417,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z298 u86 86),Z4706,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1393,Z6054,Z1393,Z1393⟩,⟨Z2230,(R Z6855 u68 68),Z2230,Z2230⟩,⟨(R u54 Z3191 54),(R Z7795 u116 116),(R u54 Z3191 54),(R u54 Z3191 54)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,(R Z6200 u82 82),Z1606,Z1606⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7013 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u15 Z741 15),Z5670,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z6494 u98 98),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨Z2700,(R Z7193 u82 82),Z2700,Z2700⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5887 u82 82),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u40 Z2056 40) u48 48),(R (R Z6738 u68 68) u98 98),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u127 Z3061 127),(R Z7448 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4857,Z349,Z349⟩,⟨Z1447,(R Z6092 u116 116),Z1447,Z1447⟩,⟨Z2258,(R Z6902 u82 82),Z2258,Z2258⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z645 79),(R (R Z5153 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6231 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7052 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3455⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,(R Z6551 u98 98),Z1901,Z1901⟩,⟨(R u54 (R u22 Z2768 22) 54),(R Z7237 u82 82),(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,Z3696⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4426,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1273,(R Z5980 u68 68),Z1273,Z1273⟩,⟨Z2135,(R (R Z6769 u68 68) u98 98),Z2135,Z2135⟩,⟨Z3097,(R Z7646 u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z426 1),(R Z4919 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1499,Z6139,Z1499,Z1499⟩,⟨Z2326,Z6934,Z2326,Z2326⟩,(R u127 Z3255 127)⟩,⟨⟨Z695,(R (R Z5503 u48 48) u112 112),Z695,Z695⟩,⟨Z1796,(R Z6311 u98 98),Z1796,Z1796⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z7108 u98 98),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5775 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u54 Z1930 54),Z6588,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2847 127),(R (R Z7262 u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5819 u48 48) u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z6663 u116 116),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z7348,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z269,(R (R Z4636 u48 48) u112 112),Z269,Z269⟩,⟨Z1355,(R Z6026 u68 68),Z1355,Z1355⟩,⟨Z2156,(R Z6830 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5019 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1542,(R Z6182 u82 82),Z1542,Z1542⟩,⟨Z2358,Z6987,Z2358,Z2358⟩,(R u127 Z3299 127)⟩,⟨⟨Z721,(R Z5636 u106 106),Z721,Z721⟩,⟨Z1828,(R Z6440 u116 116),Z1828,Z1828⟩,⟨(R u113 Z2633 113),(R Z7171 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,(R (R Z5857 u48 48) u112 112),Z1148,Z1148⟩,⟨(R u40 Z2036 40),(R (R Z6714 u68 68) u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u90 Z3006 90),Z7425,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4718 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,(R Z6063 u98 98),Z1404,Z1404⟩,⟨Z2238,(R (R Z6878 u68 68) u116 116),Z2238,Z2238⟩,⟨Z3196,(R Z7841 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z580,Z5116,Z580,Z580⟩,⟨(R Z1630 u24 24),(R Z6210 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2401,(R Z7028 u116 116),Z2401,Z2401⟩,Z3395⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116),Z6519,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2712 49),(R (R Z7199 u82 82) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4102 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5934,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2096,(R (R Z6748 u68 68) u82 82),Z2096,Z2096⟩,⟨Z3071,(R Z7465 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z364,(R (R (R Z4885 u48 48) u106 106) u112 112),Z364,Z364⟩,⟨Z1471,(R Z6103 u82 82),Z1471,Z1471⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6907 u82 82) u98 98),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z5179 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1733,Z6248,Z1733,Z1733⟩,⟨(R u113 Z2529 113),(R Z7065 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3462⟩,⟨⟨(R u15 Z766 15),(R (R Z5748 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,(R (R Z6558 u98 98) u116 116),Z1912,Z1912⟩,⟨(R u54 Z2774 54),(R Z7243 u82 82),(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4475,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1317 90),(R (R Z5991 u68 68) u98 98),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2140,(R (R Z6783 u68 68) u98 98),Z2140,Z2140⟩,⟨Z3109,Z7655,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z441 65),(R Z4982 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1504,Z6148,Z1504,Z1504⟩,⟨Z2330,Z6941,Z2330,Z2330⟩,(R u127 Z3259 127)⟩,⟨⟨Z705,Z5589,Z705,Z705⟩,⟨Z1800,Z6331,Z1800,Z1800⟩,⟨(R u54 (R u49 Z2546 49) 54),Z7120,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3540⟩,⟨⟨(R Z940 u20 20),(R (R Z5783 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u54 Z1934 54),Z6600,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2855,(R Z7279 u82 82),Z2855,Z2855⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1081 22),(R (R Z5832 u48 48) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2003,(R Z6679 u116 116),Z2003,Z2003⟩,⟨Z2961,(R Z7357 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z284,(R (R (R Z4658 u48 48) u106 106) u112 112),Z284,Z284⟩,⟨Z1381,(R Z6034 u82 82),Z1381,Z1381⟩,⟨Z2212,(R (R Z6840 u68 68) u98 98),Z2212,Z2212⟩,⟨(R u127 Z3165 127),(R Z7758 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6190 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2368,(R Z6995 u98 98),Z2368,Z2368⟩,Z3320⟩,⟨⟨(R u15 Z728 15),(R (R Z5648 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1832,Z6470,Z1832,Z1832⟩,⟨(R Z2645 u116 116),(R (R Z7178 u82 82) u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1158 88),(R (R Z5863 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2043 40),(R Z6720 u68 68),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 Z3025 63),Z7433,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4746 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1421 90),Z6072,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2244,Z6885,Z2244,Z2244⟩,Z3213⟩,⟨⟨Z588,Z5128,Z588,Z588⟩,⟨(R u88 Z1646 88),(R Z6218 u82 82),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7038 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3420⟩,⟨⟨(R u79 Z749 79),(R (R Z5703 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1887,Z6532,Z1887,Z1887⟩,⟨(R u113 Z2739 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1256 u26 26),(R Z5955 u68 68),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2108,(R (R (R Z6754 u68 68) u82 82) u98 98),Z2108,Z2108⟩,⟨Z3086,(R Z7609 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z393 88),Z4895,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1481,Z6111,Z1481,Z1481⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6913 u82 82),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5189 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1737,Z6264,Z1737,Z1737⟩,⟨(R u113 Z2533 113),(R Z7072 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3488⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5757 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1920,(R Z6568 u98 98),Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R (R Z7248 u82 82) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4526 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1324 90),(R Z5996 u68 68),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2144,(R Z6806 u68 68),Z2144,Z2144⟩,⟨(R Z3118 u116 116),Z7674,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4997 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1514 22),(R Z6158 u116 116),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2341,Z6960,Z2341,Z2341⟩,Z3264⟩,⟨⟨Z709,Z5596,Z709,Z709⟩,⟨Z1813,(R Z6338 u116 116),Z1813,Z1813⟩,⟨(R u49 Z2550 49),(R Z7132 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3561⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u54 (R u40 Z1938 40) 54),Z6612,(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u40 Z2876 40),(R (R Z7284 u82 82) u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R Z5807 u48 48) u112 112),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R u54 Z1943 54),(R Z6620 u116 116),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u49 Z2930 49),(R Z7304 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4574 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z6011 u68 68),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2149,(R (R Z6819 u68 68) u98 98),Z2149,Z2149⟩,⟨(R Z3123 u116 116),(R (R Z7694 u98 98) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z480 u26 26),(R Z5007 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1529,Z6168,Z1529,Z1529⟩,⟨Z2347,(R Z6972 u98 98),Z2347,Z2347⟩,(R u63 Z3271 63)⟩,⟨⟨Z714,Z5606,Z714,Z714⟩,⟨(R u40 Z1819 40),Z6416,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2596 49),Z7158,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨(R Z2025 u104 104),Z6698,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2989 u26 26),(R Z7392 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z295,(R (R Z4694 u48 48) u112 112),Z295,Z295⟩,⟨Z1389,Z6044,Z1389,Z1389⟩,⟨Z2223,(R (R Z6847 u68 68) u98 98),Z2223,Z2223⟩,⟨(R u54 Z3186 54),(R Z7765 u98 98),(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6196 u82 82) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2383,Z7004,Z2383,Z2383⟩,Z3327⟩,⟨⟨(R u15 Z735 15),(R (R Z5659 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1837 40),(R Z6484 u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2671 u20 20),(R Z7190 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4033 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1171,Z5872,Z1171,Z1171⟩,⟨(R u40 Z2053 40),(R (R Z6731 u68 68) u82 82),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3051 127),Z7440,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4845 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1433 90),Z6084,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2252,(R Z6898 u116 116),Z2252,Z2252⟩,(R Z3225 u118 118)⟩,⟨⟨(R u15 Z631 15),Z5140,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6223 u82 82) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),(R Z7048 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨(R u79 Z755 79),Z5723,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R Z6540 u98 98),Z1897,Z1897⟩,⟨(R u54 Z2756 54),(R Z7233 u82 82),(R u54 Z2756 54),(R u54 Z2756 54)⟩,Z3691⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4178,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u90 Z1264 90),(R (R Z5964 u68 68) u82 82),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2131 u106 106),(R (R Z6760 u68 68) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3094,Z7638,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z414 1),(R Z4908 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z6132 u98 98),Z1495,Z1495⟩,⟨Z2304,(R Z6922 u98 98),Z2304,Z2304⟩,(R u127 Z3252 127)⟩,⟨⟨Z692,(R (R Z5469 u48 48) u112 112),Z692,Z692⟩,⟨Z1787,Z6306,Z1787,Z1787⟩,⟨(R u113 Z2538 113),Z7102,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1926 40),Z6583,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2840 127),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1027 22),(R (R Z5813 u48 48) u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R (R Z1972 u98 98) u104 104),Z6658,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2946 113),(R Z7340 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4610,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z6018 u68 68) u116 116),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2153,(R (R Z6826 u68 68) u116 116),Z2153,Z2153⟩,⟨(R u63 Z3140 63),(R Z7736 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5014 u76 76) u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1536,(R Z6174 u82 82),Z1536,Z1536⟩,⟨Z2355,(R Z6979 u116 116),Z2355,Z2355⟩,(R u127 Z3294 127)⟩,⟨⟨Z718,Z5623,Z718,Z718⟩,⟨(R u40 Z1824 40),Z6432,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2609 49),Z7166,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u54 (R u22 Z1096 22) 54),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨(R u40 Z2031 40),(R Z6707 u116 116),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u90 Z2998 90),(R Z7420 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4710 u48 48) u112 112),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1394,Z6056,Z1394,Z1394⟩,⟨Z2235,(R Z6862 u68 68),Z2235,Z2235⟩,⟨(R u54 Z3192 54),Z7836,(R u54 Z3192 54),(R u54 Z3192 54)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1627 u24 24),(R Z6202 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7024 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3357⟩,⟨⟨(R u79 Z742 79),(R (R Z5676 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R Z6495 u98 98),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116)⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z7196 u82 82),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5914 u98 98),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2083,(R Z6742 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z7449 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R (R Z4864 u48 48) u112 112),Z353,Z353⟩,⟨Z1452,Z6098,Z1452,Z1452⟩,⟨Z2262,(R Z6904 u82 82),Z2262,Z2262⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z646 79),(R (R Z5161 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),Z7057,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨(R u15 Z761 15),(R (R Z5739 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,(R Z6552 u98 98),Z1905,Z1905⟩,⟨(R u54 (R u22 Z2769 22) 54),(R (R Z7238 u82 82) u98 98),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩,Z3697⟩⟩,⟨⟨⟨Z194,(R (R Z4454 u48 48) u112 112),Z194,Z194⟩,⟨Z1277,(R Z5984 u68 68),Z1277,Z1277⟩,⟨Z2137,(R (R Z6776 u68 68) u116 116),Z2137,Z2137⟩,⟨Z3100,(R Z7647 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),(R Z4955 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z6140,Z1500,Z1500⟩,⟨Z2327,Z6935,Z2327,Z2327⟩,(R u127 Z3256 127)⟩,⟨⟨Z702,(R (R Z5504 u48 48) u112 112),Z702,Z702⟩,⟨Z1797,(R Z6312 u98 98),Z1797,Z1797⟩,⟨(R u49 Z2543 49),Z7114,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3528⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5777,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1931,(R Z6590 u116 116),Z1931,Z1931⟩,⟨(R u127 Z2849 127),(R Z7267 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),Z5823,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,(R Z6664 u116 116),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z7350 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,Z4646,Z275,Z275⟩,⟨Z1363,(R Z6027 u68 68),Z1363,Z1363⟩,⟨Z2189,(R Z6834 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R Z7754 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R (R (R Z5025 u48 48) u76 76) u112 112),Z512,Z512⟩,⟨(R u90 Z1545 90),(R Z6184 u82 82),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2365,(R Z6989 u116 116),Z2365,Z2365⟩,(R Z3316 u112 112)⟩,⟨⟨Z722,(R Z5637 u106 106),Z722,Z722⟩,⟨(R u40 Z1829 40),Z6446,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2634 113),(R Z7173 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1153 u24 24),(R (R Z5858 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2037 40),(R Z6715 u68 68),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u90 Z3009 90),Z7429,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z315 15),Z4726,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1413,(R Z6064 u98 98),Z1413,Z1413⟩,⟨Z2240,(R Z6880 u68 68),Z2240,Z2240⟩,(R u54 Z3197 54)⟩,⟨⟨Z581,Z5118,Z581,Z581⟩,⟨(R Z1631 u24 24),(R Z6212 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7031 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397⟩,⟨⟨(R u79 Z746 79),(R (R Z5694 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z6522 u116 116),Z1871,Z1871⟩,⟨(R u49 Z2717 49),(R Z7201 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),(R Z5942 u116 116),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2102,(R (R Z6749 u68 68) u82 82),Z2102,Z2102⟩,⟨Z3073,(R Z7483 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u40 Z366 40),Z4889,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1478,(R Z6104 u82 82),Z1478,Z1478⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6908 u82 82),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5183 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1734,(R Z6255 u98 98),Z1734,Z1734⟩,⟨(R u113 Z2530 113),Z7067,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨(R u79 Z786 79),(R (R Z5749 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,(R (R Z6559 u98 98) u116 116),Z1913,Z1913⟩,⟨Z2806,(R Z7244 u82 82),Z2806,Z2806⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4498 u48 48) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1318 90),(R (R Z5992 u68 68) u98 98),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2141,(R Z6784 u68 68),Z2141,Z2141⟩,⟨Z3110,(R Z7657 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4984 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1508 22),Z6151,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2331,Z6942,Z2331,Z2331⟩,(R u127 Z3260 127)⟩,⟨⟨Z706,(R Z5591 u106 106),Z706,Z706⟩,⟨Z1808,Z6334,Z1808,Z1808⟩,⟨(R u54 (R u49 Z2547 49) 54),Z7123,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3542⟩,⟨⟨(R Z941 u20 20),(R (R Z5784 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1935 40),Z6607,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2859,(R (R Z7280 u82 82) u116 116),Z2859,Z2859⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1082 22),(R (R Z5833 u48 48) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2015,(R Z6680 u116 116),Z2015,Z2015⟩,⟨Z2965,(R Z7358 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z286,(R (R (R Z4660 u48 48) u106 106) u112 112),Z286,Z286⟩,⟨Z1382,(R Z6035 u82 82),Z1382,Z1382⟩,⟨Z2214,(R (R Z6842 u68 68) u98 98),Z2214,Z2214⟩,⟨(R u127 Z3166 127),(R Z7759 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5040 u76 76) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6191 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2369 u48 48),(R Z6996 u98 98),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3323⟩,⟨⟨(R u15 Z730 15),(R (R Z5649 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1833,Z6472,Z1833,Z1833⟩,⟨Z2655,(R Z7179 u82 82),Z2655,Z2655⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3959 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1159 88),(R (R Z5864 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2046 40),(R (R Z6721 u68 68) u98 98),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3037 63),(R Z7434 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z6078,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2245,Z6886,Z2245,Z2245⟩,Z3215⟩,⟨⟨Z590,(R (R Z5134 u48 48) u112 112),Z590,Z590⟩,⟨(R u88 Z1647 88),(R Z6219 u82 82),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7041 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3433⟩,⟨⟨(R u79 Z750 79),(R (R Z5704 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,(R Z6534 u98 98),Z1892,Z1892⟩,⟨(R u113 Z2743 113),(R Z7226 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4158,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1257 u26 26),(R Z5956 u68 68),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2109,(R (R Z6755 u68 68) u82 82),Z2109,Z2109⟩,⟨Z3087,(R Z7631 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4896,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1482,Z6120,Z1482,Z1482⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6914 u82 82) u116 116),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u127 Z3248 127)⟩,⟨⟨Z669,Z5190,Z669,Z669⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨(R u113 Z2534 113),Z7077,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3489⟩,⟨⟨Z811,Z5758,Z811,Z811⟩,⟨Z1922,Z6570,Z1922,Z1922⟩,⟨(R u63 Z2826 63),(R (R Z7249 u82 82) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4534,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1326 90),(R Z6000 u68 68),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2145,(R (R Z6808 u68 68) u98 98),Z2145,Z2145⟩,⟨(R Z3119 u116 116),(R Z7679 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1515 22),(R Z6159 u116 116),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2342,Z6965,Z2342,Z2342⟩,(R u63 Z3265 63)⟩,⟨⟨Z710,Z5597,Z710,Z710⟩,⟨Z1814,(R Z6340 u116 116),Z1814,Z1814⟩,⟨(R u49 Z2551 49),(R Z7133 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3572⟩,⟨⟨(R u84 Z951 84),(R Z5799 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z1939 40),Z6615,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7286 u82 82),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5808,Z1023,Z1023⟩,⟨(R u54 Z1944 54),Z6628,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u49 Z2932 49),(R Z7322 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4576 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z6012 u68 68),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2150,(R Z6820 u68 68),Z2150,Z2150⟩,⟨(R u63 Z3127 63),(R Z7702 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1530,(R Z6169 u82 82),Z1530,Z1530⟩,⟨Z2348,Z6974,Z2348,Z2348⟩,(R u63 Z3273 63)⟩,⟨⟨Z715,Z5607,Z715,Z715⟩,⟨Z1821,Z6420,Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z7159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1093 22),(R Z5845 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2027 u104 104),Z6699,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2990 u26 26),(R Z7396 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z296 u86 86),Z4698,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1390,Z6050,Z1390,Z1390⟩,⟨Z2224,(R Z6851 u68 68),Z2224,Z2224⟩,⟨(R u54 Z3188 54),(R (R Z7767 u98 98) u116 116),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5050 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6198 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2384,(R Z7006 u116 116),Z2384,Z2384⟩,Z3328⟩,⟨⟨(R u15 Z737 15),Z5661,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1838,Z6490,Z1838,Z1838⟩,⟨(R Z2672 u20 20),(R Z7191 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4034 u48 48) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,Z5882,Z1181,Z1181⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6733 u68 68),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u127 Z3056 127),(R Z7441 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4847,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z6090 u116 116),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2256,Z6900,Z2256,Z2256⟩,Z3226⟩,⟨⟨(R u15 Z632 15),(R (R Z5144 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6224 u82 82) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),(R Z7049 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨(R u79 Z757 79),Z5724,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,(R Z6547 u98 98),Z1899,Z1899⟩,⟨(R u54 (R u22 Z2762 22) 54),(R Z7234 u82 82),(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩,Z3692⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4186,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1265 90),(R Z5968 u68 68),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2133 u106 106),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3095,(R Z7640 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z415 1),(R Z4910 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,Z6135,Z1496,Z1496⟩,⟨Z2318,Z6927,Z2318,Z2318⟩,(R u127 Z3253 127)⟩,⟨⟨Z693,(R (R Z5477 u48 48) u112 112),Z693,Z693⟩,⟨Z1788,Z6307,Z1788,Z1788⟩,⟨(R u113 Z2540 113),Z7106,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5772 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u54 (R u40 Z1927 40) 54),Z6584,(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u127 Z2841 127),(R (R Z7256 u82 82) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3842,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1065,Z5814,Z1065,Z1065⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z6660,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R Z7343 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4630,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1341,(R (R Z6019 u68 68) u116 116),Z1341,Z1341⟩,⟨Z2154,(R Z6828 u68 68),Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R (R Z7738 u98 98) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z5015 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1538 90),(R Z6175 u82 82),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2356,(R Z6982 u98 98),Z2356,Z2356⟩,(R u127 Z3295 127)⟩,⟨⟨Z719,(R (R Z5628 u48 48) u112 112),Z719,Z719⟩,⟨(R u40 Z1825 40),(R Z6438 u116 116),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2610 49),(R Z7167 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z5853 u48 48) u112 112),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u40 Z2033 40),(R Z6708 u116 116),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3002,Z7423,Z3002,Z3002⟩⟩,⟨⟨Z300,(R (R Z4714 u48 48) u112 112),Z300,Z300⟩,⟨Z1400,Z6058,Z1400,Z1400⟩,⟨Z2236,(R Z6873 u68 68),Z2236,Z2236⟩,⟨(R u54 Z3194 54),(R Z7837 u116 116),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨Z567,(R (R Z5098 u48 48) u112 112),Z567,Z567⟩,⟨(R Z1628 u24 24),(R Z6203 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7026,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3359⟩,⟨⟨(R u79 Z743 79),Z5679,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),Z6504,(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z7197 u82 82),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4070 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5915 u98 98),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2084,(R (R Z6745 u68 68) u116 116),Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,(R (R Z4872 u48 48) u112 112),Z354,Z354⟩,⟨Z1464,Z6099,Z1464,Z1464⟩,⟨(R Z2263 u48 48),(R Z6905 u82 82),(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5168 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6234,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),(R Z7058 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨(R u15 Z763 15),(R (R Z5743 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1906,(R Z6555 u98 98),Z1906,Z1906⟩,⟨(R u54 (R u22 Z2771 22) 54),(R Z7240 u82 82),(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4466,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z5986 u68 68),Z1287,Z1287⟩,⟨Z2138,(R Z6781 u68 68),Z2138,Z2138⟩,⟨Z3101,(R Z7648 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u22 Z1502 22),Z6146,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2328,(R Z6936 u98 98),Z2328,Z2328⟩,(R u127 Z3257 127)⟩,⟨⟨Z703,Z5587,Z703,Z703⟩,⟨Z1798,Z6314,Z1798,Z1798⟩,⟨(R u49 Z2544 49),(R Z7115 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨Z917,(R (R Z5779 u48 48) u112 112),Z917,Z917⟩,⟨(R u54 Z1932 54),(R Z6591 u116 116),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u127 Z2850 127),(R Z7268 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),(R (R Z5824 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1978 40),Z6670,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2956 113),Z7352,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z277,(R Z4654 u106 106),Z277,Z277⟩,⟨Z1364,(R Z6028 u68 68),Z1364,Z1364⟩,⟨Z2191,(R (R Z6836 u68 68) u116 116),Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R Z7755 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z5027 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1550 u86 86),(R Z6186 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2366,Z6991,Z2366,Z2366⟩,Z3317⟩,⟨⟨Z723,(R (R Z5643 u48 48) u112 112),Z723,Z723⟩,⟨(R u40 Z1830 40),(R Z6456 u98 98),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2635 113),(R Z7175 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),(R (R Z5859 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2040 40),(R Z6716 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3012 u106 106),Z7430,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4730,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6068,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2241,(R (R Z6882 u68 68) u116 116),Z2241,Z2241⟩,Z3200⟩,⟨⟨Z585,(R (R Z5123 u48 48) u112 112),Z585,Z585⟩,⟨(R u88 Z1643 88),(R Z6214 u82 82),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7035 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3417⟩,⟨⟨(R u79 Z747 79),(R (R Z5698 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R Z6524 u116 116),Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R (R Z7217 u82 82) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4118 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5943 u116 116),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2104,(R (R Z6752 u68 68) u82 82),Z2104,Z2104⟩,⟨Z3082,Z7587,Z3082,Z3082⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4890 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1479,Z6108,Z1479,Z1479⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6911 u82 82),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z5187 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1735,(R Z6256 u98 98),Z1735,Z1735⟩,⟨(R u113 Z2531 113),Z7070,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨(R u79 Z787 79),Z5750,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1918,(R (R Z6560 u98 98) u116 116),Z1918,Z1918⟩,⟨(R u63 Z2808 63),(R (R Z7245 u82 82) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4510,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1320 90),(R Z5994 u68 68),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2142,(R Z6788 u68 68),Z2142,Z2142⟩,⟨Z3113,Z7662,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1509 22),Z6152,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2338,(R Z6943 u116 116),Z2338,Z2338⟩,(R u127 Z3261 127)⟩,⟨⟨Z707,(R (R Z5594 u48 48) u112 112),Z707,Z707⟩,⟨Z1809,Z6335,Z1809,Z1809⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z7125 u116 116),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3553⟩,⟨⟨(R u84 Z948 84),(R (R Z5785 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z6608,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u54 Z2860 54),(R Z7282 u82 82),(R u54 Z2860 54),(R u54 Z2860 54)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u54 (R u22 Z1083 22) 54),(R (R Z5834 u48 48) u112 112),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z2016,Z6688,Z2016,Z2016⟩,⟨Z2968,(R Z7361 u98 98),Z2968,Z2968⟩⟩,⟨⟨Z288,(R Z4670 u106 106),Z288,Z288⟩,⟨Z1383,(R Z6036 u82 82),Z1383,Z1383⟩,⟨Z2217,(R (R Z6843 u68 68) u98 98),Z2217,Z2217⟩,⟨Z3177,(R (R Z7760 u98 98) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5041 u76 76) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6192 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2370 u48 48),(R Z6997 u98 98),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3324⟩,⟨⟨(R u15 Z731 15),Z5653,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,Z6474,Z1834,Z1834⟩,⟨Z2664,(R Z7183 u82 82),Z2664,Z2664⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3971,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1161 88),(R (R Z5865 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2049 40),(R Z6722 u68 68),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3045 127),Z7436,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4764 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1424 90),Z6080,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2246,Z6888,Z2246,Z2246⟩,Z3219⟩,⟨⟨Z618,Z5135,Z618,Z618⟩,⟨(R u88 Z1649 88),(R Z6220 u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7042 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨(R u79 Z751 79),Z5708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z6535 u98 98),Z1893,Z1893⟩,⟨(R u113 Z2744 113),(R Z7227 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩⟩,⟨⟨⟨Z146,(R Z4162 u106 106),Z146,Z146⟩,⟨(R Z1259 u26 26),(R Z5958 u68 68),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2121,(R (R Z6756 u68 68) u82 82),Z2121,Z2121⟩,⟨Z3089,(R Z7633 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z406,(R (R Z4898 u48 48) u112 112),Z406,Z406⟩,⟨Z1483,Z6127,Z1483,Z1483⟩,⟨Z2295,(R Z6916 u82 82),Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨Z671,Z5432,Z671,Z671⟩,⟨Z1782,Z6276,Z1782,Z1782⟩,⟨(R u113 Z2535 113),Z7078,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5759,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z6572,Z1923,Z1923⟩,⟨Z2829,(R (R Z7251 u82 82) u98 98),Z2829,Z2829⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4538 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1327 90),(R Z6006 u68 68),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2146,(R (R Z6815 u68 68) u116 116),Z2146,Z2146⟩,⟨Z3120,(R Z7689 u98 98),Z3120,Z3120⟩⟩,⟨⟨Z455,(R Z5001 u76 76),Z455,Z455⟩,⟨Z1516,(R Z6160 u116 116),Z1516,Z1516⟩,⟨Z2343,(R Z6968 u116 116),Z2343,Z2343⟩,(R u63 Z3266 63)⟩,⟨⟨Z711,Z5599,Z711,Z711⟩,⟨Z1815,Z6346,Z1815,Z1815⟩,⟨(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),(R (R Z7134 u98 98) u116 116),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118)⟩,Z3575⟩,⟨⟨(R u84 Z952 84),Z5802,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 (R u40 Z1940 40) 54),Z6616,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨Z2912,(R (R Z7287 u82 82) u116 116),Z2912,Z2912⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1025 22),(R (R Z5811 u48 48) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1959,Z6655,Z1959,Z1959⟩,⟨(R u113 Z2940 113),Z7331,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4578,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z6015 u68 68),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2151,(R Z6824 u68 68),Z2151,Z2151⟩,⟨(R u63 Z3128 63),Z7708,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z5011 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1532 90),(R Z6170 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2353,Z6977,Z2353,Z2353⟩,(R u127 Z3291 127)⟩,⟨⟨Z716,(R (R Z5613 u48 48) u112 112),Z716,Z716⟩,⟨Z1822,Z6428,Z1822,Z1822⟩,⟨(R u49 Z2598 49),(R Z7160 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u54 (R u22 Z1094 22) 54),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨(R Z2028 u104 104),Z6700,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2992,Z7412,Z2992,Z2992⟩⟩,⟨⟨(R Z297 u86 86),Z4702,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1392,Z6052,Z1392,Z1392⟩,⟨Z2229,(R (R Z6853 u68 68) u116 116),Z2229,Z2229⟩,⟨Z3189,(R Z7788 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6199 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2394,Z7011,Z2394,Z2394⟩,Z3351⟩,⟨⟨(R u15 Z739 15),(R (R Z5668 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6492,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R Z2673 u20 20),(R (R Z7192 u82 82) u98 98),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4035 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5883,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6737 u68 68),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u127 Z3057 127),(R Z7444 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4855 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u84 Z1438 84),(R Z6091 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2257,(R Z6901 u82 82),Z2257,Z2257⟩,(R Z3227 u118 118)⟩,⟨⟨(R u15 Z634 15),Z5146,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2520 49),(R (R Z7050 u82 82) u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3454⟩,⟨⟨(R u15 Z759 15),(R (R Z5728 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,(R Z6548 u98 98),Z1900,Z1900⟩,⟨(R u54 Z2767 54),(R (R Z7235 u82 82) u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩,Z3694⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4354 u48 48) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u90 Z1268 90),(R Z5970 u68 68),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2134 u106 106),(R (R Z6763 u68 68) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3096,(R Z7644 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1497,Z6136,Z1497,Z1497⟩,⟨Z2319,(R Z6929 u116 116),Z2319,Z2319⟩,(R u127 Z3254 127)⟩,⟨⟨Z694,(R (R (R Z5490 u48 48) u106 106) u112 112),Z694,Z694⟩,⟨Z1789,(R Z6310 u98 98),Z1789,Z1789⟩,⟨Z2541,Z7107,Z2541,Z2541⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5774,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1928 40),Z6587,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2846 127),(R Z7260 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),Z5816,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6662 u116 116),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),Z7345,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4634 u48 48) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1343,(R (R Z6020 u68 68) u116 116),Z1343,Z1343⟩,⟨Z2155,(R (R Z6829 u68 68) u98 98),Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R Z7740 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1539 90),(R Z6176 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2357,Z6984,Z2357,Z2357⟩,(R u127 Z3297 127)⟩,⟨⟨Z720,(R (R (R Z5634 u48 48) u106 106) u112 112),Z720,Z720⟩,⟨Z1826,(R Z6439 u116 116),Z1826,Z1826⟩,⟨(R u113 Z2632 113),Z7169,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z5854,Z1129,Z1129⟩,⟨(R u40 Z2034 40),(R Z6713 u68 68),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u90 Z3004 90),(R Z7424 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4716 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,(R Z6062 u98 98),Z1401,Z1401⟩,⟨Z2237,(R (R Z6875 u68 68) u116 116),Z2237,Z2237⟩,⟨(R u54 Z3195 54),Z7839,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨Z579,Z5115,Z579,Z579⟩,⟨Z1629,(R Z6204 u82 82),Z1629,Z1629⟩,⟨(R (R Z2400 u106 106) u112 112),Z7027,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3380⟩,⟨⟨(R u79 Z744 79),(R (R Z5683 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6512,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7198 u82 82),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5930,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2095,(R Z6747 u68 68),Z2095,Z2095⟩,⟨Z3068,(R Z7458 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4879 u48 48) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1470,(R Z6102 u82 82),Z1470,Z1470⟩,⟨Z2276,(R Z6906 u82 82),Z2276,Z2276⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1723,Z6244,Z1723,Z1723⟩,⟨(R u113 Z2527 113),Z7062,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨(R u15 Z764 15),(R (R Z5747 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R Z6556 u98 98),Z1911,Z1911⟩,⟨(R u54 (R u22 Z2773 22) 54),(R Z7242 u82 82),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4470,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1315 90),(R (R Z5990 u68 68) u98 98),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2139,(R Z6782 u68 68),Z2139,Z2139⟩,⟨Z3107,(R (R Z7649 u98 98) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z440 65),(R Z4979 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,Z6147,Z1503,Z1503⟩,⟨Z2329,Z6937,Z2329,Z2329⟩,(R u127 Z3258 127)⟩,⟨⟨Z704,Z5588,Z704,Z704⟩,⟨Z1799,Z6330,Z1799,Z1799⟩,⟨(R u49 Z2545 49),(R Z7118 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3538⟩,⟨⟨(R Z938 u20 20),Z5780,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1933,(R Z6592 u116 116),Z1933,Z1933⟩,⟨(R u127 Z2852 127),(R (R Z7269 u82 82) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R (R Z5828 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1989,Z6672,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z7356 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z282,(R (R (R Z4657 u48 48) u106 106) u112 112),Z282,Z282⟩,⟨Z1366,Z6030,Z1366,Z1366⟩,⟨Z2210,(R (R Z6839 u68 68) u98 98),Z2210,Z2210⟩,⟨(R u127 Z3164 127),(R (R Z7756 u98 98) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1553,(R Z6188 u82 82),Z1553,Z1553⟩,⟨Z2367,(R Z6993 u98 98),Z2367,Z2367⟩,Z3318⟩,⟨⟨(R u15 Z726 15),(R (R Z5647 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1831 40),Z6460,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2636 113),(R Z7177 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1156 88),Z5862,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2042 40),(R Z6719 u68 68),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 Z3024 63),(R Z7431 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4744 u76 76) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6071,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2242,(R Z6884 u82 82),Z2242,Z2242⟩,Z3209⟩,⟨⟨Z587,Z5125,Z587,Z587⟩,⟨Z1645,(R Z6216 u82 82),Z1645,Z1645⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7037 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3418⟩,⟨⟨(R u79 Z748 79),(R (R Z5702 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,Z6530,Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R Z7222 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,(R Z5954 u68 68),Z1235,Z1235⟩,⟨Z2107,(R (R Z6753 u68 68) u82 82),Z2107,Z2107⟩,⟨Z3085,(R (R Z7594 u98 98) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4894 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1480,Z6110,Z1480,Z1480⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6912 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5188 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1736,Z6260,Z1736,Z1736⟩,⟨(R u113 Z2532 113),Z7071,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3467⟩,⟨⟨(R u79 Z792 79),Z5752,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1919,(R Z6567 u98 98),Z1919,Z1919⟩,⟨(R u63 Z2811 63),(R Z7247 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4522,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1321 90),(R Z5995 u68 68),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2143,(R (R Z6790 u68 68) u116 116),Z2143,Z2143⟩,⟨Z3116,(R Z7664 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z449 65),(R Z4991 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z6156,Z1510,Z1510⟩,⟨Z2340,Z6945,Z2340,Z2340⟩,(R u127 Z3263 127)⟩,⟨⟨Z708,Z5595,Z708,Z708⟩,⟨Z1812,Z6336,Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R Z7131 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3555⟩,⟨⟨(R u84 Z949 84),(R (R Z5792 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1937 40),Z6611,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u54 (R u40 Z2871 40) 54),(R Z7283 u82 82),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1084 22),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2022,(R Z6691 u116 116),Z2022,Z2022⟩,⟨Z2977,(R Z7374 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z291,(R (R Z4678 u48 48) u112 112),Z291,Z291⟩,⟨Z1387,Z6038,Z1387,Z1387⟩,⟨Z2218,(R (R Z6844 u68 68) u98 98),Z2218,Z2218⟩,⟨(R u54 Z3182 54),(R Z7762 u98 98),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6194 u82 82) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2372 u48 48),(R (R Z6998 u98 98) u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3325⟩,⟨⟨(R u15 Z732 15),Z5654,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1835 40),Z6476,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2668,(R (R Z7185 u82 82) u116 116),Z2668,Z2668⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z3978,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R u88 Z1162 88),(R (R Z5869 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z6726 u68 68),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u127 Z3049 127),Z7438,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4831 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u84 Z1429 84),Z6082,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2250,(R Z6891 u98 98),Z2250,Z2250⟩,Z3222⟩,⟨⟨(R u15 Z621 15),Z5136,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1655,(R (R Z6221 u82 82) u116 116),Z1655,Z1655⟩,⟨(R u49 Z2509 49),(R (R Z7043 u82 82) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3437⟩,⟨⟨(R u79 Z753 79),(R (R Z5713 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z6536 u98 98),Z1894,Z1894⟩,⟨(R u113 Z2745 113),(R (R Z7228 u82 82) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3689⟩⟩,⟨⟨⟨Z156,Z4170,Z156,Z156⟩,⟨(R Z1260 u26 26),(R Z5960 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2122,(R (R Z6758 u68 68) u82 82),Z2122,Z2122⟩,⟨Z3091,Z7634,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4899 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1490,(R Z6130 u98 98),Z1490,Z1490⟩,⟨Z2300,Z6917,Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨Z680,(R (R Z5439 u48 48) u112 112),Z680,Z680⟩,⟨Z1783,Z6280,Z1783,Z1783⟩,⟨(R u113 Z2536 113),(R Z7079 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5764 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1924,Z6579,Z1924,Z1924⟩,⟨(R u127 Z2834 127),(R (R Z7252 u82 82) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4542,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1330 90),(R Z6007 u68 68),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2147,(R Z6817 u68 68),Z2147,Z2147⟩,⟨(R Z3121 u116 116),(R Z7692 u98 98),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z459,(R Z5003 u76 76),Z459,Z459⟩,⟨(R u22 Z1520 22),Z6166,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2344,Z6970,Z2344,Z2344⟩,(R u63 Z3268 63)⟩,⟨⟨Z712,(R Z5601 u106 106),Z712,Z712⟩,⟨Z1817,(R Z6411 u98 98),Z1817,Z1817⟩,⟨Z2594,(R Z7136 u98 98),Z2594,Z2594⟩,Z3585⟩,⟨⟨Z969,(R (R Z5803 u48 48) u112 112),Z969,Z969⟩,⟨(R u54 Z1941 54),(R Z6618 u116 116),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u49 Z2920 49),(R (R Z7291 u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25168 ok25168)
