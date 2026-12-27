import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s35133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 1044926380263669798) (lf 57349)) (node (lf 6509830169) (lf 837748701971038224) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 1080983764853325914) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 134148204101727) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885787659) (lf 13087014947) (lf 7231970451485188653106) (lf 2885787659)) (node (lf 1400875) (lf 1135009369000722456) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 945860935041040404) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1044949472155336716) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 107213658783784) (lf 14764834872) (lf 3422724115)) (node (lf 12617924756) (lf 9150368779262130241576) (lf 12617924756) (lf 12617924756)) (node (lf 139103053766813) (lf 945860936517435434) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 846758101054357524) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 1080981571400237142) (lf 990907380030652486) (lf 14698111123)) (node (lf 16980091067) (lf 8855401021365870575662) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 120959433957444) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 111055640920100) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3473761) (lf 882803388063301680) (lf 1335435)) (node (lf 10773348921001831055364) (lf 981863890047156240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339913230) (lf 122604942032908) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 909804095509135372) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 1116999919636250640) (lf 9002920932959310135346) (lf 7453250302387237781643)) (node (lf 1392780) (lf 1135043453861691416) (lf 1392780) (lf 1392780)) (node (lf 14295802005) (lf 122607492284452) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710125199416) (lf 882786895388770324) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190509587) (lf 981891932828155950) (lf 8560199080687033729084) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 9297996775047603634216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585337444088922144) (lf 134153237332016) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445859000902036996286) (lf 936859783100186644) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 783705503086870544) (lf 8560235117180634153034) (lf 103914386186389)) (node (lf 1597507) (lf 8855392018564662329398) (lf 1597507) (lf 1597507)) (node (lf 108807456308923179341512744) (lf 120959568175174) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506479) (lf 120959432949796) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3260781) (lf 891820483057057840) (lf 10000375941)) (node (lf 127005875364007) (lf 1134992876326060056) (lf 127005875364007) (lf 127005875364007)) (node (lf 131955422773392) (lf 114358605307916) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315731) (lf 76973062094860) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 131952334995480) (lf 1044938474622779448) (lf 1140973579)) (node (lf 855780147877691534) (lf 9150368772665060474908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650839) (lf 14764728356) (lf 16577650839) (lf 16577650839)) (node (lf 16980598971) (lf 846758097833033748) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 891820485607211076) (lf 1237015)) (node (lf 8120639513) (lf 981877084186689576) (lf 8120639513) (lf 8120639513)) (node (lf 1892547) (lf 105015977410616) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9003056024455457079316) (lf 3162371) (lf 3162371))) (node (node (lf 8117288054694580748428) (lf 7822122127965194256400) (lf 127557308350568) (lf 8117288054694580748428)) (node (lf 1026937276495052932) (lf 9298113878533520130106) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 111063493083210) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 1098989367538040868) (lf 3522875) (lf 3522875)))) (node (node (node (lf 891803995751956615) (lf 3424633) (lf 111057922768944) (lf 891803995751956615)) (node (lf 7046766631) (lf 95663954444312) (lf 7046766631) (lf 7046766631)) (node (lf 133605092925651) (lf 105013292957716) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 7748515293456293724172) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140973581) (lf 1116999920441557020) (lf 1098987168514752568) (lf 1140973581)) (node (lf 11289668611578869858322) (lf 8855392004271011168284) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733439179) (lf 891817740720455718) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498824900668) (lf 9002812830075578630164) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10330428900450345598996) (lf 119859854393416) (lf 1044956072983199812) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 837765193034842158) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 882808887433527356) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 108856349163556) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 783705504831881232) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 1117024657037197384) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211047) (lf 115461539594322) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 91266713255974) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 9002812842170206535722) (lf 155659)) (node (lf 10805813393) (lf 954842291477479440) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 1135039055815114848) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 6936642381429482881036) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885902347) (lf 878294295977984016) (lf 936856486578520114) (lf 2885902347)) (node (lf 12550791339) (lf 138546787188760) (lf 12550791339) (lf 12550791339)) (node (lf 14295916741) (lf 122610311659540) (lf 14295916741) (lf 14295916741)) (node (lf 16712130743) (lf 8560235083095773691916) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1116999921246863400) (lf 134148204101688) (lf 10403094675)) (node (lf 134153036513428) (lf 7600878305864728363048) (lf 134153036513428) (lf 134153036513428)) (node (lf 1135028616763703452) (lf 1098983323848310826) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 7748515297854340235284) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 1080983770423492698) (lf 1044956073117417542) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 9150666020136072118318) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 1044942872669577284) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 127550328602660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 108856349229104) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 9150666003643397701648) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405666967751) (lf 860285394758287372) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 76973061996556) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 92369915805720) (lf 990907378688475186) (lf 1946296333)) (node (lf 26941189349415) (lf 756690504137375772) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206549) (lf 107758515421220) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283625) (lf 120956211462164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046451145187346) (lf 1116999921649516590) (lf 114361826639932) (lf 10182981046451145187346)) (node (lf 855784546461073558) (lf 1080956277062434856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942181) (lf 882810542271004722) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 9002920916466635718676) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730843) (lf 927820693310210064) (lf 120959835930698) (lf 121508719730843)) (node (lf 680003) (lf 1080963973644025910) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 108864469827654) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162419) (lf 909835981346619428) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3408241) (lf 120959432949808) (lf 1105927)) (node (lf 8486322021408760414342) (lf 92363808899096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 120955675074572) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 882782497342423052) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 756694358065217564) (lf 114362363183160) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 819740900531290140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644751572) (lf 7248535588) (lf 16644751572) (lf 16644751572)) (node (lf 16846250171) (lf 114359141793812) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 963877535123947578) (lf 990902981849858116) (lf 5838921751)) (node (lf 33539064487979) (lf 1116985074618466344) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 108864469516344) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 882796790993436708) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615890572) (lf 9297861653864642740240) (lf 120960372801618) (lf 8117414157133615890572)) (node (lf 56630151028807) (lf 1135009369001033786) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 134154378182692) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1677860869) (lf 3187075) (lf 127557308317744) (lf 1677860869)) (node (lf 3825541157) (lf 837769590141796376) (lf 3825541157) (lf 3825541157)) (node (lf 133605361377491) (lf 860290892853379092) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 936857583540027404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3288604689) (lf 819747502097350696) (lf 1044946171204288568) (lf 3288604689)) (node (lf 12282388627) (lf 1080949679992864796) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 945847187588923430) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224522429) (lf 114359141859348) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959660571) (lf 131948912115779) (lf 9003056050843736145988) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 9150422825756193669166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 1044940129527726140) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 14764343332) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 783705506442493968) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 1117005965339394126) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 127558114336872) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 891803990382542886) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8560172049193664806954) (lf 1204357)) (node (lf 352291) (lf 1134986279256653840) (lf 352291) (lf 352291)) (node (lf 7315431437) (lf 12818571312) (lf 7315431437) (lf 7315431437)) (node (lf 13577380161132188991536) (lf 936830095748923404) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10403029131) (lf 837759150552727568) (lf 9002893911361545863218) (lf 10403029131)) (node (lf 15772115115) (lf 1117009263874179096) (lf 15772115115) (lf 15772115115)) (node (lf 134705007206611) (lf 105013293449236) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 1098999264753647628) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 837765192095219747) (lf 990899682778054716) (lf 14161207443)) (node (lf 31339772796951) (lf 9150404808059149271080) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 107764957872176) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 9002893894868871446548) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 131954482479200) (lf 9003056051943247773766) (lf 33537050976269)) (node (lf 1564847) (lf 837769592691966006) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 1098986069003329604) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 891816085010481188) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3309923) (lf 14764408880) (lf 303109)) (node (lf 88859811084653856798556166) (lf 783712100156669976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297862) (lf 860290892316508172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255332403) (lf 7305676342096147333132) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940491) (lf 107214866432024) (lf 1098999267303784498) (lf 9731940491)) (node (lf 25841409253391) (lf 9150341751067296202780) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 122608834625572) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284712) (lf 7231871355800711905300) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 107214598111286) (lf 1044956072446328892) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 8855364989270316662824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 909832140035276850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056889) (lf 114359142285332) (lf 1056889) (lf 1056889))) (node (node (lf 103914654638221) (lf 1080943082922508304) (lf 1098989367538319434) (lf 103914654638221)) (node (lf 1728707) (lf 9298239977124063477814) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 1099000917913403462) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 1044943972181000228) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3539313) (lf 909835981346619440) (lf 581639)) (node (lf 31338833174565) (lf 92365419511832) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026216531) (lf 76973062479884) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867109) (lf 945832893065134092) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892722831) (lf 878301993364799516) (lf 107759387836472) (lf 13892722831)) (node (lf 7583703087) (lf 7822257242551085383708) (lf 7583703087) (lf 7583703087)) (node (lf 2031830) (lf 860280998456541222) (lf 2031830) (lf 2031830)) (node (lf 68727732084845) (lf 1098959680723877908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642887) (lf 1080966176089964602) (lf 120960239304772) (lf 14429642887)) (node (lf 11585104750433446281258) (lf 9298275998224501112872) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 7315726437) (lf 122609640030264) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 91266713174052) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 756683907067609104) (lf 127558113656936) (lf 221207)) (node (lf 56630687883271) (lf 1080977167783411784) (lf 56630687883271) (lf 56630687883271)) (node (lf 1126030764498567338) (lf 127557308317791) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 14764834852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282961) (lf 3416479) (lf 115455969345584) (lf 4899282961)) (node (lf 7046832169) (lf 1080963973643681816) (lf 7046832169) (lf 7046832169)) (node (lf 8043744303020015894674) (lf 891817739512496148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 9002902897670079692812) (lf 16980549861) (lf 16980549861))) (node (node (lf 87970662170764) (lf 92369916067880) (lf 14765654072) (lf 87970662170764)) (node (lf 16308920467) (lf 9298239962830412316700) (lf 16308920467) (lf 16308920467)) (node (lf 138003407790235) (lf 1098983323579875366) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 81371108671508) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3959644171) (lf 113260637192270) (lf 990902981984075846) (lf 3959644171)) (node (lf 4094124061) (lf 1080959575597318190) (lf 4094124061) (lf 4094124061)) (node (lf 7986815079) (lf 1004411581708681284) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 882803388063301668) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627507527822) (lf 6863008529720864587792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 981901273442500692) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 14967079020) (lf 16175194287) (lf 16175194287)) (node (lf 3440975) (lf 8560181054193896308774) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1044949474168602666) (lf 1204359)) (node (lf 1466531) (lf 8855391997673941401616) (lf 1466531) (lf 1466531)) (node (lf 182526178525196) (lf 860268902083624972) (lf 182526178525196) (lf 182526178525196)) (node (lf 132507124957392) (lf 9002677717688710758412) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13624270987) (lf 89619862126608) (lf 9002902918560800620594) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 136347495694360) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804037) (lf 105014500835364) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515496) (lf 81367081975828) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7748434236364146507923) (lf 107214061240366) (lf 990900782289698876) (lf 7748434236364146507923)) (node (lf 11437233557518980268054) (lf 8043618178033072422952) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1827035) (lf 115455096930352) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 990900779605344276) (lf 2023647) (lf 2023647))) (node (node (lf 10478020867438799962124) (lf 1135039060579942512) (lf 1044949476316086346) (lf 10478020867438799962124)) (node (lf 1441222253529727024) (lf 1080963973643829302) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 66528037642281) (lf 114362497622086) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 891820483057057828) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 114361826246704) (lf 4630618117)) (node (lf 127005338443943) (lf 954848888546885656) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 891817738975625228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 882782497342357516) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279629) (lf 117658683621400) (lf 891816085010481208) (lf 10537279629)) (node (lf 11142328842320922066958) (lf 783712101901647900) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16577650899) (lf 115461539381284) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 7231889370199221420052) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670533) (lf 100066497658934) (lf 936857587298123844) (lf 117108525670533)) (node (lf 66524279136297) (lf 9150539916047970631720) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 120958225211442) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 1044956069761974292) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572181645) (lf 6420169578360718196752) (lf 1098993771758911570) (lf 121506572181645)) (node (lf 125908377182341) (lf 1135009369000837178) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425576) (lf 120959835824202) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 945866977925742628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 108858899480624) (lf 13355835527)) (node (lf 3288670247) (lf 819750793317302296) (lf 3288670247) (lf 3288670247)) (node (lf 102158438002440724053245970) (lf 81370236092436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681428) (lf 936852085981806604) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706439) (lf 963877533110681628) (lf 945864778902454328) (lf 13892706439)) (node (lf 62125695639569) (lf 85768350007324) (lf 62125695639569) (lf 62125695639569)) (node (lf 50033349713947) (lf 122606687027238) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619436) (lf 936846588960456724) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3825410071) (lf 1135014320964337722) (lf 990907379896434756) (lf 3825410071)) (node (lf 103916399648923) (lf 819750796135940142) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 12818677816) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 93465736462372) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 9150341744470226436112) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 119853210615880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 120960373481554) (lf 8389501029) (lf 8389501029)) (node (lf 3293509) (lf 134148204101668) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152083657146372) (lf 3506559) (lf 127550597431344) (lf 9740205152083657146372)) (node (lf 15570641062) (lf 954865381221548056) (lf 15570641062) (lf 15570641062)) (node (lf 1744981) (lf 909808494965243924) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8560199054298754662412) (lf 8121147479) (lf 8121147479))) (node (node (lf 114359947894924) (lf 963877533915988008) (lf 120960372588600) (lf 114359947894924)) (node (lf 12685041813) (lf 783718698971414568) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029609626) (lf 882810541734133802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 7453331363877431509012) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 1135020368882270286) (lf 120960239321158) (lf 10537361547)) (node (lf 1548475) (lf 954858784957300782) (lf 1548475) (lf 1548475)) (node (lf 7986798663) (lf 114362363404356) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 1098976173398310948) (lf 3440927) (lf 3440927))) (node (node (lf 270365) (lf 8855256889685120040976) (lf 270365) (lf 270365)) (node (lf 58829979607051) (lf 9298239993616737894484) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911023) (lf 127550597431391) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 1044949473900167206) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 1098969576329019430) (lf 155653)) (node (lf 270353) (lf 8855274904083629555728) (lf 270353) (lf 270353)) (node (lf 981897982089117834) (lf 1117012562409160794) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946225) (lf 134155384815724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5033271307) (lf 136352529055779) (lf 936852088531943474) (lf 5033271307)) (node (lf 32438747488267) (lf 6443040792) (lf 32438747488267) (lf 32438747488267)) (node (lf 1531287650685304900) (lf 945837291984273428) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712130803) (lf 114358605414412) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 1080956280485314600) (lf 134155183489080) (lf 5570207763)) (node (lf 16376103090) (lf 9297942731852075089960) (lf 16376103090) (lf 16376103090)) (node (lf 139103053717661) (lf 120959098241066) (lf 139103053717661) (lf 139103053717661)) (node (lf 14093889000144529899614) (lf 7305793440084505690132) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12550627467) (lf 1117010368419266646) (lf 8560235114981610897478) (lf 12550627467)) (node (lf 139100906021021) (lf 1080959575597514798) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 120959433171012) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 13959102500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3490145) (lf 114361155076144) (lf 1597579)) (node (lf 1315106069256880132) (lf 1080943082923098128) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912858300615) (lf 860278797688422412) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986913395) (lf 114358604824588) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 1134996725959720976) (lf 945870282903142450) (lf 1155085)) (node (lf 12617859212) (lf 6420223628153316507676) (lf 12617859212) (lf 12617859212)) (node (lf 16443416725) (lf 12818251812) (lf 16443416725) (lf 16443416725)) (node (lf 136905775554793) (lf 891794094777729044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944596496389) (lf 95668451147822) (lf 945870283574231100) (lf 15944596496389)) (node (lf 100617327796375) (lf 927833887450136616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 134148203995184) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105473) (lf 990902978628632596) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 819734300642705424) (lf 945866979670638666) (lf 121506572230805)) (node (lf 565315) (lf 9150539923744552026166) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 120959567388742) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211569) (lf 1044942872669356068) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 909834881834975280) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 783718697226534936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131955422773392) (lf 945860934504169484) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315699) (lf 801717703244398604) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 131954482479128) (lf 103361341259832) (lf 1140973575)) (node (lf 1071961176664260774) (lf 9297942725255005323292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 127556167467044) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 882786895388868628) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 9002902928456405270596) (lf 3691192343)) (node (lf 66524279021593) (lf 8855419032465845207080) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 107764957872184) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1098959680724369428) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939732) (lf 702640713149677584) (lf 1099005866386817128) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 981886979791339578) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 111057922941002) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 14765654052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677860871) (lf 3449251) (lf 1098989367538040880) (lf 1677860871)) (node (lf 31339370061861) (lf 1080959575597105176) (lf 31339370061861) (lf 31339370061861)) (node (lf 118211795902611) (lf 860285395295158292) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114419) (lf 990899679556829196) (lf 16712114419) (lf 16712114419))) (node (node (lf 3288473615) (lf 1134996726765027356) (lf 114362765885496) (lf 3288473615)) (node (lf 11289920813158002606098) (lf 9150539909450900865052) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139091) (lf 909832139229970470) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 882786895388934164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 13087014984) (lf 120959433277508) (lf 1269787)) (node (lf 138001260109995) (lf 7822257252446690033710) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 891817742196850748) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 111055640854564) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 7822203192758487072784) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 1135039055815114824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 115455969452114) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 7231925408891845099558) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 936852087995072554) (lf 77978150488493595035746308)) (node (lf 10805805200) (lf 79171280240656) (lf 10805805200) (lf 10805805200)) (node (lf 7315480645) (lf 1135043453861691488) (lf 7315480645) (lf 7315480645)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033385995) (lf 878297594512916496) (lf 7748515314347014651954) (lf 5033385995)) (node (lf 11745452171) (lf 113256140750872) (lf 11745452171) (lf 11745452171)) (node (lf 16443416787) (lf 1044940126843371540) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 945832894810177548) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 1134999476013858856) (lf 7305793462074738245692) (lf 12013707411)) (node (lf 16376103060) (lf 7822239234749645635624) (lf 16376103060) (lf 16376103060)) (node (lf 138553297944732) (lf 105015306240048) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 990899680093700116) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 120959567495238) (lf 1286173)) (node (lf 16980091037) (lf 9298239972726016966702) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 107764958199876) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 7248216100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3195235) (lf 111055640920112) (lf 1089541)) (node (lf 56628540203047) (lf 9298239956233342550032) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858267791) (lf 801717705861644300) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986896979) (lf 1098955282677268492) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946263557) (lf 107213658325016) (lf 8560235103986494619698) (lf 1946263557)) (node (lf 26941189349391) (lf 7822176177757792567324) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470204565) (lf 122608700391460) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018101) (lf 1044916484390027284) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981044251920580612) (lf 1135002774548742190) (lf 1098992670905106492) (lf 10182981044251920580612)) (node (lf 1107989974220161190) (lf 1116985074618269736) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876647) (lf 882803389875388466) (lf 876647) (lf 876647)) (node (lf 1056893) (lf 945870280889876500) (lf 1056893) (lf 1056893))) (node (node (lf 88521223348365) (lf 954842291477086224) (lf 1098999268914397258) (lf 88521223348365)) (node (lf 1614019) (lf 1116992771199860790) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 108858899685446) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195187) (lf 114362497417252) (lf 3195187) (lf 3195187)))) (node (node (node (lf 122887) (lf 3457393) (lf 1044942872669356080) (lf 122887)) (node (lf 8486322024707295297670) (lf 927833887449874456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 1044940126306500620) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 891789696731381772) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 878294296783290396) (lf 945863679390810168) (lf 9731956875)) (node (lf 3288719401) (lf 8855256896282189807644) (lf 3288719401) (lf 3288719401)) (node (lf 1753300) (lf 134153237332004) (lf 1753300) (lf 1753300)) (node (lf 16846119099) (lf 945837291111579668) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 981891933633462330) (lf 8560199085085080240196) (lf 12282159251)) (node (lf 32439015923739) (lf 1134999473396383784) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 122608834625592) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 114360349671460) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 6420223621556246741008) (lf 1098999269451268178) (lf 270363)) (node (lf 43435608825863) (lf 9150666026733141884986) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846250187) (lf 115462680338514) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 120960372588580) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899151877) (lf 3219847) (lf 13959528496) (lf 4899151877)) (node (lf 57728185999397) (lf 100060390408216) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 882810540257738772) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 7748524300655548481548) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035244966473436872716) (lf 878301994170105896) (lf 111057922768952) (lf 10035244966473436872716)) (node (lf 16308953267) (lf 1116978477548699676) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139035) (lf 120959098208294) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664395965) (lf 945837291111645204) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 131954482479176) (lf 1098986069003436100) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 9297996778346138517550) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134155989721284) (lf 1098983325056270396) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490073) (lf 127550328537124) (lf 3490073) (lf 3490073))) (node (node (lf 1564823) (lf 8855220860888101011472) (lf 1564823) (lf 1564823)) (node (lf 4899528773) (lf 1135020364117311566) (lf 4899528773) (lf 4899528773)) (node (lf 16175194347) (lf 127558113624159) (lf 16175194347) (lf 16175194347)) (node (lf 3244363) (lf 1044926379994841126) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 936857585553293354) (lf 1335429)) (node (lf 417827) (lf 927820694518611984) (lf 417827) (lf 417827)) (node (lf 182526178574404) (lf 12818571320) (lf 182526178574404) (lf 182526178574404)) (node (lf 132507192074449) (lf 990873291277369356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476770955) (lf 107212047974416) (lf 7453376416366379712562) (lf 11476770955)) (node (lf 15771984011) (lf 1135023662652096536) (lf 15771984011) (lf 15771984011)) (node (lf 121510330785941) (lf 81371108990996) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 1044912086612508684) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 837765199141748782) (lf 8560172059089269456956) (lf 12013756563)) (node (lf 65424767508531) (lf 9297978760649094119464) (lf 65424767508531) (lf 65424767508531)) (node (lf 778331) (lf 107758515421232) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 7453376399873705295892) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 136352529055840) (lf 1098987168515063878) (lf 85835946946058649289785356)) (node (lf 4094107697) (lf 8855274924974350483510) (lf 4094107697) (lf 4094107697)) (node (lf 66528037642343) (lf 1099000917779185732) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 114361826246692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 565253) (lf 3342691) (lf 127550328602672) (lf 565253)) (node (lf 88859811120682653817520134) (lf 819740897712504856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8191291231262545068174) (lf 846753702135431180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 936842190377009164) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 13086818328) (lf 9003056040948131495986) (lf 10537246859)) (node (lf 61026049777679) (lf 9297915703657241051164) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672278) (lf 111063492804644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 990883187419037716) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 927848737836482614) (lf 1044938474891575356) (lf 117108525670547)) (node (lf 3825655849) (lf 8043735271623384268840) (lf 3825655849) (lf 3825655849)) (node (lf 1892581) (lf 114361155444786) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 1098992668220751892) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682637) (lf 1116971880478343184) (lf 120960373620818) (lf 121506840682637)) (node (lf 1613893) (lf 9298276005921082507318) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 114362766057546) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 108858899480612) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 3178869) (lf 114362497417264) (lf 2617434119)) (node (lf 2751782949) (lf 1080956277062172696) (lf 2751782949) (lf 2751782949)) (node (lf 50033618214931) (lf 1098983321835044876) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 120955674755084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 837759151358033948) (lf 1098986069003108408) (lf 11745222795)) (node (lf 62125695688721) (lf 837755299040804892) (lf 62125695688721) (lf 62125695688721)) (node (lf 2031828) (lf 105014500917286) (lf 2031828) (lf 2031828)) (node (lf 68727732019261) (lf 7231925398996240449556) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429905047) (lf 1080971125435793466) (lf 1044949475913433156) (lf 14429905047)) (node (lf 11585104750433446281242) (lf 6863008546213539004462) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7852597349) (lf 14765514808) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 882798990016725028) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 7822176171160722800656) (lf 1099005867192123496) (lf 221199)) (node (lf 98531217821735768226848834) (lf 116554675683400) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584194667) (lf 127558315802728) (lf 7584194667) (lf 7584194667)) (node (lf 3178821) (lf 134155183489060) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899282969) (lf 3539325) (lf 1098993765584617520) (lf 4899282969)) (node (lf 7046897705) (lf 1116992771199516696) (lf 7046897705) (lf 7046897705)) (node (lf 8929188018558074372242) (lf 891794096455729172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 936859782563315724) (lf 16980549845) (lf 16980549845))) (node (node (lf 114358941237388) (lf 107213658587176) (lf 127557308317752) (lf 114358941237388)) (node (lf 133602945163411) (lf 9298275991627431346204) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 105014769352746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 1098959680723943444) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6107127819) (lf 113262784675918) (lf 8560199086184591867974) (lf 6107127819)) (node (lf 8389107771) (lf 1116988373153153070) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 909834889686761540) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 909824986230177828) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 819734301850910736) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 1080980466318442580) (lf 6107553867) (lf 6107553867)) (node (lf 16040943823) (lf 134155184103540) (lf 16040943823) (lf 16040943823)) (node (lf 3457359) (lf 891803992932794406) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 990907378151604266) (lf 1335431)) (node (lf 1315073083908046852) (lf 9298113855443775946768) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1695823) (lf 666609717040283660) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 76969572335628) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476885643) (lf 107212048171024) (lf 7748542335944778924082) (lf 11476885643)) (node (lf 12684976269) (lf 138546787385368) (lf 12684976269) (lf 12684976269)) (node (lf 16443482325) (lf 105014769303588) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 801722100888141844) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 927848737299611694) (lf 8560181066288524214332) (lf 1220629)) (node (lf 11437512781245968695334) (lf 837761896110571560) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1827031) (lf 14765514800) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 8560181044298291658772) (lf 2023615) (lf 2023615))) (node (node (lf 10478020865789331144716) (lf 1135043458626453624) (lf 114362766164042) (lf 10478020865789331144716)) (node (lf 1441222253529727008) (lf 1116992771199664182) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 62129453998121) (lf 945864786217418822) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309867) (lf 909834881834975268) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 120958896013360) (lf 2483200005)) (node (lf 100616656707719) (lf 85768349646872) (lf 100616656707719) (lf 100616656707719)) (node (lf 132505178595473) (lf 891789698409218060) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662515) (lf 909804095509233676) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 117660831105048) (lf 909830483788398648) (lf 10537246853)) (node (lf 96218744414351) (lf 7822203199355556839452) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 115455096930340) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 990885386442326036) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295474325) (lf 107214598307894) (lf 7748524331441874059332) (lf 14295474325)) (node (lf 66524279136281) (lf 9298113868637915480104) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1044940128856637490) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 120956212051988) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730837) (lf 6715317483540607893520) (lf 127558114476136) (lf 121508719730837)) (node (lf 125358554259650) (lf 954865382027067450) (lf 125358554259650) (lf 125358554259650)) (node (lf 1117024664621465768) (lf 122610312101962) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391803) (lf 120959835652132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 1098987168514752560) (lf 11208417415)) (node (lf 57727649128487) (lf 837765192095219736) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020455122562727954) (lf 122605478903828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 8560136003903971360780) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892968591) (lf 981891931620196380) (lf 120959567183928) (lf 13892968591)) (node (lf 7583703057) (lf 1080949679992668188) (lf 7583703057) (lf 7583703057)) (node (lf 67626072629275) (lf 860290894061338662) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 7748434233061047418900) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214797333) (lf 113262784528456) (lf 8560235113882099269700) (lf 2214797333)) (node (lf 138001394393267) (lf 8855256906177794457646) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 134153237332024) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 3758489636) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 9297915697060171284496) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 131948912312392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 120960372695122) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 91263223595046) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152083657228294) (lf 3539327) (lf 1099005860212703280) (lf 9740205152083657228294)) (node (lf 15570641062) (lf 102261024309272) (lf 15570641062) (lf 15570641062)) (node (lf 64327135158341) (lf 1004413777510744084) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 9002920912068589207564) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 981891932425502760) (lf 115455969345592) (lf 1204243)) (node (lf 16443220147) (lf 7822203205952626606120) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956382669815962) (lf 882798991828877354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 936852086518677524) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 1080980469741125716) (lf 1044949476047650886) (lf 12550643867)) (node (lf 12685107357) (lf 8855392014166615818286) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 945863686705791044) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 103358120001572) (lf 3473695) (lf 3473695))) (node (node (lf 6509830173) (lf 9150404794865009737744) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 981902372954128470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 1099005865245966440) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 990907377883168806) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 114360618188842) (lf 90119)) (node (lf 6509830161) (lf 9150422809263519252496) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 1135026961187078234) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 666609713080860684) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885804043) (lf 107212047581200) (lf 7305793456577180106802) (lf 2885804043)) (node (lf 10994736874783047434250) (lf 131948912115736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531270608053633044) (lf 120959098060820) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 1098992667683880972) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 1080971124227833896) (lf 127550597431352) (lf 5570453523)) (node (lf 134153036513428) (lf 6863008542915004121128) (lf 134153036513428) (lf 134153036513428)) (node (lf 138553297944788) (lf 1044940128319766570) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105595) (lf 7453367392674450538516) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 1135024766928781398) (lf 945864780647383110) (lf 14698111115)) (node (lf 1548445) (lf 1116988373153349678) (lf 1548445) (lf 1548445)) (node (lf 16040911047) (lf 122610312052804) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 115454224302116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1098976173398310960) (lf 1335443)) (node (lf 1368103) (lf 1116971880478933008) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 860280996711710732) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255348851) (lf 120955674591244) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944059559947) (lf 1135014318145765392) (lf 120960239157298) (lf 15944059559947)) (node (lf 1540236) (lf 6715371533333206204444) (lf 1540236) (lf 1540236)) (node (lf 134705007206597) (lf 105015977410596) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130805) (lf 909808493555646484) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190542357) (lf 107214061436974) (lf 120960239239228) (lf 46731190542357)) (node (lf 135801968418983) (lf 954855485617012776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 105015306289202) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 8560199058696801173524) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 837748699420622864) (lf 9002956974950468698186) (lf 103914386186381)) (node (lf 581699) (lf 9298113876334496874550) (lf 581699) (lf 581699)) (node (lf 108807751488355205353373736) (lf 1044943978019749958) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244337) (lf 107759387836452) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 114362363183152) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 819747494782369816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131955422773392) (lf 945832893937762316) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 936846588423585804) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 136352529055768) (lf 891820483057057848) (lf 3154255887)) (node (lf 1071961176664260750) (lf 7600878299267658596380) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 127550328922148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 891794094777827348) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 107214866546746) (lf 936859786321412164) (lf 5838675991)) (node (lf 11511308765289750265880) (lf 9150566937645734903848) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990891) (lf 107758515421240) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 91262686642212) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 8855139796094808195088) (lf 134154378182764) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1080966172667281466) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1098989372571549770) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 127557308317732) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899086343) (lf 3506553) (lf 115462680231984) (lf 4899086343)) (node (lf 3288670245) (lf 1116988373152940056) (lf 3288670245) (lf 3288670245)) (node (lf 133605361361107) (lf 105013293023252) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 8560172032700990390284) (lf 16980549875) (lf 16980549875))) (node (node (lf 2214731789) (lf 783718705078321192) (lf 945866977925742648) (lf 2214731789)) (node (lf 11289920815357025861650) (lf 9298113862040845713436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439131) (lf 114362028441638) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 891794094777892884) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378259) (lf 131948912115747) (lf 1098999268511744068) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 837765194645454894) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 114361826533436) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 13959036964) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 7895990169053459496976) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 1135043453861691464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1098993770618060882) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 9002812839971183280166) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 7305793452179133595690) (lf 1106053)) (node (lf 303139) (lf 1080943082922901520) (lf 303139) (lf 303139)) (node (lf 5033730061) (lf 9298276037806919712880) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323242032) (lf 7305577262904345001996) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5033517067) (lf 819744752043212816) (lf 990899682106966066) (lf 5033517067)) (node (lf 15772016811) (lf 116554675683352) (lf 15772016811) (lf 15772016811)) (node (lf 14295916693) (lf 1044916484390510612) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 1044956069225103372) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 1135014319756378152) (lf 936856487249608764) (lf 14161191059)) (node (lf 1499191) (lf 819747497601056808) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 12818251824) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105535) (lf 8560172037099036901396) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 1135026965952036954) (lf 1098999268645961798) (lf 15944730714125)) (node (lf 1564859) (lf 9298276001523035996206) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 107759388057668) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 134148203675684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3228003) (lf 13959102512) (lf 106501)) (node (lf 88858040197222780681601030) (lf 9298275985030361579536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405532717255) (lf 105012756152332) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 7305658327697637818380) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 107214061027352) (lf 9002956961756329164850) (lf 9887580933094851559428)) (node (lf 61026184060971) (lf 756690505747988508) (lf 61026184060971) (lf 61026184060971)) (node (lf 9003002017000365523092) (lf 108864469516324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114409) (lf 81371108507668) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182981046450943836164) (lf 1135014320159031342) (lf 8560235109484052758588) (lf 10182981046450943836164)) (node (lf 1107989974220161174) (lf 1134999473396187176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942183) (lf 1004410480989077554) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 120960238911508) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638229) (lf 981863889643962384) (lf 1044946171472969802) (lf 103914654638229)) (node (lf 1630403) (lf 1135007169977778230) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 1098987173548294214) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309875) (lf 945864778902454308) (lf 3309875) (lf 3309875)))) (node (node (node (lf 188423) (lf 3482023) (lf 107759387836464) (lf 188423)) (node (lf 1384489) (lf 954855485616750616) (lf 1384489) (lf 1384489)) (node (lf 63228026200147) (lf 1044912086343999500) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306159701) (lf 909804095509299212) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 120959432949816) (lf 9731956871)) (node (lf 62125695688745) (lf 9150404801462079504412) (lf 62125695688745) (lf 62125695688745)) (node (lf 16644751572) (lf 134148203995172) (lf 16644751572) (lf 16644751572)) (node (lf 9298289549712696230074) (lf 120956211560468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 102265520914490) (lf 9002920942854914785348) (lf 14429642899)) (node (lf 67623924949035) (lf 9150666016837537234984) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 13959422008) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 120957419438116) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 6715371526736136437776) (lf 1044950569519480914) (lf 270359)) (node (lf 56630687899719) (lf 9298239979323086733370) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250155) (lf 14765654111) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 115455969345572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2751668241) (lf 3375485) (lf 134154378182704) (lf 2751668241)) (node (lf 7046766629) (lf 954863182198259736) (lf 7046766629) (lf 7046766629)) (node (lf 133605092909203) (lf 882786897200971796) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114405) (lf 990900779068473356) (lf 16712114405) (lf 16712114405))) (node (node (lf 114908697059469) (lf 837761900606865448) (lf 1098989367538040888) (lf 114908697059469)) (node (lf 12550824083) (lf 1134992876326617116) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855819) (lf 1044940128051331110) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 120956211626004) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644179) (lf 136352529055816) (lf 936859786455629894) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 954858784151896110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 891820491177246788) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 7248150564) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 9150368766067990708240) (lf 1564815) (lf 1564815)) (node (lf 7047028807) (lf 963886874932985940) (lf 7047028807) (lf 7047028807)) (node (lf 16175194343) (lf 14765514860) (lf 16175194343) (lf 16175194343)) (node (lf 3391821) (lf 936852087726637094) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 8560181056392919564330) (lf 1597573)) (node (lf 1368227) (lf 9150512881256066826256) (lf 1368227) (lf 1368227)) (node (lf 182523896823820) (lf 107764958093380) (lf 182523896823820) (lf 182523896823820)) (node (lf 141303419314385) (lf 8559955859918876213260) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624254603) (lf 927848735286345744) (lf 7748524321546269409330) (lf 13624254603)) (node (lf 102816082649227) (lf 119853210615832) (lf 102816082649227) (lf 102816082649227)) (node (lf 117112149942421) (lf 122605479493652) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 9003056020057410568204) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 837765192699297838) (lf 936857586761252924) (lf 14161240211)) (node (lf 30239992635415) (lf 837761894499958824) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 108864469516336) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 936857584076898324) (lf 2056383) (lf 2056383))) (node (node (lf 10477894764999764770828) (lf 138551552344160) (lf 945870284513755210) (lf 10477894764999764770828)) (node (lf 3825606689) (lf 9150422830154240180278) (lf 3825606689) (lf 3825606689)) (node (lf 66527500738633) (lf 909835989198389318) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162411) (lf 120958896013348) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 7248216112) (lf 1409392645)) (node (lf 100617059377319) (lf 837755296490422296) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125297806) (lf 882810539720867852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 8560054939110678544396) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 113262784528408) (lf 1098976173398786098) (lf 86321394720901)) (node (lf 11142328842871013457934) (lf 6715398554930970476572) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104422856248573974) (lf 111057050353700) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 747678909252026388) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295408787) (lf 963877534855512118) (lf 9003056046445689634876) (lf 14295408787)) (node (lf 3825655833) (lf 954855486422417448) (lf 3825655833) (lf 3825655833)) (node (lf 1925349) (lf 945860937054306354) (lf 1925349) (lf 1925349)) (node (lf 1056881) (lf 990907376675209236) (lf 1056881) (lf 1056881))) (node (node (lf 121508719763613) (lf 1134986279256260624) (lf 1044950576230367314) (lf 121508719763613)) (node (lf 5704851525) (lf 102261024423994) (lf 5704851525) (lf 5704851525)) (node (lf 1117024664621465828) (lf 945866985240674378) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522871) (lf 1098987168514752548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 120959567183920) (lf 4765048839)) (node (lf 57727112241189) (lf 1116985074618007576) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 1098955282677751820) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 76973062160396) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706443) (lf 878304192388087836) (lf 909835981346619448) (lf 13892706443)) (node (lf 3288670225) (lf 8855274910680699322396) (lf 3288670225) (lf 3288670225)) (node (lf 1794139) (lf 860285396503117862) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 7305712375291212873748) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 963870385950048390) (lf 1116999922454822970) (lf 114362363510852) (lf 963870385950048390)) (node (lf 11585104750433446215706) (lf 819750794525327406) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7047258181) (lf 127556167467064) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 891806189405683748) (lf 3326217) (lf 3326217))) (node (node (lf 10551960966120767406094) (lf 756683908678221840) (lf 134155183489132) (lf 10551960966120767406094)) (node (lf 98530627489893313900199942) (lf 1080980466318344264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501035) (lf 13959528543) (lf 8389501035) (lf 8389501035)) (node (lf 3195205) (lf 127550597431332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061028098951397380) (lf 3359103) (lf 127558113624112) (lf 9740061028098951397380)) (node (lf 1384614) (lf 1135007169977434136) (lf 1384614) (lf 1384614)) (node (lf 8929206032956583854226) (lf 1004411578487455764) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 7748542315054057996300) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 936836693155233932) (lf 927848736896958504) (lf 13959528504) (lf 936836693155233932)) (node (lf 133603213598867) (lf 6715398561528040243240) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 860285396771553322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 7231970434992514236436) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107389979) (lf 1080977173353726030) (lf 9002920943954426413126) (lf 6107389979)) (node (lf 68723570860061) (lf 1135002771931070510) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 909834883244310596) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 945853783786012708) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 7822239221555506102288) (lf 2214830105) (lf 2214830105)) (node (lf 7181295691) (lf 1135023662652194900) (lf 7181295691) (lf 7181295691)) (node (lf 16040943791) (lf 134155183489119) (lf 16040943791) (lf 16040943791)) (node (lf 3490127) (lf 936859784308146214) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 120957688447018) (lf 1597575)) (node (lf 1315106069458231330) (lf 963849491537641488) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12322848423038629232654) (lf 105012755988492) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1153054011731804368) (lf 882782497342259212) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624369291) (lf 1080953530431176720) (lf 990902980641898546) (lf 13624369291)) (node (lf 12617859212) (lf 1117024657037197336) (lf 12617859212) (lf 12617859212)) (node (lf 14832803989) (lf 12818186276) (lf 14832803989) (lf 14832803989)) (node (lf 13872496543863466164280) (lf 81367618846740) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15944596496403) (lf 954870335063883822) (lf 936859785784541244) (lf 15944596496403)) (node (lf 11437512781245968695318) (lf 8855274917277769089064) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827023) (lf 127556167467056) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 891794097328144404) (lf 1958111) (lf 1958111))) (node (node (lf 10478020867438799912972) (lf 702640708586242064) (lf 1098992671844630602) (lf 10478020867438799912972)) (node (lf 1441222253529661472) (lf 927841585239539766) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 66527500509225) (lf 945864779774967878) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326251) (lf 114362363183140) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 1044938474622779440) (lf 4630683653)) (node (lf 127005875314855) (lf 1080949679992307736) (lf 127005875314855) (lf 127005875314855)) (node (lf 16107839694) (lf 909832137485139980) (lf 16107839694) (lf 16107839694)) (node (lf 16577880275) (lf 114358604922892) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 119859854393368) (lf 114361826246712) (lf 702640716170477700)) (node (lf 131403384971431) (lf 783712103512260636) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 122609640030244) (lf 16577650887) (lf 16577650887)) (node (lf 16980599019) (lf 765693307761541140) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408773) (lf 1080963977066709046) (lf 990900782826569796) (lf 14295408773)) (node (lf 3825541145) (lf 963862685677174824) (lf 3825541145) (lf 3825541145)) (node (lf 1925351) (lf 105015306715186) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 1098999265290518548) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730829) (lf 6862891436130552741904) (lf 14765654124) (lf 121508719730829)) (node (lf 116561454579844) (lf 8855392020763685584954) (lf 116561454579844) (lf 116561454579844)) (node (lf 1117024664621449384) (lf 1044946177043005514) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440955) (lf 1044946171204288548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 114362765885488) (lf 13355901063)) (node (lf 3825541159) (lf 95662343831576) (lf 3825541159) (lf 3825541159)) (node (lf 102158438020456222074355730) (lf 860278798225293332) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101522781798484) (lf 7305793435686459179020) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7600842263877932630150) (lf 107212853477404) (lf 1044943972181000248) (lf 7600842263877932630150)) (node (lf 11216124826914795094032) (lf 1134992876326420508) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765696389844703002650) (lf 882810541465698342) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619388) (lf 990889784488902676) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3825410069) (lf 116553870278691) (lf 945863681135755332) (lf 3825410069)) (node (lf 103916399583387) (lf 9150404811357684154414) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 134155384815672) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 103358119936036) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 6715398548333900709904) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 136347495694408) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 1044950575089516626) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 114360349753382) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152083657228292) (lf 107212852977692) (lf 134148204101680) (lf 9740205152083657228292)) (node (lf 15570641062) (lf 1080966172666970136) (lf 15570641062) (lf 15570641062)) (node (lf 46734814781461) (lf 114362028294164) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 945870280353005580) (lf 7986896951) (lf 7986896951))) (node (node (lf 1543675923) (lf 92369916264488) (lf 1098993765584617528) (lf 1543675923)) (node (lf 16443138197) (lf 783718700582027304) (lf 16443138197) (lf 16443138197)) (node (lf 139103053766869) (lf 891817740988891178) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 990895282047123476) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 1080980471888609364) (lf 114362497728582) (lf 14698127515)) (node (lf 16980091067) (lf 9150539919346505515054) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 945863680263340100) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 107756703383588) (lf 3490079) (lf 3490079))) (node (node (lf 2214797329) (lf 9297978747454954586128) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 1080981565830070358) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1099005860212703327) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 1044956070969933862) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 7231925411090868355114) (lf 155655)) (node (lf 794657) (lf 9297996761853464100880) (lf 794657) (lf 794657)) (node (lf 1053962173196812426) (lf 1117024657037197408) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695729) (lf 666609714423037964) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5033287691) (lf 734172510832263184) (lf 7453367409167124955186) (lf 5033287691)) (node (lf 10994736881380117200906) (lf 136347495497752) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832804051) (lf 120956211945492) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 990907376138338316) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1116985077504344104) (lf 1099005860212703288) (lf 10134659219)) (node (lf 16376021140) (lf 819747495990444072) (lf 16376021140) (lf 16376021140)) (node (lf 121510666338460) (lf 105014769844266) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105591) (lf 936856484565254164) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 119859854442586) (lf 9002956972751445442630) (lf 14698373275)) (node (lf 2072765) (lf 1135002771931267118) (lf 2072765) (lf 2072765)) (node (lf 16040911015) (lf 1044942878508122180) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 14764408868) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3539297) (lf 107756703383600) (lf 1597587)) (node (lf 30239724216359) (lf 1134986279256850448) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300559) (lf 765688908842614796) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 1044912086343516172) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263563) (lf 107212852920344) (lf 1098992670234017842) (lf 1946263563)) (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 107764957872164) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130793) (lf 114359141695508) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182728842672787832836) (lf 1080971124630487086) (lf 1044949475376562236) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 92365419773992) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 860290894866645042) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 909808495837659156) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 79169669234704) (lf 1044956073385853002) (lf 121506572230797)) (node (lf 614467) (lf 981884780768084022) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 1044943972181205062) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260721) (lf 1098986069003108388) (lf 3260721) (lf 3260721)))) (node (node (node (lf 107762072780933) (lf 3375473) (lf 945863679390810160) (lf 107762072780933)) (node (lf 8486285992611741450374) (lf 837761893560287256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16107839632) (lf 120959097995276) (lf 16107839632) (lf 16107839632)) (node (lf 9224480056519836713138) (lf 9002812825677532119052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 138551552344088) (lf 909834881834975288) (lf 5301739535)) (node (lf 1071961176664227982) (lf 7822239228152575868956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868629) (lf 12818677796) (lf 16711868629) (lf 16711868629)) (node (lf 16846250203) (lf 909808493555744788) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 927848738104918074) (lf 7748542345840383574084) (lf 3691175955)) (node (lf 1531963) (lf 1080956277062631464) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 122608700391480) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 91263223513124) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 9150287701274697891856) (lf 1044956073922723922) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 1116994970223116346) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 1098989367538212938) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 13959528484) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899151879) (lf 3539321) (lf 14765654064) (lf 4899151879)) (node (lf 57727649128485) (lf 1135002771930857496) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410819158163) (lf 122605479067668) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 9002893890470824935436) (lf 16443662549) (lf 16443662549))) (node (node (lf 3288473613) (lf 878297596123529256) (lf 120959835652152) (lf 3288473613)) (node (lf 12550856883) (lf 963856088607408156) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139083) (lf 945860936248999974) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 909808493555810324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378251) (lf 131952334995528) (lf 1044942872938086468) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 8855274920576303972398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 120959098388540) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 115454224236580) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 8043564121643404345360) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 963883576398102606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960495) (lf 1098993765584724050) (lf 7449960495) (lf 7449960495)) (node (lf 3342663) (lf 882796790993584166) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 936856486041649194) (lf 1138821)) (node (lf 319523) (lf 1116971880478736400) (lf 319523) (lf 319523)) (node (lf 7315480589) (lf 105012756471820) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323209264) (lf 7453151215494289850380) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9597722763) (lf 878301992559493136) (lf 8560172053591711318066) (lf 9597722763)) (node (lf 12550758539) (lf 1080980466318344216) (lf 12550758539) (lf 12550758539)) (node (lf 121510330785989) (lf 1044957719029415956) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 120955675181068) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 878301994572759086) (lf 7748515319844572790844) (lf 12013723795)) (node (lf 31339772796967) (lf 8855256902879259574312) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297895580) (lf 105015977410608) (lf 138553297895580) (lf 138553297895580)) (node (lf 2056439) (lf 882786898073387028) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 131952334995552) (lf 1044943972449714246) (lf 33537051025429)) (node (lf 1564855) (lf 7822257256844736544822) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 1098986074036666436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 882808885621522468) (lf 3211559) (lf 3211559)))) (node (node (node (lf 172037) (lf 3260771) (lf 115454224302128) (lf 172037)) (node (lf 88859811120685952419553314) (lf 756690501989793816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 113813078204559) (lf 76972189745164) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 936839991353720844) (lf 8255332435) (lf 8255332435))) (node (node (lf 86321394720907) (lf 107214597963800) (lf 1044956071775240242) (lf 86321394720907)) (node (lf 26941189316623) (lf 8855193845887406506012) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 108858027065380) (lf 1761367) (lf 1761367)) (node (lf 17249018089) (lf 1098959680723779604) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182981046451145187332) (lf 878304194132918326) (lf 945859283089244220) (lf 10182981046451145187332)) (node (lf 1107989974220062870) (lf 927833888658145320) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942187) (lf 891817741525762098) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 1044949472692207636) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 79171279847440) (lf 9003056054142271029322) (lf 121506840682645)) (node (lf 1663171) (lf 9150666024534118629430) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 1098987168514957382) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359031) (lf 120959567183908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3506545) (lf 1098986069003108400) (lf 319495)) (node (lf 26940786663461) (lf 981877083783626776) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033483997203) (lf 105012756578316) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727329415253) (lf 114358604988428) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745239183) (lf 878297595318222876) (lf 1044942872669356088) (lf 11745239183)) (node (lf 3288719377) (lf 837755297430192156) (lf 3288719377) (lf 3288719377)) (node (lf 16644751572) (lf 134155384815652) (lf 16644751572) (lf 16644751572)) (node (lf 2072701) (lf 81371108605972) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 107214866743354) (lf 945870284111102020) (lf 12282159239)) (node (lf 11584825526706189451290) (lf 9298239969427482083368) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876069) (lf 115461539381304) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1044926379994693668) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 6862945479326081286160) (lf 1098993765584830546) (lf 270351)) (node (lf 47833655336967) (lf 9298276008120105762874) (lf 47833655336967) (lf 47833655336967)) (node (lf 15772246187) (lf 14967079120) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 127558113624100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899151889) (lf 3391869) (lf 120960372588592) (lf 4899151889)) (node (lf 3825606697) (lf 100062001020952) (lf 3825606697) (lf 3825606697)) (node (lf 8929206034056162730178) (lf 1004410478975811604) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114389) (lf 8560181039900245147660) (lf 16712114389) (lf 16712114389))) (node (node (lf 114909770817677) (lf 878304193193394216) (lf 115462680231992) (lf 114909770817677)) (node (lf 16308986035) (lf 9150666010240467468316) (lf 16308986035) (lf 16308986035)) (node (lf 138003407855771) (lf 105014501408806) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 1044916484390191124) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107127827) (lf 138551552344136) (lf 7748542346939895201862) (lf 6107127827)) (node (lf 1548349) (lf 95663954657326) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 891820484734795844) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 134148203610148) (lf 3391773) (lf 3391773))) (node (node (lf 1826959) (lf 9297942718657935556624) (lf 1826959) (lf 1826959)) (node (lf 7047028805) (lf 8855401042256591503444) (lf 7047028805) (lf 7047028805)) (node (lf 16175194319) (lf 14764834911) (lf 16175194319) (lf 16175194319)) (node (lf 3359055) (lf 936856485773213734) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 9002920928561263624234) (lf 1138823)) (node (lf 1400995) (lf 954842292282884112) (lf 1400995) (lf 1400995)) (node (lf 182526178574348) (lf 134153237332063) (lf 182526178574348) (lf 182526178574348)) (node (lf 140753663541480) (lf 666609717912698892) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 963877532305375248) (lf 990900781618610226) (lf 11476787339)) (node (lf 129204361715851) (lf 131948912312344) (lf 129204361715851) (lf 129204361715851)) (node (lf 134704470319253) (lf 1098983322371915796) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 1098955282677858316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 878304193596047406) (lf 7748524327043827548220) (lf 14161436819)) (node (lf 65424633258023) (lf 7822257249148155150376) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 115461539381296) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 7748524305053594992660) (lf 2023663) (lf 2023663))) (node (node (lf 10478020867438799962132) (lf 1117024662070427760) (lf 120960239353930) (lf 10478020867438799962132)) (node (lf 8657510449) (lf 100062001168438) (lf 8657510449) (lf 8657510449)) (node (lf 66528037642313) (lf 909835982755938374) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 1044938474622779428) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 134148203675696) (lf 2483134469)) (node (lf 96218610196615) (lf 85766739034136) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125265038) (lf 882782499154460684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 76969572433932) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 116553870237720) (lf 882808885621522488) (lf 9731940485)) (node (lf 11142328842871013425166) (lf 6862972507520915324956) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14430134471) (lf 13959421988) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 9002758786880050085908) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 981891933365026870) (lf 7453376426261984362564) (lf 10537312389)) (node (lf 8120639543) (lf 8855392010868080934952) (lf 8120639543) (lf 8120639543)) (node (lf 1990885) (lf 120959098306610) (lf 1990885) (lf 1990885)) (node (lf 1056865) (lf 945837292856688660) (lf 1056865) (lf 1056865))) (node (node (lf 103914386137229) (lf 6198808649475800924176) (lf 115462680445010) (lf 103914386137229)) (node (lf 97926681115941660810297348) (lf 1080966172667084858) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461608) (lf 945866978798223434) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277113) (lf 114362765885476) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 1044943972181000240) (lf 11208351879)) (node (lf 31339370061863) (lf 1134999473395925016) (lf 31339370061863) (lf 31339370061863)) (node (lf 102157552558725185994768402) (lf 105013292859412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250681444) (lf 1098955282677432332) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 107212853280796) (lf 114362497417272) (lf 11745222791)) (node (lf 7583703081) (lf 9150422815860589019164) (lf 7583703081) (lf 7583703081)) (node (lf 67626072694859) (lf 105014500982822) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 7453286327881157722132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910037) (lf 1135009371618508858) (lf 1098992671441977412) (lf 1677910037)) (node (lf 103916399648939) (lf 7822239238048180518958) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 127550328922168) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 120957687906340) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 8855193839290336739344) (lf 1099005860212736104) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 117654187327560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 134154378182751) (lf 8389533805) (lf 8389533805)) (node (lf 3260741) (lf 1099005860212703268) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205152083120275460) (lf 3383707) (lf 14764834864) (lf 9740205152083120275460)) (node (lf 15570641062) (lf 102259413696536) (lf 15570641062) (lf 15570641062)) (node (lf 8929206034056095482002) (lf 909832138022010900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 990902978091761676) (lf 2023543) (lf 2023543))) (node (node (lf 114359947894926) (lf 954870334661230632) (lf 134154378182712) (lf 114359947894926)) (node (lf 8929061901273685835922) (lf 6862972514117985091624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 105014769418282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 7305757411287486660628) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 945870284245319750) (lf 10537361555)) (node (lf 8389107741) (lf 927837187193028654) (lf 8389107741) (lf 8389107741)) (node (lf 7449927751) (lf 114362364190788) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 120958224842788) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 819734303461523472) (lf 2214830097) (lf 2214830097)) (node (lf 6107521035) (lf 9150666041026793046100) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 127556167499880) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 8560199068592405823526) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1098971775352274986) (lf 1204363)) (node (lf 10773348921001831055364) (lf 8855401004873196158992) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339945998) (lf 76972189581324) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140753663492304) (lf 891789696731217932) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13624500363) (lf 1080971122617221136) (lf 8560199075189475590194) (lf 13624500363)) (node (lf 1540266) (lf 1135039055815114776) (lf 1540266) (lf 1540266)) (node (lf 16443416773) (lf 105015306240036) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259417144) (lf 846758097832935444) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46730922074131) (lf 963877534318641198) (lf 990902981312987196) (lf 46730922074131)) (node (lf 11437512781245968597014) (lf 9150422822457658785832) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 193522637217886) (lf 127550328922160) (lf 193522637217886) (lf 193522637217886)) (node (lf 1958079) (lf 9002902902068126203924) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 756683904919994384) (lf 990907380299087946) (lf 86322065875085)) (node (lf 1441222253261226016) (lf 954863183003811894) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 108807751488355205487820840) (lf 1004418178912763974) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359023) (lf 945863679390810148) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 103361341259824) (lf 4630814725)) (node (lf 100617059360903) (lf 1116978477548142616) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027440272) (lf 909804096918732812) (lf 14027440272) (lf 14027440272)) (node (lf 16577880243) (lf 120955674689548) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 13087014936) (lf 120958896013368) (lf 1171471)) (node (lf 131403384938639) (lf 8855220867485170778140) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 14765514788) (lf 14430036119) (lf 14430036119)) (node (lf 16980599003) (lf 81367618945044) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848892909928580) (lf 1080971125167358006) (lf 8560181070686570725444) (lf 954848892909928580)) (node (lf 8120639529) (lf 8855401018067335692328) (lf 8120639529) (lf 8120639529)) (node (lf 1990887) (lf 1098983324385181746) (lf 1990887) (lf 1990887)) (node (lf 141304157634800) (lf 1044916484659019796) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 6936696433977169445004) (lf 702640711539064848) (lf 134155184242804) (lf 6936696433977169445004)) (node (lf 125357547602052) (lf 9150539925943575281722) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 1044946171204460618) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 111057922768932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 1044946171204288560) (lf 13356032135)) (node (lf 57728185999399) (lf 954858784151683096) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953392339) (lf 860280997248581652) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250566740) (lf 936856484028383244) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1187857) (lf 1080971123422527516) (lf 108858899480632) (lf 1187857)) (node (lf 1466419) (lf 954848889352650780) (lf 1466419) (lf 1466419)) (node (lf 12765696389844702937114) (lf 1004410480183771174) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020102025499227553852) (lf 8560090972305744085012) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 3825475609) (lf 117660831105096) (lf 9002956971651933814852) (lf 3825475609)) (node (lf 138001394393259) (lf 9297978763947629002798) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 882810542942093372) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 107756703318052) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 6862972500923845558288) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 138546787385416) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211051) (lf 1044950569250971730) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 1044926379994775590) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 107214597963811) (lf 882803388063350834) (lf 1138699)) (node (lf 1900713) (lf 1116994970222805016) (lf 1900713) (lf 1900713)) (node (lf 64327135158293) (lf 114359142178836) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798647) (lf 120960238845964) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 92365419733032) (lf 127558113624120) (lf 1812111379)) (node (lf 16443220117) (lf 8855220874082240544808) (lf 16443220117) (lf 16443220117)) (node (lf 121510733455517) (lf 909832139498405930) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 8560136008302017871892) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 117660831187030) (lf 1098992671576195142) (lf 12550627475)) (node (lf 12685107357) (lf 9298113871936450363438) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 1004418178778546244) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 108856349229092) (lf 3522847) (lf 3522847))) (node (node (lf 270361) (lf 837748700360425488) (lf 270361) (lf 270361)) (node (lf 129206509461643) (lf 1135024762163822678) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 134153237332076) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 120957420011558) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p35133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101e1d7840688eb0ec423a44fb8a3213ea27bc51909ed13d628c84f489f3146427c51eb875e47aa1f3c3ad07cd4ac61d892b0a44f0e3c9135303808612aa1e0c04507811dbe2888521103a21c43b78169243e066405f80a301e14c060b092ff903e1da64318768858b090c124858705894bf601e83b68f3704b43cd83b6a5f71ecc406c82510191ec643187b0a5f317c430b52f785120d9297ac65b076e1f6442b52f382024ad2978c76510ad162e2c585830d610afe39082bf03e10f9e02f858d07cd4bbe06b80d300510ede1d183b6a5db150400e8246a5d7144439b8520a5d31cdc09292cb24ee4b82973c37125a94a969528a4925cb0cd458352a5867a4a92239c3b108e54b8e1c880cf24294b860fc837125bf05a40cb52dd88fe456296dc48108fe456a96cd2cb25af07ec41381970eeb1f443ba52d5840e4af2969c6c106cd14962888524a5a3160c2dc52cf8bda17ac2a652cd903e21864318860a59714440fd8520a5930cfc1a0833714894b1e19f834111554b1605c81c6a587102c2088e7aa3973cf48b2847d23954ad61d1803d02561e6c1db44738c8a11ca539d2b514e54aee95d88e0a5831cec3775073a09e3b4423e907288e7045c23952bf92120cf446252bd8a221cdc290925307394aee1b88954a5730ebc2e7854c86d30e341b452b78b860204298828510661e763e1879ca56b0cf419a8b1094e729cc1998a54a567043423a52b18a32146c23752af8b16161c39052ad85120d9a171c21305c54aae1d8810d08e54aa63608368a4931cec92452a7876211ca952c33314d520e641c875390321d4a951c8f5067a22d2950c3ad0b020f8a94fc2150b06091294ec0c5056d0dae1c6836aa5370e34360836aa533082405c80f4858f0e4416352978aaa168a94ac2c3252717e42fa854c9cef39dc731840b1d1d4a461f78555076d49365b982cf141d47be2069162905b084404682868fb320643ec47fd820600ec23f92210f3f4864095476590321d92110c561041a1ff43fb884510d21e1c42982210686196a3cdc7db0ecf1f0c3b347998a7a14fc366430586e207e40ba881b103a21dc43887b90ede49340cb82df02360c123aec58d23dd051e10287330a22179406283471036208443b884d0eee1e7c43a875d10964a4415b80eb0c1a183c1408575009e020401685c30aa20a1c3cd87991032216c3a5882d0f22002c2988233028e19f40ea870302c61acc1b552918bca0b4c06282b490931c9c35a85d70dbe1834437887110914a3e395839a8a47144439985228deb02e405986f500ae00a2946c559006248aa945c55d0b860844040922f050a1e543c05289a4e61ce439047a9811a0a1207cc8690f5103ce07c81db01e54a1e94385610aba45aa943cfa50ab23e9a942c11708ed4a0e3a787d485e700a48f882f306594a0604a8402a4ff05f40bc8402a4fb146c8f9802902ee07c293dc8770f3d49e62888523032a49de40e927590e21dba939c6bd0d761532938c0cf01ed49be7b282531fb949b62e385fc848f0854123526b812a10128f7c21523dd49a6835840b20b9497e8cd915524be45128cdd19b081a102c741519ba336104473952678b96101420080210d861532932c1d301d5498e35f85010de149860b584dea4bf103c2058e5e859b1794166860e886b147406d8434a4bb0254203525b8d86119427b52598e721c8435d85cb0a99495e73f91bd0822454292ac511040e494429192538f9a208e4128822a4a3081c1cf524f8082480c014524d8d7205d41a9524b871a1b24924c5eb0e410efe28c838d0d961c820e4c045077d071e0e381d70391491e2408101025949162ab8220a48715ec02a83d8a483094c91fc21f247b01dc91dc7830e9f21ac3a752398be2186a91bc20d0f02088291ac73b0dd948ce133821ea46314e429983e2a45f083401b8222a45b062c096522b841a088a41fc85b107d48a636b865ca44f1a4c0a9832ca44b17fc220522388fe040c09652218ac2088a90fc1fb243b0754290877710ee206a90dc12d24331e1c3b1c8450ec51a8e35186a90e411dae3b5882510c9485e2f7861aa42b17c41635213828619ec18f869f24231ebc43b885ca41f16d4906c6a70d5e1c8230fc3af2419186630c87090c3d48362e7809f0809480e084810703e11fa60718031005e3a643f49202886b17ec21a520b87220b128efc51d0bf610e237ac19f035602cc0f8810723bd1bce37987050de9477e10a80bd0052067c0d591dea413147421a52078f261f9640c87e48fd300ac3d547dd90d21fa23a1c7430fb948163ee886910690f061d583c08f2b21a43ca47498e921ff241bc57307ad1d1e3a388368fbf1d1c3ef47ab875612841de478f8f1e21ac3d55203806600c47af520190d61e3a1e0c569078112ae1d58567077d0f0625583c085830e4416051ff8f1e21ac3cb51fd894247ee1d583c09c4f38742b38e268f1b21a43c651f987560efa8fbc82123eb21343ae51f3829a054401451f1829e052c01451ef80be09228f6c7b910ee21b28f5c17902fa101a875d1eb21d6104486351eb881e103486851e9842a00742a0824a843f083410f51e78e1a1c140bd8368a3c7478c49382cf113d479616882db13bd478e16882db1115478602b91df80b607c28eec2d105b627b21e1c0430785476e017802d006238128ecc2070735) (ReplayFast.packedGroup 6 0x4bda9efd2ef058d4f761d883af09e94f6e06d82c6a70b1a0418e47f1a70a1fc29ecc7730f7d4d4e0b486b726a606629ebc7690eed4ab6027857525594f56145920aa7a71ee43a5835302820b7c19653d182d613729e7c74710554f3611a82c305821c5c0f4832ea63b036c98e53cb844a164413e53a7871a4e9a9e4d2f50a494f1e0f180f6a78b05f40f853c3830e0da29e0d26920891d663ac841ea77f04940ca4811902220729dec39d277706649dcc7730f994de69bc83b6a76f1cec91c53b58e224d5a9d9c8071036149293ec289253502d605a927ca763046c0b0538d82d24e320bcc17702f200a29c6c37527191dee8fa877aa75f103482653ad8d161c829d5c3f3275317a420f53a78d8a0da431fc63f0e410ad62f482b4a74b168c9d1c7470f054e863148828a72705ec9c9539f8b9a0a629cec6c906d54e6e144935703c64a6a9ccc16906e206629cbc3770e560e723acc75901d54e560fb925926cb0dd49b2529d818a0b3c07542d990364baa166c8211096206c93d82d90bca0b34130929c828f0b4c0a3539385124e469ab871106d54e3e0b4938d8d6e0d529c5c72b073a4e2636f9387908a1f1a9c2c8090969184605f81d30c214e0e02183bca703089413c537f82d24df60cc9275103a4baa9bdc21f26f31e2c3ed5377a3ee14929bac6b907e6137a9b9c0b701e54dc68f8832ea6df0324210536d8d9613ea9b5c0b7016200a29b4c4fb09f2117c2875367829212d29b2c16903f6207493a80a903314d8e16d92bca6c30b3c062935ca6bf010405e535d873a4cfc075535b819a03da9acc0cf26af0a249055355a65618329a9c6df10e71dd4439535182ea137a9a7c281054149969328198a69b160c123534b82fa13e29a4c58d07c94d1e35a84dea6534ca43065345830e1b2c27c46f9824a065a308c3550502482a305c6110df2182a9a1c1f926831cd41ce533f8ebe1f3299ec0cf24154cee39b839ca673033c98f5337a4a6149299ac5650b714cce425860ea663066493b8524a65f1afc27c532d8bc60f1c210532b8f9e2142994d3230a494c9e35a932588961372991c823109d1d663f78758a643033c144931f8be2482a98ec5fb24154c6e2f482b6a6331d9c3bf53178b0216e298ac2812627028c15053118ace0eea987c7490fad4c3635a84dca5ef149436f92f5908a2072963c2611ed54afe3e6882326114ade3ec877ca55b002c3be529583aa20c2948c5ef086d49e62af92f4a4cf1ad442a52619ebe157c7b752598e521492924c47b1d85491e3df872910461492922c5f105851f063e08826a4831b742ac86de8edf07ec3b74147871a051a37ac0410de948ce2af9236a4430ebc92c42bf87220afa90fc211256d0bce1c782f2a427144490f42c5842a0b128f7c391252929ce0fd927890f700c492045218e5e148243cc561245121de19d921290eb0e3497b4871881e47ba437c033252121ae35e924890d34b1c95f486387224ab242dd2c914e51ff610687fc8f5317143d448558a26498241bc3a5106d213601d9220904b08349224819875e499a40ac03d248d1f462ab923285c3084c170421b841a086a143c211050d0a16108828487f70e9c1fd43d3874a0f4a1ecc3a507b108ce1078232845f083c1174231841e08c2116c20f04590876106821c85cb084c1724459875211621eac3a507a90f5e1d283d687b70e941ed44558752115222ec3a908b9115e1d4845689bf144c26f441f8a2e107a3bcc7d10ef11f3e3e887ce8f831f443e047b58fa21ed20eac82503a91dce41287728feb20943fa47c3904a20523afc8250ebd1e2e3e1878a8eab1f0c3aa400b9032002a3abc8190ead1ffe40c87fe9097213442547f3909a1fca402c863100920264318808908b21c4437481190e220423f6c8710fd91eee43887ba905f21dc417474b90ee1d2a407c877101d201e43b88068fdf21dc3f747b990ee1ee23d7c8770f5d20ce42288548f6f21143db47eb90b61faa3d2c85b0f491e8e43587a2905321a4414474190d21d023fbc8690fed1c0e43d8702906321e4381482f90ea1c0a298c82f0a6120ae4158530905320a4298477f906614c23bec8310a6107563be81d48ef71dec0ea47798efe07523bbc77903a91d2e3bb81d480171d2c00547458e8a002a3a0c7410015088e106855904454c2e02284a723f5137628984dc8967145425944b58a2a12d220ec5170839108628b842088b70ea422d451f8a22147a984c20725d54b4e1c692d287870eac1e152b9842e4ae2954c38d25514ace1d892b2a60f081429152518e6e4942416c5c5105949fe1d7927ea5030ebc94052858c8a4a1292ec3af24b948be2ae922ea4d70ebc9355243874a490a0e4c3ab0391496e28c925aa42b0e4490a5305808647e28fec56723f91eae02287aa85870e4416142c987220b2221cc51d087113ce28c84f2877b0eac1de43bb87560eea204c3af0811100e1d7840288030ebc20044338a3a10ca218c51d086110de28e843686570e3c195432f871e0cba198c38f066111be1d8846e86db0e341b64367871a0d9a1b2c38d06c9092610a8248848b0854122424b842a092a23bc3b108ed11c61d884708487085412143e5875a0f92262c51b09890ca61c78328865b0e3c19642f784320bda14cc21705310f8e1d683e287bf0eb41ef43e1875a0f82202c3af0809)) (q (ReplayFast.packedGroup 6 0x168420d80df244933761c6838f05ee0e4414c8cdd080e338c0418cff19d60fb424c8de899d7083402883a5071a0e3c17b8ceb0e861d041ec8103020212bc23b8d3499ff126465f4cf18f021e243a08765014e04b2672c38d07220a646258c39183a33941f68051080a209420d87810e8620da677c45b19db1ffc3c44ceb8f0250ea671cc771b2a33fc6598d31074a084404080510202338ca1d4ce59896306461c8c29187a307461283a504260404028808d104a338e005878899bb1c540f28489093213da66dc38f0722335e2c6805f0495335601d815d28c9334e1c783910802100c29e80170495334600b80bc9847308c6754c998f1648aa611cc2319c9317602284a70779308e6698c5d03d61c6c6688ced19b6337466a849d09961314a3d8c9919a6317424e810d2566308c2708ce29933334c62e8cdb19ba326401f8563245612743c388330e2a1c6c3108cd719e2191c0868c2319c613842828ce78d9e195c670c69509a5335e0f5871b0c721ab426284c899ab334c62e8cd5092651d266accd119da1c540f28cd52542108c67184fb19ad33566698c5d19a233b466d8cdd0b02339c64c803f0ac648ac3c087f70e2a079400b8ce109f6518c66a847b19e20bfc14f4ce199ae338c211840299ab0e341c7842307c60f7c00b8019095e100c20284d50a8a115c17b810519a9336e2b3930a99af334c62e849d0f56141c66e81b919dd33466698c5d19321c540f285572556339c1d4849d0f56337401f922b0f021e243c180f90fb21d1c437847b19e20bfc17e8cd719b6335413581050c660b941718349066e3344a2e8ce128c613ec28294678cd6134aa31c4230c3d4aae64c855719a63174955930b19ba00fc91587810e86124c08683ef1846338c27092b308e2151425784b70802338420d83d38ae60f4a611ccd318ba1034611804128a706e409f52ab99a631742498c990aae14dc95587ab19ba00fc91587810e86518a677c40d1845334e677847928ce33c4240847f19ba339c66987810e86520467694530a6e0ef40089463254d520e270925ca8a733bca33945319e1519e67594672906524464c803b19a61e243b28127031619c467784790a1d519e66b8cd30f061d1c677847902363264a338cdd0ac611f4673863928f60c04375948b0cea33b434a826b28ba338425b92a700320f942b683b50b45519ea338ceea92b15a41dd549388f2134aa48c15d19ad51d625b84ca99df520c64c803b19d6334c3c487870eca20cc0958cef28ea33c4a498cdb0dd65242a49d48319a6326401d87890eca04b41b88cd7290633ac66987871066326401d87890eca04ac677947519e20e341c7833509362e3aa3ad4750cb60d0466b5491a906326401d8ceb19a61e243b2812d0316523e24d850e99df33bc64c4cd39932334ca1d54858ad25212a46c7871066195a677c55d19dd129625283baa91711e42b2847d19ce522635694878c7219d2a42c4a5078551d6314947519a9520e081810119ce51ec66a548188f212049888cdca8ff18a401d922b0f0203e408082e30f0e20cc23f87fd0cba196ca3ec72510ed51ee1c6838f28f3045c32282f6a8ef159c1e15475871a0e3c310862705ee045c67351fd808a47f2a39c83f0bb551c6270850ca8df10ec07b546d8c520404a3682e30f5a03e43b2885302560d0432d546d866e0cd4a35c12b25e2196aa34c5cf0531519e23c83baa89f513c10f5465825648644125463895e12dc670946187da15cc02883d8a8bf00ec0959219043d51761f48573252d516e25b92aaa8b312dca2bc58107c95156319810508b1514e23c848107763372a28d22b289f196ca26c8330f0d512e314865a99a7099466954498c724aca948c43b2521511e35b882ea88b1ebc3e25443842e0854161446d88da1312a20c73d0b66185a31fc6430c7d50fe35b86dea87b0bc408c8639060d4f5601492ef27a950ee01d821aa87302a40fb8198a86f15a49825435a4160b1c14682390a994ea606493a8a8671c1c38b8616a86319e40a284b4a85f00c41348561285b01e4a15d23b043d50a60c386cb09ed4bd639492f4a84f032c0668028a67f4cfc1cf5425814e059c0cc542382d2508635b8352a5370e0494d541f840a1492a0ec68102920c7aa0dc1450cf212caa0cc1f526a5505e3c5877ea0af415c1f5904aa82b0b7c32483089ed709a47b5535386ea4d4a7c4d4151f120994819541584e209b47ad541384021ed2a08c5d7281f1adc97b47b58a4a501c3da8826a81b47c401482e90659502e1768368a49f024c10b924ea81307ec0b59330a80f0cec0a1867b063d49960b483750d6e4992a02c59716a1500e0a984c4a2931ad497b4e778cf21a6a438ce7710e2452420891a8a803045408881f0a7ff117c26853fd887210f29fdc13b037d4fe60bd837b037d4fde382861aa7eb17ec06d8436a70b05249c2535186aa1eee3dd87c6a677081c99d52658f720d522dec6b926a116ee2dd85330b791d7e0fb875f0ee649929f8c0a927e14fce06393f183ee49648fbd1f701d549f60bd927ca7df035c11f82c68ef71dec075521d8a22051490e53ed82d207dc9f680e703254fb63b693eb81c61d2a9edc5fb27b50cc616081e906614fa60fd9258a7cf1ad436f53e5a7b2065a9f1c7f3104105de0bb813303814f8610092f58a4a4bd436e52f78e52) (q (ReplayFast.packedGroup 6 0xedc941807693eb07b40ee80f10abe0e3c01f821f0f121d4c3ec83b7294a01bc24e833513e9366e2af864908f211eca51813f0376529c01f821f0f121d4c181947b1886345c6cd80e707d601daa52d4a500f1529e65c947b0605529603a83eb1a2a039c61c54a388f2514a326c38f0722160c12580170092003494f824d19b6328c6a18d490ac600fc1f5821f0f121d4c3ec80770c9a0edc06f80bd2946356c2408c650372354aa51c38f07224a7c66d8d4907d6328c01f8563049a5286a508789043d52863ec949f876e11e4a4ec6ad09a5526e05387408c9b35246868c2d00a21932a48c75319c5110666e84411b0f361c2ab8555194d361e6c385631985110666e84411845522e398887690171fcc405547fa8f6517618181bb027d4c2e41d878b04394bce1c6838f256f042c17b5233828a39dc3b5c76b02c136a625784ce9b4b0bfc6654d6d89c211ba69fc48125e533f601f8cfd043d338e028807899a700ec0ae82692859193607380768883336c2208d6d1b0e329c6c5857307da09b4a4d462d843a16969d1859e8883110466d8ce30c5a19346568da904da1692326c62d0c9a334c6634cfd8f061d1ca2e4cd3807e0fa42b9862904260e8c028826d28fe34fc3a18829076e0f5c23d841b07ea37b46f08dc109c2334a326c62d07d21934324871f0e1a1c6c30b8c9d19461ac4303869717c11936136864c99c7110466d8ce31b4a330c69d803f28f633f46ee824d08f6087c3c487d91a5f0fac1db4ce38746336c6718cad1a5e00fca3d8cfd1b36093423d937a9bf717544144ce387d237eca3d8cfd049a338c6638de1007e11ec6fbd379043d338e67e824d28f60fa42b983a3071a0e3c1c8864d1972189c23d8ce3049614f429f82f7003e042c14c8c57193600f410885c3256e0eda671c3e907460e341c783910092005c00c82f70a8a21bc14c87d3193608446714cfd871a0e3c1c88243048a0064985464d807e08341f485730746087c91987890f061f643a383b728ba168432685d31051110666d838d071e0e442208cfd1bee37eca48801905ee14fc31d82451b1e36b46658dff049a522aa48cdfb071e0e44121824b049a15b4a488ca71b16526e10e87830e8e1684a4cc6071a21525e028815d00f152461c6838f0722092c29f82f70216090c126947b19b65264a488cad1b36525c6385499998e37846489497807e209423e9378a9230e341c78391049614fc17b810b0ada090c126947b291632e462b847d007a0edc3ea87470b42181c64e548b807e52426fdccdb1a5234bc64f8d3d007e09b4a484df7871a0e3c1c883ef1b1e34a431d82f705f6007c00c824b0a7a365614c829e9aef51d414f4cfd871a0e3c6c38cc31bf634ec01f947b0c760bdc17e8ddd01f6322c6aa847d2456312e3c4876502ba04aa220c4410c5a361a60bc093053118b666d8da507d60144661803f1bee0e3c1c88d1d04ca087c3c087890e861d4c03b80df01ce102c6258de91b7a0254a3a862d0496003405e8c15837a0a7a316c53d0ada49ac20d83d68883084c66d838d071e0e44220824d04da090c1228ca7195a332c6638049002e14f429f856d07460fbc14c8c9b0b86102c6598405083620dc3ef8c151055110666d8c17088235b46568da90b4b16942058d948b4b0fbc01f8cdb043e1e243c287830fb220fc3a383b71b4216943038d148b4b11e466d947519fa170c0f5871b0b4a176c34a86cf099a141427084c4888311046538cc7081632cc2b983a5042651d464d85c30c5a1df43108c158c6632e41c78391082232fc60e849109c2025423a8407003214f4125462da8ea326c2e180330ae60fb402883a504261f943ec883707b20edc20d84af08f2334c65f84e1197213343198695105220d4a2e44418ae60fb402883a519b61c7c0f68031291630546c588250c5a1e243c18cf90ea61d1ca3a80770b4210e406f85ff088235da69fc0311a7d522e01883a529164dee9bd886ea923104420588250eb315cc1f680510f021e243c187430ea61d1c41b807900ee16840fe80c70c0e18043ac548b88f200c42b983ed00a251fc3a183d9095e20943c187470b46520634a84cca8ff00c43c08824a8eb0e341c894698b9e027c14c54178c0e168260bc38d0722363c6d68c17199637fc1d1803f07de18b468484110816314c6e2809528d134fe3ed878b104918b62b980510426170c10f87810f121e0c3a188290ea61d1c41b83d90c6618c431680790b42168c2f1941b0e5a20344184cff80622092671c573074a520266ecc2319b633742a785670ad20e441c78533048a0934125838d0a6a005c29b801905ee012400683bd1a7e33fc6714d3f998637ec69d848909423774a3f8c8a99ff0e341c8829919fe12646814cff99fe08441f68573074a00c4a3a8d3f1bfe12242e18de5043e18cca0b5475842215cc1d29475104a1e04a40c743105220dc2e285c3083610146e054758c52189c2448d34a79f4f3c2d154658a7a10129d2c3010dd619d2985c53f05ed337661183bb19ba47e2955c10324ab189c22c52258aae4e944124d31a47601e2675c73724a9339619b89a299bb336c1c6838f0722003400780110056011402182430496093429e853f0ada160c17b8ce519ba338e24c8da099bb33746458c7d18ae155c1f68051043e1e043c487830e861d4c3a383d700ee) (ReplayFast.packedGroup 6 0x1df42ed86550aea17fc34a85b5198531a63ff845b09aa102c92e8cb298970aa464e4c118f1a08c23e1c441194e1d6e2ad8cc6888311042b194ac888351ec0f5875b088235ac01f87c31822310c60c810308fa312c6164c1198d230446a44d77849e34726a4d47b1bba11f4081803f03d63554625c2511896087a608cd770d2a3044a4f947b1b42352401f838d071e087c3c48765025604b40c58c8105ee18ec0ae8d5a982300fca3d838d071e1204608821f0f121e1c3b288330cb6188417b80fb245a3202608c03f03d6083c1278251182221326dac03f293e087a6d0c47d0d5a37926bbd47b1b4211e423e84811bca37642b2863b0cea1bac6f0840b1aee36d26d0d3a50c923684a29c385061536860f58225071a0e3c6d053a5a93e00fc0f58225071a0e3c6a4821f0f121d94096818b1b43320417b853f0a6e4e92640c011003e02f2634cc6518d251ec17d81eb04a2320401f8c9708f6189c10f87810f0e1e543c688330cb631840f5825103d60a6c62f8c910552170c1428337045b001411647c39ad600fc220947b03d6037c3e182511b42320460c9453192e11ec313821f0f0e1e1463088330f4a1974185829b18be324415494a58bae0b72a29c2fb18d331a41c98c609b4307ac3e1825101be35ac01f821f0f121d4ca294d4981f63682609c4af0d2a13423e1cd6b08821d6ca4f80df28f6319401f81eb044a35546098d4f08fa1f0c02794a31ab60fac2b28d490d5a16049d247c38f86087a608cd1718221f0a6b5c441186a35ac6355499849e34423e1c62708fe040c1d481eb041e1e043c487870fee1d94419845908b6488c095865b0cba19e40a286b502d607d4392869f10ca013c3e181d50e82021c26f5453809e057403a4d6b9a2235ac67c829b1abe0e4c6a1522988fe189c9144d6b83d63444127803b28f635ec10f878710661e243b287810fee040c1408d6b08fe189c911865d08b6062c36784d50a1636026b5cd8f18630bec14f44418eb64bcc2a282f9088230d468a829e888307ac01f844110b21e2c129821e88830be4979862105fa51ec2208c4318a630c423d8879189d296619b834114b134561c68391182d110602082f925e6188408582fd28f652642208d1508f235ac23d94531bb135ae68a8479008252c268ac65b1ad60e4c6904441a5e6188416f84411a2a196aa4fc25303d5526634a92f30a6e14fca4c81eb044a0e3c6aa827b259152660f58225274b09d42dc4d15a8f60b7c220847b1a9d1d6e16f81eb04aa15d468a803f104a1e043c6804f07de08cc3ad82309a2b07ac12a821d0f061d1c6c5949903d615d412a859f1a2a363c17d8d5f1a860e4c6884d638552344268ac6971a851d6e3c187470f121d4c03b80790b42168c16980c503fa050c19d867b01d60c743d8875a99bb0fb46714cdb80ee20e42d04c25984a51d461e4c238ae616823a8c639254d11066ad82fd1a4907ae6118cdd088219340f58751295e00cc66d8c9d19960bfc1c98ca499b7158c1c78391253e093466d821f0f121f646b18d151a420faca4f4d9b866a0d045cd4d638ac60e3c1c8929f049a087c3c487d90ea60e3c1c885830496005c024800d253e093466d8d63294a4e9403c81b91b3552d6251949ca96706e41524d63871e0e442c1824b00320124006929f049a336c6b18dad07d601dc1db80e708f2314ca58c13f037237ca6b1ccdb29620fac17f83931ac552c61c783910b06092c024929f049a01dc1c78391066a0b3c1a086ad16b952be3a881eb0c9a34446c782ff0726357aa44c54505311d460f5864d071e0e442c1824b0032005c024800d253e09343a88ca71a225224a56c55d1b151d3e3a787830435528635685b4a913329c635815d0062087c3c487650ea601d406f80e7186a02f40c58385024e0c046d0c10329111d461c78391253e160c1258019002e0124006824d19b61d442b1803f1b4231c464b83eb2941368601f8563043e1e243b287531b420574097818b274952a624d84d29b4311f4a44815d1b4152261c6838f28f60bdc31d8de49b4300fc2b1821f0f121d4c6d094a5274a06f4180547f86020c1c2b286eb29114e96a52807501be02f26d0cda107d6338a3a8c38f07224a7c1268cdb195a315c66583eb006605742b28ce30ea21d8c4fa812b08f211f465f8cb90d5a51ec31c93a493eb04040818c9f28f632e20f5c64d071e0e442c1824b002e0124006929f049a336c0f589f50abe51fc6568c5707d600cc0ae848119c64a0e94183b6a8ff157c324803f043e1e243ec947f02ba31c41f583b708f652a464054ab8d2a196aa54d47b060d51fe2af803f043e1e243a9947f01be01d2a3fc55f007e087c3c487530eca01e4a5283eb017a31c40c58481025d27d66538d1118d61584018815d043e1e243b2875300ea037c0738c35017a062c3fe81271af60404a3d8d2883d71924326838f0722160c1258019001a336c0f5871b13ea360424e84cb28fe13124fac649071e0e442c1824b00320124006929f049a336c2af89f5295211e423d8cbf1a3636846ec803f07d651ec10f87890ea604fc03b830301ce06dc62354a98abe00cc6cd83b70fb61e2c10f8cbe9b370fac6d049f5871e0e442c1824b00320124006929f049a336c6cd89f50372529e24e813ea94700cca5149f58abe27d46568c9d183a00cc1f580e72947)))) (q (q (ReplayFast.packedGroup 6 0x488a625c627020636a422c4c478c4e040c62587f710a6338432d4c199832311a627c57307da168a623c1031c5609b466a8e569833040c2a7802b0752311c7ec826d18311d16900874498333f641068c189897307422c4c47820614d42a7800f188e3f242078fc1080e101415884d508363ed42b983ed00a20f5c3f18749183a115a623c10300560ea4106826d1833306410f4c43a71e30e639587bb073530663c48765025633c4033827f164921062a788411832475c7eb8e95020600ac91787890eca04ac616c15d220d3066015854f183130a610688010f16213260ccc190c4e040c60e845910021fdc3b38853244619740c586cf0a1e3f3a60ec4af099530663138103041a21343c087870fee20cc22c8c0f981e196a420cf3f1e823aac70a8627245e1e1c419865b1082303e34a8da89083189c91787810f0e1fdc41984550cba135436785051e711ef63cf922e8f231c3c383878f8ce21bba298c69328050ac629a853308460f8c147c01708090a0e147818306c908be11882dd0f4a1e42116c24f043d014e27092b280171d6c220800b00a608b4184822f0936359a117c03f0ac648ac3c487650f0214c4117849b190908be07c8479020204b424d848b1bb218cc1b882e4845b014c005875b08820c1c2b1803f045e0a6c1418c63045a317a141c2b1050614c624d8d368563158c6da4283820207ac3c080f905620c3c14182e28563126c6a942838c66122c24d8dd8845f07ac6148c19185a04041878251043e1e0407c82e30c66122c621421b8e620e6c3e1869a80a7002c3ad844103d634a4635805303d65264080803b0a4e363c10d81010f0203e417186331af612446c0400b8eb611040f58841001634a461a8c6b053600ec0808cf905060ac46b1822e8a4f1584314821f05c60b8607c8780856352640f5422f85621e0410f85290a4e0b8c3c7822e85631e3407c85308507110469481eb00a70c3c6a1400b90821d6c22087bd183211046148c1d0202303c2b1803f07460b8461681eb041e0e341c78391061e09445c78b57043e0d2c15482b105060e141c3878900162b1c5d2805303f24e5c3a587c485c304042b1803f08fa12046218c4718a618e461681eb061e094410f87810f1a03e43ee82e305c214bc296822f04660a0c0248055187212dc1f0846f0836135427083fb18791ef60f582250e3e1c341c8829b0f7a312c6318cf508fa34d469b8d2528fe34f468582511a76185c64d4c4b8f7a312c627822d08fa120462b8df31bd237642b286390d5a0e1c33a4c579896158c01f949f043e1e0407c830708fa07ac112838f07221bac62b82a918ca355413b830f15e93196240847d020207ac2b2947f1b42353c33a830f0c420b8a62bcd1d28fe345a116c563007e07ac9158c65192231843c0830f04a2170c15487950f1a08b41424c4f989e32140de8c6503d615d412a8563007e0c3c10f87810f1a08cc0038c56989f07ac12a8563007e040410f87810f1a315c0de81eb0aea354c1878c4f045d315e0f582550ac600fc10f878101f21e3462b4c9f83f24ef262bc1eb0aea16441b7871f0e1a185c62b871f0e1a164430b81eb044a0e446ac8d0d193709dc154860715fd315e0f58225071e0c3c13b82e1045e2a94587834b055207e439a93bc98970a6c0f582250e3e1c341c78c5f08fa3404681947f19ee34146838cf30c2e09dc18782510c0e2c3a3dec29b0ac600fc1d181eb18ae317c3de825526f51ef614d8cf50202158c01f836f03d648ac68387810f121e1c07c8765106604b468187bd189634223dec62905c60b9432e865b061e0c5c9c786d50d3e21843de4c5798ae0c1a612c105184931a62b1803f2455315e62581eb071e0e4469b8d53061e2d5c627c2a91a35312e0de86eb0a1d3096319845a983b3094115c40b189d08a60f5820f071a0e4411582290efe1d042df807f0531210622083008f871f3c433477d906621023adc441194e328c60e875b0efa1f0c65c847d08f6369462b47c38efa11e464f81eb061e08941c78391189632fca3f8cc305361f0a625c479008206dc4fac10d027d210e29a85450ce91f0e12f8c9b193a09dc1548af48eb71d6c64f81eb061e30741c6838f0f86315c42189f5171e0d045d18c4b05fe19ac65283731749312e64f81eb061e010466583030c52196c0db8853027e03e407d82e293eb1f0c62b849d197d210e0f5830f03d608941c78c9d04ea095c52247c3993e07ac1878225071e327413a82570f4f05745224531845e14b41714441888214c466582fb0f4d1df63be8ca48f4f3294651877d87263272298c441194e14c464d9475108514c62208cc7088251ec65c86270f863074653847b0efa4bcc62b838d071e0bdc00880fb003e0064298865d0cb600f40f59229194a32fc0de8ca3017a327412b80df05521e9c3b1834102551e9e3d394a4908732cc2058cc68a6311ec31383a303d6083c42988330f2a1fdc22c845b095e1354298925d1966312c3d4453183d6083c2df853d0a620f942bd8cac8efb331c2a28d15193651ec65c847b0c4e07ac2e1877d001227d462b82f9194a1b5c32e88530f2a312c142477d8a8a345464d85c30a6e14fca3d8cb908f6189c4218c5705f2329436b8c690ef9210e2a28d15193607ac11283911946327412b82a904ea0574521477d874607ac107884310ae) (ReplayFast.packedGroup 6 0xad606482b498ef31dc2924c85a60a03c263ecc71073d31de991860e98e34ccc3e54c6b81be1112632c00d0a6647e2631c2a90461317e31c92b098af0ec494246e18e521b82623c4b507da1a7a616c6cb030e0daa318c6310d6e0b92612d2cd0a49306602f9348981f14443298521259a1a6a418c37d255120ae13894168fff015411847ad99322002302d21b245d164e61287ff0f59136603283ba889f1afc27943b98322486c91540878b9e101a032c043008a15a41dc856707120136006800f0056013423f844f0206153c29980651d2e38ac748826d043e1e043c487430fee1d4c26c8e7107c60f9420d84af010e117426a85050a0e11361c582a4810f11fc2a78e9104da087c3c087430f121d4c3c1874709b239c43c2883f0eca1f7462a81030a5e14b4315844d0c5e3a141588e7b07f60014043808b0c0a055c0ad84d303aa1a542c9859e8c0b049c03a818b01be143c22386cf0bfe176a26cc82b1d090196006800f0056013423f844f00ca3f6429a840f1f82101420d84d904e23dba26cc54f1f920ac47da857307da01441eb87e70e861d5441a80770b42037c3004065801a003c015804d08fe113c29a854f0a6609b426c80652362101420d821f0f021d0c1eb919308464712032c08308fe4754136820d020600ac00683a9043e1e043c487dd0fee1d043a9875700a2464c1f183e5095e12f4302806500fa039c83e4065883601448c980831bfe380c03291c5015a10a40c585070a1e1354607852f07f51816092806301591366006800f0056013423f844f04da153c10f87810f121e143a187f70ea61d5c3d2883f09b118062ff84468b271814300883089b311fc29a854f0a66164c202841b07ae306429a8405080e1364836860705ba0a9c60ec2a1054a0de414c44d9983214642a782b1084e10946d6905b231a181c27384d7088e03c410484cb0caa12bc26c4c1981ce3064158905a8b2730742c9840f23553076207919c9833039c83645939056164c073840f20c5164e207906322ea0f8c1f28429095e12f4303840f1b8a418c6e482dd054e13640c580ad0102405c295c29906fe0a9226cc50f0a0e1b3c607852f0bb5113e8eb8fd71d2a48bc3c48753089e41ec07391c309b2103c8d744d980560ac48c88051185a01d2227c26520f5013629a804d1e7e3d047558e15245e3ce43c087890eae103c7928407080a139c26a8e151e72103c79287f70c4e322c6478f2f084a113c26bc4d30caa1cf4390444f9916323c223842501be132c32a84af09ad013629a854f0a66164c026844f09b23abc794826d080a087c20d87810e860f5c78f84231e65136629a854f0a6613647528405183a30642954c1d84e23a6260cc41b106a1d0c1eb8ea308463a9a295c54f1d4e0ac47518ce1189d1366136821f0f021e243c287830ea620fc3a384d91e421d0c4158f1307c60f9421584bf0a56181c7634c0f89aa1afc26bc45d0e42002426b48418a0a05f4287452b9e461124420852b0bb61b3c4aec5050a1e05f427d48419e4621042ed852b8a5633842cf484198ee31ec36786d70a0a143c77c84eb036a07c2415c3ed00a20f5c03b841b01be10fa26cc40709b210123acc6cf0cad1366136821f0f0213543fb862709b2307422e44d984da087c3c0874308360f5c28c87890eae002426c8f1918e23c542738425188e135c390865589a61a1c26544d984da087c3c487570a320f94211842d18fa3cb427384bd0e42135c0738ec889af02b40c5850f0e72134a227cead1e4e174c202878108361d0c1eb8f1d08463cc2026c40f1e863ab4026852b1e863ab42e987830e8e1e1c4198f3b0c4e3d0c1368c951922113c26b8c4f0b3e3c742ff83e307ca3cc425f842b0a0a111c28782092789135e34b8ef0889f339c7a1404d8ba61e1c41987890eae1e043ee8f3b041a189c6498083075220a42b8856f0ae63c741f1841b07f6135422784d909ae1d04026804b0a0a141c367818b0cae02b410187312529174e1368cfe8b27153c29983a91c2e381470c820d04da189c32a87810f0e1e147098833107e164c7068573105217043ac459387c60f9425785931c1e108c708459388361fdc3ee8627041a0ea42e088290b2613541fd800908b9164e28286cf0bb6164c32b43898a6a153c299802b001e00341d488411832174c70b8e051c32083431386550f021e1c3a187f7106621e4704882b1c1e170441485731c1a0f94257845509aa0e24709482b880e101426a841b08aa0f5c25783e51c19195613688248ba714d42a785330752174c7a18ead0c4e083413686551e3a48dc2b9874310520f5c1fa841b080a3c9a32ac3e5095e09b431388250f021e1c3fb883308aa135479d85050d9e19722e9c5350a9e14cc2e98eaf1d4e195475182b1081e3a9232ac627075215cc1f6895d081e3a94203840509aa106c1eb87e30fbe20cc3a4882b08aa175425794810ca9174e136821f0f021d0c2e98f33081e3ca4202842308360f5c78f45d384da087c3c187470f0208341d48627181e103c2e9862704da087c3c3883310f21e043fb8ef91e260f94257845509aa3c8c1c4c5050712141a607c62704da087c3c388330f021fdc20384d5181e1152623c0e71d89174e2b983ed1052174c2d04c199832153c62343d78ae60fb402883d69897196c34a8c4a98a748a40c888570eca)) (q (ReplayFast.packedGroup 6 0x21cc0cb552b8d6e0d42a94c34128fd1fc61e386810fe1549e24384faaa431344a9084d2aa4b122426255238e2e52bc125805b0989548622f85308dc308043704f4f84e209641328f4eaa3f04940cd534b8a024d2a3b5c76b0d3554762f7843eaa374c04975551985ce489a9e4c4fb090e143a370d3c90dc11d363a68cbea5af4b5c29255178e5e2d32a8ac05128c2358e6b18076aa270bdc18355119d020fbc72f550f85ce0c223f8c7f10841543622584b2975f0d0419a8baeaa170824831550986ee3fe2a83c3372845541611a8276aa070b9c418550183a229caa7fc2651f453f161388fc4863b050c18e4fc584ca3f12a7ec14302c153ee399851ea9f310f47f854f787de0fb47cc54f59f3a0fbc7e254f38b2e4f5aa78c573244953be0288839184553b69018154a7c319ec19d869ea7af1ccc9f085249cab4f5c0b04e4da1d63954724840b1c994ffe9ff84d2a9d715ec1ed54e9830e05fc23a54e789321eac2448f390206471aa72c499231148f601885d307da014491e4e3582a60cba718ce3107da38d2a71c03f043d30466088780a31f459c1f5918ea8e751cc3c254e1a2aa0fac8be47ff8af61ffaa6fd0c907d6435a809d00f07d6404a749d1ad1d2610348b341cb83f206761bb928e8337066c0e5819c8f1f1c44384878ea9bb07440cb54db8f620c72a6cd3e924ee0672a6bc3e301ae0b02a6ad4c500be17ec90d54d3895e1342a68c4d309a2121c26254cf97320cd454254cda1ea181c87954cb80b609227f5c27104b23faaa64ca53066a2c3a882d10507de4342a63c499077938a67d28e29081a3efaa0bd4171fa1531602f8246a88b1cc40ff9444a98707fc64c4fab9f563e72a60c05d097e0f923a6c02f0e9952fe3039154a97b17ec21e54bb81ce388aa5cc72f296f08042925481a9023df2a52d4a51f8d52c624c9382a95f10a4a56c05f07c552963038fc4a9330fac7da4fab87d63eaaa4bc2f9244d5116a039445073552061f58f7e90cf122429841cd90ba219c3d787cf063e07341cd4c99873632643e4547f83fe4cdaa2dc3c7096951360f480f0a8930fb41f791409ff34c249298ff8a66f1cdc99b8ff8907320e403b5435a80211daa15c4250c3d508e33d869ea82f3e842058fbaa80705ec1b453f7819e0b029f0c821109618229eac2bd0bf938867108f9b081e3872710c411081638828d8c1d703c603c274bd16b2362103474b474d809e34d43a68076a78b08240df53bd884a49aa9d9c20901e14eae16985a08deb085437a511f8062447a680c47f1a01181601b86048f7b00dc3de53a5a8864f529ccd29328694e5e38893f6a43b080490e535d84064d72179c54905e50ee601b83b8981f1c946074c538ab2314a415c551105533561398cd499fb155467e53938e524f829b0c20326c13cbe1028f2ea71f00dc10f53878076087a6f0c5551bc14dee06493aaa6eb0dfc9c9536382ea4dd294ec20325394d2610293628a43144429051f7829e47da236c68b08d94a461ba9422a4fb1234a2d51d9870249f280cc1f9272d21be1d1886e8f5308443d4484d841a21327fcc73723b1125e24b944892af034494848d38172234a471d01905523fe2469c8d312ae0dc447148d386e60ddc46953338102170c142530b89c2101a97dc57d0afe1c8218ec67b06394bce1448c2ca5e3024c047920aa56714949f18420a563007c00880ef036602f2954c17d09ed4a6e38b87110c8e4b3a942c5410a7216d2916c05d07c1486e2c283e2a40301640f851f784760cba7b5c26f04e63daa8e1c209019a07c27f8d1c31fe20fb48a951c39fe244e28bdc57504613fc61f783eb22f535de1f783eb1fe109560f582551aed447e129907ba85601d2831c51d01a207c245dc4b325f64e1245cc8b91176153280bc1f9040607fc4ce4fd7a222102c88f4fc98be61532797c2d3018a47dc9834ec7818e178c210463b8c7619d2762c09d09d2101a755c7090e221bb273dc16b1c5539de0fd81969c5707ec0cc4e0583f24e62701c337066a2a626ffc72f1ced37de98482d7104e1f3c92843f5874a1d0c41483f507ad37a631482e29bcb1cbc10093b3283537861f492fc9bbb1fdc22c4dd98076486c10f4dd3900e21726e4c28925351f963f287889b8b00bca4b4cdf8a36147466f4db58ad20f0a6d6d2191ae1369623f865a9b43513410f4d71807604aa679c70b0a361c642c88d0519e535ae33784ca99b3146c28e8d4b07ce33623a6c78d0e99359e01f8df69ac71d543f34d4fa616168a6a4c04f285932b60dc8519191312742834c5f8922317a381c7750e0508be154822e90f7013c43d4c7b98f632b498947d1806e1f4263dcc8918f6127467a4d3d8376141a69ac575009e09841184c95875211ec4374c7b98f6103c64a4c899a6a322269dc55507de09b42d14cdf99be0f9c6b84d359b7633d4250840d1b09349628d84d09a134c8c3064d0784d62092682ccf50a3619bc2684d018c4e323c9114cff9ba61c74385851d0c2e10f267bc51b0932132a67ac51b099533ce35884d099e31cbc2928ce7a59a1a7a670c18b1935332e314865c998f05141008729197f4c042924cb9809e1d02659c499077532b628c851d0813027c2e7840899371b3c2854c9990c21a7a648d3870db5315e28d851918ad323e978865c847b0cb419782eb047a1532645c49d0615) (q (ReplayFast.packedGroup 6 0xd0486149e582d21adc2ee871725224e3416f82ab244e0cb44f281410a2a19e494a50c388c255ac0ff82a104f226f414090c2a88b4d3c9c652658bae50fa861c2d1251e479493289b893f309e44fc4c998cf60cec64c85910676511285dc2cf14cd27de85b90c3081642ea41dc7311426289c4fb8a0103fe145c33d8373288e1f14ad647678ece20eaaeec0c7018a2dda512d5dd144926f61b98377137951169c09444abeb0b6cafa55f7859e2e2aafac2cf16f557ce50c82d113c557c61bc836a8a43081429055ef908a1b62af6c2cf158157ae1678b8c88c3118413f55e98e22562c96692ce99cf1cbc67355e78362082aaedc2d11371574e08b8474ab7f0fac8695595a2ae0fac8bf5591aade1312abed5d3053d544e1bc9512aad71c4438b83792ac30b9cab58368a9d719ec19b8c98a59b0e1c3c74ce580aa53aa230c46119ca4b342684ce584f233948ee83412bad339623084d119ca4b362be85af0bd617bcab04ce588c2134491382e704f2288cabe85f3182e56fc14f446184f211844fcd1dd2bae0d0413c95d713f201bcae744618b5e09d42f782152b22565423049f984f24774aeb8a23259a576c4fc49fb93f60d0467249fb93660cd44fd4cf1840a33c2af2cff91449578e16788acabc30b3c48c55db85a22772aecc3dd00c157564f782d11455573e16d95ce943f576450649e5abaa287c4f24a23abb6288aaeac2cf2ba9576e16d95daabab0b6c5c04a23abaa288a50fc2d1143d577e1678a60abbb0b3c5c255db859e2e0aaecc2d113c14776aec91dd059e2e22aecd1dd1451575eaeb82db05a22682aebc9b1059e298aaeac2d113d1574e04980bc8043004c01080bcaba32dbc1678a0a99a3003466855cf859e2dc2ae6c0b92b6d572e1c2829cab930e1409881be8573032415c55c787d2308a519c3371465571619b8a68ab870cdc45755c1870e0a92adfc36f1ff156f61b782a4ab770cd44a0428386f20b9c14155b98cca0bac18155b7870a0a92932d2650f8956d639a839aab67026cac455b1a7a61f12ad7c15309a153ce2eb94f2ab5b1cc41cd431982860c62567c373159d56ae1688b78ab5344a43039126ab4f103478755a585a22e1aad1c5d72291119e23384faab43175c97b559f81a210ca64cc7311931119e27c84670a1d56760668060905715cc415559b80a25666018923eab2f0cdc53854c38e62530aacac05b2ad9564ea228ba888bf0cd422f51f7a3ee5032ac4c5c90531551e2b29546ab03082405c80f0aa971cccaa555758b0a0f7aa26c1d92899548e066814f00c117de00d8017001a08ec8f8806088bf0b445aa42798e2e134426995810162564c2f980d12aea09e49e58433098a117c2034279aaea564c2fb9581016202dc05c84d309a2562438f80ef04f212ec245846308be1234831818906f20a7c1b0830884f314c438b84c52a4609e4aa392850a7647caabad5930be6560405880b70172134c26895890e220eb4216842907ba12dc9e384fb04fe551c98185650a7600a4aca8387026a55d2acac7110e120a7c37782990a160da408584acab275624abe827eab23017c90d558189a61344ac4871701e60a842e4958101a210a421280f103b25344262848910e1563e1688b68ab1b2a0c1a08bdcab170e1c33292c085e747dc179558984fe184c2d795892796550c230c46109a14f2e0ec93ca88c31c5c262846107624b3aac4c5ef2436017c13a452b8a560a82ac3c217054156062fe957d2b0155deabb8bdaab0b2b6cac1c2d1157156062c38278a9b307eca6c557f96e60b445f0557baaf62ba2abec71f0e221c7438492fb2a8e14d42fe557b85a22af2871d0f52192102c871556d8e3e1c4438e87092ad955e62e38404aaef0b445b755758a1612b2ab9c71f0e3a55c6048808f03e155be02c83e2aadb4abc12553c783ae4f1a418c2e7106255ae0f0832caad3171c9355567803e04faab2c1e306d952f61a0950881eb076407a4c478682311a3e0c16b24250d3e0fd81690a461f041a7446188c213123dac5f129791d361008521103e218439781430e9a1ed2a01c37b05de500aab1c6730ddd339e290867919cd0cc610b821504320cc2ab0c71723ee489c0a9921b2a7613123fac7f50f993d2e1328f4aa95f1614a57555d878e5574292555f8afa16daaaed3e326dd48469089422aa87085413a47c383f20ddc94787c32a85311e0a2867903fe1cc41bb928f0f9220244308c46aab7054c26754dd824a07fc1bb928f0f921f343b4877329b955660a1867b0ed54f0e17793c2a9b70cb4195814f048d1ddea6d8776a79707a407b40f583d203d2966c2010a424b349e555578ba61f94a3053cb8e5e4f2aaaac11b03294bfe97f8524aaa71adc9c9555182f60decaa7c2e706d1553610a821906551a76966869caa9707d4292881f103a1da493a94dda9ba0582aa4d29106ea05a49f255478afa16d27e4c5f71f91136e26d841eaa8b0bbc1b455438e4a194c34d554182f620c2a9ec2352a7954fe020813eaa7b0bac195474d8e9a508aa9dc219076219142a653cba8264f2ca11553985d60cb2980c201024a4c049654fb19f620fac7d1446188c2134a350c217042a4fda34ec6a10dee1a72a9bc6790d3d54d61378f88aa671ca428f5531aa3a1862a97c0dd03e154b60f084c490e708040a1951a8fe303240a487f0832f) (ReplayFast.packedGroup 6 0x17ecaba568593b20b6c5a65683842a0b2299fd33f01d5486601d821f2432049aa1ec5490a9650f4014568184ea160c2da567f8a7e16d2ae4c53f2add4f160ed81e301724f14ae48137284d59f602283bcacf7140c37956798e221c1430b5677982e0a7ab3ac66b2ce70e1c3795671802e3652b37c5ad0b4e49cab36c5a90b5e49ca9aac73526aa0e62b35c56308fa1d3e081945e825f039c3a78074825304bc0018128acd309949c74cdb80a2181c2a882710ae60fb466d566795460b4455756658206040484556638afa5282b30c373154d586e58a83711551502e04f9469281600a2537c33d066629ba578c37315e12e0e5c1961aac9b12049bc562d97be0ddc56c52298ab248a2629c03518a54f562e493d4ab17158cb1652c783724b1aa9ec6bb2b1554e63469538a98b1a34a9e431d86760c729e1c6cb27854dbe2f4936ea71f15749c754038d8a500a9a5c6bf269538d63498e34a77b1634a62446d8b8e4ef20a6c14d08d9013623c804c87eb15cc1fa4b9bac9a0cfc5cd54d58b0e53525cdc3331735597e214921aacbb0cf419f8a90acb740d481384111c6d596687a8e4f08224322b12c57d0ace16da225c9811312112c4be56138b8e10025b8d61305ae0b2c5b8507395ee0dc45514ecbac4a3b2c8394b7b85960b5c5bd56578c2603cab2ac3872581594e19f8a98a4671cb49194b1982d605a458c4d098e663424a7d563b819e03c27fed63b04da094c7fe5621870e1c443849620aca3161c122564f851257c25c8cac906e22e425c1c2cb05ae2e0a7efc73326513d3e7a78fdeac9b2cac19b8b06ac972cac1a08a48ac93294c1688a42ac7b58f4afd564785ce4b4a9eac58727a9591681982611fb5546e0fd81252a3558d61368f6ca00358d480082531fa958d61369634ac870804a8d5641ac7a4d02b1fd03307de409a8c8c3ef07d64642b1ed32b0c1958ee7e782611e9958e610b829eac6f2bec1688b36a6f331a42b1803f26f158d67a882611fa93bce7718ef308f63baab19c10308fa4ad2b18c30b2bee0c0ab17c56120f958b62ad85551fa9459e2ab855d0ac6459ab15cfc708163edab14d07d09023b3a4fac48d13e9498693085610ac6413ab13d627090211f487e5627a1a611fc86552c78082124c4fa4fdf9fbe4b1c7a24fdf84da094c7ef5625a0e611fc2409046ac47189c32e5607ac0e4112b10d4670ddd587e0fd937cac3b2c741b88aaeac372d1c1688afcac33586416b82cb124d586648282d111cd519e3399466ac2f14c42685615a0d20fbc822511f809e447a82bd05707da0fbc820561395f20b44594478f8e221c24377878f0cca4b3aaacc3712ab131de3998c76ac2317cc92e959ea1e743241f790f2ac1f449c1f7910ca4db10b4936560d807a120493c46578c4e195aae9c6452ba5582e2ae821eac13156c943560787d6414ab02d02707d640a282cd04d07d64162b01c371129d4dfe0fd937e98e31cd46389342aab305a464f552589a654942684acd86765562519ca3315995806a00847094670d045194e03840e07fc5414b959c062e54ae1c34114dd498eae19262abff3cd423d8f0a97272e4c19a8a7cabfb05ac73b55fb8e6a0e7aae1c3412b850c6e33d831aa49319ac185460d8e6a1832765d2491d954c8e991860aabf32ea419a8a96abef042c09f55ed87d639ba3b8c8090ee14efe0fa93beabd719ac35855dfa6564d02aeec9f50c8d56ee37e8354847b553411e55b385f2011aad8c28b01620a825e4c20703fe07e451d4ad397920dcc1bb8ad297932f241b88aec832f1adc0b48196aa270a241c0829ea7a3028c14e46df8d6a4f420cbc1970dbd2b365668335147d4f4e1448379053d4d963f6881c972b380c5d54a7f94fe0cd45ca44678302119a931d5bb11892bce579837306ee2b5a579caf306e22f3a85dd51306152ece19a8bb29caf0e2c9314c2581ce395a5bbc72f184a37fa5acc5c7084a1002512c71f0e3a172414c95b3012e07c250ac2db2bed284e27e86ec88c308142304a0583f6491c9c649f98ca64bd213cc9f904f11186054933084f31184ae0827893cb039c72749c782d6487241dc055046509e613c8a052bbe09e4502883b13ca17bc4e384612bf21c5c0fe95dd06820b3c55e8b6516ee0ddc0b486b70a2e4a3c3e687c503aa050c9e98b58940b11844e382792bf21cbc1038a0521760b3c5188a5b26ca1492502c9c708c209e4afc8341059e2814a848ab706e654a2502cac3142a2daa41dc2cf170d09e64e389e50bde09e42ee8717140a28944d789e9144e270c5008a13202e0d044de883b02d21adc28b80c92b624a3a512ca05138e27942f782790e2e1cbc1038a25133a26844d289b5135226f406486b702d21444afd9508944b28944de9528945b51a41504a25940e272450ac3712a51271e13c8a25138e57b4af58a0527d20b3c9b28b68940b1184afc49c784f228944f285ef08c21c5c4f68a15019257e45028a2d0d6e271c0b4873706ee081c28895e52bf714944fd93d3103557e61bc82a4a88b127426949e593ca27e623095b693cb1184ae082792bae27944fc827923ba118416d95f72ad607f41a082cf157e2d9c1bb928f0f8a1ee4a2250c38f7e1dcc0b483752871279623095c104f2575c4fc95d504f207fc8ee87312ad626f486189c513d6280c1a0928f0f762792861c27923ba))))) (q (q (q (ReplayFast.packedGroup 6 0x37ee2ac86271bf6588a7b9c04d1ee6127c8584f73809a11e40288f770c0a3dd21c4c04d0912424c1c48f7300990e261c48051009a11e424f8499216218147bb4389809a0e2424c909687130e2429a91f9001a103c026853d07c6108c24c909ca137108c1f15093809a12648524389809a12641c4804d1eeb12248544389809a11e422481031eea127c1c44f75893201327b9c499215133be84e82b1212d181608183a9006a0834426860529361e021c4c40f213a3ddc85890a9080e189c42684d519dd0136026801107790136b79811b081e028c026909329223dcc1dd9495077a0e248518f752135424e02696f30236103c05190931ee616441dd9495077a0e24854404dade6046c20780a31ee642ac85490930b220132855c11b081e028ca489557077615a47ba90a708fe428a7bac53505620ef40078065080a42ac20d8f74aaaf426c026c3bb292a01341de4f73a54e12dc7b990932e32427ca48c5671965424e98890ae9ee74a9c2578f732e3252447bb4f739ee6555c8495491aaae425a84ad4910f113dd67ba90952d760f5ab8ec74307ad5c6e31c971989c211d2b8ad7152e2e42cc1e0908eae2f15942b39090ae2b3b7c2b28ee0a6870dc49a1571382d20dd40cc48118bde0f7421b44dd83f6148c40884dcaddb1ce430996eca47b09b491e571185ae0b6c4ed548585524cca9d6c1c3290a06fa90fc3c1045147b628d93ac902714fc29b85b88fe710ec30f46b98c7e0bda26fd38d23da49920e7c3f30d7205d49b184df1026073c3f9841e8cff0de414e467d8f721adc0b4938d06ea511ca1f92411c5619f433f921ea8d7189c081946a86b30d6417b52f386f24bca54ecbaf15395a4639687c90f96218442596910d3d1de60a18778ae1f07ac12c8c9cad7b07841b44c9f8e5605ac64f568387e6137e292881109bd4d461b8934302d24d42aa2c25d04c21a7aa76c6c52a8949963939264a6474c8c9834fdb84d23f6a779d6271de541ce8398e84a66b489c2675317820a5af2170c10505c25af2839d1571be310448e24de98d2e39c228ec2cb0a3936ee2d585b10a99363e38783689b1753b40f84497aba6125c1814d818ac6155c8674d7b88223f1a6b9c33d1539357e29983e490930dbc4244d438a7a14d42da4d29842e5a0a688c689065933e61748328994f159c98b4c35a59e185a3a2c745046108a661a8d8b194e1574114829f1abe002c2208d2919f2170c6888dbb03d6350c187821d0f020bfc3ca80f91b1e0a140048de89abf08a49894c359a2207ac1278ca6845308a461a8391071a51a46b9840f1b1508a66c58391071a51a46b983a71a2207ac0518441194e002c694824f0aba08743c0878b01f2357c6c08031258e35ec31982289abf34440f58ca7049e0a6c6af80a300160e441c682251b0206e413a90728453041411496bc9b9f15d42d04dbb83d60aa467c4d858d5a4cd23f8c1ff040626ba38ec5e90fe1147619982271fb5020610880810e8114660738cda83bf077c28e843d1b9d07be28d851d2e01077e38e81ef1b0a4c0c0ef41ef83be146428e92811b76102c6f841df83de077c28e80f1087e373a6d0c5611b42588a38ec71d0e16185ab86c10308fe5c2e313845a9db75c2c770847b1db55c2e240847d21594e8e2ab826d0ba64e8c6274c119822087ab84d3bd01b65ab2b83c1fb25e95c1698392532d29071610480b903895c0e0fd9330ae0316041ef56f1830a5bc2b7fc4312dde4822b7ed6e9086d5bee24d8bf08f3f50ec01d81010f3d1f0e19b87c2adf3061c3658368adef378c23e8d8cadeb159433a56f38a6e0eeab78c18100515bbe0f1842f09f54e269c4839aa7734ee41cd56edacde1c82b75c43108661c5cb74c1e909895b9e0f184faa6db061c9b656e58d861b1c2a656e381a210dab70c04523f54c3e2af930ea533034494c56df8026009409f5567801e559ab6ec57f0d161532b6dc4b7090e1384985854508dd5b66021809501795b5e2e98cc0adab145c289808d0b8a0feab69c4a1190d5b4625b8db6ad9f006409f56cd885e55bab65c041190204fab64c101061e37a2987c47b076e4c3cb63c5130a2a189c22a43d38a2e14541e956c584d64e1ab61d30f2d7d5b062639310ad7f144c28a810308ad0a1e3a1946082db01441ea40898f2a0224143816d0e815af631982e2845b158c116523f806202f406f923ead771f9cb5cc78b0ba55ade1bb9348ad6b1b5c2ac85da8eef03fc07e81010eed5ace1c786890e41021e04f8086ad6310ec06792152d5b017cb5656af8b5a169c2a654f78d0e1ac28f0d1e10495403680683ed20213ec6a7b8fb0ad5b16341f154398a7a14d42dc53d982d24e349ec9438a8a31584a2853e582d24f949c656ab802e034c1249214ad53190431e8720ad4f1a2c390864109895a96069920aad474a842c0956f00be4852b50c58304915a7e31b86350e415a761dd856725f15a6e098813725dd5a6639e9238a637032498d55fd86ee57f2b4bc6850d061532b4ac2db2bf51d9e3b3812cad2716cc13f46ed8e721bb2b48c7010c1d323e1a0925080fb0b2c1bb8c9e80f701f4000807a902b157c40a8629191d5a262b391faabeb5a2457f82cf13ad57ceafa95f2ad1f1624390568da5f616d2ae7d6810b75287eae78a1eab7f56fc870568b87d6413ab44c2db05a2272ab43cc19058e) (ReplayFast.packedGroup 6 0xa76144829ca8cb0dd4a1f542b8bf60eb41d780db0871502e1d583b1219a43e423d9102a7bb07840ec81c2a6d30eb41d785ef08714bde2d986b082fb05f49ee52b3a2c20fb489e511987560eb488883eb2231488617b8302a41f1c4421c51df81b6477a904c2e71a2130d6299853f0b4e30d28dcc6890656162ca6d51ad8bae3f7a714c75d27b538867108e28a15f5c2490550ab9f1610447be50a99af6388a4fcc37313f142969ed921b058d427639084ed212f5aa423a4af9859e2be2849c2cf15f9423e21d8618a11b3ccc23e91b8a1170dcca1f435d87020dfc1ae93690a153706208840d1b81421e0fd92f68cd31ce43588669099542162e6835f0531420620891ac91cb240c16888e4a00f03242f492b29fc754244db4f77aae254ba76cc2d71db13dc658f837316a128ae16a8a2a8cff0a2433f4edf870a071a5e6cedf14a52bc65708bf32a122fe256acaf115aa0ddc5e64af186e22bc22fad3db2af23dc214bc2970bea4cf27b9c9c5059e2afa7b8c61f05853b7e16a89b09db3267c16d8a529daf51a41bc940a9dab18e423a4ed3a2ce562c7d285511f453a6ea5f915294535a1416b82d5145136a650c82d5166d359e9ed861e8feb1fd40e5480b89c2142a12dc54504b51f4616b82cb05aa27aa31dc63b06010b9631482e48f7b02ccab347a38be209e23cbc2a501260a7a302c5631acd17de9de875d263a489c1f3459f819e0b1a26cc4d90779146606885ef0876482226ec16b09b912ce33c81450bc6031c20f880b09650e2627095d284b70a348f74099a802138424396012e3212ec2a2809880a71244b8d404d809a104481083891fc6014c12d87d11ee1096e029825b0c0e15d42a88411009a422420790870f021e0c3ca87430e8e52142cf90070d2a187ca31841b210a0154a6983da8713014c2a8840f082201348439089211a40843038f7120421f441338759210a15cc3c187470b3e1a5483f869729524242110c02d0a31026676281f080a70134208840f210e42241c48fe30eb24214846908f00a602642c18ed3014640843028221002e027c1238ed724150886208804d211e014c76983891fc6103c84390890eb242148108605211a08a469682210bee3a6c3cb920d0f3b172c27384068f2f50e42dd843b08090886208804d211e014c76983891fc6103c84390890eb242148108605211a160c0518247049218f427082210a62513468884d08c0b00d41268f7120fe0144302475988465ab22fbc04d082240840298ed3006a01242fb824d1ee241fc302c15d025d17de2fb804d08220e247f18049081e421c8469089211e014c2c182151da60ebc1148d2d048a18f427084e7087e422c21283fd088e185439087590b725c5c7b8847f0c091d662d696968c7b021c98e84028bef013420883891fc6017c02d840f210e4234844908f00a602641d785f70442101c688943884431044026840f210e4234844908f00a60e247f185831da600d469684d509c2139cb32908b087e109422386152d6641fc2dc97171ee211fc313970b04421ef204cc215075e028c0f181e900ae026436184e10232011c0144389882201348478389210a01543cb863d200e103c843908d010e139c8448425083615ec1148d2d20423dc4127938f0f021d0c1ed84af241a13421c4c04d08224224207908708461e5a029c411009a423c02983888d8702642138402871301342088fe3211208a4696908d081e421c36184e71d364834208804d211a103c8438fe30d86139c1c4875921121e5c20d8423084e42142bd80551b520f6c3f3879d0f161e8c2dd824d271e3dc23d1c04d08223f8c846840f210e48548109485200e51a41b4837f0702143a3cbc411009a422420790870c3e10f421f90070bfe037c81082a9290a1e5c3d182dd049e3dc274dc613084a10f25acc53f0a6e16d2361c04d0822103c8438087200e18f6208804d20423dc4154928a80a71044026908f071242241148d2d211a103c84382150b061b0c84584e100a62d6429b96a90c7a18542da92210a091b0e208804d211e3a6c361475989d2068c28346c3809a10442079087211a34b411490890b060e2476a84d30d861a54208804d211208a4696908d081e421c2a797170b5a3dc435786a7087a41fc21282690e424e3c27387870a0a20cc3ac4ed587123b542d884d29dab028c2078411009a421c8448ed70b0608541c483af211a3b5476c92732dca141276cc2291a5a483a76bd42b05413b56208804d081e421c84682292112408483f8583042a0e241d786150c2651041c9908103763b542a6850f099259b48f64ed58822013420790870146173c1504e9b882201348478583042a0e2408d840f210e0ebc1148d2d0a5e14a431086272e2a42442a685c70b963dc435185b90b6a19d412685ff0d9e51cc9c746c38b6e185430986c30b96173cb598cef84924a7c02b920a8d87184c30a8583042a0ebcb4b854d2dda1c84361850487131044026849d211901361c4804d19de59f2026c04d07123b7ca488edc99df07242538567215d0e2602683890f563b6474d923d2d76037c1eb841b087d0e26026840f071233bc15890a518ba3b62677ced518ba425a1c4d09d18ba3b5a158c2b1084647e4006800f28ca0f8a026c40f009a0e240078f7323f212646774f758c4e5142677ccef21493dce02684991ee5)) (q (ReplayFast.packedGroup 6 0x53ca035c72903f6149440e884524ea206c40787ef0f720ebc1d89731117a4db445883752e264e34a3292650502103c46193a9267222b2025c11d0e5206741d583b10096229c09d84ad09fe22f435a806b116a147c40d87ef101e4dec9b188ad27a622c2035d42b118a14441d683af07621344298851f115e206c410867b23ea20bc2ee8439017e078c0ed80d1110a081403595e301d501ae05193fa80970474394819d07560eb41d783b10402012c470813b095a13fc292898b103e206c35a87b10fde534c4c18531128225b4039890900d625dca15816f26d210e44cb85dd04f246b20b7c0d100de2282035c0730286220c10083a12d064dec1f981d302de05cc20e841f07920f2c3808335063e01ac3a2404b8402047439492ff023a06741d683b12c2e012a109d3190259012e93182010e52149440f886104021ca428883a10f62012c1728231028619ec18e93e1280e058434d82130202154c1308575009e00bc91187610f1a03e4414852522f60acc40d85e7288d08c6394804b05ca2024100847907420eac1d888d110fe04ec25684ff0a4a24dc40e87ed0462040c017812d0ec21d8c3b287f70fae215c22c94311bfe54dc2b98de10ca237ec1fa841285cb18ac325869a8463080439485251036203c1d683af07620584663814103a224d49a384c507e624c438b893300de10e4068888e80971ec410083ab075a0ec402581610286234409d8f091e2e0fac498404b84021ca4288847907420eac1d8811b005e12b4292881b104e012c07f812d0ec203e4118838302ea05cc159887f0e82019c49842b38cf60c74172869a84630e841d783b126da13fc46a887d11a205c465c94068097203c0178479075e0ec4986838326da13fc46a863111a2511c34f831d0ef2501c159856f0202012c1308231025a1d943c9438387560eb41d8893727c225841f683ef2275047623c83ab075a0ec4463899b04021cbc1c18525103e1da43d88861023a1344298894312de0cec18e93e10d66164c0b0881507da44ea359c3830e5e080419d93e10b26058401785531a0104761d783b1023a05ac0b4898d26da256208ec8c70402266c39786b30a4a207c43087b1033a11e41d583ad07621b7408e84d1095e14c44a1896f06760c749f085950b2618a41f683ef0cba44ec6ee88528dbb08043978525103a49d473b836f19151ace4638383133608040ce83ab075a0ec4256811b2972207c3b481610676585c4a14383875a0ec40a2814307050676324819d118e266c100872f0a4a207c43083410b271cbc1d683b10d3637fc33d8382833b164c24d87290c920ebc1d886b309e6081c984881f103a209c43088450f9e0674470898b0da70ddc36e419d833a1b4c453419d86ee067436e83411179225e1d683b1121e14c448f46b38c921acc46d889706ee229a44bc6490d66236c39482010a4a207c4308377112d23661d683b111f214c4475489791c21b4e31883410d3518c61d683b10cf219ec46c45938b26192424d817d02361ca41c281c7258a028c36988bd110a1ad410292f50a4a2074410884523ea1b6431881c303b64a741b988ad26ea22c2369c7290402149441387cf104247d440e8845103e218408d8385038e028c962817d0da6070c44b81db1316228436e929d06e624a49ba89548da71ca41008525103a21140be817b0da65ce244bc201070a071c05192c527ba1ca41d683b10386076c1a095ad16ee1a6c1b98677098a252444b9375253a247a369c20102364b141d583af1fae18c60bd817d0c620dcc4a5463182c61ca4292881b101e4d1c369817b03c60eacb41840b22a2111c9b48373128d164e24d8593027618c234cd5ef103918c61d583af1e163c8c2058f3a8b27192423c83b109461a641b782fb1e6a3b7408288db0d6a164c31848dbae0e4bd410088a68d333bf4394864907560ebcba58f0b1e461a6445388db04021ad4292881d108a102c36c4699875a3c641d78f2307563c2c394864903f6149440f881d10c2211420586d90dfa1ad44c5869b0d320fa4ba6834311795d361d58f0b0c0a3aa2ba5c3af07624db41b9837711a94d4e3939352ae931cdc3958994ae8f24941688990ae8b409c815840b20695d0e93a8e04ac07580c46e574191ba38144a7573f875a0ebcb9ec43d088e5cee0688438ae731b6435b86b512955cde39a82d10c1d5cd62f185e512e650ac49257338bca3f7a7bac0371ee93cbe0548f2eae630fcc93346dd8d6a1cac36e47bb8f764a420f3c1e70e41538e195886887f3158ca71432b8d120caa1e7c10324310f3628a851308b90b363138561041a00ec42681030f021e2c3fb845908b60f341e7877f07f21d020a3c2cd028d5cbe2ff841b08894cc63949330ae5b588499e572b91f20f1c47a56bd85ce0cac194870f2d790a1e14387d2ae53157ca515727a85624a241dc57b10755c9638786eeae4714c44c14985846a09d21c1c9430a6226120e2c38302f60712b74d6e908715c8633986f2ae3f192418553fb870a4feab8dc1b906155c5e1028fdeae2b132c32a84c4ae1358849ac56f3a85610f2b76c0a32e255aee0c5850aad0b0eb41d88143028a599649d853112fd580644983ab075a11147f8558b8bae41aaaabd1bd22a254be205919691b3234429888d8889f0ebc1d8844ea97f02a4b89549b827612b2a42c2e70605) (q (ReplayFast.packedGroup 6 0x243447d872b0d6a5a0c480460d80961d843448777106218323bbc0bf075a0ebc06280c71092246a306c04b0ec21a241d683b10a62074c05f83af26da1ddc306873d26d21e4c3d780c911ea16cc6b586b08f5f012c39e892111ce225c2d993090d62206c337880f264e24723c9c925017e4da43d7460d8ec202fc1d683af0c1a1e4c44587af109355ac21c47938ec21e4c49287af819225ca3c9c04b0d120ec41d7936d08a2177438889872e8e264442495608eef24b445280c90f2625e2306c7610eee183449380c912ea1e4eab584508eef012c34480bf075a0ebc8f1888b25aa03241b78895241e5582306c1d307620ebc9b6877712424c2440d880f268e4c24410884b2b460fcc2eb8393123618342ee84508eef0b443b5c5e523591d861d7890f018a032444789330a32114449f85dd2c425d2449d82d12652175c4a1474d8d120cba36ec74b0eda064a36cd2ed11de0b9ca7146b38d820e0496046518cf60cdc34d462b875a0ec44a48531125d179eb10861a8bb33a5c961914d081e399a26dc1fd159912d635b820713f106761a081ff2d2905c672f81711cf9012e02584d282e73ccc23d8f0682e311ec742414788f646da025c171096a2284462804b089e262c0ce85e713261cdc26d8977018e507c0a3892923b205cc47044db82e2264c39b88c5096a22840fe942b125214940a3c171096a22844c98737009606742f386c106de220c1d08147132e19cc960419d82e2264c25a81710bb2067426d45d982e212d445080c71326136e0b888c50096113c4c583ad07621cdc7fc92630a6210744c189c711c112d60b88993096a3fe42ec8868896b05c425a89971326136c49493210bcd12d60b8899309b624a44628201009612d416b89090bb24cdcb8485e782e2012c20e92ba8bb305c44c984db1252012c93182350b2b58842cf44db82e2012c227898b075a1cdc28f881b0fde12d4168899712ae4dec4bb44b580961cdc28f88270f9e05c44628201073a49441b792630ce6107418182e7257505ce0b581728793028cae041c58e76588430b4171838a534c025844f0d9e11e41d683af0762134429884b50bb20f24a5c881b0fde203c0b880df0a32136c31594b9103e21843d8872f07560eb41d8833b0cf64f8418e869b0b2a0fb41f786290cba44ec42982b38fee51520b8d4b9103e21843d8882704021cec1d683b10a621cbc28886cf08f218c40a1833b2826164c107804f005e10fc18e93e10676146c1d093690bde179c05f81ed0e4219dc3bc869b0eee18a42a9865d10a603e43a08171056518c6498806f111d18ae49b893326f64d8c44b9321125d0f26025844f038a0eb41d884d10a6212d43158885079222bc4598651115618c42c8926319e119462ce833919e118c6025844f038a0eb41d884d10a6212d42ec862b003a150421f942b049609f2315c8bd0e5e0ebc28c88b50a3e206c3f7880f26f64d8c45693211161176602584b5075a13441d783b12dd61cec29881c50e5e534c22785d90b2218aca5c881f103621843f793e1126e24cc9bd9239112d18ae39788af0a3e207c43095068bb3186425a44db91661764a5c44b5875a0ec42688531038a534c025844f075e4a1425a96eb09b6037c397851f07560eb47f885d990361fbc40f88610e5e22cc498895b02860cec33d941327c2164caa2802f0e9a54549b744db8e5e14441d583ad0bb258047f8881b040a22cc4b589611262256c3f781430cf6178c063874b09b620ba2f3c3ad075e0ec438787112dd11766a5c85211109164e1008cbe896b012cb10973e838b534c02583ad076225fc298893b117e12d40e283ad00960eacb108963250a1144a7c41c583fe0ebc28c89730676050c22789870a26164c3d79407044a4b8c49280c90e9605ac0ba88dd129e140c0e245938f8a164c4a785d9083a23722ecc3712b59164e36086732ca912d645f889b00de258a229c5ef0c2d11461d683af2e75113e27e844e883b140c1d583b10ce6526a1fac209017258ea1e5c5e50bc622b4a1588b48793152429c85470a820eb41d886790cf622e429888ae87071c5c21c42e586f20b9c18042138bd25572035c33f2a11012e025806b11ba084c4c3817d89fe05f2109c06b0096237409d8995132622fc10983852e3d084e1a086b50a260b94392869b10ba217c41788450db217642ea81ff05ca1a6c42e87af10ca203446e9685110211e41d583ad075e0ec43b5802f042625fc298893b12c60c7403780730202226c6ec80b91c41084e1d0941b096a114c228857704250b961d683b10cf219ecb32419d914225dc062972680d7012c035899482df0d040e5406b80960ddc39581f9031622fc4c9834107361f343e287c70ee61ee4422806b129e5d0408ed315271901ae1d583af07624db41bc850b130e3f5c9f3404b87560ebc1d8819d023a012c0c5806b05ca4db428584ad023605bca5e898a85cb01ac08e804b0e5207ec292881d108a49d440d87b9031611e41bb95092a52255435b971325224b8446d9241015702aca36423186ea4b7a0b9c1fb0a4a209c28883ad0762484c3bc81452e4625020b7c72903f6149440e92752bf901ae08e804b033a231439481fb0a4a207493a818b07560ebc1d8806b110a52fc05488b126da22f4285816b2aaa12b2035c1fb075a01ac45a942b12ae22b445988c30bca) (ReplayFast.packedGroup 6 0xfac9b34149809600742d986a70d5a008c1d583ad076211e4b138149098a264446181412c8505261d883af031e009c2a482f726da0b7c49f80231302112c3408149117505f60118cea803b063c01183ab075a0ebc0be82b70842084c00e854104924b8c28e8227056a0eb44ab802300960eac1f583ed219e1ab420e95be8a3b008c1d583ad1fd20fac7f34421803a150412492e311e624c428e8918844f01cc4568227115d1076011804b11565cac48088eb098e23dc23f8872831f10840c782b7920a230c039896a831f10840c7817d856e10740be88aa883b0b54442807311250ade01183ab075a581444988f300da22ca0c7c421075a255c02583b10a62008c34a83ab075e063c3a692ed0be24ce426584790c1a0ad4b02841d23620a6c15b866f061656fc24e86270abe196c42c878b18d2505a306c0cf0046258c701958126b2235c4a28371266d107601183ab075e39341d683ab00465814025874d25da033c2f8822512ae1cf434483b10a620e3c15b841d0e420fac66c441d8e2607c4077861a831f0eb44ab804b076214c4011814103d251340c792e326720c8c20e8f890d5a0a6c181441d80460eac1d683af11e65cac109d0c521aa102c86f418f831e22ac47c88f511e6239c48081ff0e6e084a0c7c0232b022f2420e88b312b6257c4b1891911ae1cdc7fc8cbf0192063c90e441d80460eac1d6960500e610722a3c023075a435a210c4210a8e18ac30689748c57264402586890046034422895810e22237c7fc837106de55844a9460d8842230c4b583ad076214c44c089910e6e07fc1098985124d151e210889f0842230c037896a8843012c1d683b10a621a246b587ae87e7008c1d683c787d60fbc86e42b780460eac1d690c51efa0994b9542b580460eac1d683b121b20fac8654023856e0ad402583ab075a0f1c01185b320ad0f2e313803f07e5008e21085910046230c1e58735056e183c42788230a3e22fa1e3c2b7056a14e41d58541075a0f1c2db9056878f008c4558333115e0ad41d683b10a62151c2a085390a9222e415b83ab075e4164038888512ae22d41e3905108164102227c6890c61108615b82b507560eb482b42b7856e113c01182d511550ade15b8420889f0adc02580232d26221416d88c28843008c442441d91560b2c45642b7856e008c13788aa872b012c39e85b325f10ade011804b056e5a4c46142b7872e0e5402583930046152401382d1115a033cac088a704fe09d4356823527a622c417b8169060e046c96b88be856b008c459415faad64d62011c2b50a92009c20e802305ee1e841008523103a49d419a862b125e0c0c183836f070a046c46881691ced008e20e85ff02be0ad402585390a820eb41d8830d0a621a24265866f03fe0cf401189010b6e236447988ef0c621ac4291890d0e12206c1b986b708a21ee43f792bd25465864308932c8047057c20e82b503fe0adc1d683b10a62132c011854704ea08d414c842107260b4448c8917089e0e14467816926264df2227c04b0cde0c2c24e911888431ddc95e42b792c610842c897350bfe09d41128235124a5d1cb9b884710a249ec3e782b7268202fcac09602884317fc1d583ad2a0a5d1c82b441d80960eb41d8860d0a621a24265866f083a0cf44c887af1201107610083ad07621834298830d02be0ad419e8737083a241446c88f311de255c0a2972b2546084c28f88e7103e206c06785f110121ee43f7945b2b021bf438088cb08420dc4308441d8402012c1d683b10a62132c33786890f5e26040a2876f00961a2433787af12a61cdc227841d1312237c965838706091dbe1d683b10a6226044a9896b0e6e008c2a383af13320dcc13a82350532249c10989752b3e0344ac088df054203bc3b747af8e7a4bda306c04b066a1834b49893e8f430cd449d47938e7a4be23bbc36f053d18ae02583ad07621924a33866f099612bc298862b1276250c1b995528d6b53dc26546318e7257aa306c335067a23aa169c2531fb5057e0af833d02fb222403788f282bf057c19a89850c61057e0af888b00de24620afc17d05a6478c03782d3113e057c2f283ab075a415c2c89737109e208c291889a868f0fbc80a42d3ad26012a0bec275044a05640af83ad07620d1c29882b5128a224c4af80c50a2a0b4c4b5817d03aa1e84af0804b056e1774a20417d82ea05a44b088d702fa132a169c0c505a6179415b87a110464c1c4b143f388f651421a3c3350c610ad619a86b50c620cd435a893b066a1ad41d883af26da24dc3bb8933067a0d1c30682b5264224fc2f181ff0a46206c3f783f3083d0ad6475804b003a1504125890f056a24fc2d98276856b1ddc49981ff12760b44291881b24f61fbc98d82b526de4ea441d91ff10591dde1d7942b0a321144487893f0bba588449d82d112861d862eb8d088d6b0cf430686b500961b66173837906061ab413f46b580960b9c90481e102821a2441883b1075e4db41a386d911f6243439589010f82232c1bd88748c1b0cf40ff833500961834a1586b5018e24cc47a823505ce0caa35ac6b5066a24ec35a833503fe0cf4306888f264224fca1589330e6a0ec41d7936d126e074c292881b101e1d841f9934720ba250c1c9837d22391d8699096f28d6b0cd40ff833d0c1a50ac0e983b1075e4db4025868905ce20c419582352546)))) (q (q (ReplayFast.packedGroup 6 0x19b4331854c919f1cec447861a919b0574a3548cb820611f422c48c789124c42462c20501d5230e2eb963c91830e1cb1c405d80ba48023afc0a90ebd22fe0c386cb06f2553a45ec4070b961bc245dc0d900511e461c3972086fb0df414887910a9922e605d80b3109d00060008007025517a601f82691a620fe220ec10308b50eb62a185830b02018401442b98b5a0adc0e6c8a30311032602080a302360244084819f278e18540eb83ad0b66058c2c89543005209d4112823b046e54fc0e6836f053e0a0406482b914762baca458ac8857328cc39b9309103e206c430927b0572107451f81430b250ae655a82b9158903265e4837701921cdc539436d8d7e1bba064c36f01920db45c88bad0d82558a1b6c73106da21dc42e8a61151649ec15c40c997562e145f48a99066a032428b88ba839b2f242f4819324ea20743e393091172145c0e68bab170a2a6419a80c91177050c72a41cd839a570cad645e994663fe457581cd15910ae62f482b891732e74a758be8839b1cc41b683370cf6073245ac8b10c2d22ce39385d727cd22c638b87090d61071e1c581c6915f160c10a85650d521a8cb4f85cd0a9922b62c2968e80ab15ec02a82a907b6481c3ff4015802a3b5a455c0151869229e00a93de84b7005412d48a5802a36ea451c0152dc9228600a96dc913f0054b7840b5802a02d20bcc01502f1227600a93c491370054b364899802a59ba44bc0152d2d225600a969a912700549b84891802a5aba3c7c0150f1d08f600a823c911f0054af4488d802a47da445c0151f91222600a929a910f00549d24885802a509a441c0152731220600a940c90ff0054927487d802a4a4a43ac01526d521a600a92ce90cb00548f746f5802a1bd242fc0152511215e00a927290a300548f8484f802a47ca014c0150051153600a854c9093187c31e96132d49211e15e82a0907718a4a28482d8432085419548118b325a42406c1eb1986097c651461d8e2218720f3c1e503cd201e29d85430b711fc60fd940e8fa307ec99847c18e56422a3d7c5e52e6d0cc619888e48f430e049cd477786ee327a3b7c6bf14251c4e1039704845b00fc116454b8aca598a179c54b05e51be6a4f970e8dc30364408435982260d6234dc5572d891a1624f94948d03081c3f8462d84065a52315c14b19f1183e1be96468c1b0054153831125dd163e1a09592832f0dd40cb45498e521b822a3d6112dc515060fa86f88a730d04a6142f38d1a0bca1b6c7312a0d09761698f4504ba3d6a1a9c59100950d36a5c833b07e6207a1a5c53b0a8616da198c2cb06210c5e93b8522862b0cd47fc43118a82085410b93f7062215042a3854908850c4618b85410696086410a82170d42510c92282c10e2e1774388889d017e078c198836d0e66081c448888d0a2214e418a838711460c441c2888686231adc103851102d24fa440d8ff90f721d2c1888352862b086410a82172106402c18a8fec86970c5c1028541069a0b6c95e8541062e0d2c1a682db0432085c811834920090d3610b85490eee510c38b8331127a3fe419a88c08697150418b834b0432085410b9443248a0b04388956512a10d2e10282db0a724af218bc5410a8e25c42a4898f0bc6145c10c8215042e1a84a2182c111321c5c38880bf03c60cc41b68939129a086410a821705b61cd41019023200a3f7418ac34b069a0c5418b92948a93085410b92448a8f036c2fd8d288a8358e44918541070e24aa2a0c541119a0de448995870146147670287750a3900862a080212b0d15061c296388a730dbcb1c451d83f6209c92c44518432085c1be92d2889707d492392908843359c9fb441d8e5e508a1f9c67b02861da43d8886102c20c7434d811b28290ec62fd9578875f12dc60c43ad81a251ba1d5d5371ba650c21d0c6a50d561c821cac1b905b302549af42cd8d0a163a15bc0150d8a1b24b5742b58fa257d2113c4fb09ea1afc287421382a61a4ca68417d9c76410c2089060829336a416d82d713a5012e39a8c7c804f3b645e6402387d60fb48894015804e005401185ff2e8e50ac025802712c5008e0138963002a1cd4013802307560eb4b9a88bf03fe57ec3e5884b0c1e0fb41f790c4804f009c00a85ff02fa084c16d942b112611140a44027802a009c16b817c804f008c0be8ff9044e0ad4a158026856b0054168891b08a20344b10892d06ee56044674227802a05f416885ff0836009c48c804b887a0522013c0231ff20dbc00a85ff0a720eac2a083ad004e16dca7c88f2804f012c2a4802704fe09d49e986ad046a48820c7c55f076d052601183ab0a8e0fac864401d87da431200ac01d031e00540a4896b04ee0e548f44213a3c605f20a4c01507e6008c1d683ab009600748628015219e15cc12686951efa360431640158096007401183ab0b661ab44b5801521a605241098ee30756008c1d890cb075e431c1d690c507420b347be4213809600742d9814912fa005401183ab093a43320a4c3ab0096007401183b10d5a16ccb1388c3044e264200ac04b0d5a008c01383ab002a0ec40a4821308f23bcca2e940a844f063c49f802310e5084e025801d0b66063c49f897d098e26044c888c30d0208041099367100e0b62109c04b003a16cc1f5896a8293012c00e85b312d6063c49f802305be05244be84c713021a049c287b3101a) (q (ReplayFast.packedGroup 6 0x17ac4684dd38ad247e26ddd2d5169536c6337949498cb0914632824293133d6c81a902920663e242ae89889b5b2e6c6614a4191aa29024c4c0311311366e7b083eb1ebd29ae6cd8a87066e29aa321c6430605179e39d85e69b5300f474c4d9f8aba58ba6c9cbcd0659362e4db806f1551360614d82c298fb246c63e4d7f9a9609d26b5cb1b0d6e2d2a34fc72d0d3d359e2af85632c123f626aec09508713546981800a9a97160c48c4d49866e2d526a3c15d2cd534fe15e82749a630fac78e4d2d8d262232694c6c50d922292647c38d0e4223ae4758c8e914317444504d25826a00a267fc70f19fd342686883eb21bd3416246947909160c1a2c5c58b0d621a241254477921a11da05ac0af016933fe2e88bcc99f31cec30b4cf7923a4a9a67ac84f09a122d639e88b499e707740f680f08c3b1c1430e405d80ba0f92678c9470485337e66c891f03111f0e47c89188dd324d4438467b8cf61f0a372c6e50dd1336607780ed03e1333e5e687209997015c1244c9f993e0fbcaf64cc78a1e142c243936c99873fe45934cbf8eba429265ec739122d32b6656899e997317c4153831107221cf444b872099630cdca844cad866a2732650ca571696328448b947f19570cd45894ca194ae2d44a948b4a993f39741f68e64993324ec24091ca93e3269419a89f0991f1b142a6468fa3da1a3c2a646b58d6a134a50bc2ff2bb927064e08a172a12286a645c655095a12e42684c7d923a12b263dce7107d6399a63ac90d254d1ba6374872098df569c7934c679c16385c2058e0e98bf2a3c19a8ba098b74334240910298af22b41f14c35986a3c341f58f1a986b0fbc1f68f0298433c641f58f0a97d33bb4881847f21f12f36348868d0a992ebe2e58720924f131c4934bab91a20c1a5ced1ed25712e4626084d096ef190c3664b73a7b610fa5aed22709a12b7644d86f0959f42dc1f590b8959b39241f58e4a81bb025c06e4ac59c6a1342532cb5d066a299254ec70d0e3e185a54cc22907de35a24c1d449231d0d1e80683eb068d008e011898322152a2e30f925e942726644fcc70f0c6106feb1c81e303b622540df49d3ac721cec3c78616938f142c28788a32a4d089e1138506933708940f581f110a224624ccc66b132f1ce43774995849205e442881f09327131c60c499183c6070e0ed81c2931b1c3c38286b0931706cc0d381f093130fb4a774987923618fc1844985841607c24c1c3ef223525fe1c882bd0b0625fa17ac2f50a99260688a83eb221925fe2da897d912e217a4bcca5d06822dca4bbc10b005125d68de860720cd25ce4f98337141d25c66d6943a92df213c262496d913e13da4b5d62110bd258e45184f292c31c1c38b861a82ab131c087815492bf2ebcacb8a9c9243131c26287070e1e1c5c38d861b1241256e2b0938692b34854b1282c68573278416589d08037006400d80170b4e0ae2277c4ef03cd255645184f892a716e4a1c890f071a0a6215bc38d056e1c820c1c18302fe00a24a8c5ef2abd253e21d9216929b52e49298c8e81970354065844492971604a60494987fa1b1cb738438852b0a540c193908987130c27184e50e420174b2f494780b6015c0f8494583c649fc8f585f3086d250e1f7826d0c09250631388ca927f014413983ed02ba00bc03c47d58abe4bf20c7c18f0faa1d1c94b852d24f124f6a6a90af277924eeaff8f3c9273026c0f849378d6e0dd4b834935880a100c2e584f6926703bc43f4931857a562231ac675125e18d431b86130c2a1c82497d67f0ce9077e2ae821c80bb077c02e48af83be22ba456c1df11590e860ef83a0925b077c7bb492b83be4272494c1df212d249e0ef8d8a924b077c90646b983be1ae204cc1df0131248e0ef96a69243077cb46491f83be55c248ec1df2d51246e0ef969e9233077c8f0491783be5aca489c1df2385243e0ef92fa89af077c26b463f83be18fa43fc1df10fd24360ef94009213077c9d342bf83be0afa435c1df10d523e60ef92ae8deb077c37a485f83be217a351c1df0d4523ae0ef924a91bb077c901472183be1c820f8c1df03e123660fc837127724b8238cc1df2d5250d2385c1df00ba0f8a0c6c0ff031a04b228dd6bb1bb107be29f85370b6d077e46e88f903be1c2c28d8719006209a4682890919ea11e424c848709a21a5435881ef11d61584a2788d90c4e0fac6cf490999ea341447c88dd04d2077c23c849d093218146378d9302ba23e446e826908f218140ef8561285e094c0038cf300a2517c67f8cdf03de129c63a48fb95260dcc53c48dd91f2077c692890902ba33dc34a8cab11f633fc0f786ad1962333c1f588dd2c19242662d811b18f6308465681de91f7077c655855507de58cc65e8c5f18ae333c47d8ca0920b1e0c3a38c22920305ac96c48f983be146c265849b11f1094e01882531a9123ee2af8d3e91f335740ef870b0a361c64243849d09a2354463384990d2a1ac43138d4703de58341f58d4a91ef157c95a48f589321362479c031009e094c03c48ef837a142a475cd9307d636c2473c03104d2368219cc33b0672338a472c5830b6d238601b945091bf158466548dd8c4e18a465e8c571941236e5678adc918b20848fa88c48b2705142c948d98c4e18a46bf8c571a59235e1de83bb001a48c2406c1ff1931095612a880c91ab0ddc1b98a3491a3) (ReplayFast.packedGroup 6 0x94442d8015118241d400a4347870e2662128c2510dd250e440380150bce1c6494f80b7016202e42c88bc9068e03b41d68d850d663d1c60b829f06de1c7238cc0b90e760e4499c93b726424b8c14d80ef2d42160ca6592d1003215941b68cde8dd3094400a85a70b5a1ba41c886a10be226244be46e984a24a7c00a8f470d5a1ba444c96548dd3418447e45e7ab8200522bfc38105310d1e2f3801484a3071400ac6e9002a4b8c1a396a10032160c99c829b2642094440985b905ee1594181401584a2216c12886e901720d1c3f98719002a10ec981943924d627dc4698cc708c74334880840b21cd005638c87f3068e09443749439017242f446993972c7202dc26893c706d60054935905d21e100569e393970a321b8400a42f5ac720bd41b543ad8afe160426984d1109e131423183ac8fe71ba438c836f068e094405c859117921c767fc8b0d29d62d2238cc347253e3d1a169c11303e1094637480b9068e1cf42d385ad04a20e442f892e31312186cb5094cb210632e2128c6e9068e4c0c39e80b7016202e4051894f0e3a319430980ef01da094438c85a70e7a1a9c2d69639191e234c35682d3167a2f249528925194207ac11484411a4e1ca41f5830f15ea401c5844719868e09443748c6501da03bc309871d0e7a253c05b80b10172037c1b786ad0d4e4c0c2d685a701461fcc169c71519e20b4c40c8715167a2f2439e90b9114633d438c84cb25d612b440e811b24ea066c44e47f3967a4c0c39e80a3124a32841b48d51023653643f942d391d20cd445442518dd231941a386130e3a1cf44a7929f260616b42d380b904a21a9c35682d3124935de19e88d5223133d6263884f20a21312169c81905a633d410c83072dbe1274a0b4cf5a172505a678c5a70e7a5c04950870b0d0e006c0f34c65a78e1ba4058873d129e186cabc939701720d1c9818b0ba0ba555a44eca2f0fe70cd4552471d8e7a253c1a3929f0dd216b42d380b91e8e1c74b1c829f0c3e1fcc30986a7191e42e446990be8fe71cf4b1c80b10c364f1c43494ed2b111c7639e894f0dd202e41b78ff90e391ba61a380f319e6185437487f30ace47e415282a125a216e400792e3210a243a3f9c6e910b61fca374c34701e6561c30a843b2cae33cc8d885a70b5a1a9c49288190dd20d1cb2b8cf3124a16b458583470b5a03cc21d85a72cae33cc49288190c2a561c353889d217221c2374d33925c60a2c1fa89892d4242e4448800d123a47e43744b0ba3f20a94150800f21092626146933884af2c2c526425183d6094412b8c9c8feb0cf41998a6c8fe70a84b2c87f31c990d1e4c48619211e31943fa8347016e02c405c885b053e187c14f9639071a1344663884f268a33646788361286e0c0a678c50b219a3e1c87f84d308f2250a632c7f52c7237724c4c7f505492326554837716591fd61bc83479192216c7f58619211e02e406f8ed911a60d1c14d8f1b2d621fd21a3c8c91fd602e476c861901de234c6d69433153a423c05b80b1014617fc06f933919ea1d746328cf113123b4c4c18fb1068e058c0ef85c30f0a20fc2ed8ff9214933d676c8dad0fea26246bb93050a7633d4a9247f59ff21fd26bbc9831f620d1c0ef87850f4a0b741548d771fcd3fae464885b2b0e22747f5422f809e15d41174feba36259e484782a10c3e41747299101081e439a476cfeb2c89234e88590de91931cf430b92f92ca2446c05c80a31bba234c83d8f4f11da4dfc464511bab0e377288cc33d148329045404cab9956295a860cb3d2181442e1bb83711641437eb308ab2a14b42940e581f927751fd61e28cd71e9e2d2c5978afd155a1fd49b750dd82fe21d286ac2ed06c901f65ef8b6f164e2b64395807ca18f4174663939e8e3b4304263871d164d43065a58a51166a537455650b9938e13ac0f350af8e564e22852cabd05962ab284bd62d212d42765fa83731775425e5418b97101a2f72648c72b19224a3a845c6f306da141a841c01b19b141ee10a8f4f11f935460f582290eb6158c88f4bb9ab12005cab643698146354454e42f585220bd41b444eb89d6142a46dc8db06ee0dc45dc5075870e19ac0e288992581326604d82989277472c64c92dd12754186b1c836f28fe22a282ed3c90a15018642784b700c14146486892894830dc4520489dab020e1444e46998e521a642925043a2a20fbc8dd504191361c8280ad6ad0b0238d41ef500d85be4a42805d35b2541401617588688d1f1a3c3904ff58e7a22aa3f8c3750fe13d1e1698f5b04b23d1a7f6c5f12ca10b4e13282d29fd354843664fdb9d2e21c2567cacf0dae56fa7ebc4e30a093f260fc839e9f13226435692c09eef04c409b80289ed744a472c84112219228638788a09ec3134434995249e8b51cc9154f2789ce141278ec225048a23e60f588f8950f0cf419f8a869e3742e47bd923d21813c6617b83009e2f139c3664a4f949e41d259eca51066a2c32585c33516151c765868afd167a1c745974edd96922c6c55687312ab13b667b58f88949f0fb482a468b8d16323a27cc4f909f6121c9534777945e295c3bb8a4e9daf00c483d4e978426134273bc5330a7e19d2466c02f1199073664781cc9cab025427484029c773fbc2058ff49c2f17343904e0f84d23f1a701d2d5164d37ee4168ddc9bc333ac5934ddd8e7a22aca1986170d62))) (q (ReplayFast.packedGroup 6 0x4d3285fcf6504d240b212ec25d04de3d1a4f2c9e5205942a6487854ca14b2f3419745899c6a0f7c9168589065d425e4cf834113b1423e9ce854c99df160c6774fe99fd2409a0c4c0170312251a841d4db253d31ae20d8c6a8cbf17242e686a28593078c164465991ba54fa1f3c65f0a5219621acc35907cd41ee0ff95faa0eb0144b944d25827a34922b4c947269912962b484a49c2f07c44868e1688ef142c23b84aca0d757ec1cf8731180d41862eb946497830dcc58a4ad195a20ddc1b88bc0a0bb0de4a8750518ac2475a0d4c1b5035207c280ad2a51bc1227e44f84faa00f06c40d281f099ff1c5c67f479b807a1e6a7f5d64905ae0b2c53142d38052043e08782d29fd318147ad4f058ce60c2a637c71b0e1a1ac2633cc6718de103c2088f048803171c2004fe7a6161514b8c4f6186ee4b5271fc5c7080d38e68249077082238fa0bece3902f93c6e8548f9c975f1ce435845c78b8e2eba238c4e108e1289610493f8886741147b2906d2c9a3b22218c43308624fd40ed81e914493c661688af69da74f6c21e4e558dfe4e2a667c38f199d390672082a094eb0cf41998a749c834fd45454af595ea5322584c5f5161138e671c93af1c8138e62058e389c5338a49fa498993120b5cb334e39881e38e270bc4e508e937ee1b08dada9120bda4a4c28d1291364e1c38a129ae71a244404d5183e20aec3a64d05a44e0e242984c659a0a31945294d05867e35ca2dbc53d0a6a16da5bdcb7b2c6d1026204946899eb10e4584c0872df251a2204d6f908112bd61688af5066a290a232c46512c517e645885f911a1292e5258335161133c6523837314ad1fd61688b0284af1fd412b4cb999d658b2572cb3b06ee2aaa50bd5f7142d0cc6350833095a32b441b98ae499432abc5a78b470fe22c72632c34116992d761918306950f2a1cb254b0ba7de221a4c4d66705962afa4a4c2410a99083e080820e856f1cf415b493381da24ca466c47f119904be132812e831b00d40c646518e621942453d443114d096e29a825a902b120440a48838d42220a432c6a110c90a562f9894881a7034c14a46a18d42008247cc4e1091e14d4203801f0a6e11d23a2c22511f1083e107874481130844044412f806204ba4abc37527c9253e1ba93d891035534440478fac721e3a489c48b290d230675f90271eb6593481b4359886a4ef217ac17f05e90ae609d935e839b0b5415c401b860e0d641854015839a0054344801b118202dc058864c918351340e680150036344244ec6130c2a079a326c32d2a9a214228cc64d0a311c666c982150651104e20993650a49073600a8b5d003700541c78219039a1a2438c889d017202dc05880ed01de21440f8811310ea37ec39e861300361c8244ec719039a0054344838f113a37ea455c2a10e3a0a6244ec73d043222ac30985ad0e4218fc2a6877d8b9a0a8238cc1cd0e7a086400a86190c3616b4802443b8efa176a0e6c719039a255c00a908f0876258444e93bd263a0a2c02f821911821c6421d80f291d338f4822841120d5230605b8880913b16041978e35029e0f9238cc219002a0e3c44e80b9016e02c4428871905d20b9c46080ef19be4054a9048c18432227438c80b9039a4e5c9e388cf260650e49358b0a915309947c14719802a22740588219016e214405c838f0c3250cc66c832f02265ab41738718913b073400a838f01e6227430990150c2a50e440982e7158a0c9439095c11fd1227600a9433289a0cbcb5682a10c3e3d847ed48938802100c29e8807802e091a38ec2a106ae0a9238cd52103111b8630f82a08d272ce41a08a4c8c9b0cf4b29451996920d0452842f3aa9a224a0e6c1cd002a550c05b80b105e614642d788690b521534428838f111a09d4383870f064a258411d894f01de03b466c887511ba227c18092810536174228cc0b70162550c428838f0c3209f4a198cd904760cb40898874839b561c064944d01e600541c784d10d2609fcb2b85af0c2a0a8470b823c819316cc6ee4015802a073428c80b1016e550ca9e827f119e0e1c2d485af01de03b413a829f0a9a220c148824b133600640648f188bcf4c0c13f4519ab82073638e80b7016202e405180150e3216bc2d485e709a61344aa1884f039a2e5413a822503d6146421d86150c2603b466c8a332d5a248c0b180c90a9a220cb0f824b06de006444e829e8a3302c405b884f278e193414d85192d5a2484246848b0615146605880b7109e146437092b910ea04d4a1e464da72e4ce4af88cd71a0a24820e6c5e7002a1c64268871d016202dcaa1884f260602e42d785a904ea1934403843b0c2a184c0768cd92d5a248c064854d1106092c00c81cd0536227614886b9060107362d485af2a86184c13a96ad26061934268884f0c2a248c2a6829f039a0dbc13a96ad1ff2227484b41cd914207342e8489d9caa206686683eb21b5201e00a82750bce134438e80b1016e550c4278961100e5ab4a6890f0900f4f1c00a82750bce1c64268871d016202dcaa1884f09a616bc068851912ae1b8466b88830c7a496c24e943c8fe745941f5918c8e3b179c00a871909a203cc30a843b289a33cc8d896572a8616bc2d4827505425ab430f89230a9a2624125800d122647e44e388708e3309fc00a46e9866e29d22f3d69300290eb619a8b9e84a32e5c19a8a82802b) (q (ReplayFast.packedGroup 6 0xc441688966a0b75a2c82d4d59806201d250ac43719ad251626893ff1ab122ee50a95d4886f4c7421b43e1ad0e035c06d83e090cb22ec269443790ca5ab429994d6886351a421841c381da4ff20d1c437128a070a09bc137109e068a8c7c0e71ccd44a65599265154d3f7e37f8fde8c1b1834160511d857a221a462c8652779147e462851ea237419c0738e7ea2232f8c1688b74a12f2a3c16d89aaa027404c16a82d71419282698e808723bd25f65ea82db141108e610b8239057a25f2847cf5f04da412a840cb4b16a2253452b42d3844a07ac10b82bb046e0a2c169507b816602ec0145055844a07ac8f0501393a20b6c5944fe3ab4a30227e2c73511b13d1e25b847290cb4c74b5688652b920b02762cfc51eca09b48344e3b8c1a482a71acbe306ee2b6a706d3bd0486594402b84389177134424683dd0989035606a88ba86573b1419541af8bca4d520d1c1af034607c26f0c1fd246536062b0948d245528fe5508377147d35762ba8c109ab75a4483d4d59aa5a13d2661cf950c0a444264cd405169d2f365e695fa985b2b7c1bb8bf486cf30b4ae9836706ca1904a744c57801a5b3a5e6d32b0c152dce01c8e228d1f1c3c38b871b0d1d2cae2069080964b0cfc51f492d844a07ac0d981a7128e24b258cc1a90a1d24b60d981a712592c1e8c8914307da45a256ecb27162a2cb45028aa889f7228c27d4ac59192330a484c3fd1799226e48491eb11351c2e215870a94d3005c60e4999a0920fac82a4939a8f21b2cae9492b87d63832493c8570ddd1e3e39d878f0c35235639d877c8cf72cac5838b2d155219ec5924097812e24e244dc909211d224634b855311990f1e4c18c9f08224aca147c3df07c214f4147401d878e00723e8c8d5212d1df600a802115b91b3619a8ba28813226c91a4361897224aa02ec05d06c20d8e39e80152a62185a195c42703e10ade19e833314d1064e4ed8373139d01861b186cc80bb0d84030874d03d20e3c2d381d903c238d402e873d0d120cac2d6801500420bac44888690b8e446c30d406186c216cc00a806107221be4356819306de0adc9528b3d195a47bc96a42b78df20e446868f470399064e37c85b3002a064c9528cad0e2a0e341c8899900de478c6788d0e83271be438a8391002a34346ad8d41039a59546ac86d702a3276c0378a5680c30d840308613124a064c0a883850efa00540108613124a1a9c15b86ad16e60a8418385cd0416326414c8017012e10223bec73d002a008431f877d1121064e1b085ad002a00842d380610c2616cc49288a30d4e217c15b80a3032629d40a8836f070a360412e8b3d0fa22a8c4db82cf25a9064e1b08061014616b400a80210b4e184c2d9892511461a9c42f82b70d5a1cf40a8836f070a2f2412e83bf1986249c183811b158a064c0378a2e83272c640c94ac5a4ea20740379202924f005464086b882a30d8403086a7002a00843098925056e1ab432140d982a20362204c9272acd01861b085ad0e7a0054010861b242e5a64434806124be10242f5c37914591026151946905de1022030c01500420d842d985a712c24e5c39e861b242e1ab42d688692d3217ac5628c17119e35741c295e706de09746f08061167a2f2453a87290a4a207493a92a5014633449358c5729c2404c71d82a91546381457b4061a54a581c030800d243537865798cc300de463a6aec6ad158a59da323d10d223a102c8944061a54a581ca60921b2ade55d4ab98061098e191c12b95f71d952b1617783790605190e32191e886c309d41b08ac510b5023e0478d5c96133d94834894320890d36100834c930b27544db89db0fe2273a476c09f16110d8600a836104fa23b430c8985087e4f6c0e68de106de3d1e8f78af29bc310fc9ed829f09a648c4043946927fe47dca144d1583724d7a579cff913a92616b1f8de0877f27547f189da86c30d844c284d11c6a0dbc2c880151e8e09d41df89e5198610fc9ed8d14930b0d841b78591002a0a6c7a38275248a134c26884791c6a2bcc1df8985087e34568f7922c930b47bc81643bf8d022764a7589cc86c30a9413a836081b30364aec4361a442184c30a8015287210fc9ed9231084e0a7c04a840727fe134c68a9469161250a41df836109fe2e444c2523189a647dc231522dac0a108cba2522184ea25849cb801509a61344a1c90f121c6121c762925d24d613fc2f7921704165bf438684bf2dde07c2909c9b706ee276a62dcc5b1dd9483e5078341134d007600e90cea41b433472984112201481e24e850e8d17005401094690d164ae25ced4751739480e52b8a2f27d22942900c1f7135d47fe10281fb13391f4658c87d0a3ef127424d830aa3eb3934a3182a0a3e702ec05982f295f3247c05e41cd839a2be28f8d1e3068247628f7c06f23c52bce57c8fe88d27597434948d5867a0cfc4d9434395e60d0c46a51ed852257c22e8c5d1017947ae148854ca3d30c0c95b830a95f32be44e851e3859e290a8f0c1310de947661678b008ba3025414985d0a397017c17951c381ce39228c7c99f14860b3c8164cab801a0f92520d473043d235646a8a40831300640c44a7594ea32aa366c5cd0d99463609d830a8b135ab42c4517b98325af289dc605216d197e10b865f11a1447e00a843ea23710e421f51198b020172885d6a104b9439e21b90df81b2) (ReplayFast.packedGroup 6 0x4e1c84887ab1dc1001669a90a111da3de485a855d142a3f9412787950f1a1fdc3ff90990562518c2119091201200fc2e19333050a391c00280092502304426a828f0a5a12bc22e84b7215934d647690b5142a3f9476d8e470816424498190b31e961e043c68d349e9742d4205909121623de42ae8a151fca093c9c38c5d1dc123b685a88ed009a391a476ca151fca0aa48048f4b21420a6c4764f4ba16a102c7a590909caf15d411687830e8e1e043c68563049e0fbc69a93ab10f5285650a90b3204a395c30390b49caf42d47bc8a152166395c48290989caf3e2c72b8f8121413e2e7bc9025142a42cc133855721220fe43c187470816571c85090990eb2429a7c0c40f1c8e3d2ea5890b0942b2854723804d21693b6e20790b4942b0c0c8128f4b142a426402890b51ef209942ae959901be4c0c8488605081611e485090b1037a0e546408edb2e321514a414f4b9e96426450ac05f0b060f941819227053628527a5c3eb2606424272bc2b1214d24162ab826d0ba60fb44824d958aae09b41f68051256d31de1f68c22932330649138a148e17138404341b183621c2c80345038aca1ab424d86f12de90e2e1c5850313210e2e1c597211323069c6c984d28ddf1bbc67c41a7834e0e2ca3389272cf6134a493d6390e7216ac2d889268d3b1a74a5c40eb8d0203aa45cc02904760bda3c7c5e518ed0e7e340839e8347068c93541a7834e49cc3c748578e0e5c923c7c44d07165c6c37946f18dce1b8c48d90a8887f02ec8fd41c7871e3c7402e41a7802a069c21f838b0f1d069e1c582a51e96071c28193110bde0e2c051800b034e4b0435184d288a33e042058f8a834f3d2c0e385032622028c00581b3034e02cc2f7838b2c721b0435e879d08a207c421c88b92231114606d8d94838f17bc39d8e57071658e437986f1038e159442b84510b02264421c4f4b8e760e2cb1c926f1e960f04378877d113237fa937c38b29661bca7a5c1b9089937fe2b28de5a5a20172520c55d148132ae1dd83bd0a6632aa607cc7503e11d9e0838cd88b13162429846799e9649ba2c9c16b2649080603687290402149440f8809286221846f2867900de339c2c98dff181e01a42a98c2302061d9a65eccbd0d761af4452844ea587178c4614d5b8682356a95ed2bd0e66545a95ecb470e5a2d2253dc38f10b51eee19e8a3b153629ec3dd90188f5f0b44aef87ae9b830b443d7932b267530f600a95f8845737041158c3ca14715842b190d292df1a1c4b7421d8ac208743c388330cb6512c31390a2a3cf0c3c2934e37a06a38dc207902aa2db027c60e4af38ce61dba497c565125d2736205916c933f00544cf836313b1267e00a8695133e4af430b873b0fa22754a5c881f0f622bcc1df836f0326479c16f82e7063a273295ec0152a614aee00a951ca137160484d52b7806250b288fd11f087918d63568634a56b0b3c5ba494f962a2aa44e8894f16594ace52e82cf134d1cbe397834ca55f1d74706836109894a8e1bb8a10a53b07dc0548194a53733ac5a34e6d9d1a0fb4736529785a22d9294ac3eb22f14a4e3939418a5133a2c8ae840d2345421e2eb90869abf357c8fc44ed8b9613b492e526d8b0a49b2943c3ed1cd145065d08bf7101a2a3a89bcf6520d248f482940d381a600a272ece5d226e103c8a05285881e3892932c01528d25cec21e4cffa52229f263ac4bb18e9018631f80610e412426ad58bf29073242467f45a39072168a377c7090e221bba7a5c2591e9540e6ad49038915b22b41f2508fac563e726fdcdfb211d3c66469802315b9079e78c8b1c813b10e404e926503cd4a0e4648e02932f1b044cb527fa2d60fac8c94d7f9afe09fa93dd1bb22f248f47e152798dce1b8c0f34d679ace4a1a93bc21500be00a2939c6ad0b754996278840695b34b5456c5263810e0a8292dc3e11411494e5c1961f1311493e1f58f14a49700cc9414c71a5aa31c22cccb270b322f72595cb2b081e452a923d0ff07da436a920c5612b3148d62ab85530aa23f62638caad15fa31c45a3459d8b2e5a422ccc59d0b322f6a919c875289948c614d944ca0a3087cb059050a45b07c4087809a98e31794638520190ea03c28f6cb470bae2d2a85fc1f524013fd6148829e9bf709c4a7f4d4f846a4f6a665d31f19960b0a329d5f31176194c8ee42b3895e0aca66fd4bb1ec92f9e28885150a2e2f9a454d0bf0e8b09bc45446f58e8a092a17ac01f05ea0a62099c1330de928963de8d1481bb0aec06e463b8c760c2a4cdc5571a9d08be12c822e8137026c6fd46c98d9247b24cac0b91449150e2a18ff484b71a8412d4977843225da4c7c021002a263a4b3c021002a259a4bdc021002a25ea481c021002a240a33ec7290cf90fce10a899486770cec1f9497f81de337a1afc21512fd0d761af835c91431c5c450422f8c0e08ba45ec215133518d62b2863488a3025445e437d88a20df27a3c48d1e8d488609c8133005147fe10091fe8d1b14fc34694daa43721f49055203a7de08fc38b82f28deb08940f586f48d1f1c1c3474f759f8646fc73f8f75236544ee521834116013dee89d8f7a940f39b474693a31c4927263968608937b26f45038371139138363ae91df1c1928aeb888a2b169d447611b911ca3df08dc44351eb910e092a8f1c62708b938d61bb95831c694786145860ca323)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e15e8bb882ff05fc86a411383f642fa06ec05701b9026e089809a8cfb092429f82150a66486c12145bd99722b622a4c5110cf912d6928906a84730e4411c436186c233da05ac209016911961c88d5086d3071c1b4444d8a6e11921a6c217129105ee20785bc8193032400a844d222205ec1a6957f068255dcae695092b091136ae080c9016e0e1c2a484b5089a225a2a4d673096b19cc269834d869a19ac0648015069a2dc422fc387124d113605c844c869b032400a8707016202dc888957708be192425a817b23222dc41a685491ff2175ca6747078192005488884b508be1df4324957702f60a941bc93930e0e1adc5db477dab9a032222fc0c9002a4444abb84b50e5605ec22f838506f21c1c5db8adb02d2112c16f830702364b62383c2d10bae2ae43f88b6088bf032400a8b71096a05ec126919106060c2c08595cd054a02dc058953f069a11e42f3845e896b0324ae680c9002a38d4888445f9ef6117ca67434d8d1222320e6c22503d624644a38d7282f729741688a848193287c0e680c9143e05ec39d95d1249a1df41678a11069a12d44df434d869a05ec3be82cf0e0e0734ae88021070a56dc3cb80bb111a25cc7fc434d943e05ec39d877d059e284438295d1249a1cc41b7837706e626fc4ff9551069a27ca3beca1f02f61cec38295d1249a1cc44f08b750efa0dbc522837716c22ae4aa8834d16a91df60bd8707039a574492680210efa2ae41c295b70f2e02ec4468d491ff11df60bd87050e0e1df45b08379113655845aa489baba2287c0bd873b16ea32c4926477daba2278492687310de305a4230417b839a57449268731143e1e8c010889b059e05ec55c86170efa2dd43788b6102d20dc4230477d91360b3c0bd8ab92ba2493425ac377194505ee1c2889b059e287c0e687a30042185c25a8b6102f61df225ad5d111360b3c50f8c6b16ea07343d186172b6e4c0c1c2924d049a291425a8b6d23ee330a44dca1f113627fc4e98d1b18d6284268dd5d1249a0dcc65149d3913627fcae88207249a1cc44df816906e2274c5088d03a7d2281440e828124ea5bb415049d3ab82028cb81489b943e07343d1802106f2226c4df8d030de2274a681d5d1249a4a8c651d5292565226e1bc8a1f039a1e8c010817b0c2e1df62d785a911351bc62d7838d07021acc3be8ff50de10d361a692b2819300840644c978276514a635c1a703892f760dd850e921b12f41f04897a3ee58c2361d68104fd15fe347889689b71cc439b8bdc81d708149bb80ea86730a942bf82a084a74f6c2c693f48443520c27085450d8611d4958890c80b33ccc1108f111e86156c02c8c970822102c70c8f291e7a11b404a879d00ee3c7c028825307d63d0449284470b76037c12694932945094e7a182211e22016476882338066181c66d8c6b194908866518ed10442136c70c42219e823d0c1108f1f081e08cc79940599e863b4402c8e1906723d0430c822104a63c7a19cc0591c323d0c19c8ca3a9223cf202cc0591d5d01de211911e80b3328c7a18015192e102c7998f2900ee0fbc1f58f411e3e160484d9463298201646689007053d01de64b8ed11e8609942058f29012a3ccc79e879d08da181403b8f410c2a1c8423c865480ef17fc48280770eb23c7a652c55504e20f5c90295c684670ac479440779d6e08cc70c807719473c4426dc043298e3cf2119ceb704663ccc7a1825384a60ce62088f1084a70ac42078f28846709842ba804f006220943c0878d04661e243a987431e3e36541f693a3120a0f6491e83391bc101de1308575009e00c441287810f1a08cc3c187470f121d4c2ab83ef1a7601dc6e782530e5a136a611d2871d012e962f784d69533103c8cc4897912e1342512c49d144929161b992b493371ff48a748b98b66134a43dd22109a51d6e31c8c74858b4c7c1628c2304951c6e8b183eb231518c60a783288b171cf42c54441866a2e9221fc49d2acd0b661a08ab084ab1274b6541c7838e06e412a8387240d08b63679206838f346c12a80a30f561d6c14d81eb0f5608a411687810f2a00fc37c80a30882071c6f98d371a060aa46f685c31aa60a1418780090a4d09560e387ab0146110418141b7836e0b620e3c25505fe071a12acf4b1aaa328c0f58d0d1cae487a0e3c2fd1dc23d2c43d88b904aa1c541c6870d0e360e4453d86310cda19bc46981b9087e071c15a8d1a917309540f5838f194a35a46a08d270aea4b24656830f133601bc522487b9dc222e453d8f4b0e3618c417f825501be07ac1c680b911a60f046528a9910f522e67a580df1aaa0f0411483ef11713d2e77087150e1a0e448fe86ad038e16ea770d4b51db74e040f54e47890e134a6f2d5470aca18e44344d959b2a3c7a6c3c6051efe41d47c648b983d6328c43dcd8710f506160c381851171217e175868c8e331734a60885f1146018438c4863a76a218a6d2c6271b49284eb1c8f88924f249c5094d478cd61ce48454d3582562502611c5a904fd304676c858304b91f5624087d4942b09a46a3476381be21d4024959880f709b434d815d00f50eae2b294a08257189c08187631066588c095865b0e4a05741d548ed9bca16ea296c561006209a410f407ba47601ea259c02f04da3682127cc4f18460f5ca3084b319c500168539025142a3f947bc824f216a15740028781045a) (ReplayFast.packedGroup 6 0x89413a8a7a83cb002c0f58225071a07740f2859104be08a4685822b04fa0bec13b8d0f275a234c3358a7a84fb16441148d0b04563184a3d8d171a42154c34b8da510b21e2c34d8c9c845707ac11282fd04ee1552114c00b04520f040f5830f04be1644112838f1a4231bc34b8277162108a60f5830f18c207ac12f8591044a0e3c13e87a6801708a4051800a845308a41c68391145a08aa2aacc6f14f5071e02780330aaa15d41f785a28017071c005479b8dae29d23b3c63924f91c560ae86ca844f126c265911f085201dc24d84b7097e12f43b3822729521ab438a950b074259e4223471589361c54a33895c8ecf49e442047518b06420a312c21510d217c43468fec8c4712dc3a8457b8e6a3f222bbc69704e6313a29fc15d11ed138e00a8a5288e312dc23840ad81ce02b2261c99f13ad12a63038b28811b0e9c04692ac890701442bd825918c511d6243822088e3121c238801f2db504ae095845888773264596441f8ab210ec32e43d183a2207493a93be879f06f41ec435d906621e20d9c00706ba06cc1e782b1237646d447c83ba879f4624093918286bb001c26c81b383660ac4a7241b3893246ea093c8f9091e47ec00780111fcd01262ae87ac800f049c205840f000e399429f83d10aee170402487ab1c29012624c8cb3094a531c26c911f0a6a14dc74a800f00223a2420d8475254e213426a84af096e1e0473791df0e861f7402883fb07aa0234718829906ba0a92003c007016e001c01585770aba049c20583f722a648ac3c2883f009245a42e081b322261804b5a41b3824e0fdc20583d1037a0a6c808808d000e00ac2bb855d22a60104786922b0f0a20fc3c388330f021f7402491690fde11e444d4049824e102c1fb8dfb07ee049c20581b322b615dc1e8800700823c348a9802b0aba170424d8049079e143c367860114810f3e0c588fb079d06ce093840b07a20fdc00391530022126c02482291daa138c20f4049816e001e093840b07ee188c8b4915304520f4400380491e1a12a4084813e8093001c2bb855d024e102c1fb803124561e1441f87890ea61e043ee862322d2454c1e8849b07b2523c28381b32c721b8c241849b11f60122241c0bd00fe1fba024c22901be03bc6fd8d590092014444f913f0986132a003c5770aba049c20583f7006248ac31183d103723c3482587890eca18940c582650f121d4c6c488fb24320f3c00380fd01fe120c6ac880301d24faa312c18b11f604a2311c12708160fdc6c4915307a215dc2e087671e1a1e6c414818b037a444c94686d70f121e1c3c28765106620fc094887907ce5ad40ae86250c461cb46ad8603105e217434f4829824e102c2bb83d107ee454c3b38f0d0f36157442687890eca20a406f8dfb12e623ee0ae90ce913715dc093840b07a2157444d4829824e102c1fb87671e1a15dc426878710660f448a9879b0aba20a444dc48722b6225cb1184d5193520a64268781017a01fc3c2883f0fba15743f7c5c10a1e141c36784d50bb65cbc1fd479b8aba170423c92db0f36143c28386cf09aa139442687810f0a1f7441f85db0bfe1fbc22180bd083601fc1fd47ef8452336425d84ca8f3717040de9113251a1e1441f96b50bfe02e42234767824e102c1fb915304521d9c1e8475b821254fa375c26928bd0fdea5883d18aee15741068127081e102c2e083a722c23a3402193830f5611e4244849f29ce3ce48e391d30076213444b86270f020fdc41487f70e82116402484af07a2357c8c446cba8be001c76b45779f9e049c2058fa3024e103c20594b11c4e32ca093cfbd21d2049c73c91a7165612643d58cb31e4a531c26c853702ba00448d092a7096e45cc028812f20bd06ce373850e824f46648d38dbd13a6049c0d991af0936523c371841fa23e2e9422341b3a33224cc8a591a712923c9420f912103663ef220fd1a72332274c09389491e4a36f47de911f088e50cc2f786e506da142c24384d5112e46821ecc6eb291d06ce63487871066120436b922907ce468434a8e46824f24cc8a591a70366062c4e9919912923c9401e855b113646bc24d83d9076a11f43ad91a10c723ef463487810f121d0c3b2841f254e03ec874815d024d107e8d381bd095e12dc8b9805107aa490c20d8ff701ba0a7a1eccdbd234e126c0c584cb07b2262c25d84bf234245cc08183eb0f350f668d3849b037a448401e83d90716126c282895d0d96287c47d43d9895e07a405f91a7233206f489084b722e601441f583b70fa61d0c1ec83d5248615dc20d841f1fee110c49687ef01ba17c440d83670d02185c975873b2139226e499914b234e46640de91210316274c4a48f25007a156c6de8dbf09021b5c68088152342427c24381170c8a11d4239889b269612dc05f8a1b15262fd48b981fd25d60fac40d81570f3603fc3a549d39266452c8cc91a712923c9407780ed0eb6274a50fc15d21d11d6e6de8479090211f48d791a10c721d6c70b436d93c2143c28384d30caa1ce4372836c93c3126ca4786e70dc6195439049d3a33224cc8a5855b234e252482f8f251f7a099401e821f0f121d9406f8f2521d205744b9c0011dad25266de80410ecf06e4a53810982121d9c64049338086531c8d3489b836631d44c5489798525c3229fca991d01117e335845e889b14fc226487f838e24ca3bec1c710fd)) (q (ReplayFast.packedGroup 6 0x115c2478de68d3b1c946fe931123fa11e402c869d2cd2348a392cdd70a2e174c3c0874307ae103c6d782b11b8d1a763c087f72d7e379c2478df48d2700fc28b851504ca01441f5821f0fca0f521c1d1df0496015c02d838310c90cce00a833d066629c2332c05b0476262a2d2d4991f4d165600391c086370c6c39292108a931a5c2d28d068883080c99f429d982a0a820a4cb7b02920a9c14e43ad823a2db44f1806f14bd0c7e3d1861a823b0a7408e8a5f00e62db214ec257019e56041c38d4709a5095e08e80cf2b02095c00a829d151e0cf4578429d823a0b5c14e8a931ec228e214ec11d067a37da12bc29d002a2fcc5468c2d05ae0cf4287903b06f2252208ec11d15f62cd40679581063e2aac52681ff002a2cdc39a8523103a209c42287cf07361a4c12b8a7b1676175c45987f1166622fc58b431f95562b941b89513162d0a7610381ff151902d605a93b28457043c183411d8d3a04741b7829d019e573456882a5016e58c433886651105047634e801505822104ae6811d2e5a1654140822508be2f2411591412b6a0c7c7fc8a8c863f0c7c5d19529173d0c7e0a1880d177e0c7c571411dab9a1a741608015023a317c578411d8d3a57345e4884105822a441d687350a4a4b5440d881d24ea211408e88b7152629b451c8a790a92180ca32411d866a1104563811d171d0eb61d68a8c952357345e4884112931cd4ada87cd0f8e208c422852315be2fd48308bba8d3b09fc5bc869d16fe2524a8495cd1575252652f81ff06820cd45be8b572612573436c8abb023a2d8a34eca5f06221a741a0833516fa2d5c2d585b10d12252234ec59114be069c1c382a5016e58c4324866b0d3a2df253dc3871a8d0b0606782350b3e34fc1604a5d87ae01446b14a45904a4142516c5d30062425236ecb832126267a0acc15902ba1b72362d06d1d923d9483285611199088688f80990d89002e005822093c3002c4f0436d80160db223ac00b08e9042600581088e33002c38c4a1f8016542a162c00b058906c600581b0812f002c04b45038016140a31ac00b0c6922b600588ac8cb3002c32c4a1b80164aba030c00b00c1274e0058d7e9317002c9164137801604da4c3c00b16310d8600583608657002c195497f8016262a2b4c00b0ad111de005847692e7002c67b41898016062232fc00b0cbd25ae0058e3e821f002c08741a9801606a205ac00b0169257600590069293002c4b545c78016171a200c00b0801251e00589868dcb002c3724933801625fa497c00b18f924b60058d4a9253002c66c47c380161f0a492c00b128d0fce00583f2915f002c45743a180160e82491c00b12511ae600586b88133002c04c491f8016248a48ec00b123d246e005891c9233002c48d490f8016246247dc00b20c523e6005890e89af002c26b463f801618fa435c00b10d51a8e00586a291bb002c46e472180161c820f8c00b03e11afe0058c0e8c77002c39d86bf121d0f0e0078c1c853309fc2b283c30d5a002c2b280931cee210c497801500ba0a6c31d804120aa04fc14c82bb0416196247bc00b057a22ba475c8132de923660f49590868f1b041a347f585ae1fd2453c00b1249227e38788ea8eb7002c3ad489b83ea53f2431ca09223d1eb600787ac8ca30c74a0a865090bb155c6ae437f86fe2166144829e90830de414e431f82d21f243e287b10f7256ec18f411d903a49d440d87b9023a5c4a14ec0cf0d420a72414c235279a0a2c1794803888e42f23f7d0552b6d1eb600f91e08e0707e435b954911b24b8418987028f4f0e1c924471fa3de229a333d31d223d0bbe1bc82a50f2e3fd42a6866705de500c9af83088e1b002c39d90410c2d1be6211828e8d8b08a421c45c5890e5c6227dc1e3084e13ea1c7c5ef27ea439a17ac2f51dfe0e442d18ef485eb3bf477d8f0105ea3c041c78ef90b8a103c70445c5872252c477a438f9d3e0e4477a82b1071d0bd63038ec0853358e42a682990d8a0bd21c8c3911d3d11169ed84448aab017415a4391801615547808ec10f2e0a7c1328efb07223bdc1f58605081611e477c8efd0c3e111c3ce8ba48aab3b0414f85551dea3a7c780855b01be099477d85c50d9b0facacd45c59dee102ca318ef88aab155477f85a38ace4c1415245559e02155406f8efb05623bdc91e8e9e87233c041c88ef50562155677c840f1c1252c477e43919e02102c03b8ef883db131c0f6438f920a3bda1c6c3b126790dae337918c853b0a2490582c1046e1c4414e90dd06d50da6a1f819710da046c3dc900d060d0d96313847f18950cde144836503c6218a13ec00b00862be213bc2370c19097e83c907d20e22244767422b84560d0419b8a6c84571b345484229a576111a0f6c4b700ee089c4c68baf12b907aeb70853724f9079623c83e6814b02943a0408d8b8a0232005c00b03d607761128274801707740f28391056a0da4005838d0e3e1c341c78617054212ac8fe800f002236b4114800b093e0c1a0eec6f907220794005838d03da077400a958119e632140f38989014602c429a816905320a7c1b7961f170508a60f2800b072208ac11482b5270633ca114c2291db508ae54e8229a622002a0f2cd0d0452079468e822b1a42002c8fe8c610d2a07ac64e86f90ac2256c3c0878701f220cc6d28d1728f65b24685422b83ca3474356822983d6) (q (ReplayFast.packedGroup 6 0x5c3425b8c4482db00e409b804d10ca00e409b80d518361a742898294826f0134247804d260652c49c184891bb61a74b6388010f165b5c6f540d58f56013204cc5170a2a05b2026c0991b0604dc04c804d0d3a11ec6f78ddb19824a343c087430fca102c06a4137813204dc660869d1bde4a343c093790fee0fac6d196c7009a37bc6ed840b0df236e209bc0991b0503566dc8a6d1b45024e04a80931315026634e81371b1a02641c481bd1ac21b5cb1c804d069231b428b85130a2a144468980b9016602ec2348beb180a2ffc27f884f17ea25fc23f80d508d635f2234c5130a2214040d38a210dde0b6c6004389826e013404c834918da1a746c685590a260e2465484690a1e1b3c23a87810f0a1fdc41f970d1afa002c6ba85c10bb617fc05b844688eb04dc34e895b04ca344a234c137009a02641a48c6d0d3a32a42898487112e35f21c4c137009a02641a48c6d0d3a144c1c484871afa5c34400878b109a32a21c4c04d0a1e1b3c09b80990d3a36342ac85170a260e246ba85c108d201fc1fd87dd107a02c430085da88d30134283813701320d24636869d0a2202f407780ed1a2611d423f8d7d09ca1afc23484ca88eb005408e82a712110e26026809908da0db209bc099009a04dc1a4c1b9093a1d6a09bc099009a0d241c48077026e0fac639413787d6013403b869d0a2604dc44b8cae871302641a4869d0a260e242058c7907d612046cb84751b6e225c65a44758a2a144424384b717d90e260268349223e1a742898c9307d60fbc6d58df9085610a42c094c112fe0db42438de32e1a20043c5884d19910d26026869d0a2a1444019930f069204dc03b8bd7116e12dc2058de286931a74019930f009a0d241c4847519050d2634e834907131f541b3c7d30e861f921a4cc93081631e209bc69d18e636746d58481026e102c6cb4099807230dc04c8c1b0072314434e8481081630fc2898137188a0a5644b8c1e826f144c288848709c22fc204cc03918a2307c09b8c450132102c61f40998926138469e8098826f00fc01c8c510d3a11ec09b4099807230cc24985130a2213843858389184e0d9c61583491785013601c869d1882373404c82951b9601346bc8481258e31fa247c47927050a5623d94b11af102666e6803918821a7404c8d79052a372cb6388010f164e0c2538c7f109a32da14acdcd0072310404c8d790086123c1de40999b9a1a746ea8039188232dc14a8dcb092a02642058db32906151464085c4892b102c6d984e1250211c42a34295807e04da04cc18b037206f463f8d650dae205469984870712102c6d9404d8d3a00e46208043009a31fc1de8513196e225c406404d8942136424a8dca807300e46e680391baa01342088d78809b01346e58127081e36ca026c4111af223d46e640398072104434e8039013229c40268295091229e224ac4952cf90a56224851718ba049c24789e318f24c441dd83bd109a36fc29b80110f024a9c3a183d7096e28e2026ca710132013434e82951b6e5b1c400878b1b72317463c884d19690a565388099009a00e434e851305621bec2988a7b052a1a3c6ed8cc1112e5b4a347c5150a2213fc27e8a1c852b447c14a8a7b0d1e5b1c400878b09321284660884d190d1a3e2638d9d152633a410a8a911bbe159c2c1868f114616d424c889d09ed2a4628a946094f7145498884d914f6377a298c5130a2a14445fd82b10a611bee3f387e30f161d24b6389e31bb6213462e8c828a6314c4289851117e22f645d384c718062a540398a910df61f9c3f1878b0e924e3cb638cba952312646d146fb8df61454549946110ed28765ff8ae70bae02a45fe8015143929c634e8ca90072013404c8d7514e235f46c180a30e160a82538c037026f0124b634099881e00e2026c4790d3a00e45388a91223e2a640268d7d08fe31b401c911f151a109c21284cb06da06ecb1c8099013e04da04cc1bb27a101362898511151a13841c4870b084e1414283804d2a8233ec04c8bc3036a0d246b04a99882200e2549c5170a2a3392548ca71007210446c14a8d881e10446ba4a798a2e3304546922e94e311e434e80390a2e1eac53c8a711982321c4268a8d881e1e046dc874305624c446d183d71bd529c622487ab19664c4409394c70a6e004495384b715222a345384a91881e278a546c517109a103c3c08dbf2e3a365a53cc0390d3a11e43d5851514f211fc65d9311109a377c20787811b6e1d0c1588a7ba8c2367253cc4d9190529c62078c78807300e46c68a7108f237bc664851719664c44a6384d90a6e37e40088de3254e174c25b87812e3a36aa538c0391b1a14542888a711b5637bc24c8bed09b212dc6f14a7194e237e401c8d8d1bde144424c83ed17a529c601c8d8d0ace32cc6f74a6d896e108c5f34039807236ac20680771b8500e61f580390d3a10349878dc31bc637bc289851114bf13845ec4a399b2e049c6d149e3996a33040938cba931733ecb6a8d7492930fb46c448b78a2a144498796d117ad21962448c44901b12246e546f9896e1be21e9c3e907a51a767008ccd0d3a348a3f2c5170a2a01441f583d48d3b375c34e8d910816371c2ae869300ee36ba392c265043d1a76018855d0d3a31549818dfd04da48dc6eb93031bfa145c28985150e861f743fb83d71b5e0ac46e393830b820fec23c80091bea) (ReplayFast.packedGroup 6 0xd861b089731246255425c84ee8a0f256c3c388330f121d943c087f70ac2040c3138da108b2488c6238da4894b534c22c44099c4a039c7b4416f82de184c30a80150b5e16a425580112606008415084090c7e1404252854d0b9a1c82204c68523fa0c1a0b7c68529224c4498191fd118e0054010840908f209348ed80152236141c51382a505420a04adb8379138628049c687b90f8a05ba283d309104e1f3c0b7cf2d1f8646f48df8f75236615740818da10ffa05bc6ec45018e3a1ae2162c5af0b6616a4b56911f12c2134c26885011242162446c805b058a187c8718a6b07260a6c4c0450189a6121c9ff92812aad12361f58a15230106867d983eb1f49025e2d985af0b52005401084d309a212342518097008204cc10581a1026a06b44448cd123d506b609a804105f21e5c14f8d25223a015e02b86648343010411d8153244e24744bb409789a61234268944500420a9415080970416525c09e813506f24474125946912c6062204bc1a1035a14044928097051656bc1254501834206b4492887a89db0a842d485651c72495c43887a30c2a246495c42e185c2077a272c6ad0a96350c5ac850289930b6caed44a785aa476206cc0d9223d12961928274892b46dc7e390f51e6228548aa4493818a03aa23ac0c5088111be00a802110d10566153831110f9000e001815888d3000c381440d80061de21f9c003288d0fa6001877a87af000c9f641d5800607521e9c0030e950d9e001882e85770aec6d48f5e857700fc01d8ec284f725dc3264217a63a21220d8c2bb07e50696492824882db10ac0f841378be21a34b28805c81ab1ccca80951a815b3a043038e828133228ca60897f0a15024e4bf8cd080f746ac8cf92ab1e45014e2b289190a9901360d281b08073185484d8423002e5c0425e84688007000c01c80d5009900e602980390d5a52a46e6404d80a6000c01c85650b021ab42da80150042013405686150c2624642a6807b12c6228c84d92a9001a174203dc053000600e42b285810d5a16d400a85130a222f6454a806f1441000e001805300721ab4a548da280a7000c026803900a601eca1b8d6e80f7000c0298da71b32013401c8da309360d2463980931b3a002c04c4053826e37440298d7907de32dc2ab8d4d1d8a013401c816d1b961d9c1e68c7f01f6057403d921901be085a0b6c09318fe0d9c1fc8ced02d904de06a8deb07a6035409b851707de09b413d8db9081637ba13dc4230eb209ec59143d381aa33021e6c48b0c4504de02980d51b0502b606a80390c72122c25b862314da11bc00c8115265e39dc1f240999b2e102c6d5409388fa5b0c437400381260fac0298137013200e4001848b0c6a1ab42b28d830072122c31c804d079e447c37186e7099258e405640998132024a10bc18b190102661f580531291024e0498003800632ec0298d7d1a32158c349409380a60f3409b80990fc21fac6c68743106a00e424586390a2a1444689882b1b12159431a80931aea5b546c18cfb223e1b8c373821717ae02b644580ac812701342768053079a02643f087eb009a344c04983d30bea03221e9c039026e013423683a100a60f3404c8743106a36344158d890aca0f4c2c186150b690f4e01c8137009a11b402983cd01321f9c3aa848b06c204346368d4504de37121e6c03909160f3426980390d5a355c04c87e70f160f4c1378d1e87a70fe466243cd87a61f9c3c58039091604dc02685d31982002c65a840b199104de0018dcb00a635e4289851107d637542058db314be3732001c04d0006010c6e980388007000c01c813718da128c1eb4137826e000c0818d8d1a8a0574654855d0dd504de001847907ae04dc0818d8307d21f9c3f1802f0f161d241e68529245632a21f4c0390a2a51846c486ad29510f5e00183d702da1fe43ef80390a2a5184a4e8d8887af00e417e8d2a826f013401c8db518d9000e001847d08f20f5c09b816c87af1f943f3878b07ae0fa42e98c5887d301341f4803886cf0d9c01c43d7809a00e41eb83e987d20d241b343e980720bf469c43d780725274646436785fa34ca001c3670a26145409b845708aa000c2948d2e826f1fe43ef87e4809b04dc88f83d7009a04dc01c8493084a2782056c4b90e41013623a8edf092a129427f850108ea04dc05683b3009a00e4288840d0822370c649842309c236acb7b8bd307d218d46fc44a5815a00e4289851117b20ed4b7d4495a23e04da249c04d015a10342088dc2891f210c202447580720bfc15244698b8e10121ebc0ad009a10446f74137809a02b42088dd4815b00e43428136805b00b40564137826e360a1c4c4bd0e4104de09b8d8c852b159430a86a311f216e209bc137223e35e209bc04d151a35e401c8425093652a41d086e31e4d013601c804d183604dc1e08c3682db18cc08283cc826f00e46208c511892089c2058c3f009a306c2518511026e132c6178d05076a0942026cc49009a126c01c404d809a3122029c6850071013601c804d094a30da026c04d08fa311401c863918a2102c61f805309c235b400f850509721b9c4b5404d809a30dc628840b187e04de62080390a26144488f8bf109ce52a421283a081ab089c01c404d894a00e628b85130d3a00e4026813701aa306c0b69311183e31342e987810e861fdc1eb8c3b077a0eec006853307ca)))) (q (q (ReplayFast.packedGroup 6 0x126c02c8f0f090e3c243138479006209346b380150256087c3c3883310f23bd43c0878d1d8617fc88f86130c2a16bc2d4802101260a6c0de8f031d724c7466885c30906290475886cf0496142c45188390e4101d602a803b025617fc126816f117211e4243849b0132447c3098d670b5e16a400a8021034245ac8af810300ea17648a680930b8210e452084fb0d9e146a03ac09902de22e4243849b0342457c08183a922d6093423c812b00aa17fc2d9803b1ace087c14e87810fee1e243a9911f041a184c30a85af0b5200540108077084e450c028874100fe1e74390867700ea0b1426a83fd063e116a03ac03b002a463c7338075077205740ad821b2bc90686126816f117211e4243849b0256015404c85ff0b6600ec6b3821f053a1e043fb87850f4a1e243b286130c2a16bc2d481a10722084c73083d581ce0b7415384d10d160a82109c12b0bfe09342d9816f117211e4243849b00aa026488f803b1ace087c3c487650f021fdc0d08391084e457430986150b5e00540108212872305bc04c88b9090e457424d812b00aa09346b3821f0f0a20fc2ff911f0c2616bc2d480150042451c2e0840f14825ad473086cf221e024c0de843903c6271a14ec7890eca1e043fb803b209e0684823409980aa093445c849d0256026423c8605053a01dc6988391082224aa1c8c8b9093a0264126805508f200540958605053a01dc698911f084e00fc30986150b5e16cc01085ff042702543ce872104260b1214ec8b908f2093402a816f093a026414e809318cd0a76302829d081634c214ec3eb1e25026602a88b9093611e40b7824d0c0a026414e85d9012649fc20583eb22e90a7645c8479090e126c0958055007e093400a816f0c0a447c1fc8099053a1e043fb86130c2a16bc2d985a9004217fc03b842724fe104463d80950f3a1c8416284d507fa107418fc6210a990b1604a824d080e16fc52086cf0a162e444bf429da39e0fac20591870846469204cc055049a05bc45c8479090e04ac1fc87890eca1e043fb911f007e184c30a85af03420a7421180932512102c2088e74812704ac88f842b0b52184c30a85af002a008404c8092853b00fc1fc87810fee1e243b281a10c0a0a741f59185081645ba14ec03f07f21e043fb87890eca06843c2883f0c0a005401085ff07d646142088e6b012a1e74390821324ba16fc52096b50d9e23bc88b41a18c4e10746d0922309aa338202ac12b02de22e424d8487093a11e402a8f5f1eda3a647b78f67020606842058f6283433d7c03b8d9b0a7e3d6a02ac12b0c2618540b788b90936359c24e84790b5e16cc2d48591058a01dc88f841b00aa0684751805100660a720d0c5910b5216cc2d7816f117204ac30a8613058a015488f841b00ee126c6b3848708f2093401e831f03423eb4028829d87d60edc3e9874329a60f520d0c1a105390c7e01e85a51f6a0edc3ed87551b8a3e320d0c03d223e01dc6b38015004217fc3fd87490fee20fc3eb8853076e16940d0922908220fac7c88e1f053606f404a8f550f3a170c39085db0d9e142c109c3fd0afd015688f841b00ee126c243849d08f2093400a8ea11f3e3e9c7d28f990206014402a8e1d01ce314c18f88010ff2084c3ef84b10af20f6a18fd70b09aa498a109c02f002a1d5403a815d0a72579202ac077223e109c12684d1012a1e743908f99083612bc1098b9d09823d4c98e897f00aa334437a8f48858b04ac309861502de22e424d8d67090e127423c85af0b6616a400a80210bfe38841628ea11f3e3e9c7d28f9b0c4e040c2e084d1095e11643fd883f0bb65ad43678f8f053606f445090b8858b04ac0b78e210c26185445c849b1ace121c24e84790b5e16cc2d482c508163ee47e08ea5063e1342049c093223d0c7e017911f002a008425789410e921f5c1db83eb1f5210ac04cc4bd0e421c3404c42c58256447c0b78e211172126c6b3849d08f216a4756803d058a1d243eb83b703425304215897f0256447c21585a92982184c30a85b3002a008426884bd04161c8438684eb03e10b1645c849d1d5a121c7e6849b1fb216cc14ed4d31281024ea60842b0126515a095c16f053a3e74018829d02de22e424d915702de22e423c849d090e126c14e8d67058a0f14783824d043e1e043fb87870b22453c313810302550a762d482c529820f142d9829d063e1cec3d1816f272e22e424d8d67090e127423c824d002a164421983f90f021e1c3fb851308161044201839108f241cc8ce80590802040c26a84ff08ae3344294439190660f142c8862710f214547088f21072210040de84d519a21154294c4af28ad145601f8d348807121c8ca84031cf9144e01f91b71e6234d48e244338b520b14a6085b3053a0c7c39d87a302de4e5c45c80151f8e102c7db84871e36100e20084ff19a213a49504401812a142c201842f12fd0b1614e85b30f46258445c848709a23a5ca6896fd03c207640f489d302de4c7c90a82c515150a760b788b90936127414e960708650a760b789611172126c14e873b0ede485c20093c0853b16a40b788b90a2617bca609397090e00542748515053a021c9e045178176011a28ac015090e4e5ca6085ef0a1613a627f96ff2dde082c27481f08a2716a40b794c1002a4a84ab7851319a223a2289c97f03520a92288c021119d13be72880e7205d) (q (ReplayFast.packedGroup 6 0x4e5c030829d80fe572a128c5ad0e7a086c002821300ba160c00a8021048a3fb4677828d070a251c2a6421b84261fbc02e4213a3fa52449818ede839b29bc59e41ad828a54320d5c23b0c61068652c8a6482f3001430c415b9132229a097d02d1d92411450a906481d301f40778015025e006c13a85b703de0d2c076846d014658840ad87110e2e02e405b80b1223e17ec21480e901922e0c7f589890e6e52dc40e927502f238aca8f819b02c6052408d8929109e11dc23384f882f309d41b7829f182e331c17988190fe61e6c38d40e980fa447c21485fb025e006c13a80b9016202dc236962102b603a41b7829f06de1c5c12e82f30606232404d90c7133103a603e911f0bf602e400a801b04ea164412e8c7080fb006cb1080152362513488f8a1f04ea16ec3a682a505420de41b78281179209d42ee825d00fa1cdc292881b0f723fe453a8091140a0fcca958313154902465238335160901f65e48aad167a2d2c6218b1a80371ed403e94af042a056c2be911f0be6109400d944d012254e44528fda812329a4125401b842a03bc00d8929124a24b40a58874803703bc88f85f3084a573403e812f295e08542be871703c2024405b888d0496006400d8c57035a0c0c1bc8933042a0e0c1a4844d1149006e38b821500fa02440979621002a573488f80b7111a07840b180a3084a0934a57815b0bba1644185830700360dbc1bc86450c422d642628695099611e407480c902f200e4adf803128a105e65e4801502f255ec7f18c3d033f175c9a9929682f30dbcb0f816d27ae175c0b7cdc1158505b600a8acb066a28f2074c0df057605b407492d504a230f46cd905b0bae360203ed5cd0f6a00542db857d048e005c03e80ef183901f638b80150b7615f43a882df048e005c02d9651241224c42db85fd001a0344a579621025e056c07881cd01460a7c0b1836f05f2494c0b692d5002a01f482c87bb23d905b6b0288c082b74c0c2b38717002a5894a26815b0542172411e415b802a589498185a306f209d438382a0825f00542a5412b802e472a08cc3ff223d03a66b38f6d1d9e40d4826815d2c521b2a03fd693002a00846ee807f223d023e21c91df21bd01fe03f8613011e4c0c2d685430e7a005401088a70d4e228c02a8a090872078c0ed856900b9038e11f8d7281b31ac44c686891e390266398844080ff01fc3d580990356067c02e8c192d5a12fc0b6409980fe1eac3ad84c71832017203fc07f0e7a005426382291832185c04bd30300b901fe00a9383012e0064640965f28821cf400c807f0e420054010801102f2150c1c58617298216b4a2c88a300ba046403088c4812f025c9c1873d002a0084b2f807f0e42026400285a70b5a4a84a2b94c100ba286c38c88c481331cf404b965f0c2d025e02f80d9099501fe3878687115901d65b784751415015639088a312d500e62288f7c800b16cc0b78055007213b403f800500aa3f42002c07f0b6601d404c87a302de017401c800500aa16bc2d480150ab63aa47c3815d282e3f0c30a8759012e3ebc7e583eb2c6501fe03a824d000a0fe43c48753007e05bc02e805500fe3cec8808a1502ba47241d7871b19c6462a03fc075049a00140b7805d00aa102c45c84790c0a01fc6108f2d0eb23c8a03fc005049a01d42d980990f4600e42d4856307f21e1441f807f117211e402a816f00ba102c2d789130c0a038c3c087f701460054010966b020637640c581f509a212bc46584570c5e05ac42a8817101e0bbc3ba881b03324bac56940e3a33e3cd487c91b30eb2123203fc015004217fc03f409980ea00e400280550b5e16cc2d4824d002a00842ff8f690ac60fe43c2883f20ee3b348188a1520de244c6f2807f8d9e1cec02985bf0bb500e60b7803900aa16cc7b487a30b5e16a400a8021282e3f0c30a807500fe153464585c6812746ac03b91be807301d402a816f0b6600e425684d28073001412680990c0a01542d9803907d6134425b91788073001412680990072181420580550b5e16cc2d4801500421854309891b0a9a134425b84b90b8e024a04cc5b32925024e1f591708073015401c80751e7500e62d984d3000a093423c860500aa05bc08d84ad007212dc38d40398b661342002c05502de001471c816f00aa001492b88710072024c7d08e63227a0144097815d2419001602a816f000a458a04bc0211226122c1c58c8106c1001602a816f219a01540b78fa1012e05bc0ad812b0b661e8c049811b00aa16bc2d480150042001449d9151060e185408b8360800b024c2ff824d02de01540ad8d67270e05743c487650256028c2d785a9000a35c40819158812f05bc0ad8d670256028c049811b00aa16bc2d4824d0bfe11e42568099000b4e1c3c2883f0f0e20cc3c48765007605746b8879f0d9604a407e816501d2038c1e9876d000a175404b8198800b290429785bf0cba54ec002415b80aa056c1c388d482b701540b788b908f2056c2ae8fa082b701540b790cd00aa05bc7d085b30b5e244c049805502de09348ac815d0e9d04ae02a816f2091026602a816f1f41025eb5a9164812705bc03a80551e1501fe49784d280eb05bc04b805c80ab05bc2d785b30b5209342ff88b9093a126c6b3812b0c2a184c02a809900ea3b0c018821f0f0a1e9403f8c6707aa382a03fc07502de22e424e809900aa) (ReplayFast.packedGroup 6 0x4a2057c15d0d2a09349c387870f6e0d1418687890eca3b5c07080e504ea089416f80af0dd6063409480fd03aa06443d987cd06421bdc1ce40af81be16c423c83bb08f209d4aa18ecb008e1a9c357864508e612ecae9893928f2045c0c2830b06f6082c15f87c280d7283c5088a0b00d626fa033d055112a0b1a024d4b100ce010c6e99303005a1eac9c19305091214d402480af0e1e1c44b3c898d088e2514b6c8385034502be27992a92db1012601693030086374c03387ab27061224982853524ba012445a8619286608a488f843900f707a4a924049888e0122033d303005a0054a5885e71db2019c8809247206212a487f40678bce4c0c982853b0a6e4e0c24494b10f56010c6e980a3005a02e4058807b01da447c0339429002a3b64046898d0dda13dc4b688d302c607840c0959d2176038c9298a4f1c050236a90885a80cf4c1429d853524ba2824b9d8eab11620c2c76c827f002a010c051885b18ca0c1c03382e7011a097c7f587f513124a4c0f3408d8bae10ec1fb408189ee13d438880952dc624d203dc0df24f5019e057885112b9013600391d080933cb487891b3237622448df4001841a00bc91587810f121d043b28067000100b6024802d009a52c48de404d809a00b4982854f270611e4a5880930f56012434282b100f60a6c13f893d0102189c05a8fd51d5a3efc7ac8f51020600bc108808c816b1a140248093005a1eaca58938308f2013403d829b04fe24f40409001086600c479f8ecf1d7a06cc75a4081a0023f648eb907d203e400c01881b280f747547e88627006201ec5228da10f020f4c3fb810305dd01ee13691d0809b01ec024802d29624722016c0930f5601ec0248081298e126400683bb09b2235c2998e8b1f9a3cdc8e694c107ca174c25e87890eae02d42f781f1056210ac02691a3225e020c0c8802d20e107c630e84d6816b012403d80810932531c006800f0026136446b83bb0a6a14cc1f281f101b617ec8db8447016a0db20f8c3390a56143a0d9c04f05522172049c4252621020603d80490d0a3a3c7e891d52392136431384790942109479d91d10206020425784592d722002040c10307523f4401b820d18323ffc7fe804f12b61e043fb80810e825c3480e808309aa021c8d4407b896e12246554049809201ec9c182a480f701249c184d911ae0eec29983bd001a0f9425b84bd2982024c73e840f232a5b34216807a812701249c184d911ae0eec29983bd001a0f9425b84bd298210ac214807b80f60136372898680931a1424c80931fa6126404984310b8210947e784891f96189c23c8f690c0e01247ca86d7083d012624c80931ed23f0c88f842b084a3f3c02493050a66530402681f103ae09f414d80df04fe3d5c49e822f1e99024e02493050a66530421284990942122423c86850126447c21581b3009a07c40eb827d0536037c13f893d053a471c837901b045e3fea14ec68508f212242508499084a012498285332982024c0d9911f085607c414d804d03ae09f413f893d01be0a742198f391d9a3aec1178eb283e353040268929041607c2219c03b0206189c42694510f021a543fb84a4853b01648e9810319aa0a720d9c68509420c2a049d1b3260a153c05183c5006246ec8df8f2d04da087c2598627020637643c087870dae517c0fa87f710665c3422c8da502d650c43b8819880931264244804900f73a1c8d9840f0562467a024c685078a10940d984a1093211e4024840f012610c4313847911c21a542078499094212242e987810fee534c03d44319f860ac47dd407b80f6116415881031e5901268ed8e131d223894081862700920bbe1779450884b159c2c084ab07fe003426394568807548c0a5c14b246510064c492d917050ffe2dc80050b690ff61098a7e87b7010cabe43d5a7ea10c21e9c2f50dae3cea1e7cd29114d0ee660c827486b70d6c78b4391853656ca1c1c16903aa1efc1aa43618312092218fca570bae294a189ce111e0e104479842ef9826116214ed1032922441c7c68499298e32cc26c80110a6e174c87e92a70f0212bc25b874328c24382119cef104663b8c14e8eed04663b8c2078ee7024e23d477542339de208cc2058ee71d7e3a7477482650c0a0fac03b8ee4858b0b7415380c88577160414a429d9dda52c47034295875600146c24233853a11e402c82bb1dc610442058e071dce3bb477480950f3a11b411383a1079e3b94b1c82951dde3afc3038233194a33e420d848e852b139400282948577525402c429d88f2192414e82bb1dd63bb40938ee7081e4e0c70342bb88f2136214ec4791dc63bcc62d84110816381c773800b1dd1035609280d4813b078c04e421b8082237493b40eb81d606c413f421386825712075c1b1002a00846ee885b01d606c4a1991f32b6d03ae42d81b12cf2554400a87d104263b6489d80c5070a56dc3cb829f0146562430b87230a3247c4075421390b608fc00a8021070a0a7c1458f7706020ba483d95b6836300140d883850436084c6ff830a84a30cfc1a08a5683630b1410d8005042601742c1838b04a20bbc15d823f053a0a2c28b81b0853b1cf448b829d272d0aee344800505761d42177c2510b5a0014109805d002a008443482eb0c490b162d6821300ba0054010838b03b20944688900505771a242d6873d0b06005401089171146))) (q (ReplayFast.packedGroup 6 0x133c08acec9005e408c02786ad1a2241b481696a11eca22a48f38fdc8117040c23c80e108e6013c9538641102607bc45388c7026d020e2c084b728b20f7c00c92a70a6e19044098951114d013e081804f1d92020c045906d090200b4822408b81c20f340088dd3029d020e02781031d9241a47b28557041a3b1482983ed00a20e9401780e10892174c89b8a2d0f021e243c181fd023e055c3a187530e8e1d0412780c10116020c1f4404fa0d2040c23c80e11eca3b14018902d009e411402281eb20a60fb4094869729e1040e0818ec9022a2c2402290691eca40b409081299ba641b2090c55701c214b434b87870f0620cc3a3944b0aee408c7a39052822b040c76491fd01c204540a79606822b41147b288a90c09040e081815d2059040e08188a91499040e09080e181c2040c08a8ec9093a419a081c18501c34194070906d0c4e3d94018856102523b24081847f025e1e043c487870fee1d94419841d025a588c26a818b0d9e1434833412f9eca0384836852d205904a67b2812920d2174c094906901c241b483287890fb21eac64a904482533d9401880e120da41940949023020a04bc7ee86790a4e0c3c816412fa0ca038483691fd0252408c822847b1eca40b445486050a5a581c3c082b3183104a683280e120da47f4822847b025e47f48228f65115218140949606825f41b48fe904508f63d9433c902d00ba09d4473958b166d038681690651eca22a40978ec9031a47f482282fd20460fe43c080f9262e0c3c0708fdc831b013c1e09044825f3d9401888a9205a046c0ae812f262241a434d87890ea633740169052830b126483340fd876623a2027c3b311d2013c76283b301fa58547b285630082061491f843f20cd06160dc9066809f013c0288fdd20a609fc3ae805f042a0ecc07e83b324d2419c474849d012a01044bb885102ab489c68884cc81fb3b1407e414fa08a49a423890668253411410c8f6500be0ebc097810b20ce49a44748875072903f607e8ec88243121c8334115823604bc7b240fd9eca41141fc878920d240b43a98f65023609fc097961502ba24fc479906720a63f7425b847106b103d60ee8fdd20460404126815d04fe3d94002858301ea41142b1945f09020eac83640f583ba3f7413f8583000a3d9408d85672b9e0a5434a906d0d8a4c0c2b083af1c7a00d482940e5866a27ca059c0e90451029e3a6814f0c5621d407a403b81660b445474039802212ac00c96a1049a00ec00280a71efa3e0c01c94811b0e037c22340398eb200e2053c58300325a84126803b01ca08cc85180a721a643dc30295bf0eb243b42059108814f0064b50824d270e1e1c41987810fee00bc2c1824b054e03ec112859112e237640fa80fd014e181483f81172196189c6d08da508b20c6c6738b9681fb20ec293947d11bd029e07d8971270e1e143d282250b2201bc16e87350a0e029c865811720fe20ec43b8526814f03ec6ec818b003200a41d183eb0002029c07e811528b2537c7258929190103f687790d90eb2439420590fa81cb08cc00c80110b223d6c81b895b0ac21e043c387f7106603947f490272c0a0fac28a9459205d03962b383ff23f61a542448da5205d02ce08e90968077160c14a847900225a241199627022e0c1a014c1d901c200a40f4822b024202cc01d80fd01c200a4072412186460384014830681fb016c2c180052ab6092201dc6950166038401481e903b20c1c1858323021e0e141bc8387217651e4310850f17d208cc28780fd00763e1a07ecf8728a2440a059c0e10052016c2c180b316ba0922059c0e1005207a40ec8005016603f411a8307021e039207ec0e101f902ce07080290b0602cc070802900b608d40aa8306816707640f080b2820f160c1ff40fd805207640f0858301672d744874029816600a4020805b23fa160c1248327269a211c152920d093a1b945ee402980b6041c05991fd269a0854014828b054202543de849d08c502ce10a81d903d2016c08380fd240209342c18295298247f40908129030a02cc24e8f86830b3df4a408e1b01ce361c23d8f831f0e08847c24129842a07640f4805b020e03f4900824d0b060a54a6091fd024204a40c2924100a24314302847b21ae436c11090d8830b00142c194c123fa060622394de825308540ec81e900b6093407e8583052a53048fe812101ce04a456694df06920854083805b008200a404a91fd08c504a607381291c9243241a490cc8253039c06f860508f211ec05989e51ca6088427741219f1a434cadf90e1214618143668479184a02ce32c80b31eed03f612685831eb607a40ec8295298247f481b92612052409cb0280510c0a566423d80df206240bc110902c81cb2d6485d40e18b060a5205ac56511ee19840ac920a815f031c1c140a58a7a14d41ff4093a606159c0e491f9001e004400980a50d0a024c3098615016a001415282a1015e03842a188a310c5038605a870f25a20b1c0f4832f0a020c1a05ac8a711f20ffa057d085114e254a052c5672606111c88f80d1014a16dc4728959078647e2052c0a50b56111c074911f0ace47e4009800f001a02bc1f2973b00ab1abc3538054815f5b04052c5672b9d00d60ae820d00a20e94126938719a63b5c3c0878907d61d9405780b508f200d490c81012622408201ac0350242029205ac15d0152) (q (ReplayFast.packedGroup 6 0x29e00a94c9014e319212bd247019240c2127c34117c108e6b108cbc845f02a409e41ad8b261bf40d6418386f20b9c1728283035601040c18d8f110108b60e58377277508ae1389634845337a47374221801a480a10cc3ed10550846002838e83fb1c1444f41c784c2071a0fdc00d04ed07e600281c483eb00c4392412b801a04aa0f8c0150e7d070e00a81c2835f0b440d741eb8be2332a0eec3cf0c86229a0e8c34311a506fe0ca8b4883673954b204195832a2ac40df8b5103662c7c0e88b4d0d6e0dd484341d1832a2ac40d98b1f02d206fc5a883750e52005423089d8836706cc0df819503a2276400a819083a32c040df8b51032a2ac406284a727e106ce0df8b51032a2ac40c88377002a27640d992d4837f07440df8b4d03ba0b44a898b0083bb06fc0ca8ab103f607440ee92bf096907760aa885a83a3074459c8b1f032a2ac49748a5483a32c7c0ca8ab102d206fc95e837125b2072608d83871e0906fe00a89d90e760654558890714aa06fc59c92e9163e1acc360888f0ce2072442d860f0522333a0e4c7372596209c3e7812503f60e7c0738160837f1cdc00a89d9032a2ac40df836f07021bc458f41bf8e6e1cec0ca8ab103f62bcc3398b450d6614941828b1e832b07241c58195160206fc96a4195840e07240ca8b4d07161dac5a841c9832a2d3451482d107ea2c020cac38b002a27640ca84a7037e03ac7fc41bf920e0dbc7b8833726ea0bb406b907b037d06560758cea82c3207c40e876924ea05840e881948373546c1e892ea8367037c51485f10f42064400a89d9094e2d44558837716923fe49ca885b163e0b9c1bc8336834711fc3694191969a2d442eb8190832f048ca364191969a2ac45a88b4906ee07e4ad18ff90fe22d1442d88bf163d06363c080c301821d020c2ca5313ae01bc59441818cc619b444141578616004cb18413b827626520aac3872b7220c4307869106f90546028942e827b175c9a9412d95de0d0451e412993f606844af8a331e5e2e52022c4470049004e020801b008a004c007800d1a4a3ddcae0850f1c710456535965a8057010415282f9027a00ac76c825d001a04b4b50402b80820a8414082a506de006c0228013001e003408d8d251eee57041bc82f9022a596c094802b266a216a015d44d1a2200aa094d01702aa04a40a84155945e01bc4db412992ae273c0378a46822b010415283792b820034009800f1eee0a84140811b14922aa45968b1503fe255a015d2d50399006e0068013001e3ddc69280450082046c0158015054a513417c82ff00360934a9a81151a2216ea00dc2a506f20dbca268015003604a44c481e702d22e0c39b8400825309d413f85830496344403ec0a51839006e152838706f203cca26963b019e07cc0aa807d04ea09fc00d933d051a04a44c3814c825309fc26988a509961abc48f407d819e03cc65f81292d4201f41634129854e095ca2690c125d6207c40281291162132c32a933d098a0a042248add076a12120a7d017029e28aa015c041001a003c0098d2500560a9417c812c829f04bc4ab8aaf05b626da097c9cf05b62c72088d51906f245ea015c041001a04bc088867f02ae00ac22389e4805700340978111008219fc0ab802b029e111c87b414f802601140978041001a053c088867f02ae046c0078f77032200ac0c08185051a234433582ff0b1a16044de84452c1d060600e881909ca56fa015c00d0026003c7bb812f029e0104088867f02ae06146928045005606340c0419193fe26fc7e28a0c830306044be89ff134e26fc9748a0a831b0a3434a83e1096e06347c2847b0292270413a827f0b6208e20c6c3cb088e43ba015c649001a0454020812f029e044433f81570d2a004c0078f77008a00ac8668f7d214648ac3c38833031a0f8425b90cb045a195a0c6d0c500a20604acc418580820a8208ac24d0229055e006812f0026003c7bb90170082046c0ab818d05b657040c88335159606145d84191947a061454f418d872e405c0c689a313622674ae089b508d2180c0cb418da02e0cd44dd95c113fa06169a7895682af2e4c16d89f081230adc048414f801a003c0098d2509a5053692b909b10e104de42d801c825f0034009800f1eee3494022804100ba048415295c105f204b408a96a10eba3774094412da44e132a094c85b003a19ea090c00504fd047e2788870822f173c92f4115a21654d2088c2b504fe09d42c1824a807f01841504037822200fc01b8e5e82232dcc7ce41038be217b42f788072af103f63ae8b0b277903d6b278289059103c6201874c81c32d1cb0e8ff881171df4078404f8e02272201ac56507fd0096012804f23fa038483392c711d100960709067090e3b24012902d01ea11cc25b905300a205747b28035208a581c2f44035804a09fc13a8583000a3d940709067090e3b2481680f508e612dc82994770ace0a5471e95cf1b3e00d2041c27f000a1ab42b295ce809f09fc012c0e1009e231c822810301c211e40278025010641b42408ec90116010407e408b820641140708479009e0094041906d20ce120476489f5258e06ec15240838d5a0a544758ed50c7616ea012c0e1011612ec0818479009e020c00880fb004a00640868117029a3b2408a80a52d124114833848120da3794281408b81c2040c23c8473011603ec00c8111021a) (ReplayFast.packedGroup 6 0x75c004c29b201e170c3d48285228a00240158f07034e1ff4a2f9219229e11e40c5947122a100ae04081b680073e7401290c904c639049fa82a7227202048aa855d03ea1e043c1878d0e8e1ffc10c8fef22a606e49e9800305360af406e830306160794085802b03de2c2c17b4003810243247ce8e41004a098c8aa91390aba07d43c187470432454c01882a70f021e343ff8fef0b061e5402880a3074a0a7c807836f070a170c0449017050a021400180272d3207ac74b91508007000c6c541e5804a4c7c14d81d787264432066c73f0e41020607980b103ca033410493731f3a009413f827505661e043fb8081077249dc0dc80fb095e017c8ab9459229e189c22c845d08fe13547838c8922a1020615f8f9d03ca09fc079802521920acc3c4875304ea033410481d726e6093406f91390a8e01446ac81a7037227d4088920701010afe7ce81e504fe03cc01290c905661e243a982750162033410481d726e6093406f96ad227201446ac81a7037227d40889207126a555a066c1e526e603cc9e593c701ee49c405888fb2192274c13f9543110a0c3407d802503ca3e7415987890ea603dc066803126e6093406f900b227201440dc8d5922ae069c2938977211107960128f9d04ca00540558e9b1f3a0ac4864802501e602e47ce826522a2005405593cb03ea1e1c41985bb22aa1a542eb82bf0e9a23942b2811122ae079428742bf94ea19ac1c391f702ad0ade952876305d23442159c1f5056315748aa42a3846e4a82119c1ff02864ec432841b59f764a147e840b381662b348fa8e4e816702cc208965921d601dc68440b3a04e470c059805d005200140d68015241a59648758613223e08cc27385cb010e142c19581b5054508ceb2c920d223e43ac45380a5065642ac15281b504ca0efa059d20d21a2596487581b90166447c8698447084e56041b6849d090e08cc8658c53216e0e1c865850b09aa225c7be42af95b60b6c4df42ab87b60a9214ac3b124d908e62eb9322845b2a7c3d78a66839315747a2402f805e3a820dcc2950d5a160c0dc82750b7506e614a8583037107062a39280834f0574783400b8922002a08bc117054104460d681a70382044411a9513086e0a341af8537039104460e081a7070e335c49382a5053e02940888c168383069c0e0822d070e249c152829f014a055460b422d8382069c2c1824b00b60e1c493885729a21bca0e0c1ad034e08d4a8981c116b207261c391e88383117c0d3c1ad11ca16ec0d39675259a0e1c8fb830b0606042c62b934d0026221a0d6c015035a14420dcc68500b906b60d681af812601720d6d5c10b060a54002838b0c260054668934d25e24d7c1c3830a832f184c00a802102b50616240924e82c33dac92e8646823b2a3c08e8a1900de2f5208ec161023a5734578411d951e0cf41a08c5f01562fdc5f9816117f21cac08e8a8f2a66209c3e795cd0db22b845de9019030a28140b48bef055648720b0ca8f12f6058419e8c5f068202ac11c8bf682c30e2c5708a8f03fe2fcc39b85251ff2207c1b78371054a2ef4051816102361e9c1728bf706762e820c2d3e92a12206c3dc8c5f244e546416f9291177905de054822c82eb06bc57e416b89a200b443341458f5636c4185413b9f5e3f3c7b4840919b504e635e86bb114a2632029c0530d5200d2092d2d1253e1cf442f846f122d03fe24c850e81b703245968b2701b64d5c5e08ff881c32c9451740ab830a03fc05580e10f222cda07fc0ff155e038427181ff169e2d1c9f49509103a532493a8125168622fc58e8ca1126e08c42258559032d04969f4881b101e0ddc39581ff229250242079266815703fc55780ab168e4a6c96a8c6529920dbcb0e83772d7a546434482e72ad64d645a787510cd102ae0708b37168e02ac27e8b4301fe2abc39b84e32612038459b8673070e0c1458e951315fe05ac40f87b10ed2209c0ff8125072604e408d830905be0b9c587840d055e0c6209cc4e31136051453941258e6e072448040ab81fe2abc5a39309104e1f3c5a781cb01c253241bb881d24ea138c0ff850b117e2c74650893726fe08c42258559015503fe1c580ff163a240c0708b37024a082405c8177236256040e08139110904965a786b70e56038459b84e303fe13fc5a38b4302ea5a0c59880d12b0103fe070813b166d03865a384e30e6e0384a6495cd155e4ba49658b1d103e206ca8c8809101e03fc59f40e189c607fcae68aaf01c20494a8481b910e62d3c0a2c0a3161e46c4a8140ff89c6051439b92e9035a4c0458e8b43117e5322053c36f085a108c1f880251d8a186415880f325322f2419880a305364cf49de8feb0dba262405394a50a46207493a87ed0332066ca8f9425082e105407f86050aba0e8c00040a7814e3fe2158c4231d8a00941b7842d085e186415b82b1056a04bc98e8281053602b4ae095b72e22137c4db42b18846009430c82b5263a0a6c2118ec50986337c30c842f085a0fc404382b109c20aca15bd35705690ace5a38205004a0dbc15a93571ff21cdc0978525103a49d43f680e71cfa381420a8a15155e06ec70840ad81ce02b2158d1bb223625d426142a9801a005c11f82f2853b25345ef4291874219d213ec4c91ee509de8f28b67059e280a138c4d3075e13a4256426d800a4ef4108426185360c2a12fc6952925))))) (q (q (q (ReplayFast.packedGroup 6 0x134203ec0d10212011c02f811706f209d413f85832a8621d4150946906de57345e4813b006a1c9c2eb817d06d24a5a02fc27f002e01f413a823b172a017c02d827f2b9a2f2405180ef125203a4052911f03860cac92e9031030e067a023c2c1172a00e613a823704fe160c16086a12b6203a401a84d3008e349401c410984fe550c13a80a1021207840ec81e900b624b490088dd021e0604183410984fe03a413a95430b5616c4078801700be042402a81c282130a941bc827501e2017c11b827f054203a493240f1814209fc07482752a8616ac2d895cd0276092c0678883267a0604341804700220bc41818307053604d40868a17114614240a69714808f04ec38f88750026011a050c2752a8609fc2d8813b002a1a2411d80a081a304ec00a898f18122a5c084827f04ea03441a095f9180e1a2411d85b10143052c688823d05d221d48d882670526046405040d1802a5734574837704ea089413f80e9152e263c0e587c90f9a1f143d887730f7200a40788c0701a22ea4a0e8bfd023a0f3c5e2411d82d21504263811c81a31b640688d1081e300540e587c50f720ddc54b86950b1e1344a8c80f08213005454b80ab00e62f6a078d22701a340345e240cb81a2032c084882d01e1042606880cb1e9e09fc09d801502120cc4095859f04b617e2095c01504fe04ec0658f4f01a2042419881e68213415c80a40d184fe00540658f4f0156573412c86950276037c0688109036e04ac53a85d7038d04ae416812a836f0964ae6827f01963d3c0688109002a0cc457a812b8d1218ac3a6812b2465042600a80ab02762b14882963f0bae1fd2068c0cb0d42167c12d83e10e12161446894f6819709fc09d8215019652bc60c858d277a24f43ae84bf051a54e40db88d10ad5032e12c82310196033c09d905704fe573408482630cfe0342065c13b0462415c13f95cd04b2032c123824500b64824068c8db1db2380a065c259046204ec82b80cb2b9a447c06881092412236c6088e028197161c29e813b20ae005412192a500b6447cb9e965b04ae03bc19540a181960282133cd7301ba011a118c23104b2573413f80cf0212098c33f813b002a3b64150884701560a0456e89831f62181c64f8983223e5cf450483c708221354903948f09c245a48ad88971e19098e09d911f1252282498e818705020a6c76c8f1882130854ae681d9289a016c05b80b110ea35cc33e8109021e48c41804231842a079e09d80c91306573413f801d04c630d400d89f503ce2c1c25184cb2ace25ba0f3c259002a2e0c39b95cd1792149440e92751312032409d826f01561fd436b823100460de40f34263802a09fc7f5813b0192057400e41c7a0f23f840e3904c84b319ac1c5838702ae0e1c10cd1f72e41075e07488b082d70cd45af414599d629440eb8b2e8277024c76c80930d0a05ac45887ab02761264a29836c827705ac0498685116226341d9827f0f56447c024802d2e760fc400a80ab0dda037c20d91db0432096448b87230d2a281c0a2830728a641741b782df1792098c8f685d7156636ec59082d1069e4a2c09d4263882647448c583ed164d096653a81cd0bae1c9c103841282d701243d591db223e00b4049827f0836037c269816b0932216c76c8219a1fe436c9238a5c8413165c2cd81be83cb001c74941d783fe4b0a0dbc34d0b3d069e185829f0cbe00d208bd639020f21d415241058f56000a07cc567020d022613f81be810b07d4012408184ca0092015c7990521006670790f480070214001843705160f84040802b057612dc8a780191c520f741868f9d22ae009401882650ac2087c3c080f90112432406e8f07034e1ff206ec01312ed02268ab8627211204141714019800602141f084b7229e10dc144828b004a020401585812d5a5a8c1f18fef03de0064110825922aa0bdc8648f9d21120c3c1704081a192000c1dc808501124c74145828d086a17ec001802b004a09d47ce82b103ea1e043fb858101020084257805322ae045c93b80fb01ba042c0869089229e18a422e84d50c79037613a808501124c74001802b1f3a160404080210bf60a3402980dd22ad045e001802b0b0202040108085011217ec98e828d00a6455c13a8f9d004a006c06ecf07034e1ff41d7914e8113000c0158085054609d2042c025010200ac0018085000a575c00190c9004a0204042827519ae00840d380130772489c69682f90f2d02169de8554805718640128e9b22a609fc0158024801317ac92f4003804a002400191530c323a6c015c0ab04ce3e72001c0250102000c00482b500ba0024001934d002e00344b08751219202040428535005622aa042c05d0012000c9a68017001a25843a8929f0b064324040802105d6153408b802b81d602f2004c0030012028c92f82a1022e45b2004c24d22aa3e742ae80250062087c3c388330f021e343ca878b041a00ac00291390006020472f808506de0a6c80785c309063fbc86481b922ae022436786d10daa00248a882ad037a03740db827d03ae193caf941d78d2a0e9432d877f0af20d9c3b6951f2bad06de367865281bb12742438f07034e266a044c025000a020408888ba810b443486483930049014645380a4805700948a991391d3624147ce4003800639048aa90c91f3a09fc0dc9157004a0acc3c0879504ea0ac412682a70222) (ReplayFast.packedGroup 6 0x43dc40586d71b4243ba059c05700920a7c05c801f278e028400a80ab00060ed40a480b311a60a243fa85d723ee46f2059c0150172007c9e380a100060ed410c814881430324b0d8dc911910276287835b098e0332048cd2d1831022e024800280e7007c06f8fc30d9a45e202fc01f019e03dc0f98015015602e40518a2f063e29446e48523148e5d0c40e4057803e0092027cfdf0d31012e059801c808f0e044cb402980660eda00fc01f28ce007c1c3802880731a5c0df4029ab9a055c10c801f8072007c15280b7053e03bc014911f27b608dc169887f060100a601c801f054a02c414f80ef01da447c014827501d2160c0d3808b0436015c67a402984fe007e02780cb2b9a00a40238a2f003e012c399805f01d252dc9ac881d11a62114894405f95662f2400a89890ed62a8a023c05f0b22011a02fc0cb009d011e01480472b9a2f24025801f00be234c9e98b030fea1e3a02fc029008e013c01c804b003e3704581805f2c721a24154814b1a220ba40834047803e0ddc9f48821109657340278bc900961ccc2eb95a10dfe011c304404f8052007c0ca8039009657340278a5721020944a9494b90fea234c40f83370ed21ec443082e704662c4a027c029003e065401c95cd002a013c4698377145e25341a094b91312207c19b87690f62218417382331549013e014801f032a573400a9529145e542496492d51fd6013c0af809a809f007cae68029012100e61b795cd179200e400f804b00520de4027941100e502465e481952a52340c5174039809e0dbc014801f0072024452b4039809e0dbc025801f04fe16446e0809d171a2a841608bb30071027613f8591009e57345e4836f003e0054a94822d05821ba401c4073813601cc5e795291501026e5238091aa520652039c07315ae54241fe92d50582563a039d529146a542410992d505820b4452d404fab9a2f241bc836f0096007c027809b2a124b541688d030122028413a807314b60cd45a94091803e0dbc027809b25aa57345e48d0300960b44188950906f200a409d8af701221a24154814b1a220ba443a95b104cd026e02795cd17920de41b7801f009600a404d9411154d026e1b7804b003e573413f80a104ea16440398dc1156a0c54518404f86de012c014801f2b9a013c559827f04ea1644039816e80bf29d47fc404f86de012c00f804f00be09fc05082750b223704039807d82d6299a039c27f01d208dc99e923101e1017e1b7804f06f2007c0258029121629d459086891b761fd4154814b1a220b7c174834f10ea4d3a027cff9003d012e014801f2b9a00540558bc900960dbc1bc804f014201cc02f8a9f062a2ec2039c16d1ff1017e00a95091a062e4a027cbc9002a3fe4096804f1a06005453e95291795013e00a8a9f2a523032025c029002a02acb1c82a501da03bc05b80b1053e09fc13a8583009621040c188bd013606e4181404b80520054055827504fe160c152829f016202dc07780ed0146007c39b95cd17922b5449885251ff2207493a804b12be04b4160819902c622f2025c27504fe0a7cb1c80a1115e0772014c05f0096007c01487372b9a2f242928ff910361ee4027405f809600a4ae6801515aa1ed49ac404f8d42093400a833318ca0cf434482a9147a2a7c0a58d1124120b7c67f404b85ae007c6758029223e17ec9ac82d7003e57346bb92d48053007c0148df72b9a007c014804b05ae0cfc19e8a3f25a9012e014801f2b9a012c16b833d009e299c7b08a30809f012c01482d72b9a2f24126801f0bca46b496a8a751aee1a241bc82e72d7a1d44065404b80520b5c00f80290e6657345e48525104e1f3cafd4029809e03bc0ec801f002a012cae6824d00be032c03e874d066601cc014407d8b6e29a49a6405f802a2f8c56d8a85067a5422027c04b0196012c12680150b6e03a412e929f277a15a4344911f0d5e0272025c015049a007cae68c650052012ca848aef13122532025cc0d17160b2c4a64029802a28f4a848a9e803f007c0148b4b153601cc5ef4029803e0344ae6801500962ab41bb8029009e47b40ba404f803e57340258aad0052072c3e3884506ee034402792f311662d02027c04f0052007c02595cd155a03446b58b1b26a20a0498e8144809f007cae6804b155a00a40e587c50f7203445e4801517064f4c58d938d05020a84051813c8053007c02588fd005204ec00a81cd0d12013c5c182a902961d34688824105d221d4133800f052e2c2c46881d6809f007cae6804b155a00a4068801520321f2c42591ed008e182a025c0d12b9a2f2416b804b009e0cf451d83770365013e16b822b1799012e2eb80d0808f16440654029ab9a034400f80290a32005402382d7155a06440e587c90f9621844258b2704121a7c2eb804e808f14645e48015008e012c1048598808f2f2428c95fb0dfe17742f28047170a4d6499e8bc705024d4457540478a3220442ce8b26805314645a58aed18160b5c408857a803f0344ae68bc9002a007c54d8029170e3f8c2f28109181609fc1a083528053007c54d82c1008e00a45d6401f81a2573400f8a3b00be0b040238ac9005309fc13a8335046e00a4078405fab9a28ec5e48015157a55ec2f2805f15d609fc050859115920cd4025405f94760d04461401f81a20424023827f2a8609d42c1805f049601f4008801f1a5a)) (q (ReplayFast.packedGroup 6 0x1a9435585c711a1029e3b38f47060502867278e2303723a142968787106602742b183b301423914181944b08f205c473f810d037604fc00d8024814306e47428e4f1c4614b43c3883305f23964711809d1d061b5c1e583e7081639f423c8e73092e138473f409d813a388c74288a91cbe15840538e7d016247f4708895b01421e043c387f710660d92053ce85015e029a058ce85014f3a040538072815f231c72f40a78b2222a40828e1112b61e043fb8e5f014215843c3883306ca39f41068e7f024e39cc74183a70b82308c1d784b71c5e11cc2ba93a11c89028672f84991cfd02763428e5e812329ac543809112f2005402b920f09b6563424992d5014656f2048c0052a09020602b8e0280e7015c012406b9fe2015a033c01b04f5017e0b483712e05015e00080570242017c0358f4f01924914140828900ce253c90a81db03c6008402e8895070a4eb4a29406b8192015c090805f04b648540f4802100ba097404985672606274452490a525ca2792033c0c900ae017c2f893b7035e33e202fc057019201ac02f806680d7020402b812100e62a1c04881b909a601ac16a9509192e2aa2035c6cf13a2325c03540918d9e015c090861900e62a1c06485f1223e3b6406d408180ae04840488a0a80e7015c064873d25f2032402b85f1024200842d385ad114e056c0fe806700e603ac04e8081012102764e8833d134d024616a8b268103015c09082d515524e5458a407380ae03242f888a7004216b42d388a302b601cc263925b223e4e5a039c73d2d3a1414906807f2471019e02b8121165a0b54508405f8be233e40dc811080af008406490130122080c16d807300be02740508be300ce1ee43e2928f015e0a34058805680cf024416d90130192029c0338d3f015d019e01080c92026024416d8081014e01cc02f809d01422f8c03380afa79a533a033c6b705020a6c9c6835115b60b7c0338300814f0244039805f05b602845f186b7013a0324057835505024c745e880c70192404c048807300be0b6c04e80a117c61adc05782030e560e6c3e680a700ad02be04882db00e6017c04e816915b60e1440140a783aa0d540a18281279a2e62040c09105b60324809820300e6017c04e80a117c61adcadb82af010202bc5cc80a702d21cac4b48965049a015ca6781430736390c70d83d70f9a0404a1d8123031a0752057c2351a9e4f341948bd10502050405740b1a99e093ca8294c51149029e054809081430e1c152838b014d02761b9837117c60e2c56d4091819202449e989fe81230244157809d141a028405180b1027a2842058c0a10122029e80980a70ce219ac36140a7870e0c2c00d957c81430284ae08a1081430244157809d1a06282a048d0130192008404880a113fd024633f80bb012102861c58a1106e61adc50685d700ae027480980c90142006c098871f0e2e20a407290ae81430e2c50883730d6e0e1402b8a0d0e6a027480980c928a60c0432482df0db6324443683350f7227cc1a88281279902760ff805681230a241bc817f03f6034a040c2df06e205a4861942080e70de442c80c880bf0b6c5db4057950a0b6c4d340538dae0722028c1852b29000600f80f3003e0094000801500a23b14a52827f01550146000801f00a20a6c01280b101720054981908f1f861e741c680c91f560a540dc88a70b7602945ac827502220ee44c884bd0139014602881b9003e009402980c9260600047c980b9053e423c14484210222236a029c01f00a24c0c00080b1017200547d5829f211e3f0c04382950f3a0db445384fd09a207c41c44051803e00047c9802501723b14028804929e9014600f93c704fe0282000c01f010202c405b801f01be014c14d80010bce000c2b186cd00ae014413a82150122335a028c01f00a60a6c00085e70006037c2b186cd00ae02c405c917d139a01cc3ce805f2dc61014028827e80bf007c0e084e122ee009413c869507b20f2c8bf4057803e10dc99e931d22fa55a44e64001803e014c012829b278e005406f80572606000c2b186cd00023fac02f843722f900060298057017200542dd801f004a4c0c00180a7076a05245e480df0ac61b34055829b06de028c000815d0166033c21b93f7016a01cc78a8111240d02ce4c48b83062e066a000c01500ae007c02980252606000c05383b50ac60e8c055829b06de02e405180b317062624b0f954b02ce059400040b3803e10dca6f40a7803e015c981800307f21e243ec8563002a0d2c2dd80ab279602e40518a49155200a415b80d5164d015e00a80ab003e014c9e580250092459c02b88f1299a0adc5434057803e000c00a80ab004a0a6c05883ef1fe2410c2ca91c1086e029cabc85d7277a0a3c47184bd0dca2c0a029c0b1003e005406f805700a602ac059801f207102ce89293030b7616dc00181610c8e158c36684e7222a0a54453405380ae58e405880b7003e005406f85e7004a000c2b183f90d9a1e043c291150fee1e9405982750b020ee414f864724ee12bc2e78407052a03ec02984d508d644ac8f191228167583c81c82c480af02cc05c80b700ae09fc0dc963080af02cc13f80570166179c00f800308f218141f583f90f021fdc01880b1017202dc0dc82750222032c8be91c507720ebc93b84af236e03ec92a40cb803e11e406591f72aad032e00f839321e2) (q (ReplayFast.packedGroup 6 0x8bc055403f807e06e4183403f8372014c01f830305360e1498180df263a006c01d86950c1a04fc2fb847913ea10f402b88a92b2a08747d540538cd60e1c181403fa3fa0a8414095b70cfe046c01d803f04ba04ea01fc2a1051656dc33f801b01c600fa022c2db019900feb50884718ae036cb508583034a0624453849d023d00ee39e8543001201fc1b185ad032e184c01d86a70126229c07d805d01da0a84145828d00c256dc098801b01c6036c1b0403b801201fc1b186130372065c2d685430e7a1a9c04988a7007603b401f4033a3be0102018c85b06de55840e84005a3fa014c8fe8031000a47f402e84d30266160c26880db026a005c48e8153049100c6002925f24ae00c42d385ad00ba06c4081843f00a900c6a229256805f00cc018802e800300040224085800202120a2c0012af904e600082768043008409c4141800209c209ec021030504be000812e827700040a74129800204a202ac02100a904d600082b8826300845d5412d80423dda095c0010985049e000827c82470004515411d8002289208cc0010d01044e0008112822f000445d410f80020efa086c00123fd04260008cac820f000490941058002064a080c0010fa103ee0108c8e81ef008446840f380024d7a078c0011451009e000802681df008445240ed8042228a074c001056903960008a2281c300048ee40df8002320206dc0010415035600089aa81a700044d840d18002277a067c0011395033600089b68197000450140c98002273a063c001134902f600089e6817700044dc40b98002277205bc00113dd02d600089e8816700044d440b1800226d2057c00113a9028600089a0813b00044f64095800226ba048c0011365022e00089da811300044e2407b8002267203ac00113d501ce000844280db00044d6402180020082005c00b0079019634381ec802b00540dc81c4802b07141c58015070e0aac088805c80b3002c02c8001164e282c0368a8280b3015c6758059001600245438197089d0166005805700ca01cc00080590016015c39e868900ea06c4358866f25aa132c1b9951914ee0cf458a407580ae33aa039c057000201647b0800b250628dc19e8cea80cb2a1c67540599422002c596806d1511002e00581f900b22f9402b829d1511002e032872b00b2024400a805700e6028c00593d319d6015c03a400b80ca01ec02c809100ae002c1b9808880171cac02c8091000a09342ff8057073240fc0058f5d0f8a15440ef87830e8e16842b8856f07e602266758bb480f707e402c809100ae0e142de407383f2016404880572b6e16f2032c0590122005402b8377203254243e6875f1415016600285ff12ce377201ec073003f007c223400ba26600f488991270822002c72d403da26644c4a638cb300ca44b4093800680471d64011400b876644cc003800b00ee008a005c01f207a44cc8988007012a345417a803d0ab60164005913480b359347cb400b801644b423e83b70fb61e2c0fa8f968083447c0044019a11a11ec2408f2a801318640dc8009061600241528619002a00640018059144a54bc04a804080b3005451291bc8083010400a81b1017900668fe8618801300640098009237a103c8cb801900f617aa00cc00902f20a6c012808b0766015c1f59179086e4ef402e40098c32006400493030005002600c8961004a06f400480890c3200541d9856304ca07d43c087f7013a3cc420581b91e4201640578cd109aa138479581730c4e181422a8529249d027600a82548033002400c86188013022475381050766027403d8008813b02247538105002a0e54b1540898c3202840448fc70033006404e40898142046c30c8015037a3f1c0128cd104ca43d40dc8049238a000c24a808928b245f2050c0a1053606f400a8cd10c3205e4024805d0b064d341249699263a5a8c74b40afa4ba21ac28540a18c32004c208809da922000a00cc619000a00640dc8df1002500661d9807b00260174136809d0822466c92b8893003213840a38604813b01ec1d9805d277a004c20894e080f701ec30c4085a5aa275203dc005010a2584b4c8ca701f201ec90a4085800a000c00a8013276e19fc01295b701ce35ec20882651309014eb4c800500ba16b49cb81248077001402e88ed253e1cf48dc403781c20cf416c401380263a1401d81b90c31004e01d809d1c46158c00983b3006e014c4a18e81010a1e243ec802907d606b48cd92571cd211c44a585811cfa5b340d487fd240e3842042c09d1c46158c04240538c9200ec7118013013a0ecc0b88e4f00ba02841d78e68806f192401d8e830bfe02741d980371c46396402980af0b82170c0b88e731c661c2c73f40af8446014c3c3852f06b900ee009803b004a029e00095d681430fac0a8403b8076029c012403b814202741d98013004a015c1f084c7096e00ec0b881b92a21028601280a1014f015c73483eb01390286050809d0766015c2dd9510814302747118563076600dc126821f0f021fdc02b83e1095e12dca888e7d013a0ecc0dc8e8502e20a944a094551c220be472240898902157c1f5924b1b89004e00983411c9d004e04e83b30066388c727815d04d238440508e812a22022473f82ff03763a140c78171002627d2044ce81013a0ecca888e231c9e09a40198cfd1cd248942b689432c72029c0b8925f0112) (ReplayFast.packedGroup 6 0x26004800d800a00ea004c275003641540a24007800a007a000c001000b001400380151c9a048471b8035000a00b401940078012001400a8121000e017400681e50c2605f401a911f1c1a023c98e82a500d6252c486828b065a0e44440400d802a0014003887100ba0024090859104e6447c706805907da0fbc0148227183217640328038800f00240498005001a001c026911f093217bc26c8011239900360168009000a005400681b5223e12642f7843903d25c54008c4d709a6022c7eb400d824209cc3429235002a1eac8ed802d0012024c00285ff104a1e0c3a3801118ee462c8c9911f298e1a5c02991df001a06fc2ba858b1fe500460048093005a1a1400a87ab23b609cc91a8121002e00142ff840f120a45d478991710d2e2334a638499196606fc8b780110a6e1cf4a7b92a6802f002400280150242005c2ba85731c5a08a40df911f0e7a477c06c4017904a1e0c3a380150bfe014c2d083ed1ce1001600e80370082005c2118121277a0074002875d005a10bc0dc85ef263e4e5cb4c8031010d005e00e8121008217bc2c182110126005c02c929f2d56008c2d68057002a0144b2d4017803a010410880930b0617bc00a8121002e4a7cb5580230b5a012c028c12110b5005e0908041003a084404984270b0617bc00b931f1412027c01185ad2a41005e00e80410422024c2c185ef002a04849a68017004614d460e402380aa23b200ec01d00a21eac342830a803b01042f786170c321cf40288015003a015c02c8114803b0104213873b00ba01c42f78121003a415c011803526ae03ac13788d280a30104090836f00a201c403b879314123b64033808d003901de0288071002a048401a80770e7a02b482b811480ef114c02040718082108c30c406782420202028c3851db201041b780510bde33e407f4051824201040048423010200542ff8e6d00a2039c0954051810a4b540548aac80830054370403780ba024c0044031a7ea0904a6081408053397400ac01500fe1cf430d8015005216b409087110be2049404b402986c600560208121150e00c4014804101d6005405181210012216c01b81010c2601c403781bf00a21ddc3988377203222fc9b0935d0f8a291c89d87b901490106018804909a611e481390351eb6102c9bc902b2c0a01dc8164031809201740148583024200d40dc803103d60a6c144881323d100c609080350be24bc401481b90092017401880eb00820c940798306808300a402480090372048401a85f125e2017411f806704c2199a018c04900ba048401a823f0be24bc401481b900ae00c474b8818806300d421b890d0536019c18540298092017400a81210bfe1864014803500824c7402b829b05123b64095809b00620074037875919e227da04dc75d026d00c60908029006a17c497894330092017411f80672cf2005405180eb0a3200dc0188ed905ca4dfc04d40ada0ae0162014c4d1286659e4024805d09a611e400a8121095e00a43ae893d00b258fc0758031053647dc81d40298242415c02c8b9b204e40d481990290ab60a1c01440a58d6e1842045c66b0e7206b435a407380e619ac493407380e619ac377802b000101ce0158a130001014e135805280c30b5c030406b802e088202dc02b01e1014e2a9854880a302c40388a56808729cc0e9851e807f0144001403b805616ea01ac035059e00ac01f803b01d206e42d180a500ba4a7c9a694852ce100fe01a82cb133e03a201ac0351db200fa01ac02b0086027401f803b01d20cfc02b81ad016e09749de858301f2342401a8ace80870b5401fc057019e01bc521403b8056014c01d804302d2016c06781f7070e00fc89d81768087014c1c280428077014c1bc803a80b70b3c0158053070a0e1c080810e80a70b541658387070a00ac05d80b7013a0cfc0e587cd10464fa405a404395460b3c066403f96060b3c045403b95ee0b3c064402b807603a401580530cc619b40ac83a08057014c01f87110056096c02182cd01ed010e01d803f00a600ac38882c3058e078c0ed81e908ca3d3c0558ed300b6374c02180ad0212533202dc03b00564f6c01f8f4f0e220b1c0f181db078a0b0c0f484650156015c8798a4b02120734763873327c6507a015c03f00a600ec05f802b093e264c21e806a805702fc015803b00e5011602280aa80574f4c06b8053007e016c05f866d0c6e1c4401594ad0195035e01f80530d8e03dc2c680cb8d0a01aa05fc053263a0a3405f825301ed02fe01d801e80b700fc4fc405380a600ec01f8d93024622c476c80ab017e0c0c18582df0236006c08580fd161638ec443828900b604bca3c811901960dacb8a40cbaa92011205fc03b007e3b640558d9302460de41c2812f008a2f2401d80ab1a060182029c03b004e00fc6c98123116226343d68f4f05860b1c07a80ab050202fc0f480d7025e1d3435b805306de0e140228bc9070628140a18b0c80a70c0c06e830a807f00fc02982f9053e00fc02982f905fa00ec145828901ba08840f791e880a7014c065829b03720c2a065c03f186200ec029930306160e1c091931d007610dc02b911f0e8a53842eb80aa80c30b6c0574053807606e4185838702460dbca29867f007e0b7c5e4802705420a0402982d705aa032c35b8351067a30e2029cbc9007602ac022803b025e2814057803b025e)))) (q (q (ReplayFast.packedGroup 5 0x54022894d14cd007e04e8015016e0e2c05d801d0e5a0084ae080a300be034409e80b9070e1cbc0164015802a027400e85d7005a0d040384015802a007c02480210e264d240d0837316d20b9c14182e5035604b200ac015004625340144023802a08142eb823919d61a5c027401585b601240c5803706821484a948201103e0dbc1b980230ed21ec443080590466546400a404980922b0400b82db129a28c2024c0a90a3a3d8416d801f0087006c0108379054a04f400a872f0051010639493f10fd2030c06080a927e6010c1029259103a1fb440f88090bae08e4b8b804f0832105c1f786ff0bbe1f5424087d30fb6063c3a187dd0fee1d54325883707f601e4a1888cb09b900e61268020805700241854021806a0002007c56700a2003c13a802a801f159c01c80f9132647ec00791fd03720c1c02480410b06014c38e80211262229a01cc0930ace03e402091fd03720c1c185803900a7012415040398372160c1ab83d5004200e44534009807609fc00380088077000401a93d300ba014c01d80271db202bc064952906e204141c580cc80bb0034000405385aa0b6c02a402b80560002023c03b000100f60038ff0804300842e680ed16ed00b603280b1005a0254399805d00da001c023803d086a02cc2f181cf2a26031a023c065016201d403d8113005a025429188270f9e00dc0338ceb2686011c0298155018d019e016809500ea01ec08980a1006e5cca023c065016201d403d8113005a0254291881d24ea206c407805d00da01cc335804706de031c0bd8e7a80cb00b403a805d0d9e175c285806480bb025403b805d016201d403d80371ec1017604a805d01aa01dc01b807f00ce4b5203fc25f012101de03b80b125e6031c03a807b022602540168523103a49d41e48e0480ef025403a810d00f64bcc68180c680eb01d41c580b080eb00b42eb8075103a21143e080c706fe00b405085e5006e1d8404a4075805a53ec04a4071800e43d2035d407063a356c2ba820e80cf0dbc0394065800e46f202ec4fd0f21016e1c2829f071609d4adb87ef0532098201ec087042d0016002803c80b3001409c4055800a02aa029c0050251014600295ce809b0014093404b800a2d62022c005022d010600288e48077001402d4027800a009a01cc00527a900de00280a6806700140724031800a0382016c00501a500a60028a62804700145c0401f800a2e2200ec00500e9006e0028b66802f001455f4015800a2d6a008c011000a0b5c16a8088802300140224009800247f40dc800d0012495c1528275022206ec9034009801a015c8fe800905360474008827505f22642008d2950005) (q (ReplayFast.packedGroup 4 0x31406081550f621dcc94e806b161900461a08055129a54a4389803500220dc4a8980c8802b009c000400b802e002c00a8a60802f002c00a80b500de2dba00ac01f0029002e01180170042006c00580bd030e0de436493c301de09fa005c029040e002c29188270f9e005c010862d0db2007455a83351461007600b80210db2002c01483472d6e01f200dc029040e002c291881d108a49d440d880f002e0d1c1bc802d075a007405b80bb0036068c36f401d800a0074005800500525adc0378a66805b0014014800b0cde0c2c08d801b00de299cb5b8a30803702dcafe80ba802f00a400d8016805302d400582db000100760378a3080370e1c016400b80520074010806f0015005e00b80450001005e00d8031006e005c00e4037840e006c35b83732b4100c600a802380460eb41c2836a804711e402d8020802b008c00a4017a72a005a00dc01b16d200c40118b648063006c00f8b648037006c12c8b6a8037006c5b280d1040a1a5448a89110072175c02c91ad0472010402785df0bc22adc2a9838506d6296c1d6806f0c9e4f3a00ac015171900b6039801f803e00c41c58ac1005a06840aa92e716d100b600f803119d5007e1c5801f005a28c400f802d005200dc96a871306e229640aa8a5a805b54a41a087130716005c1b880428047) (ReplayFast.packedGroup 3 0xebc01f401f804a00bc10f87871066028c06f801f046a10dc85d95950c4252ac02540218cce0e1c1c283790146011402680590a3a00ca00fc045009a016494887bf0ee601345e49712803b15ac13f803d277a1d7449e82eb0699006e13a80108027004c00ac24d00ba3b62009c003000a00546b383b50002001c009831301ce1c52001c0070005005e5e48033009a01646818044802b001cb2c4011802a00440ff801700360d04023401b80aa148c41387cf0c5a57ec7fc8035020e0dfc082401780aa01840004011870e0e2c00a805500e606fc1a08011015e23fc5568061033a018c03480a901323b743e487cd03a6))) (q (ReplayFast.packedGroup 2 0x14001800100120c1a002c0090002020c1834001800a00040078ed900210016000800f04fd000600480050002000c185400584fe06e4015800180120002001c0111db230446c2400185f6001400a801b003a000400680030002004c14d80208007006c009801d02220a6c0018d6705be0de41c2801f0032) (q (ReplayFast.packedGroup 1 0x6e4000800704fe003c185826128a60de41c3802500ae000c00580048003001c13f800f0001002e1538016800b10dc005400180023c6a001cfab0003) (ReplayFast.packedGroup 0 0x1d800904fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35133 : (runProg 6 (evenMask 217) (s35133,get4 s35133 0) p35133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h32 h38 h40 h46 h68 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R Z7395 u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R Z4845 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),(R Z5863 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,(R Z6711 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z200 1),(R Z3958 u112 112),Z7578,(R u1 Z200 1)⟩,⟨Z1023,(R Z5001 u76 76),Z1023,Z1023⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z7019 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4240 u112 112),(R (R (R Z7683 u46 46) u92 92) u118 118),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5220,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2384,Z6326,Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z7126 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4684,(R Z7783 u46 46),(R u79 Z657 79)⟩,⟨(R u86 Z1535 86),Z5496,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2623 113),(R Z6554 u46 46),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R (R Z7230 u82 82) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R Z7491 u88 88),(R u65 Z29 65)⟩,⟨(R Z888 u26 26),(R Z4894 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2002 u40 40),(R Z6036 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,(R Z6909 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z244,Z4044,Z7611,Z244⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5056 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2177 108),(R Z6184 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3097 u44 44),(R Z7043 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z466,Z4352,Z7709,Z466⟩,⟨(R Z1367 u31 31),Z5257,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6398 u88 88),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3263 127),(R Z7145 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,(R Z4736 u76 76),Z7805,Z703⟩,⟨Z1659,Z5635,Z1659,Z1659⟩,⟨Z2670,(R Z6586 u46 46),Z2670,Z2670⟩,⟨Z3542,(R (R Z7253 u46 46) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R Z7522 u88 88),(R u65 Z66 65)⟩,⟨Z961,(R Z4920 u76 76),Z961,Z961⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6075 u40 40),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4110 u76 76),(R Z7640 u92 92),(R u15 Z302 15)⟩,⟨(R Z1176 u88 88),Z5100,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2225 108),(R (R Z6219 u46 46) u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3154 127),(R Z7084 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,Z4464,(R Z7739 u118 118),Z512⟩,⟨(R u32 Z1413 32),(R Z5303 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2532 113),(R Z6450 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7171,Z3317,Z3317⟩⟩,⟨⟨Z719,Z4761,(R (R Z7830 u40 40) u118 118),Z719⟩,⟨(R Z1762 u100 100),Z5692,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6622 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R Z7271 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3860,(R (R Z7544 u88 88) u118 118),(R Z139 u68 68)⟩,⟨(R u4 Z980 4),(R (R Z4962 u76 76) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2112,(R Z6114 u88 88),Z2112,Z2112⟩,⟨Z2994,Z6995,Z2994,Z2994⟩⟩,⟨⟨(R u4 Z354 4),Z4184,(R Z7659 u92 92),(R u4 Z354 4)⟩,⟨(R Z1256 u26 26),Z5175,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2326,Z6258,Z2326,Z2326⟩,⟨(R Z3203 u46 46),Z7106,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4572 u100 100),(R Z7763 u46 46),(R Z588 u44 44)⟩,⟨Z1490,(R Z5444 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z6495,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R (R Z7206 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),(R Z4803 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z5786 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2811 63),(R Z6666 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3645,(R (R Z7318 u88 88) u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7422,(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z4861 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z5870 u112 112),Z1923,Z1923⟩,⟨(R Z2880 u40 40),Z6890,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3984,(R Z7590 u40 40),(R u1 Z211 1)⟩,⟨(R u86 Z1051 86),(R (R Z5020 u76 76) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2164 108),(R Z6156 u46 46),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3051 127),Z7024,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R (R Z7687 u92 92) u118 118),(R u65 Z437 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5239,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2397 u112 112),Z6346,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3250 127),Z7131,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4700,(R Z7791 u46 46),Z669⟩,⟨(R u90 Z1545 90),Z5506,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2634 113),Z6559,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R (R Z7235 u82 82) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R Z7503 u88 88) u92 92),(R u65 Z34 65)⟩,⟨Z934,Z4901,Z934,Z934⟩,⟨Z2009,Z6050,Z2009,Z2009⟩,⟨(R u49 Z2921 49),(R (R Z6915 u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4054 u76 76),(R Z7619 u46 46),(R u38 Z262 38)⟩,⟨Z1130,(R Z5063 u100 100),Z1130,Z1130⟩,⟨Z2181,(R Z6195 u82 82),Z2181,Z2181⟩,⟨Z3108,(R (R Z7049 u46 46) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R Z482 u26 26),Z4364,(R (R Z7716 u40 40) u118 118),(R Z482 u26 26)⟩,⟨(R Z1388 u92 92),(R Z5274 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2511 49),Z6410,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7151,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z707,(R Z4743 u76 76),(R (R Z7813 u46 46) u118 118),Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5647 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,(R Z6594 u118 118),Z2680,Z2680⟩,⟨Z3553,(R Z7257 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3827,(R (R Z7527 u46 46) u88 88),Z88⟩,⟨Z967,(R (R Z4927 u76 76) u100 100),Z967,Z967⟩,⟨Z2083,(R Z6087 u46 46),Z2083,Z2083⟩,⟨Z2965,(R Z6972 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z4122,(R (R Z7645 u40 40) u92 92),(R u15 Z320 15)⟩,⟨Z1181,(R Z5123 u112 112),Z1181,Z1181⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z6227 u82 82) u118 118),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z7088 u40 40) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4492,(R Z7744 u46 46),(R u15 Z531 15)⟩,⟨Z1452,(R Z5308 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z6458 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7178 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z723,Z4767,(R (R Z7838 u46 46) u118 118),Z723⟩,⟨Z1771,(R Z5704 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R (R Z7277 u40 40) u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R (R Z7549 u40 40) u88 88),(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R Z4979 u76 76),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2121,Z6126,Z2121,Z2121⟩,⟨Z3003,(R Z7002 u40 40),Z3003,Z3003⟩⟩,⟨⟨(R u4 Z370 4),Z4202,(R Z7664 u92 92),(R u4 Z370 4)⟩,⟨(R u90 Z1264 90),(R Z5187 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2330,Z6271,Z2330,Z2330⟩,⟨Z3219,(R (R Z7111 u40 40) u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z621 15),(R Z4579 u100 100),Z7767,(R u15 Z621 15)⟩,⟨Z1496,Z5452,Z1496,Z1496⟩,⟨(R u113 Z2575 113),Z6522,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R (R (R Z7211 u46 46) u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),(R Z4809 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,(R Z5833 u112 112),Z1821,Z1821⟩,⟨(R u63 Z2826 63),(R Z6690 u46 46),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R Z7334 u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7450,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4867 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1943 38),(R Z5899 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2885 u40 40),(R Z6894 u40 40),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z4002,Z7596,(R u65 Z225 65)⟩,⟨(R u86 Z1058 86),(R Z5040 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2168,(R Z6162 u118 118),Z2168,Z2168⟩,⟨(R u127 Z3062 127),(R Z7033 u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4321,(R Z7693 u46 46),(R u65 Z447 65)⟩,⟨Z1344,Z5245,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z7136,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R Z4712 u112 112),Z7795,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5594 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6567,Z2647,Z2647⟩,⟨Z3501,(R Z7239 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3773,(R (R (R Z7508 u46 46) u88 88) u92 92),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4906 u76 76),Z940,Z940⟩,⟨Z2024,Z6058,Z2024,Z2024⟩,⟨(R u49 Z2930 49),Z6937,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4076 u76 76),(R Z7629 u46 46),(R u86 Z276 86)⟩,⟨Z1141,Z5071,Z1141,Z1141⟩,⟨Z2203,(R Z6200 u82 82),Z2203,Z2203⟩,⟨(R Z3119 u92 92),Z7058,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4432 u100 100),(R Z7727 u46 46),(R u90 Z491 90)⟩,⟨Z1393,Z5289,Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7156 u40 40) u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z711,(R Z4748 u76 76),(R Z7817 u118 118),Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5651,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2688,Z6600,Z2688,Z2688⟩,⟨Z3575,(R Z7262 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3832,(R Z7531 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨Z972,(R (R Z4933 u76 76) u112 112),Z972,Z972⟩,⟨Z2095,(R Z6095 u118 118),Z2095,Z2095⟩,⟨Z2976,(R Z6976 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z335 79),Z4140,(R (R Z7650 u92 92) u118 118),(R u79 Z335 79)⟩,⟨(R u32 Z1191 32),Z5131,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6234,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨Z3182,(R Z7094 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z556 79),Z4502,(R (R Z7750 u40 40) u46 46),(R u79 Z556 79)⟩,⟨(R Z1469 u31 31),Z5312,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2542 49),(R Z6472 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3355,(R (R Z7186 u82 82) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),(R Z4774 u100 100),(R (R Z7849 u46 46) u118 118),(R u15 Z731 15)⟩,⟨Z1785,(R Z5765 u100 100),Z1785,Z1785⟩,⟨(R Z2750 u118 118),(R Z6643 u40 40),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3620,(R (R (R Z7288 u46 46) u82 82) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3875,(R (R Z7555 u88 88) u118 118),(R u4 Z160 4)⟩,⟨(R u4 Z989 4),(R Z4988 u76 76),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2131,Z6134,Z2131,Z2131⟩,⟨(R u90 Z3009 90),Z7008,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4214 u100 100),(R (R (R Z7669 u40 40) u46 46) u92 92),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1271 90),Z5191,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2341,Z6290,Z2341,Z2341⟩,⟨(R Z3227 u118 118),(R (R Z7116 u92 92) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4634 u112 112),(R Z7772 u46 46),(R u15 Z632 15)⟩,⟨(R u32 Z1503 32),(R Z5470 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2596 49),Z6536,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,(R Z7217 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z757 79),Z4826,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5843 u112 112),Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R (R Z6696 u46 46) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3683,Z7367,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7471 u40 40),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4886,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6030,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6900,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4034 u112 112),Z7604,(R u65 Z233 65)⟩,⟨Z1075,(R (R Z5052 u76 76) u112 112),Z1075,Z1075⟩,⟨(R u108 Z2173 108),(R Z6170 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3092 u44 44),(R (R Z7039 u82 82) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z455,(R Z4332 u100 100),(R Z7701 u46 46),Z455⟩,⟨(R Z1362 u31 31),Z5253,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6379 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7141 u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4728,(R Z7800 u40 40),(R Z695 u46 46)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5614 u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2665,(R Z6575 u40 40),Z2665,Z2665⟩,⟨Z3521,(R Z7248 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R (R Z7515 u40 40) u88 88),(R u1 Z42 1)⟩,⟨Z950,(R Z4914 u76 76),Z950,Z950⟩,⟨Z2029,Z6066,Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6949 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4098 u76 76),(R Z7634 u92 92),(R u86 Z287 86)⟩,⟨(R Z1155 u31 31),(R Z5092 u100 100),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2218 108),(R Z6210 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),Z7072,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z503,(R Z4454 u112 112),(R Z7734 u40 40),Z503⟩,⟨Z1403,Z5296,Z1403,Z1403⟩,⟨(R u113 Z2528 113),(R Z6435 u46 46),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z7167 u46 46),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z715,Z4753,(R Z7822 u40 40),Z715⟩,⟨Z1758,(R Z5671 u100 100),Z1758,Z1758⟩,⟨(R Z2697 u100 100),(R Z6615 u46 46),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3589,(R Z7266 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R (R Z7537 u88 88) u118 118),(R u65 Z127 65)⟩,⟨(R u4 Z976 4),(R Z4953 u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2107,(R Z6103 u82 82),Z2107,Z2107⟩,⟨(R Z2988 u26 26),(R Z6985 u40 40),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4168,(R Z7654 u92 92),(R u79 Z344 79)⟩,⟨Z1201,(R (R Z5153 u100 100) u112 112),Z1201,Z1201⟩,⟨Z2313,(R Z6248 u92 92),Z2313,Z2313⟩,⟨(R Z3198 u46 46),(R Z7100 u40 40),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u4 Z573 4),Z4512,(R Z7755 u46 46),(R u4 Z573 4)⟩,⟨Z1479,(R Z5439 u112 112),Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R (R Z6486 u92 92) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R (R Z7200 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),Z4782,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R Z5779 u100 100) u112 112),Z1789,Z1789⟩,⟨(R u38 Z2770 38),(R Z6658 u46 46),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3639,(R (R Z7292 u82 82) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3885,(R (R Z7564 u88 88) u118 118),(R u4 Z165 4)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4995 u76 76),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2136,Z6139,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7013,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4232,(R (R Z7674 u46 46) u92 92),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1320 90),(R Z5212 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2345,Z6310,Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z7120,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4648,(R (R Z7778 u40 40) u46 46),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5490 u112 112),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2608 49),(R Z6543 u40 40),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3463,(R Z7226 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4835,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1891,Z5851,Z1891,Z1891⟩,⟨(R u127 Z2850 127),(R Z6703 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R Z7380 u40 40),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R Z7397 u118 118),(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4846,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1919 u102 102),(R Z5864 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2863,(R Z6712 u118 118),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z201 1),Z3966,(R Z7581 u40 40),(R u1 Z201 1)⟩,⟨Z1037,(R (R (R Z5017 u76 76) u100 100) u112 112),Z1037,Z1037⟩,⟨(R (R Z2157 u44 44) u46 46),Z6147,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 Z3045 127),(R (R Z7020 u40 40) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4242,(R (R Z7684 u46 46) u92 92),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5221,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2393,(R Z6334 u46 46),Z2393,Z2393⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7128,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4688,Z7784,(R u79 Z658 79)⟩,⟨Z1536,(R Z5503 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2624 113),(R Z6555 u46 46),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R (R (R Z7231 u40 40) u82 82) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R (R Z7494 u40 40) u88 88),(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4898 u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2004,Z6038,Z2004,Z2004⟩,⟨(R u49 Z2914 49),(R (R Z6910 u40 40) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z247,Z4046,(R Z7612 u40 40),Z247⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5058,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u108 Z2178 108),(R (R Z6186 u82 82) u92 92),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3099,(R Z7044 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z470,(R Z4354 u112 112),(R Z7712 u40 40),Z470⟩,⟨Z1381,(R Z5269 u100 100),Z1381,Z1381⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6399 u88 88),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3264,(R Z7148 u46 46),Z3264,Z3264⟩⟩,⟨⟨Z704,(R Z4738 u76 76),(R Z7806 u118 118),Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5636,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2671,(R Z6587 u46 46),Z2671,Z2671⟩,⟨Z3546,(R Z7254 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R Z7523 u88 88),(R u65 Z68 65)⟩,⟨Z964,(R Z4922 u76 76),Z964,Z964⟩,⟨(R (R Z2080 u102 102) u112 112),Z6078,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2956 113),(R Z6959 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4112 u76 76),(R (R Z7641 u92 92) u118 118),(R u15 Z305 15)⟩,⟨(R Z1177 u88 88),Z5101,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,(R Z6222 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z7085 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4468,Z7740,(R u15 Z518 15)⟩,⟨Z1414,Z5304,Z1414,Z1414⟩,⟨(R u113 Z2533 113),(R Z6454 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z7172 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z720,(R Z4764 u112 112),(R Z7831 u40 40),Z720⟩,⟨(R Z1763 u102 102),(R Z5698 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6623 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R (R Z7274 u40 40) u46 46) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3861,(R Z7545 u88 88),(R u4 Z146 4)⟩,⟨Z981,(R Z4963 u76 76),Z981,Z981⟩,⟨Z2113,Z6118,Z2113,Z2113⟩,⟨(R u90 Z2995 90),(R Z6997 u46 46),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u4 Z359 4),Z4186,(R (R Z7660 u40 40) u92 92),(R u4 Z359 4)⟩,⟨(R Z1259 u26 26),Z5176,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2327,Z6262,Z2327,Z2327⟩,⟨Z3209,(R Z7108 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z618,(R (R Z4576 u100 100) u112 112),(R (R Z7764 u46 46) u118 118),Z618⟩,⟨Z1491,Z5447,Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z6498,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R (R Z7207 u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),Z4806,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z5787 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6667 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,Z7322,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R Z7437 u40 40),(R u1 Z18 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4864 u100 100) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1930 38),(R Z5871 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2882 u40 40),Z6891,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u1 Z212 1),Z3992,Z7591,(R u1 Z212 1)⟩,⟨(R u86 Z1052 86),(R (R Z5032 u76 76) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2165 108),Z6158,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3056 127),(R Z7025 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4250,Z7688,(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5240,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6350 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7133 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,Z4704,(R (R Z7792 u46 46) u118 118),Z671⟩,⟨(R u86 Z1546 86),Z5507,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2635 113),(R Z6562 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R (R Z7504 u88 88) u92 92),Z35⟩,⟨Z935,Z4902,Z935,Z935⟩,⟨Z2010,Z6051,Z2010,Z2010⟩,⟨(R u49 Z2926 49),(R Z6916 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4056 u76 76),Z7620,(R u38 Z265 38)⟩,⟨Z1132,Z5066,Z1132,Z1132⟩,⟨Z2182,(R Z6196 u82 82),Z2182,Z2182⟩,⟨(R u108 Z3109 108),(R Z7050 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z483 u26 26),Z4366,(R Z7717 u40 40),(R Z483 u26 26)⟩,⟨(R Z1389 u92 92),(R Z5275 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2514 49),Z6411,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7152 u40 40),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z708,(R Z4744 u76 76),(R Z7814 u46 46),Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5648 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2682,(R Z6595 u118 118),Z2682,Z2682⟩,⟨Z3555,(R (R Z7258 u40 40) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R Z7528 u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨Z969,(R Z4929 u76 76),Z969,Z969⟩,⟨Z2084,Z6090,Z2084,Z2084⟩,⟨Z2966,(R Z6973 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),Z4124,(R Z7646 u92 92),(R u79 Z328 79)⟩,⟨(R u32 Z1187 32),Z5124,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z6230 u82 82),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7089 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4496,Z7745,(R u79 Z550 79)⟩,⟨Z1464,(R Z5309 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2538 113),(R Z6460 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z7181 u40 40) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4769,(R Z7839 u46 46),(R u15 Z726 15)⟩,⟨Z1772,Z5705,Z1772,Z1772⟩,⟨(R u113 Z2743 113),(R Z6631 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R (R Z7279 u46 46) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3868,(R (R (R Z7550 u40 40) u88 88) u118 118),(R u4 Z156 4)⟩,⟨Z985,(R (R Z4981 u76 76) u100 100),Z985,Z985⟩,⟨Z2122,Z6130,Z2122,Z2122⟩,⟨(R u90 Z3004 90),Z7003,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z377 u40 40),Z4204,(R (R Z7665 u92 92) u118 118),(R Z377 u40 40)⟩,⟨(R u90 Z1265 90),(R Z5188 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2331,(R Z6278 u46 46),Z2331,Z2331⟩,⟨Z3222,(R Z7112 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),(R Z4580 u100 100),(R Z7768 u118 118),(R u15 Z622 15)⟩,⟨Z1497,Z5453,Z1497,Z1497⟩,⟨(R (R Z2593 u82 82) u118 118),Z6530,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3437,(R (R Z7212 u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z752 79),Z4810,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1822 4),(R Z5834 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u127 Z2834 127),(R Z6691 u46 46),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3665,(R Z7340 u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R Z7454 u40 40),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4879 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5907 u92 92),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2891,(R Z6897 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z226 65),(R Z4012 u100 100),Z7597,(R u65 Z226 65)⟩,⟨(R u86 Z1059 86),(R Z5041 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2169,(R Z6163 u118 118),Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R Z7034 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4322,Z7694,(R u65 Z449 65)⟩,⟨Z1345,Z5246,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z7137,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R Z4716 u112 112),(R Z7796 u118 118),Z692⟩,⟨(R u32 Z1617 32),Z5595,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2652,Z6568,Z2652,Z2652⟩,⟨Z3505,(R (R Z7241 u40 40) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3774,(R (R Z7509 u88 88) u92 92),(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,(R Z4908 u76 76),Z941,Z941⟩,⟨Z2025,Z6059,Z2025,Z2025⟩,⟨(R u49 Z2932 49),(R Z6939 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4084 u76 76) u100 100),Z7631,(R u86 Z281 86)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R Z2212 u44 44),(R Z6202 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,(R Z7064 u46 46),Z3124,Z3124⟩⟩,⟨⟨Z492,Z4440,(R Z7730 u118 118),Z492⟩,⟨(R u32 Z1399 32),Z5293,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2525 113),(R Z6423 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7157 u40 40),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z712,(R Z4749 u76 76),(R (R Z7819 u40 40) u46 46),Z712⟩,⟨Z1712,Z5652,Z1712,Z1712⟩,⟨Z2691,(R Z6603 u40 40),Z2691,Z2691⟩,⟨Z3578,(R (R Z7263 u82 82) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,(R (R Z7532 u40 40) u88 88),(R u1 Z102 1)⟩,⟨(R u4 Z973 4),(R Z4934 u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2096,Z6098,Z2096,Z2096⟩,⟨Z2977,(R (R Z6978 u46 46) u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R Z7651 u92 92),(R u79 Z340 79)⟩,⟨Z1192,(R Z5134 u112 112),Z1192,Z1192⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z6238 u88 88),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨Z3186,Z7097,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z557 79),Z4504,(R Z7751 u40 40),(R u79 Z557 79)⟩,⟨(R Z1470 u31 31),Z5431,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2543 49),(R (R Z6478 u46 46) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R Z7192 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4777,(R Z7850 u46 46),(R u15 Z732 15)⟩,⟨Z1786,(R (R Z5770 u100 100) u112 112),Z1786,Z1786⟩,⟨(R u38 Z2756 38),(R Z6644 u40 40),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3632,(R (R Z7289 u46 46) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3879,(R Z7556 u88 88),(R u4 Z161 4)⟩,⟨(R u4 Z990 4),(R Z4989 u76 76),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2133,Z6135,Z2133,Z2133⟩,⟨(R u90 Z3010 90),(R Z7009 u40 40),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4216 u100 100),(R (R Z7670 u40 40) u92 92),(R (R Z402 u68 68) u88 88)⟩,⟨Z1277,Z5192,Z1277,Z1277⟩,⟨Z2342,(R Z6294 u88 88),Z2342,Z2342⟩,⟨(R Z3228 u118 118),(R Z7117 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4636 u112 112),Z7773,(R u15 Z633 15)⟩,⟨(R u32 Z1504 32),(R Z5471 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2597 49),Z6538,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7219 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4828 u100 100),Z758,Z758⟩,⟨(R u38 Z1873 38),(R Z5847 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2846 127),(R Z6698 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3684,(R Z7368 u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7475 u46 46),(R u65 Z26 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4888,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1977,Z6031,Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6905 u82 82) u92 92),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u112 112),Z7606,(R u65 Z237 65)⟩,⟨(R u86 Z1110 86),(R (R Z5053 u76 76) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2174 108),(R Z6174 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3094 u44 44),(R Z7040 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,Z4340,Z7702,Z459⟩,⟨(R Z1363 u31 31),(R Z5254 u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6386 u46 46) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z7142,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4732,(R (R Z7801 u40 40) u118 118),(R Z696 u46 46)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5615 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2666,Z6578,Z2666,Z2666⟩,⟨Z3524,(R Z7249 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R (R Z7518 u46 46) u88 88),(R u1 Z43 1)⟩,⟨Z951,(R (R Z4917 u76 76) u112 112),Z951,Z951⟩,⟨Z2066,Z6067,Z2066,Z2066⟩,⟨(R u113 Z2947 113),(R Z6951 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4100 u76 76),(R Z7635 u92 92),(R u86 Z290 86)⟩,⟨Z1167,Z5095,Z1167,Z1167⟩,⟨(R u108 Z2219 108),(R Z6211 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3151 127),(R Z7078 u46 46),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4456 u112 112),Z7735,(R u90 Z504 90)⟩,⟨Z1404,Z5297,Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6438,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R (R Z7168 u46 46) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z716,Z4755,(R (R Z7827 u40 40) u46 46),Z716⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5689 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2698 u100 100),(R Z6616 u46 46),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3591,(R (R Z7268 u46 46) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R Z7538 u88 88),(R u65 Z128 65)⟩,⟨Z977,(R Z4954 u76 76),Z977,Z977⟩,⟨Z2108,(R Z6104 u82 82),Z2108,Z2108⟩,⟨(R Z2989 u26 26),Z6989,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4172,(R (R Z7656 u46 46) u92 92),(R u79 Z346 79)⟩,⟨(R u32 Z1202 32),(R Z5154 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2315,Z6250,Z2315,Z2315⟩,⟨Z3199,Z7101,Z3199,Z3199⟩⟩,⟨⟨(R u4 Z576 4),(R Z4560 u100 100),Z7756,(R u4 Z576 4)⟩,⟨Z1480,Z5440,Z1480,Z1480⟩,⟨(R u49 Z2547 49),(R Z6490 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,(R (R (R Z7203 u82 82) u88 88) u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),Z4783,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z5783 u100 100) u112 112),Z1791,Z1791⟩,⟨(R Z2775 u22 22),(R Z6659 u46 46),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3641,(R (R Z7308 u88 88) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z166 4),Z3886,(R Z7565 u88 88),(R u4 Z166 4)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R Z4998 u76 76) u112 112),(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R (R Z1020 u68 68) u82 82) u92 92)⟩,⟨Z2144,Z6140,Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z7015,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4236,(R (R Z7676 u92 92) u118 118),Z406⟩,⟨(R u90 Z1321 90),Z5215,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2347,Z6311,Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R Z7121 u40 40),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4662,(R Z7779 u40 40),(R u79 Z647 79)⟩,⟨(R u90 Z1532 90),Z5491,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2610 49),Z6546,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R (R Z7227 u82 82) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z762 15),Z4836,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5853 u112 112),Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6706,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R Z7384 u46 46),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R (R Z7404 u40 40) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4847,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),(R Z5865 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,(R Z6884 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z206 1),(R Z3976 u76 76),Z7588,(R u1 Z206 1)⟩,⟨(R Z1046 u22 22),(R (R Z5018 u76 76) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6154 u46 46),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3049 127),(R Z7021 u40 40),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4244,(R (R Z7685 u92 92) u118 118),(R u1 Z426 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5235,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6338,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),Z7129,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4692,(R Z7785 u118 118),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5504 u112 112),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2632 113),(R Z6556 u46 46),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R (R Z7232 u82 82) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7500 u88 88),(R u65 Z31 65)⟩,⟨Z917,(R Z4899 u112 112),Z917,Z917⟩,⟨Z2006,Z6042,Z2006,Z2006⟩,⟨(R u49 Z2917 49),(R (R Z6913 u46 46) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z249,Z4048,(R (R Z7614 u40 40) u46 46),Z249⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5060,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2179,(R Z6190 u82 82),Z2179,Z2179⟩,⟨(R u108 Z3100 108),(R Z7045 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z472,(R Z4356 u112 112),(R (R Z7714 u40 40) u46 46),Z472⟩,⟨Z1382,(R Z5270 u100 100),Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6402 u92 92),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),Z7149,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,(R Z4739 u76 76),Z7807,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5637,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2673,Z6590,Z2673,Z2673⟩,⟨Z3547,(R (R Z7255 u82 82) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R (R Z7524 u40 40) u88 88),(R u65 Z70 65)⟩,⟨Z965,(R Z4924 u76 76),Z965,Z965⟩,⟨(R (R Z2081 u100 100) u112 112),Z6079,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2958 113),(R Z6964 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4116 u76 76),(R Z7643 u92 92),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),Z5119,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,(R Z6223 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z7086 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4476 u100 100),(R Z7741 u40 40),(R u15 Z519 15)⟩,⟨(R Z1418 u26 26),Z5305,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2534 113),(R Z6455 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R (R Z7174 u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z721,Z4765,(R (R Z7832 u40 40) u118 118),Z721⟩,⟨Z1765,(R Z5702 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6626,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R (R Z7275 u40 40) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3863,(R (R Z7546 u40 40) u88 88),(R u4 Z148 4)⟩,⟨(R u4 Z982 4),(R Z4964 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2115,(R Z6122 u92 92),Z2115,Z2115⟩,⟨(R u90 Z2998 90),Z6998,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u4 Z364 4),Z4194,(R Z7661 u92 92),(R u4 Z364 4)⟩,⟨(R Z1260 u26 26),Z5177,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2328,(R Z6266 u40 40),Z2328,Z2328⟩,⟨Z3213,(R Z7109 u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z619 15),(R Z4577 u100 100),(R Z7765 u46 46),(R u15 Z619 15)⟩,⟨Z1494,(R Z5450 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2569 113),(R Z6507 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,(R (R (R Z7208 u40 40) u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),Z4807,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z5788 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),Z6670,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,Z7331,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z7444,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4865 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1931 38),Z5872,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2883 u40 40),Z6892,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3998,(R Z7593 u46 46),(R u1 Z213 1)⟩,⟨(R u86 Z1053 86),(R (R Z5038 u76 76) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2166 108),Z6159,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3057 127),(R Z7031 u46 46),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4252,(R Z7690 u40 40),(R u65 Z441 65)⟩,⟨Z1341,(R Z5243 u112 112),Z1341,Z1341⟩,⟨(R Z2399 u102 102),(R (R Z6354 u88 88) u92 92),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3252 127),Z7134,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,Z4708,(R Z7793 u46 46),Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5508,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6563 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R (R Z7237 u82 82) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3769,(R (R (R Z7505 u40 40) u88 88) u92 92),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,Z4903,Z938,Z938⟩,⟨Z2015,(R Z6054 u92 92),Z2015,Z2015⟩,⟨(R u49 Z2927 49),Z6923,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4064 u76 76),Z7622,(R Z268 u22 22)⟩,⟨Z1133,(R Z5069 u112 112),Z1133,Z1133⟩,⟨Z2187,(R Z6198 u82 82),Z2187,Z2187⟩,⟨(R u108 Z3111 108),(R (R Z7051 u82 82) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4368,Z7720,(R Z484 u26 26)⟩,⟨(R Z1390 u92 92),(R Z5276 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2515 49),Z6412,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R (R Z7154 u40 40) u46 46),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z709,(R Z4746 u76 76),(R Z7815 u118 118),Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5649 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,Z6598,Z2684,Z2684⟩,⟨Z3560,(R Z7259 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R (R Z7529 u88 88) u118 118),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R Z4930 u76 76),Z970,Z970⟩,⟨Z2089,Z6091,Z2089,Z2089⟩,⟨Z2968,(R Z6974 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z331 79),Z4130,(R (R Z7648 u46 46) u92 92),(R u79 Z331 79)⟩,⟨Z1189,Z5125,Z1189,Z1189⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z6231 u82 82),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3175,(R (R Z7091 u46 46) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R Z4498 u112 112),Z7747,(R u79 Z551 79)⟩,⟨Z1465,Z5310,Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R (R Z6467 u40 40) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R (R Z7184 u46 46) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),Z4771,(R Z7840 u118 118),(R u15 Z727 15)⟩,⟨Z1773,Z5706,Z1773,Z1773⟩,⟨(R u113 Z2744 113),(R (R Z6639 u40 40) u46 46),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R (R Z7281 u82 82) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R (R Z7551 u40 40) u88 88),(R u4 Z158 4)⟩,⟨(R u4 Z986 4),(R Z4984 u76 76),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2125,Z6131,Z2125,Z2125⟩,⟨(R u90 Z3006 90),(R Z7005 u46 46),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z383,Z4206,(R Z7666 u92 92),Z383⟩,⟨(R u90 Z1267 90),(R Z5189 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2338,Z6282,Z2338,Z2338⟩,⟨(R Z3224 u118 118),(R (R Z7114 u46 46) u92 92),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4584 u100 100),(R Z7769 u40 40),(R u15 Z630 15)⟩,⟨Z1499,(R Z5466 u100 100),Z1499,Z1499⟩,⟨Z2594,Z6534,Z2594,Z2594⟩,⟨Z3451,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),Z4811,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1828 4),(R Z5839 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u127 Z2837 127),(R (R Z6694 u46 46) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3672,(R Z7346 u40 40),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7458,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4881,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z5915,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨Z2902,Z6898,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z227 65),Z4020,Z7599,(R u65 Z227 65)⟩,⟨Z1063,(R (R Z5047 u76 76) u112 112),Z1063,Z1063⟩,⟨Z2171,(R Z6164 u118 118),Z2171,Z2171⟩,⟨Z3071,Z7035,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4323,(R Z7698 u40 40),(R u65 Z450 65)⟩,⟨Z1355,(R Z5248 u100 100),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6366 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7138 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4720 u112 112),(R Z7797 u40 40),(R Z693 u46 46)⟩,⟨(R u32 Z1623 32),Z5596,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2661,Z6570,Z2661,Z2661⟩,⟨Z3517,(R (R Z7244 u46 46) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R (R (R Z7510 u88 88) u92 92) u118 118),(R u1 Z40 1)⟩,⟨Z948,(R Z4909 u76 76),Z948,Z948⟩,⟨Z2027,Z6062,Z2027,Z2027⟩,⟨(R u113 Z2940 113),Z6943,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,(R Z4092 u76 76),(R Z7632 u118 118),Z284⟩,⟨(R Z1153 u31 31),Z5089,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2214 u44 44),(R Z6203 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7066 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4448,Z7731,(R u90 Z495 90)⟩,⟨(R u32 Z1400 32),(R Z5294 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2526 113),Z6426,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7159 u46 46),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z713,(R Z4750 u76 76),(R Z7820 u40 40),Z713⟩,⟨(R u38 Z1723 38),(R (R Z5668 u100 100) u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2694 u100 100),Z6606,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3579,(R Z7264 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R (R Z7535 u46 46) u88 88),(R u1 Z104 1)⟩,⟨Z974,(R Z4935 u76 76),Z974,Z974⟩,⟨Z2104,Z6099,Z2104,Z2104⟩,⟨Z2986,(R (R Z6980 u92 92) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z341 79),Z4144,(R Z7652 u92 92),(R u79 Z341 79)⟩,⟨(R u32 Z1199 32),Z5135,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2295,Z6242,Z2295,Z2295⟩,⟨Z3188,Z7098,Z3188,Z3188⟩⟩,⟨⟨(R Z562 u76 76),Z4508,(R (R Z7752 u40 40) u118 118),(R Z562 u76 76)⟩,⟨(R Z1471 u31 31),(R Z5433 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2544 49),(R Z6482 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R Z7193 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4780 u112 112),(R (R Z7851 u46 46) u118 118),(R (R u15 Z741 15) u31 31)⟩,⟨Z1787,(R Z5771 u100 100),Z1787,Z1787⟩,⟨(R u38 Z2761 38),(R (R Z6647 u40 40) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3633,(R (R Z7290 u82 82) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3880,(R (R Z7561 u46 46) u88 88),(R u4 Z162 4)⟩,⟨(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R Z4990 u76 76),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z2134,Z6136,Z2134,Z2134⟩,⟨Z3012,Z7010,Z3012,Z3012⟩⟩,⟨⟨(R Z403 u88 88),Z4224,(R (R (R Z7671 u40 40) u92 92) u118 118),(R Z403 u88 88)⟩,⟨Z1280,Z5209,Z1280,Z1280⟩,⟨Z2343,Z6298,Z2343,Z2343⟩,⟨(R Z3229 u118 118),Z7118,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4640,Z7775,(R u15 Z634 15)⟩,⟨Z1510,(R Z5472 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6539,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7221 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),Z4831,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1874 38),(R Z5849 u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2847 127),(R Z6699 u46 46),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3686,(R Z7370 u40 40),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z7484 u46 46) u118 118),(R u65 Z27 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4890 u112 112),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1999 u40 40),(R Z6034 u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2910 u88 88),(R Z6907 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4038,(R Z7608 u46 46),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5054 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2175 108),(R (R Z6178 u82 82) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3095 u44 44),(R (R Z7041 u82 82) u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z460,Z4344,(R Z7705 u40 40),Z460⟩,⟨(R Z1364 u31 31),Z5255,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6390 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7143 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4733 u76 76),(R Z7802 u40 40),(R Z697 u46 46)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5628 u112 112),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2667,Z6579,Z2667,Z2667⟩,⟨Z3525,(R (R Z7250 u40 40) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7519 u88 88),(R u1 Z44 1)⟩,⟨Z952,(R Z4918 u76 76),Z952,Z952⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6070,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2952 113),(R (R Z6952 u40 40) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4104 u76 76),(R (R Z7636 u40 40) u92 92),(R Z295 u102 102)⟩,⟨Z1168,(R Z5098 u112 112),Z1168,Z1168⟩,⟨(R u108 Z2223 108),(R Z6212 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3152 127),(R Z7080 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4458,(R Z7737 u46 46),(R u90 Z505 90)⟩,⟨(R u32 Z1411 32),(R Z5299 u112 112),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2530 113),(R Z6442 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7169 u46 46),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z717,Z4756,(R (R (R Z7828 u40 40) u46 46) u118 118),Z717⟩,⟨(R (R Z1760 u100 100) u102 102),Z5690,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2699 u100 100),Z6618,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3593,(R Z7269 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R (R Z7539 u40 40) u88 88),(R u65 Z129 65)⟩,⟨(R u4 Z978 4),(R (R Z4956 u76 76) u100 100),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2109,Z6106,Z2109,Z2109⟩,⟨(R Z2990 u26 26),Z6992,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z349,(R Z4176 u112 112),(R Z7657 u92 92),Z349⟩,⟨(R Z1205 u22 22),(R Z5156 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2318 u46 46),Z6254,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3200 u46 46),(R Z7103 u46 46),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u4 Z579 4),(R Z4561 u100 100),(R Z7757 u118 118),(R u4 Z579 4)⟩,⟨Z1481,Z5441,Z1481,Z1481⟩,⟨(R u49 Z2548 49),(R Z6492 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R (R Z7204 u82 82) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),Z4800,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R (R Z5784 u100 100) u112 112),Z1809,Z1809⟩,⟨Z2806,Z6662,Z2806,Z2806⟩,⟨Z3642,(R (R Z7313 u40 40) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z167 4),Z3902,(R (R Z7566 u88 88) u118 118),(R u4 Z167 4)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R Z4999 u76 76),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2145,(R Z6142 u40 40),Z2145,Z2145⟩,⟨(R u63 Z3031 63),(R Z7016 u40 40),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4238 u112 112),(R Z7677 u92 92),(R u1 Z408 1)⟩,⟨(R u90 Z1324 90),(R Z5218 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2380,Z6314,Z2380,Z2380⟩,⟨(R u63 Z3237 63),(R Z7124 u46 46),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4664,(R (R Z7780 u40 40) u118 118),(R u79 Z648 79)⟩,⟨(R u90 Z1533 90),Z5492,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2621 113),Z6547,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R (R Z7228 u82 82) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z763 15),Z4837,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z5857 u112 112),Z1911,Z1911⟩,⟨Z2855,Z6707,Z2855,Z2855⟩,⟨Z3703,(R Z7392 u46 46),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z7413,(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4848,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1922 u102 102),(R Z5869 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,(R Z6889 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z207 1),Z3978,Z7589,(R u1 Z207 1)⟩,⟨(R Z1048 u22 22),(R (R Z5019 u76 76) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2163 108),(R Z6155 u46 46),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),(R Z7023 u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R Z7686 u92 92),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5237 u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6342 u118 118),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7130 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4696 u112 112),Z7786,(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5505 u112 112),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2633 113),Z6558,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R (R (R Z7234 u46 46) u82 82) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R (R Z7502 u88 88) u92 92),(R u65 Z32 65)⟩,⟨Z922,(R Z4900 u112 112),Z922,Z922⟩,⟨Z2007,Z6043,Z2007,Z2007⟩,⟨(R u49 Z2920 49),(R Z6914 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4052 u76 76),(R Z7617 u40 40),(R u38 Z256 38)⟩,⟨Z1129,Z5061,Z1129,Z1129⟩,⟨Z2180,(R Z6194 u82 82),Z2180,Z2180⟩,⟨(R u108 Z3105 108),(R (R Z7046 u40 40) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z480 u26 26),Z4360,(R Z7715 u40 40),(R Z480 u26 26)⟩,⟨Z1387,(R (R Z5273 u100 100) u112 112),Z1387,Z1387⟩,⟨(R u49 Z2509 49),Z6406,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7150 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,(R (R Z4741 u76 76) u100 100),(R Z7812 u46 46),Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5643 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z6591,Z2678,Z2678⟩,⟨Z3548,(R Z7256 u82 82),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3826,(R Z7525 u88 88),(R (R Z87 u68 68) u82 82)⟩,⟨Z966,(R Z4925 u76 76),Z966,Z966⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6086 u46 46),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2961,Z6970,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R Z4120 u76 76),(R Z7644 u92 92),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),Z5120,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2271 108),(R (R Z6226 u82 82) u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3164 127),(R Z7087 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4484,Z7742,(R u15 Z524 15)⟩,⟨Z1447,(R Z5307 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2535 113),(R Z6456 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R (R Z7176 u82 82) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z722,Z4766,(R Z7837 u46 46),Z722⟩,⟨Z1770,(R Z5703 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2738 113),Z6627,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R (R (R Z7276 u40 40) u82 82) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3864,(R (R (R Z7548 u40 40) u46 46) u88 88),(R u4 Z150 4)⟩,⟨Z983,(R Z4965 u76 76),Z983,Z983⟩,⟨Z2116,(R Z6124 u92 92),Z2116,Z2116⟩,⟨(R u90 Z3001 90),Z7000,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u4 Z365 4),Z4196,(R (R Z7663 u46 46) u92 92),(R u4 Z365 4)⟩,⟨(R u90 Z1262 90),(R Z5179 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2329,Z6270,Z2329,Z2329⟩,⟨Z3215,(R Z7110 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z620 15),(R Z4578 u100 100),(R Z7766 u118 118),(R u15 Z620 15)⟩,⟨Z1495,Z5451,Z1495,Z1495⟩,⟨(R u113 Z2570 113),(R Z6518 u46 46),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,(R (R Z7209 u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),Z4808,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5824 u112 112),Z1817,Z1817⟩,⟨(R u63 Z2821 63),Z6671,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3651,(R Z7333 u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7446 u40 40),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4866 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1934 38),Z5879,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2884 u40 40),Z6893,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z4000,Z7594,(R u65 Z221 65)⟩,⟨(R u86 Z1057 86),(R Z5039 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2167,Z6160,Z2167,Z2167⟩,⟨(R u127 Z3061 127),(R (R Z7032 u46 46) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4320,Z7691,(R u65 Z446 65)⟩,⟨Z1343,Z5244,Z1343,Z1343⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6358 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7135 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z677,(R Z4710 u112 112),(R Z7794 u118 118),Z677⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5591,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,Z6566,Z2645,Z2645⟩,⟨Z3500,(R Z7238 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3771,(R (R Z7506 u88 88) u92 92),(R u4 (R u1 Z37 1) 4)⟩,⟨Z939,(R Z4904 u76 76),Z939,Z939⟩,⟨Z2016,(R Z6055 u92 92),Z2016,Z2016⟩,⟨(R u49 Z2929 49),(R Z6925 u40 40),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z275,(R Z4072 u76 76),(R Z7627 u46 46),Z275⟩,⟨Z1135,Z5070,Z1135,Z1135⟩,⟨Z2189,(R Z6199 u82 82),Z2189,Z2189⟩,⟨(R u108 Z3114 108),(R Z7052 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z485 u26 26),Z4424,(R Z7721 u118 118),(R Z485 u26 26)⟩,⟨(R Z1392 u92 92),(R Z5288 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2518 49),Z6414,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z7155 u40 40),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,(R (R Z4747 u76 76) u112 112),Z7816,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5650,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2686,Z6599,Z2686,Z2686⟩,⟨Z3572,(R (R Z7261 u46 46) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3831,(R Z7530 u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨Z971,(R Z4932 u76 76),Z971,Z971⟩,⟨Z2090,(R Z6094 u118 118),Z2090,Z2090⟩,⟨Z2971,(R (R Z6975 u40 40) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z334 79),Z4132,(R Z7649 u92 92),(R u79 Z334 79)⟩,⟨(R u32 Z1190 32),(R Z5128 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6232 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3177,(R (R Z7093 u88 88) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R Z4500 u112 112),(R Z7748 u40 40),(R u79 Z555 79)⟩,⟨(R Z1468 u31 31),Z5311,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2541,(R Z6470 u92 92),Z2541,Z2541⟩,⟨Z3352,(R Z7185 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),Z4772,(R Z7842 u118 118),(R u15 Z728 15)⟩,⟨Z1774,Z5707,Z1774,Z1774⟩,⟨(R u113 Z2745 113),(R (R Z6640 u40 40) u46 46),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R (R Z7287 u46 46) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3874,(R (R Z7553 u46 46) u88 88),(R u4 Z159 4)⟩,⟨(R u4 Z987 4),(R (R Z4987 u76 76) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2130,Z6132,Z2130,Z2130⟩,⟨(R u90 Z3007 90),Z7006,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z394,Z4208,(R (R Z7667 u40 40) u92 92),Z394⟩,⟨(R u90 Z1268 90),Z5190,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2340,(R Z6286 u118 118),Z2340,Z2340⟩,⟨(R Z3225 u118 118),(R Z7115 u92 92),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4588 u100 100),Z7770,(R u15 Z631 15)⟩,⟨Z1500,(R (R Z5469 u100 100) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2595 49),Z6535,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R (R Z7214 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z755 79),Z4812,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1834 4),Z5840,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u127 Z2840 127),(R (R Z6695 u46 46) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3680,(R Z7355 u40 40),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,Z7467,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4885 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z5951,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6899 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4028,(R Z7601 u46 46),(R u65 Z232 65)⟩,⟨Z1065,(R (R Z5051 u76 76) u112 112),Z1065,Z1065⟩,⟨Z2172,Z6166,Z2172,Z2172⟩,⟨Z3086,(R Z7036 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4324,Z7699,(R u65 Z452 65)⟩,⟨Z1356,Z5251,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7139,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4724,(R (R Z7799 u40 40) u46 46),(R Z694 u46 46)⟩,⟨(R u32 Z1624 32),(R (R Z5613 u100 100) u112 112),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2664,Z6571,Z2664,Z2664⟩,⟨Z3519,(R Z7245 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R (R Z7511 u88 88) u92 92),(R u1 Z41 1)⟩,⟨Z949,(R (R Z4911 u76 76) u100 100),Z949,Z949⟩,⟨Z2028,Z6063,Z2028,Z2028⟩,⟨(R u113 Z2943 113),(R (R Z6947 u88 88) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4095 u76 76),(R Z7633 u92 92),(R u86 Z285 86)⟩,⟨(R Z1154 u31 31),Z5090,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2217 108),(R (R Z6207 u40 40) u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3128 63),Z7067,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4452,Z7733,(R u90 Z502 90)⟩,⟨(R u32 Z1401 32),Z5295,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2527 113),(R Z6434 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7161 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z714,Z4751,(R (R Z7821 u40 40) u118 118),Z714⟩,⟨Z1736,(R Z5669 u100 100),Z1736,Z1736⟩,⟨(R Z2696 u100 100),Z6607,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3585,(R (R Z7265 u40 40) u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R Z7536 u88 88),(R u65 Z126 65)⟩,⟨Z975,(R Z4936 u76 76),Z975,Z975⟩,⟨Z2105,(R Z6102 u82 82),Z2105,Z2105⟩,⟨(R Z2987 u26 26),(R Z6981 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4152 u100 100),(R (R Z7653 u40 40) u92 92),(R u79 Z343 79)⟩,⟨(R u32 Z1200 32),Z5136,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2312,(R Z6246 u92 92),Z2312,Z2312⟩,⟨Z3195,Z7099,Z3195,Z3195⟩⟩,⟨⟨(R u4 Z567 4),Z4510,(R Z7753 u40 40),(R u4 Z567 4)⟩,⟨Z1478,Z5436,Z1478,Z1478⟩,⟨(R u49 Z2545 49),(R Z6483 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R (R Z7198 u46 46) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),Z4781,(R Z7852 u118 118),(R u79 Z742 79)⟩,⟨Z1788,(R (R Z5775 u100 100) u112 112),Z1788,Z1788⟩,⟨(R u38 Z2767 38),(R Z6651 u40 40),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3637,(R Z7291 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3881,(R (R (R Z7562 u46 46) u88 88) u118 118),(R u4 Z164 4)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z4992 u76 76) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2135,Z6138,Z2135,Z2135⟩,⟨Z3018,(R Z7012 u46 46),Z3018,Z3018⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4228,(R (R Z7672 u40 40) u92 92),(R (R Z404 u68 68) u88 88)⟩,⟨Z1287,Z5210,Z1287,Z1287⟩,⟨Z2344,(R Z6302 u92 92),Z2344,Z2344⟩,⟨(R u63 Z3233 63),Z7119,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R Z7776 u40 40),(R u79 Z645 79)⟩,⟨(R u32 Z1516 32),(R Z5484 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2606 49),(R Z6542 u40 40),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3460,(R (R Z7223 u46 46) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),(R Z4834 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1880 38),Z5850,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2849 127),(R Z6702 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,Z7374,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7488 u118 118),(R u65 Z28 65)⟩,⟨(R Z887 u22 22),Z4891,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2001 u40 40),(R Z6035 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6908 u82 82),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4040,Z7609,(R u65 Z239 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5055 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2176 108),(R Z6182 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3096 u44 44),(R Z7042 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z463,Z4348,(R Z7708 u46 46),Z463⟩,⟨(R Z1366 u31 31),Z5256,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6391 u88 88),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3261 127),Z7144,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,(R Z4734 u76 76),(R Z7804 u46 46),Z702⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5634 u112 112),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2669,Z6580,Z2669,Z2669⟩,⟨Z3536,(R Z7251 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R (R Z7520 u88 88) u118 118),(R u1 Z45 1)⟩,⟨Z960,(R Z4919 u76 76),Z960,Z960⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6071,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2953 113),(R (R Z6955 u46 46) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R (R Z4108 u76 76) u112 112),(R (R Z7639 u46 46) u92 92),Z300⟩,⟨Z1174,Z5099,Z1174,Z1174⟩,⟨(R u108 Z2224 108),(R (R Z6218 u46 46) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3153 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4460,Z7738,(R Z507 u76 76)⟩,⟨(R u32 Z1412 32),Z5300,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2531 113),Z6446,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7170 u118 118),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z718,(R Z4758 u100 100),(R (R Z7829 u40 40) u46 46),Z718⟩,⟨(R (R Z1761 u100 100) u102 102),Z5691,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2700,Z6619,Z2700,Z2700⟩,⟨Z3595,(R (R Z7270 u82 82) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R Z7543 u88 88),(R u65 Z130 65)⟩,⟨Z979,(R Z4959 u76 76),Z979,Z979⟩,⟨Z2110,Z6110,Z2110,Z2110⟩,⟨(R Z2991 u26 26),(R Z6994 u40 40),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z353,Z4180,(R (R Z7658 u92 92) u118 118),Z353⟩,⟨Z1235,(R Z5174 u112 112),Z1235,Z1235⟩,⟨(R Z2319 u46 46),Z6256,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3201 u46 46),Z7104,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u4 Z582 4),(R Z4568 u100 100),Z7758,(R u4 Z582 4)⟩,⟨Z1482,Z5442,Z1482,Z1482⟩,⟨(R u49 Z2549 49),Z6494,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z7205 u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),Z4801,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R (R Z5785 u100 100) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2808 63),Z6663,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,(R Z7317 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3922,(R Z7568 u92 92),Z194⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R Z5000 u76 76),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z2146,(R Z6143 u40 40),Z2146,Z2146⟩,⟨(R u63 Z3036 63),(R (R Z7018 u40 40) u46 46),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4239 u112 112),(R (R Z7682 u46 46) u92 92),(R u1 Z411 1)⟩,⟨(R u90 Z1333 90),Z5219,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2381,Z6318,Z2381,Z2381⟩,⟨(R u63 Z3238 63),Z7125,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4680 u112 112),(R Z7781 u40 40),(R u79 Z656 79)⟩,⟨(R u86 Z1534 86),Z5493,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),Z6548,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R (R Z7229 u82 82) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4839 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1913,(R Z5859 u112 112),Z1913,Z1913⟩,⟨Z2859,(R Z6710 u118 118),Z2859,Z2859⟩,⟨Z3704,(R (R Z7393 u46 46) u118 118),Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35133 ok35133)
