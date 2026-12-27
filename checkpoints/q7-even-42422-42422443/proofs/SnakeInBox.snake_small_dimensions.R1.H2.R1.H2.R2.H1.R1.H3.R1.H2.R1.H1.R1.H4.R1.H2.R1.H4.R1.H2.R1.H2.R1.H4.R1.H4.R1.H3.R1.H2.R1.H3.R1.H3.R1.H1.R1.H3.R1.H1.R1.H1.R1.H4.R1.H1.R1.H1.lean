import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 882796793678037030) (lf 57349)) (node (lf 10847144912192639614982) (lf 8043699236229295472668) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241755211) (lf 120959098060892) (lf 6241755211) (lf 6241755211)) (node (lf 1957999) (lf 1098993765584617480) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 13690830915) (lf 846777892263657528) (lf 9597722763)) (node (lf 3825623077) (lf 131955757547606) (lf 3825623077) (lf 3825623077)) (node (lf 102158438020456222141603906) (lf 1004423674591936554) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 8117414146134136815628) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 119856431841296) (lf 990899677409542212) (lf 14161207443)) (node (lf 35738222026781) (lf 9298086864632337252424) (lf 35738222026781) (lf 35738222026781)) (node (lf 136903762043081) (lf 1004418178912763974) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105591) (lf 945853788215459890) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 1135009369000722456) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 122608700391432) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 97859890610184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 891806189405683748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 3178861) (lf 7969822195638356869162) (lf 1597575)) (node (lf 129204361715851) (lf 105565330604086) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458639373) (lf 105015977410596) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194665) (lf 909808497985142796) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887797112474236461060) (lf 1080969474624847936) (lf 7969939296925250109496) (lf 9887797112474236461060)) (node (lf 101717107957927) (lf 8855337975369133785142) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045651) (lf 972882534818578482) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641107641) (lf 8117477196528920117260) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691175955) (lf 7896107262643771342864) (lf 1098993765584830546) (lf 3691175955)) (node (lf 138551150198940) (lf 8043708269816829296716) (lf 138551150198940) (lf 138551150198940)) (node (lf 121510733373595) (lf 122609103372362) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 882808890990297148) (lf 1056893) (lf 1056893))) (node (node (lf 270363) (lf 927853678659469336) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 122605479755788) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 882798990016725000) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 882808885621522468) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 8117396152626348228658) (lf 13221666949)) (node (lf 11745419407) (lf 12885590080) (lf 11745419407) (lf 11745419407)) (node (lf 12322920480632667160590) (lf 12818677796) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16846315731) (lf 972854491231846412) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 136350381572180) (lf 882808888037507132) (lf 5301739535)) (node (lf 35737953558553) (lf 8855337980866691924032) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748167) (lf 1004421476508172344) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 91269397528612) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 9150512881256066826256) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 1080977167783460942) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718605853) (lf 14966161512) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 972886381096009798) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 1117010363385823256) (lf 1564823) (lf 1564823)) (node (lf 7047159881) (lf 1004413776973873164) (lf 7047159881) (lf 7047159881)) (node (lf 7449927751) (lf 909828284765110280) (lf 7449927751) (lf 7449927751)) (node (lf 3506497) (lf 108858631045156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 10939432984) (lf 9002902918560800620594) (lf 40133852274697)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 7583948817) (lf 1004421475300212774) (lf 7583948817) (lf 7583948817)) (node (lf 136355885498596) (lf 7231925394598193938444) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1187857) (lf 7084252365015470014480) (lf 9003002003250161090620) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 9150566950839874437184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1099000917242314812) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719069) (lf 846767999343362086) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 13825064984) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1135039055815114836) (lf 1613893) (lf 1613893)) (node (lf 138553297944732) (lf 9932406792) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293453) (lf 120956212019292) (lf 3293453) (lf 3293453))) (node (node (lf 12953329821) (lf 7379481341585722294300) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 122606956216362) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 891820483057057800) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 134148204101668) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 9002956955159259398182) (lf 90119)) (node (lf 12282290311) (lf 9150512887853136592924) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710789) (lf 12819005548) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 1098997064119549960) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 14631067738) (lf 7748515317645549535288) (lf 11476787339)) (node (lf 7852154917) (lf 136355548954736) (lf 7852154917) (lf 7852154917)) (node (lf 133605361377491) (lf 122606955888682) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 7453367388276404027404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 7379481334988652527632) (lf 8117477228414757322822) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 1117002666804412488) (lf 68723570860061) (lf 68723570860061)) (node (lf 136354006221000) (lf 122608834904134) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056439) (lf 97866467868722) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 105558753935384) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393167559) (lf 122609103093768) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 108856349065224) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 846774590507466788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3342701) (lf 846770195413827626) (lf 1335443)) (node (lf 1053937981793255562) (lf 136351656640566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 112713566560397) (lf 108864469516324) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679251) (lf 81373256548364) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 109962102210632) (lf 972878681830260792) (lf 86321394720901)) (node (lf 135802102669463) (lf 9150503894947532996662) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 122607492726834) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854497302812229816) (lf 7969939272735994298380) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282159239) (lf 9298059812248247402512) (lf 118754504409176) (lf 12282159239)) (node (lf 516155) (lf 963882476215369804) (lf 516155) (lf 516155)) (node (lf 8191345281055680184474) (lf 122609640210514) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 972880883537870908) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 1080976068271767576) (lf 188431) (lf 188431)) (node (lf 5973286983) (lf 1004393985764278284) (lf 5973286983) (lf 5973286983)) (node (lf 7315693637) (lf 828760191729549320) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 972880879511109668) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 7231970451485188653106) (lf 1543577607)) (node (lf 131403384971431) (lf 136352327729216) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 860280998456541222) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1098955282677268492) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 9663873040) (lf 7969903270327254335548) (lf 5301723143)) (node (lf 8120705081) (lf 8855355995265201438784) (lf 8120705081) (lf 8120705081)) (node (lf 119311441649815) (lf 105015709368376) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 103364025614372) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 1134986279256752144) (lf 3959644179) (lf 3959644179)) (node (lf 17248559293) (lf 9150548944137946316878) (lf 17248559293) (lf 17248559293)) (node (lf 8389369933) (lf 81373255794696) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 111060607369290) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 100066027552796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119310502125765) (lf 990896930777956364) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 101162049536008) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 111057922768932) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205143287027277830) (lf 89620667334684) (lf 9002983983354093436978) (lf 9740205143287027277830)) (node (lf 7718002739) (lf 138552156323916) (lf 7718002739) (lf 7718002739)) (node (lf 630801) (lf 122606687420454) (lf 630801) (lf 630801)) (node (lf 8121147495) (lf 6936804511016068513804) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035172900632860393480) (lf 7895909104260166680592) (lf 891820485338775620) (lf 10035172900632860393480)) (node (lf 103916399583387) (lf 7600977402648716738632) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401625) (lf 1004413780731969604) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975708) (lf 91269398069286) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478020867438799962124) (lf 16107044888) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681115943859833552900) (lf 122604941836296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827035) (lf 101165002326024) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 134150351650920) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 864776895999770652) (lf 303139) (lf 303139)) (node (lf 120410282221707) (lf 122607895740472) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 990899676335603720) (lf 16040943787) (lf 16040943787)) (node (lf 3162451) (lf 7231925408891845099558) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 91266713714726) (lf 1106053)) (node (lf 1515687) (lf 9298140883638609985564) (lf 1515687) (lf 1515687)) (node (lf 59928551710733) (lf 105014500835364) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 134148204101640) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 16644333688) (lf 882806689282687032) (lf 13624500363)) (node (lf 7852236837) (lf 7379562420672666271798) (lf 7852236837) (lf 7852236837)) (node (lf 981902380672499858) (lf 1004403883919212594) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643491687329514818043960) (lf 882782499758440460) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10000416900) (lf 7379562399781945344016) (lf 108858899759174) (lf 10000416900)) (node (lf 8389107741) (lf 9298122893429356281928) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 1099000917913403462) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023663) (lf 891813891221798968) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730837) (lf 1135012667535654936) (lf 121508719730837) (lf 121508719730837)) (node (lf 118210990497927) (lf 122610311200776) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 120952453365768) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 1098976173398310948) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3252619) (lf 9002983978956046925866) (lf 872488965)) (node (lf 25841409253391) (lf 113262180548666) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 115461539381284) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8255332403) (lf 765688905285795852) (lf 8255332403) (lf 8255332403))) (node (node (lf 702640716170477700) (lf 1135017068199903304) (lf 9003002001051137835064) (lf 702640716170477700)) (node (lf 9076653869361651925158) (lf 864793388674187322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711230532) (lf 1099000916571226162) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8389615707) (lf 972854492306014220) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301641) (lf 8043699229632225706000) (lf 134148204101736) (lf 31337759301641)) (node (lf 1564859) (lf 1135019264605585484) (lf 1564859) (lf 1564859)) (node (lf 1810525) (lf 122610042863704) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 1098981673104474172) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 1080977167783411736) (lf 1319055) (lf 1319055)) (node (lf 48933166964745) (lf 860288693293219852) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 945853783786012680) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 1098981670956531748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 837759150552727568) (lf 846774593728774194) (lf 4764917767)) (node (lf 1974447) (lf 13422461000) (lf 1974447) (lf 1974447)) (node (lf 1071978770998018190) (lf 860290894061338662) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121131093) (lf 7453232280287582666764) (lf 8121131093) (lf 8121131093))) (node (node (lf 11745239183) (lf 918813493921251344) (lf 7969939299124273365052) (lf 11745239183)) (node (lf 136902151184567) (lf 7896134310629814681664) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571270) (lf 1004418178241675324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 115458653700132) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 9150666003643397701648) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 9298239990318203011150) (lf 565315) (lf 565315)) (node (lf 51132995575837) (lf 846753699786227720) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178761) (lf 990907376675291218) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 112160655638556) (lf 270365) (lf 270365)) (node (lf 14497161414) (lf 105012756578316) (lf 14497161414) (lf 14497161414)) (node (lf 108807751488355205487820872) (lf 891816085010481160) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342661) (lf 118754235842596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1812045835) (lf 12215148598) (lf 1098976173398786098) (lf 1812045835)) (node (lf 133602945163411) (lf 136353267253326) (lf 133602945163411) (lf 133602945163411)) (node (lf 925713) (lf 860285396771553322) (lf 925713) (lf 925713)) (node (lf 16712130803) (lf 8117396131735627300876) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 100065222246416) (lf 9002920942854914785348) (lf 1204243)) (node (lf 138001260109995) (lf 8855355999663247949896) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 107764958167108) (lf 8120901717) (lf 8120901717)) (node (lf 1139548161054572732) (lf 846770198366617642) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164998020038606860) (lf 900819985864507416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907840311429) (lf 14965571592) (lf 125907840311429) (lf 125907840311429)) (node (lf 1056861) (lf 111060607123464) (lf 1056861) (lf 1056861)) (node (lf 3440925) (lf 891803990382395428) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 7600959364060951412764) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 122608701046852) (lf 129207314768011) (lf 129207314768011)) (node (lf 1126030764498567338) (lf 945864778902454280) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359063) (lf 7231970444888118886438) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 9002812842170206535722) (lf 1597573)) (node (lf 10994736874783047434250) (lf 112161863598126) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315628109) (lf 105015306240036) (lf 7315628109) (lf 7315628109)) (node (lf 16040714415) (lf 828743704692326412) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 900825489529700416) (lf 891813888537444408) (lf 81000833945388945089052676)) (node (lf 31339772796967) (lf 8855301946572114755638) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076883) (lf 891817741525762098) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905775554745) (lf 8117459182130410602508) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1677910035) (lf 9150449830861283524624) (lf 990902975944425546) (lf 1677910035)) (node (lf 139101174472861) (lf 9298239987019668127816) (lf 139101174472861) (lf 139101174472861)) (node (lf 12765696388745191374874) (lf 1004423676739420234) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1958079) (lf 990893083024130104) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939732) (lf 963880277192015896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7896134315035445444742) (lf 14966161416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990819) (lf 846767993437601800) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 990893079265738788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 7231952437086679138354) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 138550948364346) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960037978252) (lf 120959097602084) (lf 120960037978252) (lf 120960037978252)) (node (lf 16443662547) (lf 882782497342259212) (lf 16443662547) (lf 16443662547))) (node (node (lf 918820095354028164) (lf 1080977171206242382) (lf 7453367414664683094076) (lf 918820095354028164)) (node (lf 1515577) (lf 7527172407557188288576) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 1004411580903374904) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255266875) (lf 990868891083964428) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330573028832560988168) (lf 927820693713305616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806208975238779568160) (lf 9298140910026889052236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6241869853) (lf 120959097700444) (lf 6241869853) (lf 6241869853)) (node (lf 17249018049) (lf 990899680093896772) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 131948912214040) (lf 1269903) (lf 1269903)) (node (lf 4899512329) (lf 1004410478438940684) (lf 4899512329) (lf 4899512329)) (node (lf 7449944167) (lf 97863783038984) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 107759387836452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 1335320) (lf 882803390479368242) (lf 11208417415)) (node (lf 1974417) (lf 136352864600136) (lf 1974417) (lf 1974417)) (node (lf 5302231057) (lf 1004411579695415334) (lf 5302231057) (lf 5302231057)) (node (lf 139104933028069) (lf 7305676342096147333132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 981863889643962384) (lf 972880880853516348) (lf 11745222791)) (node (lf 1531963) (lf 981890277923520576) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 122608163815484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 9932996644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 12214255640) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 1135024762163740756) (lf 1614019) (lf 1614019)) (node (lf 139103053766813) (lf 972854491231649800) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 990910675210174552) (lf 3326217) (lf 3326217))) (node (node (lf 4362346513) (lf 119857237147676) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 12819005476) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860028488) (lf 990895278289027080) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293511) (lf 120953527566372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033287691) (lf 12886237248) (lf 7748479288848530505784) (lf 5033287691)) (node (lf 1089971177395601554) (lf 16107044948) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 63227757764691) (lf 1004410480452206634) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880279) (lf 7231970430594467725324) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 112159850332176) (lf 972885278631592004) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 7896134315027861192776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865689) (lf 1099000917779185732) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007735) (lf 828760197903614002) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 963870381587218456) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 122607492284424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876647) (lf 9932963848) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 990883183660941348) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 9150485866255372320796) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 115461539922002) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 972888576092618760) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359067) (lf 846767996659007526) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 9002893904764476096550) (lf 90117)) (node (lf 12282355879) (lf 8855355975473992138780) (lf 12282355879) (lf 12282355879)) (node (lf 7315497035) (lf 122610311659612) (lf 7315497035) (lf 7315497035)) (node (lf 7584211023) (lf 990910671452045320) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 13825761358) (lf 9002857885863061717048) (lf 10403029131)) (node (lf 7852204083) (lf 131956025983066) (lf 7852204083) (lf 7852204083)) (node (lf 102158438002440724053245970) (lf 105014769811498) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 846753702739410956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 131951059927056) (lf 107759388131396) (lf 12013756563)) (node (lf 68723839311931) (lf 963880277192114248) (lf 68723839311931) (lf 68723839311931)) (node (lf 136354006221000) (lf 1004421477447696454) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105583) (lf 972875385979732018) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638229) (lf 900825483422728216) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687883271) (lf 108864469516296) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892581) (lf 101158828146696) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 93465468026916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3195245) (lf 828755796904312874) (lf 1204363)) (node (lf 129205167022219) (lf 109963377180726) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551661581) (lf 122608163455012) (lf 59928551661581) (lf 59928551661581)) (node (lf 8657969261) (lf 945837295004172300) (lf 8657969261) (lf 8657969261))) (node (node (lf 86321394720907) (lf 1116998271643877440) (lf 9002956965054864048184) (lf 86321394720907)) (node (lf 101717107957911) (lf 9150485880549023481910) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 1004421476105519154) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956054201) (lf 909804097522712588) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838921751) (lf 8043681215233716191248) (lf 990910672257384536) (lf 5838921751)) (node (lf 138551351550108) (lf 8855365009061525962828) (lf 138551351550108) (lf 138551351550108)) (node (lf 138003407855771) (lf 1004421478253002834) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067521) (lf 891816090245054524) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 112155823800344) (lf 270359) (lf 270359)) (node (lf 4899528773) (lf 105012755988492) (lf 4899528773) (lf 4899528773)) (node (lf 7047258181) (lf 990885382684229640) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 891816085010481188) (lf 3375413) (lf 3375413)))) (node (node (node (lf 107762072780933) (lf 3359103) (lf 828760194950823986) (lf 107762072780933)) (node (lf 16040452263) (lf 117660629778496) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717255) (lf 14966161444) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 990868890009763852) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 1080981569252753494) (lf 882808888305942588) (lf 3154239499)) (node (lf 66524816023607) (lf 9150485886046581620800) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415315) (lf 1004423675531460664) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 93468420816932) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378251) (lf 9298086833846011674640) (lf 1946378251) (lf 1946378251)) (node (lf 12953559225) (lf 1135020364117213262) (lf 12953559225) (lf 12953559225)) (node (lf 6241820749) (lf 134153237332072) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 108861584113734) (lf 3195139) (lf 3195139))) (node (node (lf 1826967) (lf 1135024762163740696) (lf 1826967) (lf 1826967)) (node (lf 5973286921) (lf 1004418175020449804) (lf 5973286921) (lf 5973286921)) (node (lf 6912794663) (lf 945857082320945160) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 108858899480612) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 10940022812) (lf 9002920932959310135346) (lf 9739988966106397196292)) (node (lf 3691405331) (lf 119860458373196) (lf 3691405331) (lf 3691405331)) (node (lf 630857) (lf 990896932522786854) (lf 630857) (lf 630857)) (node (lf 138554908754148) (lf 7969795157547918180364) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1140973577) (lf 7379400270195359711248) (lf 103361341620284) (lf 1140973577)) (node (lf 103916399648939) (lf 9298140903429819285568) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106603545) (lf 891820491177246788) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719037) (lf 882796796362391590) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537051025421) (lf 688152) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115943860034904130) (lf 8855419057754612645974) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1135028616763637916) (lf 91269397528584) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326221) (lf 120956212052060) (lf 3326221) (lf 3326221))) (node (node (lf 12953329809) (lf 837755298235498524) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 105015307042866) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960491) (lf 909834881834975240) (lf 7449960491) (lf 7449960491)) (node (lf 3293515) (lf 6936741474914936373286) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155655) (lf 3539297) (lf 972868786225610790) (lf 155655)) (node (lf 15503646887) (lf 963856087936303132) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 14966489196) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 120953527566344) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 16107044899) (lf 7969876246530466807864) (lf 13624270987)) (node (lf 4094107685) (lf 138554572243056) (lf 4094107685) (lf 4094107685)) (node (lf 120410953375891) (lf 1098983323848310826) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305946681) (lf 7748515293456293724172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85771907383428) (lf 8043564121643404345360) (lf 945864780378947654) (lf 85771907383428)) (node (lf 4362575901) (lf 1135017065582329928) (lf 4362575901) (lf 4362575901)) (node (lf 16644776136) (lf 108864469827654) (lf 16644776136) (lf 16644776136)) (node (lf 2056431) (lf 1098976175546335282) (lf 2056431) (lf 2056431))) (node (node (lf 121508719763613) (lf 963875879145439256) (lf 121508719763613) (lf 121508719763613)) (node (lf 127007486189767) (lf 115461539381256) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876131) (lf 111055640756232) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 882803388063301668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3285391) (lf 882798992432857130) (lf 1597587)) (node (lf 1053944578863022218) (lf 105565599039546) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849485) (lf 122608834625572) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852679219) (lf 81373256581132) (lf 7852679219) (lf 7852679219))) (node (node (lf 112709673787525) (lf 963880282359513160) (lf 9002983986652628320312) (lf 112709673787525)) (node (lf 100617327796375) (lf 927841584434233398) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045637) (lf 105015306715186) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521802424) (lf 945832894541742092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14429642887) (lf 7600977371862391160848) (lf 1098997064119681112) (lf 14429642887)) (node (lf 516151) (lf 981896874993287244) (lf 516151) (lf 516151)) (node (lf 9224371956933029675162) (lf 122609640243282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 990895282047385660) (lf 1056881) (lf 1056881))) (node (node (lf 10551816850932691550222) (lf 1117004865827602456) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7047028807) (lf 860280996711710732) (lf 7047028807) (lf 7047028807)) (node (lf 7315693605) (lf 846774590507466760) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 990895278289027108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 1335363) (lf 7969840214434912895026) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 138551351017536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998051014) (lf 860285396503117862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306159701) (lf 6567788564747913576460) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301985295) (lf 819734300642705424) (lf 8117477222917199183932) (lf 5301985295)) (node (lf 8120639513) (lf 9150503900445091135552) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 122607895412792) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 107762072191012) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107127819) (lf 8855401004873196158992) (lf 6107127819) (lf 6107127819)) (node (lf 12953526433) (lf 8855419053356566134862) (lf 12953526433) (lf 12953526433)) (node (lf 6241755165) (lf 76968229961736) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 111060607402058) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 102265050841116) (lf 2214830105) (lf 2214830105)) (node (lf 118760746303684) (lf 1004423672578670604) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781927) (lf 101162317971464) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 972892974139195428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143287027277828) (lf 981874339434151964) (lf 9003001997752602951730) (lf 9740205143287027277828)) (node (lf 32439284424723) (lf 13825114190) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583932433) (lf 122606687453222) (lf 7583932433) (lf 7583932433)) (node (lf 8121147479) (lf 7231952416195958210572) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 8043483056850111528976) (lf 7969903274725300846660) (lf 9731956877)) (node (lf 138001394393259) (lf 918844280784126024) (lf 138001394393259) (lf 138001394393259)) (node (lf 48934106505241) (lf 1004418178778546244) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153060609606975676) (lf 91269398102054) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10478164982626875817996) (lf 16643981336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125907840344261) (lf 12819005448) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827031) (lf 103364025614344) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 134150351650924) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 9150449837458353291292) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 105015978131516) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 107759119400968) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 7969795171841569341478) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1098969576329019430) (lf 1138821)) (node (lf 1507494) (lf 9150666010240467468316) (lf 1507494) (lf 1507494)) (node (lf 6241755205) (lf 122606686879780) (lf 6241755205) (lf 6241755205)) (node (lf 16040943791) (lf 81373255991308) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 16644595832) (lf 9002893914660080746552) (lf 7453250302387237781643)) (node (lf 1387172460931514418) (lf 7527136373262611120182) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1089988771729391762) (lf 860290894866645042) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445145505848) (lf 882782500026875916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771907383428) (lf 7527136352371890192400) (lf 8117540281008563880010) (lf 85771907383428)) (node (lf 106115557187741) (lf 8855419050058031251528) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398278171) (lf 1004418179181199434) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023647) (lf 909828289731313720) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730829) (lf 918844280247222296) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023109831) (lf 12818645000) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 6979616776) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 846777889042399268) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 990885383489945642) (lf 2483101701)) (node (lf 61026049810471) (lf 12482936890) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713499443340) (lf 122609640030244) (lf 112713499443340) (lf 112713499443340)) (node (lf 7718199347) (lf 801717702841630732) (lf 7718199347) (lf 7718199347))) (node (node (lf 7526974222789667537028) (lf 1080976071694614604) (lf 101162318364728) (lf 7526974222789667537028)) (node (lf 9076653869361651925142) (lf 900822185693216826) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1004406083345154104) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 972854492574449676) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846089) (lf 8855355968876922372112) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 8855401037858544992332) (lf 1564855) (lf 1564855)) (node (lf 6241869909) (lf 118760074477656) (lf 6241869909) (lf 6241869909)) (node (lf 17249050865) (lf 891820488291565636) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 1117005965339246616) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 860290892316508172) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 972875381952888840) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 891820483057057828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 927831143100301328) (lf 9002857882564526833714) (lf 4765048839)) (node (lf 12953444497) (lf 117661166649416) (lf 12953444497) (lf 12953444497)) (node (lf 8781650092016033906830) (lf 1004406082137194534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566549) (lf 8117315066942334484492) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892722831) (lf 927820693310210064) (lf 945859282820808764) (lf 13892722831)) (node (lf 16711622839) (lf 8855365002464456196160) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 972882535489667132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 118757188632612) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 9298239956233342550032) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 981902372551442516) (lf 581699) (lf 581699)) (node (lf 68725718556701) (lf 882782497342062600) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 115458653880402) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 113260167282716) (lf 2214797329) (lf 2214797329)) (node (lf 14497161412) (lf 122604942622732) (lf 14497161412) (lf 14497161412)) (node (lf 13282160193960349040712) (lf 909830483788398600) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162439) (lf 118754504278052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 12214362166) (lf 7231970454783723536440) (lf 2885787659)) (node (lf 133603213598867) (lf 138552290541646) (lf 133603213598867) (lf 133603213598867)) (node (lf 12396716463577138528272) (lf 1004400584847409194) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712130791) (lf 828739304229896204) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 102264245534736) (lf 945863681135755332) (lf 5570256915)) (node (lf 7010609527555859234970) (lf 9150503904843137646664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 122608700686404) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 972870987933220906) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10478164998020239958028) (lf 918834384642424856) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1026932878649893058) (lf 122606686879752) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1585337443753328672) (lf 115458653700104) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3490077) (lf 909818389160312868) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 900805693018800156) (lf 1400995) (lf 1400995)) (node (lf 8634058124478226456770) (lf 122608835264582) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930637) (lf 972886377069330440) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408215) (lf 7969840207837843128358) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 6936804527508742930474) (lf 1138823)) (node (lf 10994736881380117200906) (lf 119858445107246) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241755149) (lf 122607492284452) (lf 6241755149) (lf 6241755149)) (node (lf 8855513644349823500462) (lf 846758103201841164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797105876965343236) (lf 105564055699520) (lf 7969903268128231079992) (lf 9887797105876965343236)) (node (lf 30239992635415) (lf 9150449851752004452406) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 1004411580500721714) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 891789699013197836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1677910023) (lf 7527172381168909221904) (lf 111057923014730) (lf 1677910023)) (node (lf 105565801365660) (lf 9298276015816687157320) (lf 105565801365660) (lf 105565801365660)) (node (lf 12765696388745191309338) (lf 111063493050442) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445859000902036996286) (lf 101165002719288) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939724) (lf 1080973869248479256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486430125394151096454) (lf 134153237331976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 91266713174024) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 101162049536036) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 7305739413381651562546) (lf 4630814725)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 122610311200804) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 891789696731217932) (lf 16443662515) (lf 16443662515))) (node (node (lf 918820095555379332) (lf 119852807913507) (lf 7748515319844572790844) (lf 918820095555379332)) (node (lf 4362543159) (lf 7600959383852160712768) (lf 4362543159) (lf 4362543159)) (node (lf 12617969311018801217558) (lf 1004413779926663224) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8255135803) (lf 76973062553612) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210760) (lf 7896134284241535614992) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806492703664705601592) (lf 9150666036628746534988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 51133398294605) (lf 122610311299164) (lf 51133398294605) (lf 51133398294605)) (node (lf 17248952513) (lf 107762072485956) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 136347495596056) (lf 1564827) (lf 1564827)) (node (lf 57730333745221) (lf 891817738975625228) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1098976173398310920) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 1098986069003108388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 1597464) (lf 882803390747803698) (lf 13355901063)) (node (lf 16174817425) (lf 138551887888456) (lf 16174817425) (lf 16174817425)) (node (lf 647241) (lf 909832139229970470) (lf 647241) (lf 647241)) (node (lf 1135043461982863588) (lf 765688909446594572) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706439) (lf 1080943082922508304) (lf 9002983988851651575868) (lf 13892706439)) (node (lf 33539064487979) (lf 1116998268757901376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 105015977803836) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 134150351650852) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 12885426200) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1080983764853276756) (lf 1630403) (lf 1630403)) (node (lf 139103053652125) (lf 990868890009567240) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178765) (lf 118757188763736) (lf 3178765) (lf 3178765))) (node (node (lf 270353) (lf 131951865233436) (lf 270353) (lf 270353)) (node (lf 99740291233317385855918146) (lf 14966489124) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925227) (lf 103361072824328) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 1098999263142838308) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885902347) (lf 13423108168) (lf 7969840217733447778360) (lf 2885902347)) (node (lf 1089973376418857106) (lf 16643981396) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 50033483997203) (lf 909832139498405930) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880247) (lf 7305757406889440149516) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 113259361976336) (lf 972885278900027460) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 8043708267617806041160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901705) (lf 909835989198389318) (lf 8120901705) (lf 8120901705)) (node (lf 1007727) (lf 846774596413128754) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 1080963973643681816) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878448541828) (lf 105015708942344) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942183) (lf 9932996616) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 91266444738596) (lf 3473695) (lf 3473695))) (node (node (lf 30239724199943) (lf 9298059818845317169180) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 122609640570962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 111057654333448) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391835) (lf 9002857875967457067046) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 909818391442309158) (lf 286725)) (node (lf 11745419399) (lf 9298077833243826683932) (lf 11745419399) (lf 11745419399)) (node (lf 5167996941) (lf 12819005544) (lf 5167996941) (lf 5167996941)) (node (lf 7584210991) (lf 118754235842568) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 1335380) (lf 7305793459875714990136) (lf 11476770955)) (node (lf 4094058533) (lf 136354072559706) (lf 4094058533) (lf 4094058533)) (node (lf 102158438020455122562727954) (lf 122606955855914) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 846753703007846412) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 136349106503696) (lf 1098986069003403332) (lf 14161240211)) (node (lf 4094124061) (lf 981894675970031688) (lf 4094124061) (lf 4094124061)) (node (lf 14564376776) (lf 1004423676470984774) (lf 14564376776) (lf 14564376776)) (node (lf 2105567) (lf 990889784489246770) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682645) (lf 918839882200645656) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217785703672605851654) (lf 122608834625544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 103358119837704) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 93465736462372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3244397) (lf 7231970447087142141994) (lf 1335435)) (node (lf 837765199679471754) (lf 12214501430) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468941) (lf 107764957872164) (lf 59929625468941) (lf 59929625468941)) (node (lf 17181843694) (lf 972858892768444428) (lf 17181843694) (lf 17181843694))) (node (node (lf 112709673787531) (lf 918844280247222307) (lf 8117540271112959230008) (lf 112709673787531)) (node (lf 135802102669491) (lf 7600977392753112088630) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076869) (lf 1004423675128807474) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284696) (lf 909804097791148044) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159251) (lf 8855337954478412857360) (lf 990910672525819992) (lf 12282159251)) (node (lf 1564735) (lf 9150512914241415659596) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 990907379560972370) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 909830488754569276) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 963882476215304216) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 122604942032908) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 93465468026888) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 909830483788398628) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3383707) (lf 828760195219259442) (lf 1105927)) (node (lf 16040452239) (lf 119859653066816) (lf 16040452239) (lf 16040452239)) (node (lf 113813078204559) (lf 134153237332004) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 76972793561100) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 1080983768276009050) (lf 9002893916859104002108) (lf 5301723147)) (node (lf 66524279136281) (lf 9298059838636526469184) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441748119) (lf 105015709335608) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 97866467393572) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 981863889644453904) (lf 3959660571) (lf 3959660571)) (node (lf 141300197728441) (lf 8043744299713359953998) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389369941) (lf 134155384815720) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 108861584146502) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 1135026961187029016) (lf 1564815) (lf 1564815)) (node (lf 7047028745) (lf 972882532268441612) (lf 7047028745) (lf 7047028745)) (node (lf 16040911047) (lf 972878680487821320) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 990902974870536228) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 864780749122306076) (lf 8117540267814424346674) (lf 9740205138888510980100)) (node (lf 7717969971) (lf 131955086458956) (lf 7717969971) (lf 7717969971)) (node (lf 7583932489) (lf 1004423674323501094) (lf 7583932489) (lf 7583932489)) (node (lf 138555110105316) (lf 801717706465624076) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 18143082815497) (lf 7600761199080276983824) (lf 1098981670956892220) (lf 18143082815497)) (node (lf 103916399648923) (lf 9150666030031676768320) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401673) (lf 1004411581708681284) (lf 5973401673) (lf 5973401673)) (node (lf 141304224522429) (lf 945847191145693222) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129505521677) (lf 14362001432) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 14966128703) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135028616763637916) (lf 93468420816904) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490065) (lf 1098999265290518620) (lf 3490065) (lf 3490065))) (node (node (lf 105563922071696) (lf 7379562406379015110684) (lf 105563922071696) (lf 105563922071696)) (node (lf 113813212455051) (lf 122607493087282) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 945863679390810120) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 765703203097755686) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 990883184735125542) (lf 155659)) (node (lf 15503515783) (lf 981870486714220572) (lf 15503515783) (lf 15503515783)) (node (lf 59929625469003) (lf 134153237594228) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194319) (lf 7248609288) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 16107462768) (lf 8117450199120411656248) (lf 11476885643)) (node (lf 7852236857) (lf 138555109113976) (lf 7852236857) (lf 7852236857)) (node (lf 133605092909203) (lf 1099000916034355242) (lf 133605092909203) (lf 133605092909203)) (node (lf 66527500640313) (lf 7969876222341210996748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85771907383428) (lf 7084369458605781860368) (lf 972886378143219782) (lf 85771907383428)) (node (lf 8389140541) (lf 8855401035659521736776) (lf 8389140541) (lf 8389140541)) (node (lf 1794139) (lf 122608834936902) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 846777894948012088) (lf 2056415) (lf 2056415))) (node (node (lf 103914386137229) (lf 1080969471201902616) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986823) (lf 122609640030216) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 115454224138248) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 972875381952888868) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 8117459198623085019178) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 109963645616186) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793800333) (lf 111063492804644) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986896947) (lf 1098959682335047692) (lf 7986896947) (lf 7986896947))) (node (node (lf 112710479126669) (lf 963880284506996808) (lf 990893080071340088) (lf 112710479126669)) (node (lf 135801968418983) (lf 9150512902146787754038) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 122607492759602) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315055288) (lf 9002956940865608237068) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429905047) (lf 918813494458548240) (lf 1098997064119713880) (lf 14429905047)) (node (lf 516143) (lf 1080976068271833164) (lf 516143) (lf 516143)) (node (lf 9224371956933029609626) (lf 1098993770618060882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 103364025974844) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 113255335444504) (lf 1319067) (lf 1319067)) (node (lf 4899528713) (lf 860285394758287372) (lf 4899528713) (lf 4899528713)) (node (lf 7852564549) (lf 882803388063301640) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 103361072824356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 8117414167024857743410) (lf 4764803079)) (node (lf 1581231) (lf 112163608428616) (lf 1581231) (lf 1581231)) (node (lf 999912930287337614) (lf 1004400584578973734) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 6936723446222775697420) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 864770297587499024) (lf 909830485801779260) (lf 9731956875)) (node (lf 66524816023577) (lf 9298077853035035983936) (lf 66524816023577) (lf 66524816023577)) (node (lf 118211661586583) (lf 882810542942093372) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 108861583835172) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 8855419019271705673744) (lf 6107389979) (lf 6107389979)) (node (lf 17248559289) (lf 9298140911126400680014) (lf 17248559289) (lf 17248559289)) (node (lf 8389369885) (lf 801717702841434120) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1098989369685868618) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 105563585773596) (lf 2214830097) (lf 2214830097)) (node (lf 13490503876) (lf 105012756545548) (lf 13490503876) (lf 13490503876)) (node (lf 15503777959) (lf 1098979471933243400) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 115455700910116) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 1080953531236483100) (lf 97863783481394) (lf 1138699)) (node (lf 102816619585683) (lf 119860592590926) (lf 102816619585683) (lf 102816619585683)) (node (lf 925769) (lf 1098983323579875366) (lf 925769) (lf 925769)) (node (lf 8121147447) (lf 7305739392490930634764) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 8855139796094808195088) (lf 8117477227315245695044) (lf 10805715085)) (node (lf 138001394393243) (lf 7896125307828606435400) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526426882073) (lf 1004421477313478724) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345000124) (lf 1098969578476568614) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164998020239958042) (lf 16912449560) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 112713432342661) (lf 14966489096) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 107762072190984) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 846767993437601828) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 9298023790048298139676) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 122608164175932) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 107759387836424) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 801732000385220646) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 6789203553321033809962) (lf 1204357)) (node (lf 1400875) (lf 102266258800686) (lf 1400875) (lf 1400875)) (node (lf 7315497029) (lf 105014769303588) (lf 7315497029) (lf 7315497029)) (node (lf 16040911055) (lf 747678911399510028) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 16912769148) (lf 7969885253729721565240) (lf 1155085)) (node (lf 1387172460931514404) (lf 7600923349557583544374) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 1089990970752647314) (lf 1004406082942500914) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955257345633878072) (lf 9002893890470824935436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10470203524) (lf 864770298930003984) (lf 972888577434910794) (lf 10470203524)) (node (lf 139101174472891) (lf 9298140907827865796680) (lf 139101174472891) (lf 139101174472891)) (node (lf 67626072694859) (lf 972888583004946506) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023615) (lf 945857086750343224) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 927851479636181016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 14966128648) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925283) (lf 7248052232) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 882806686598234148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 93465736970282) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 131953878499386) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120960038027404) (lf 118760074313764) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577896691) (lf 828739301008506892) (lf 16577896691) (lf 16577896691))) (node (node (lf 918813498284261508) (lf 113255335444515) (lf 1098979471933636664) (lf 918813498284261508)) (node (lf 9076653869361651826838) (lf 7896125300132025040954) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587207) (lf 1004410481391730744) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332411) (lf 9002983962463372509196) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330573015638421454856) (lf 9150503874056812068880) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564847) (lf 9150548943038434689100) (lf 1564847) (lf 1564847)) (node (lf 6241869901) (lf 122610042896472) (lf 6241869901) (lf 6241869901)) (node (lf 17249050817) (lf 945863683820109892) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826977) (lf 117653516222488) (lf 1826977) (lf 1826977)) (node (lf 5973286981) (lf 1004406080392364044) (lf 5973286981) (lf 5973286981)) (node (lf 16376438980) (lf 990889780730806280) (lf 16376438980) (lf 16376438980)) (node (lf 3440955) (lf 909834881834975268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 7305793456577180106802) (lf 11208351879)) (node (lf 1581201) (lf 119860189937736) (lf 1581201) (lf 1581201)) (node (lf 647245) (lf 882810541465698342) (lf 647245) (lf 647245)) (node (lf 112434676557187077582389332) (lf 747674511205515276) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 79170474541072) (lf 9002956967253887303740) (lf 11745222795)) (node (lf 16711688377) (lf 9150512907644345892928) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571222) (lf 1004423675799896124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 120956211920932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 10469212184) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 1080981565829988436) (lf 614467) (lf 614467)) (node (lf 139103053766861) (lf 891789696731021320) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227913) (lf 115458653913170) (lf 3227913) (lf 3227913))) (node (node (lf 4362346521) (lf 10469670940) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 1098983321835044876) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 945859281344233480) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211591) (lf 1098997064119549988) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 12483584058) (lf 7305757431078695960632) (lf 5033271307)) (node (lf 837769598262853778) (lf 14362001492) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728595) (lf 1004406082405629994) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 828739304498331660) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 105562780467216) (lf 9002956971651933814852) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 9298077857433082495048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865737) (lf 122608700719172) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056891) (lf 93468421324842) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 927841584031383576) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 105014769303560) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 118757188632584) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 945847186716147748) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 8043681221830785957916) (lf 1466531) (lf 1466531)) (node (lf 8043708269824413548682) (lf 111063493410890) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824881924623630630988) (lf 108858631045128) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424599) (lf 8117414160427787976742) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 7231952432688632627242) (lf 1204359)) (node (lf 102816082649227) (lf 131953073193006) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315496973) (lf 105015708942372) (lf 7315496973) (lf 7315496973)) (node (lf 1974385) (lf 882786900220870668) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474236461066) (lf 963875884313002048) (lf 909828286778523704) (lf 9887797112474236461066)) (node (lf 65424633258023) (lf 7527172402059630149686) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610195) (lf 945860937054306354) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956283609) (lf 891789699281633292) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691192343) (lf 7600959357463881646096) (lf 1098989367538319434) (lf 3691192343)) (node (lf 138551351550138) (lf 927853679062138956) (lf 138551351550138) (lf 138551351550138)) (node (lf 121510733439179) (lf 122609103339594) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 101165002752056) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 1117002666804314136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466154191170060422) (lf 134155384815624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 828755793682972680) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 101162317971492) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7748461271151486107698) (lf 10000375941)) (node (lf 11745452175) (lf 112163071557696) (lf 11745452175) (lf 11745452175)) (node (lf 5302214727) (lf 12818645028) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 909804095509135372) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 119857706909780) (lf 7969876248729490063420) (lf 1171471)) (node (lf 3825655833) (lf 900825484228100160) (lf 3825655833) (lf 3825655833)) (node (lf 12618104419557713788950) (lf 1004418177973239864) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599027) (lf 1098955282677825548) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573028833030774792) (lf 8043708236831480463376) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788228421268288241696) (lf 963883575726997582) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 51133398294557) (lf 122610311331932) (lf 51133398294557) (lf 51133398294557)) (node (lf 1157563659344281792) (lf 107762072518724) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1826971) (lf 138546787287064) (lf 1826971) (lf 1826971)) (node (lf 48933166948361) (lf 1004411577950584844) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 846777889042399240) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 909835981346619428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 105564055535640) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 131954281660560) (lf 113263388508236) (lf 131954281660560) (lf 131954281660560)) (node (lf 925775) (lf 1004413778718703654) (lf 925775) (lf 925775)) (node (lf 1135043461982863588) (lf 6789203536828359393292) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892968591) (lf 1116971880478343184) (lf 990895279094595644) (lf 13892968591)) (node (lf 67623924949035) (lf 1135012667535818816) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401685) (lf 122608163848252) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245789) (lf 765703206050545702) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 13422362648) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 1135026961187029076) (lf 1663171) (lf 1663171)) (node (lf 138553297944780) (lf 76972793364488) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195149) (lf 118757188796504) (lf 3195149) (lf 3195149))) (node (node (lf 532513) (lf 136349911810076) (lf 532513) (lf 532513)) (node (lf 99740291179273090748661770) (lf 105014501736486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 103361341259784) (lf 7449976939) (lf 7449976939)) (node (lf 3162443) (lf 7248609316) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033385995) (lf 13423370312) (lf 8117414170323392626744) (lf 5033385995)) (node (lf 8929061901273685835922) (lf 16912449620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63228026216531) (lf 1004418177033715754) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 7453331359479384997900) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 9664364560) (lf 9002983993249698086980) (lf 14161191059)) (node (lf 1548349) (lf 8855365006862502707272) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 1004413780866187334) (lf 5973286937) (lf 5973286937)) (node (lf 14093889000144529899582) (lf 882803393432158258) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121506572230797) (lf 1116992771199516696) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 105015977410568) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 134150351650824) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 91266713174052) (lf 3490079) (lf 3490079))) (node (node (lf 10846928735012479320070) (lf 7600977378459460927516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 118760074805336) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 972892974139195400) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3539291) (lf 7453367402570055188518) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 9002920926362240368678) (lf 548869)) (node (lf 15503581351) (lf 8855364982673246896156) (lf 15503581351) (lf 15503581351)) (node (lf 51132458688581) (lf 14966489192) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 118754504278024) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 14362632278) (lf 7453367412465659838520) (lf 13624254603)) (node (lf 7852236851) (lf 138553095848026) (lf 7852236851) (lf 7852236851)) (node (lf 102158438020456222074355730) (lf 105014769844266) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077785) (lf 9002857861673805905932) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 138548129792016) (lf 1098986069003436100) (lf 14161436819)) (node (lf 8389107771) (lf 1080973869248577608) (lf 8389107771) (lf 8389107771)) (node (lf 16644776150) (lf 108864469794886) (lf 16644776150) (lf 16644776150)) (node (lf 2105535) (lf 97866467835954) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638221) (lf 927847081589604376) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821732469624815622) (lf 111063492804616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 107756703219720) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 828760191729549348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3309933) (lf 7969840210036866383914) (lf 1597579)) (node (lf 1053944579064422562) (lf 131953610063926) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849541) (lf 122608700391460) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990771) (lf 990873291277959180) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093899) (lf 918844286085726280) (lf 972878681561825336) (lf 112710479093899)) (node (lf 101717107859607) (lf 7896125297933001785398) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672078421) (lf 105015306682418) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284664) (lf 9002920912068589207564) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 9150485859658302554128) (lf 9003002018643323879512) (lf 14429642899)) (node (lf 532543) (lf 9298086866831360507980) (lf 532543) (lf 532543)) (node (lf 9224371956933029675210) (lf 1004423677276291154) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 945859285773598780) (lf 1056889) (lf 1056889))) (node (node (lf 221199) (lf 981896874993221656) (lf 221199) (lf 221199)) (node (lf 40136939708425) (lf 860278797688422412) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1098971775351734280) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 945859281344233508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 9002839868166017318962) (lf 1006706695)) (node (lf 96218744414351) (lf 131954281152576) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 134155384815652) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 76973061996556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239495) (lf 702640708586242064) (lf 891816087292264508) (lf 3154239495)) (node (lf 4362543129) (lf 7600977398250670227520) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415303) (lf 122607895380024) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315707) (lf 101165002326052) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 1080943082922999824) (lf 6107144219) (lf 6107144219)) (node (lf 12953559201) (lf 8855401038958056620110) (lf 12953559201) (lf 12953559201)) (node (lf 6241820701) (lf 134153237332076) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 1098987170662613062) (lf 3252619) (lf 3252619))) (node (node (lf 1826959) (lf 1117024657037197336) (lf 1826959) (lf 1826959)) (node (lf 57730333745161) (lf 1004421473555382284) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 990893079265738760) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 111057654333476) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143286557491204) (lf 900809546141335580) (lf 972875383026942002) (lf 9740205143286557491204)) (node (lf 3959840787) (lf 136353133035596) (lf 3959840787) (lf 3959840787)) (node (lf 925773) (lf 105014501376038) (lf 925773) (lf 925773)) (node (lf 2023543) (lf 9002812825677532119052) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 702640712344371216) (lf 7969885260326791331908) (lf 1140957193)) (node (lf 138001394393267) (lf 9298239982621621616704) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901719) (lf 909834889686761540) (lf 8120901719) (lf 8120901719)) (node (lf 139104664395965) (lf 972868788909965350) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569869) (lf 14630469656) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115941660810297348) (lf 105012755791880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138553297830044) (lf 97866467393544) (lf 138553297830044) (lf 138553297830044)) (node (lf 3375385) (lf 9932996712) (lf 3375385) (lf 3375385))) (node (node (lf 1335331) (lf 7527136358968959959068) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 105015709696056) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 972885277557686280) (lf 16040943819) (lf 16040943819)) (node (lf 3211601) (lf 6936777503711955402790) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 9003001991155533185062) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1134992876326518812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 134155385077876) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 134148204068872) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 16107044931) (lf 882806689014251576) (lf 13624369291)) (node (lf 7852204069) (lf 7527109351664846848054) (lf 7852204069) (lf 7852204069)) (node (lf 1089990970954113218) (lf 860288695843356722) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950812216) (lf 8117450174931155845132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10470203538) (lf 9150404794865009737744) (lf 990900776921169990) (lf 10470203538)) (node (lf 68723839311901) (lf 9150548940839411433544) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398278219) (lf 1098987173548294214) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 882806691967041592) (lf 2056383) (lf 2056383))) (node (node (lf 121506572181645) (lf 1116998268757737496) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 120959097602056) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 118753161674760) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 990889780730806308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3277173) (lf 909820590197129258) (lf 1089541)) (node (lf 1433647) (lf 112162668904506) (lf 1433647) (lf 1433647)) (node (lf 120960038027460) (lf 122609103093796) (lf 120960038027460) (lf 120960038027460)) (node (lf 8255332435) (lf 747674506507878412) (lf 8255332435) (lf 8255332435))) (node (node (lf 112710479093893) (lf 1080973872671359048) (lf 990893080339775544) (lf 112710479093893)) (node (lf 7010591510958326464662) (lf 9150666024534118629430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262711230546) (lf 1098983324385181746) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153058410180837560) (lf 8117540246923703418892) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 963870385950048390) (lf 7896125277042280857616) (lf 120953527664732) (lf 963870385950048390)) (node (lf 1581247) (lf 1117004865827668044) (lf 1581247) (lf 1581247)) (node (lf 9224371956382669815962) (lf 1004423677678944344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056833) (lf 103364026007612) (lf 1056833) (lf 1056833))) (node (node (lf 1319063) (lf 963883575726948376) (lf 1319063) (lf 1319063)) (node (lf 57730333745223) (lf 1004400582834143244) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 891810587452260360) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 103361341259812) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764852231) (lf 9664225296) (lf 846774593460338738) (lf 4764852231)) (node (lf 1433745) (lf 113263120072776) (lf 1433745) (lf 1433745)) (node (lf 1071978770998050958) (lf 1004403883113906214) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389599349) (lf 7231871351402665394188) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956871) (lf 900799095143333904) (lf 909830486070214716) (lf 9731956871)) (node (lf 12953526455) (lf 927847081992372288) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 1004411581171810364) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 111060607123492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 9298140877041540218896) (lf 10537361555) (lf 10537361555)) (node (lf 9445602264933595545760) (lf 9150666037728258162766) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68725718556749) (lf 828739301008310280) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326211) (lf 972892978165776466) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 109961632350236) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303684) (lf 122604942589964) (lf 118760746303684) (lf 118760746303684)) (node (lf 1108016365720617126) (lf 882808885621522440) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293509) (lf 990910671452045348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006739467) (lf 11678277678) (lf 1098976173398753330) (lf 1006739467)) (node (lf 133603213631667) (lf 131955220676686) (lf 133603213631667) (lf 133603213631667)) (node (lf 598033) (lf 1099000915765919782) (lf 598033) (lf 598033)) (node (lf 7986667575) (lf 7969822179145682452492) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170764) (lf 95667175669776) (lf 909834884116725828) (lf 87970662170764)) (node (lf 102816351084699) (lf 8043699260418551283784) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 1004423676336767044) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 828755799857102890) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280076) (lf 864791188308672536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571875973) (lf 12818087944) (lf 125907571875973) (lf 125907571875973)) (node (lf 761945) (lf 108861583835144) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 882796790993436708) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 7527172387765978988572) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 107764958527556) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 1098986069003108360) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 9002812839971183280166) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 6936777505910978658346) (lf 1335429)) (node (lf 58827831894059) (lf 109962840309806) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167947789) (lf 122606955348004) (lf 5167947789) (lf 5167947789)) (node (lf 16040911023) (lf 801722106928054284) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 1080966176089964602) (lf 891813888269008952) (lf 42333143965709)) (node (lf 1499191) (lf 864791189650931766) (lf 1499191) (lf 1499191)) (node (lf 8929206034056095482002) (lf 882810542271004722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 7453376395475658784780) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 8855301925681393827856) (lf 990902975675990090) (lf 1237015)) (node (lf 139100906021021) (lf 9150666034429723279432) (lf 139100906021021) (lf 139100906021021)) (node (lf 50033349713947) (lf 1004421477716131914) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958111) (lf 972878684514615352) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 109956800512024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489772093634) (lf 12818677768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 134148203511816) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 972878680487821348) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 6936804531906789441586) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 136351925076026) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 122610042732580) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846332147) (lf 846753699786424332) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379338) (lf 1080977167783411747) (lf 1098979471933669432) (lf 918820095555379338)) (node (lf 9076653868811560468630) (lf 1135009369000935482) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 891817741928415288) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255266907) (lf 990868890815528972) (lf 8255266907) (lf 8255266907))) (node (node (lf 10330573028833030774806) (lf 9298077826646756917264) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1581121) (lf 8855419052257054507084) (lf 1581121) (lf 1581121)) (node (lf 8389369947) (lf 1099000919121363032) (lf 8389369947) (lf 8389369947)) (node (lf 17249018097) (lf 972885281584382020) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269911) (lf 119852807913496) (lf 1269911) (lf 1269911)) (node (lf 7047028805) (lf 882810539720867852) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 97863514603528) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 107759119400996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 89620666875928) (lf 7969876243231931924530) (lf 13355835527)) (node (lf 1974465) (lf 131954818023496) (lf 1974465) (lf 1974465)) (node (lf 7583948877) (lf 1004410480183771174) (lf 7583948877) (lf 7583948877)) (node (lf 139104933028083) (lf 9002758782482003574796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 963849490866044944) (lf 972880880585080892) (lf 13892706443)) (node (lf 136352328261814) (lf 963875879145603136) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061472918) (lf 105015977771068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 9932963876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 864776894657298456) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 1117010363385823316) (lf 680003) (lf 680003)) (node (lf 121510733389981) (lf 945832893064773640) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293449) (lf 1098993767732379730) (lf 3293449) (lf 3293449))) (node (node (lf 270361) (lf 117658213859356) (lf 270361) (lf 270361)) (node (lf 58829174317131) (lf 1099000914021089292) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860044872) (lf 972880879511109640) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227975) (lf 120953259130916) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885804043) (lf 12482797626) (lf 7453331383668640809016) (lf 2885804043)) (node (lf 1089973376620322978) (lf 14630469716) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 50033618231379) (lf 882810541734133802) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 9002839847275296391180) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 109960827043856) (lf 8117540277710028996676) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 927851480038883400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48933972287513) (lf 1098986074036666436) (lf 48933972287513) (lf 48933972287513)) (node (lf 1056887) (lf 1098971777499824170) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186389) (lf 100061195714584) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412634141899923931268) (lf 105015306240008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 120956211920904) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 972868784883023908) (lf 3408159) (lf 3408159))) (node (node (lf 1315106069256880132) (lf 8855337961075482624028) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634004080183119200394) (lf 122609103700042) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408036) (lf 108858899480584) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490135) (lf 846767996390572070) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 7453313361573549899818) (lf 1335431)) (node (lf 129205167055019) (lf 102266795671606) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 122607894986788) (lf 59929625468997) (lf 59929625468997)) (node (lf 70926084186217) (lf 891794099475628044) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887797112474035109892) (lf 981890282822516800) (lf 909828287046959160) (lf 9887797112474035109892)) (node (lf 93696104730989123407855638) (lf 900819986669961270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 1004418177570586674) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283577) (lf 9002902897670079692812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 900799095949033488) (lf 972892975481421906) (lf 5838675991)) (node (lf 1135012671898730652) (lf 7896134317226884448332) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138003542139083) (lf 111063493083210) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 1098979474081218616) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615890572) (lf 1135017065582231576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 105013293711372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 846770192460890120) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1098979471933243428) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 7969822200036403380274) (lf 13221601413)) (node (lf 16040452267) (lf 113262583201856) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 14966128676) (lf 7449731143) (lf 7449731143)) (node (lf 16577880243) (lf 945832893064970252) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 131952334995540) (lf 8117450201319434911804) (lf 3154255887)) (node (lf 8120639543) (lf 8043681241621995257920) (lf 8120639543) (lf 8120639543)) (node (lf 12618104419557713690646) (lf 972882535221231672) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599019) (lf 1098955282677858316) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 8855364976076177129488) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 981897974504915022) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 51133398229021) (lf 12818677864) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 1098986071150985284) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 1080981565829988376) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 909832137485139980) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 882806686598234120) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 990900775847247908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 891803995751956615) (lf 109962102112280) (lf 891810589734125618) (lf 891803995751956615)) (node (lf 1466419) (lf 13690896460) (lf 1466419) (lf 1466419)) (node (lf 647185) (lf 1004418176765280294) (lf 647185) (lf 647185)) (node (lf 138555110105330) (lf 6936777489418304241676) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7600842263877932630150) (lf 85771570872336) (lf 990895279363031100) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 8855401031261475225664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 1098983325056270396) (lf 48934106603593) (lf 48934106603593)) (node (lf 139105067245757) (lf 801732003069575206) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 13690830872) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 1117024657037197396) (lf 1728707) (lf 1728707)) (node (lf 121510666272924) (lf 76973061799944) (lf 121510666272924) (lf 121510666272924)) (node (lf 3244301) (lf 1098997066267263064) (lf 3244301) (lf 3244301))) (node (node (lf 10805813393) (lf 138548935098396) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233316286277107722) (lf 122606687780902) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 1098981670956531720) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 134148204068900) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5033517067) (lf 13691543628) (lf 846777891995222072) (lf 5033517067)) (node (lf 4094107699) (lf 119861129461846) (lf 4094107699) (lf 4094107699)) (node (lf 63228026183699) (lf 972882534281707562) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 7969840193544191967244) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 117657408552976) (lf 990899677141106756) (lf 12013723795)) (node (lf 4362575931) (lf 9150512912042392404040) (lf 4362575931) (lf 4362575931)) (node (lf 8120901657) (lf 945864786217418822) (lf 8120901657) (lf 8120901657)) (node (lf 2105595) (lf 891810592686915634) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730843) (lf 864793387331960856) (lf 121508719730843) (lf 121508719730843)) (node (lf 56630687948871) (lf 107764957872136) (lf 56630687948871) (lf 56630687948871)) (node (lf 876579) (lf 93461307228168) (lf 876579) (lf 876579)) (node (lf 3522847) (lf 846770192460890148) (lf 3522847) (lf 3522847))) (node (node (lf 10847144907794593103878) (lf 918820091528314908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996997) (lf 122610043224152) (lf 5167996997) (lf 5167996997)) (node (lf 13429788193594314358860) (lf 115455700910088) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3318163) (lf 7969876236634862157862) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p31936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c90bd1730eb5485638486ff0d59484e207840b2201483601c920ca4230cc431b863b05e9483e0f6807f043548362d483688f23108c2d485e106a207b4039803904361e441b447cf8ffe1f3a905c6e70cbd482620f84211abd481e2788572a40b1cd437752038e460cf2900c351082a16a41b251ff80e646ea8fec5a70daa17f28fdd1730f0147e68ec87310e3547de1ad856d0ad60e7a8fac1331e1d47ce06980eea3e316bc2d59106a3df3ee42d38fba892f041c24b429f86560a7a8f6c7470f9147ae26e84e91345470e19391c2a3d300d41b251e786b6015c06e839ea3cb137427489bc84e300b454d82710565478e04383f4a3c315ac8ac802d029e07228efc47108ba24aa8eec7bb0f3321143cc41b38366071407751db90061dbe420876ea3b31afc35e859aa3af14e453140bb8bce186a05bc0b7002602ea8eac08707ed474e36085590ddd113e2b680dd089d474604383f8a39f1f04403c809100d470e0ee8340a37300f43c5802ca3631aec0a682dea33f182438d51678ad20cc4366871aa14b19140838278833f18d42cd86730cc106760ce81ad033d20962e18053070d1f76841875380ca1d363c18747907a1d4a3a0c0fb2129162685382131b8a3e5c8e1859d0e9a42a484187850e8e20943af85892136467c8558741204201fc3ee86d10da61b54852907b22ce39bc20891b8a2cf10b40c985668fbb177c31085f68e8337147cb91c30b3a1d3485490830f0a1d1c412875f0f021d043ee85892136177c1aa919f2156162c2c2916b047639bc1148075082246f48b3809f07be17f4852836b02c2143436885648e9b3e5c8cf90ab0b16161c845874d05220a2478b907b207e03ec13d82e3204207dc7379095807a1f4e0c6810a8e9b371484583bf2386162484d83550b3a1e1c3a687cf06ca102c20387d31cde429478b805d007a063c8d8810c8fa7371484583bf2386162484d8355233e42ac2ce90950b7a473c3a087d2a39f1f1c40b83670ca217523e9cdc5212a013484583bf2386162484d83550fa610f48b751c78ca22c2a357c6c30e351aae35787010d55470e0198f968e8b1ccc3744589a38637148cf90ab0b3a16242c291c721163e5c85491cf07ee4714737803f210618846e283c50b1216148e183f708761e0c3a287e723a210648528f17031e02e28e8c47301c202d28e2c43b21061e0c3a287e7078a10748e251cf87fa109c85286d30c42473684185fb2397469c3c251c98fe221143b351c7a33e0d842da51c581ce188423951c39b8a021c737803100da16747cb90a92383420c8dfc7850e8e1d7c8dd51bd8da610942fe51bb806210748dcc0e7013546de2c08821107620328b3c5df0806459a8dac5df0bf146c607887870e9a1f3c3c087410fd20d448cf90ab0b3a03ec07e903f214218ac251848306ce12cc8d851b38bc217e28d8c5890b060e841d2839d212946be0588175030207228d6c365235717f48d4c7cb234f20c441251a58c42174a8cfd0a9233e3e5c2d9908b0076465e2ce90828f23465c3c851a38f9e1d348d0c7872105467e3c3874d0f9e3e5c2d9908b00760d442ce919f082a0d928cfc5b32322422a8cec681025a0aca8cdc7dd0e8246663c09082a32f20ec3e351958f961d1c41291938c4217e28c8c3b7214d459e85490a70b3a160c03683550c4246442fc916707b94646013801b087610f41cd909483ef00e40f685b103ed463e2cb8587231b10b41bd518b8c861b3413d51898d0204b426a51878a3606ac3fd88410eed46163ee883b0eb50dde01f8376906f1dac4048836822b1b04295410f822a00540875181810a02c2003c403000d17fe1ae91808bf717fc2bb85faa3071e2c08551818bde02441fb51758af2174a8b5c085047608a23c5c0f901ee0722379d1750f15113e30c844e86eb0d641ba46f18de21bfc379515583ea4552003c007000645aa8bfc56d089d1f663ff87d8a2cb45943c8517d90761f728bdc35906f545e63a087d2a2ef1f4c8bac83b102d458e1ac9162a2e720ec3c847eb8faa1f7a002c0050006178410c47498e921faa8b8c007000245be2de838490331d1440c516d8baa15ec32a47d58e8a1f528b5c5df07b90de61ac8378a2d31f8c3ca51678fba459641d88208f1b20f43c651638b660dea8b0c0fb02251f8e3a687e2a2bf20ec3c5479390621e4a8aec5bf0ba9456e07e8112a2b3049c095802c953704a4092802c931f1b040aa852a92fb15a41f0844e867f0c9c19f466581f609e232fc6650b0e197a4b7c97d131e0b2c15f896e931f25f454d82bd131d25f616482bb058e25f28abc4f309e213744e0515581f618ec13c5153835e06dc0cd4b35935613a459a515182a205541fc514f884642e28a6c1b10372066a740ce811d0a108486f4e818846107c740514b85420b5a8a4d147217a0f04860514787720edc6ed508383d207da829c1f10b1e09bc1074f879f0e414c84151439cbe38dc1448e86a0a7450c7d8828120a53e1e7c3828d04fe0a2c7c851458e0e1bfc0a982f6a2870a0c1478f88a107420c7c3d143050e0a447c351439f3e0a1482350839f2640dc1449082a28311c448d513f88d2249289ec05500b20722899c03f226544ee01e8112a273126c2528f50a26f44dc01880331c2544de6b080371a9144d689a8eb30842449289ac423083e3aba899c42906f5) (ReplayFast.packedGroup 6 0x489a965c437259316cc33052c78e021c2437752c5813e17f4961c76310514b0633c871aa57f1b1c17b863f8c7e1c6a912c1e124494af62ea92bb90321e0a95cc5ed04594ade36582f8a53b0c3c94e52b58b660de2959c82b0f794ac636092af82aa4a52956c1df015a47ca955c81910454aa601f8374a54f1b342974141828205b2952c66f024612fa951c03d016509ce363815704e60bea3b8c77125431da409b476d8ff21db23bbc76f0eed1bee3cc87b10df608da94fc60f0c494a76391833ea537055429652998b9a0e7294bc1b901dd4a561f0852ca527472c2fe529187ca024a947c3e1089d4a361f0928b82be1b3429652898712114438884d6a50f073c396833e8df71bec17052858eca1f02941c72f067d476e8ed816ea503021c05c522f8d8214b2914c76b0f81487630382388e931d243e652139056200a906c0ad032d1e5e3cb877ea40f10e421983e10ac1480e3a5877ca3d306ac40951bd8c1a11428d7c60d0c4946b61c484d6a33f1c842a68572a2df041c322827aa2db004400e8112a2d700f48d74271866609c2424c3512359211e2d0916c908b0ecc917484380661f72420d25f1e7d20fe3939206907b169c8de483b8822484a41ac423241920c601a921c905f1afc8cf437b86ba0dea416c32d2451202619392028fff0d448f447e586a645ba3e2c1f322d50d061938340846f0cb411b421b83da086a10cc1ed04310e1e1a98386840307ac10041ff83d607fa0fec1eb03f908e61968238846b0cb411a43dd86aa0f7219ec32706790cee193833a86730c9c19c436586a20d921b1c35106c50da61a8836889070d5c241438586a60e12240c3570901121e1ab84868ef31f143bc47c38f8a1f0a0d5c80903551dce40487728f7320243f2476590121d923b5c8090ed5003e3dc800e8f131ee43c447638f721d8a3acc7b90eb11d2e3ff874a8ec31ffc3b0479f905a1e7a3f7c8350fdd1e9e41a87a68feb20d43fa482b908220fa3fdc8410ff51fb642087ec8f6721043d947a590821e92408c84510211fe642287f88fe321143f847b1908a1ec23d5c8450f552056415882e8fc320c43f0475f90621d7a3f3c83d0fcd203641d880c8e7f20ec39f47e990761fa237ec8490df9204e42386fc9023210c37e458190221602407c80f0b01203640685808eff20542c0477d902616020d5c77d03551dee3bd81aa8ef31dfc0d5474f8ef206aa007c74f001d1d2e3a5800e8e871d0c007473f8e7e003a93fc43907f149f6020917a85bf0ca416f42e186520b821efc35507bd0f6e1aa83da890b0d5c242526983e649a2931c1dd24c5494e1989252822b15a408a5233865e48ca8c6c359231949160f99244a46f0cc491b524186be49028e1c72f2385483e2f2920ea3c70d748f144978c8a125a8e8c35d23a1462e0fa918aa3630ca48d851d586ba4752412c3531049463e01f918e86ef0d641bb498f8ab2263a125c3350495114e2b68452844b07cc112422983e608a2113c1f3044d44ce1ae91328a4f15a4293437386b20dca1fdc35d07f50fd61ae83f487e70d741f9466583ea1992226c56d0899112e2b6844a88a315b422842b186660ac215ac33305690ade19982b6891f0d7c24742fb86620bea17ac33105e90bce19882f2841f07c4107422b83e608aa13ac1f504e909e60fa827889230d7c248439d86b60e7226cc56b09b1135e2b584d689ab15ac26a42af86660aba159c333056509f60fa827c84ef07d413b427b83ea09ea116c1f304590e7e1ad839e87370d6c1cd439786b60e5a1ccc35b07310fde1ae83f687f30d741fc449586be1252268c56b09a1134e2b584d2869f0cbc1a7527b8c1a25f2297c5690a5d14ae2b4852a8a5315a4294452d8ad214b28a8c35d22a1499e1ad9266a47b0d7c91e522383e6488a8c4c56b231142960fa90a4a33b0ccc8ce52798082458a93bc191021d49d609b9273900a1da641a87688eef1ddc0d552718a8a491a937c58f0cb949b63d787f790121fda3d6c8350f5949ae02a81c89dcb3b947765269847a0224114526780ba17341cf40d981b203540165265a3b649321b3c35106cd498e3978572a3bf119c8ef526195121174538525fa4be12742548f34a4bf3d3c2518f36a4bb1b042ac86ec89270d7c2494ee59dca128c771525b8a8e491a92cc14502d91dd6405816d0f8a1dd2923c1dd248d495e0a686bb24ab11dc28c52538d860bd291ad2351d95494630586090b35493e4028833906a20ca926c1d10a8e15ca753c40908463a9a925c7010e121ba2249c645092549262b5867d071e135a249c1070925491e3978573239e0cfa922c35d0bde166a921c03d2301463601f918c85ef0cc417b47978f721e5a1bdc42706f5490607e8494a47f15ac283523d8ad215ac247523b8b96171c38d523986be03f424952378d860bda91aced1093e3b528cfc733233d48ce39a834ea4630d7c249522f8b7a01342ea922d80ce48ae40e87578ffe1d5a914c0bf04710be619882f8a44f0cc436182f8a44b054c0cd52238bde024411552218e3e193c36c5217a42e486a90fc5a30ba9184e30b86130b35486e0f680730435439e90d90f90766439a90dc3bf074e4432750cea124363a3c2048eb8a4373a8490d84071d2548761df85a306cd486e2068ea19d4a3a8420f8e88a1db105c20290eca43317840f6807323fe)) (q (ReplayFast.packedGroup 6 0x480263dc5bd076601340198c71a1061e043c3878322f21d5c40c87e500ca11842e947f7806616f41d9804d06660cbc3a8881700ce1754165868505ae3322318c331066a18b62f780910459180e40c87e5070e18cc318862d00ce174c2ea860326961c943fb8812954f2e9c9be833106660cd455385830b3a16142c385b3041e011400d801d045a09f49c3938b074231c46878d43195e31146a38c8b06a616f40f780330bc2420c3c09179101a0e1c31984b3246234b2638c3a106620ccc13e8335045a31ec64c8c19194e31c465583530b7a07a401985e121061e048bc880d070e18a464e4c7ba71e31ec1448c3c990f100c1ee4c7b86a618ac0f783a106620cd411685bd272245e440693890fca321c21d85df07ee31ea9c8c3a1102e174c144862118814e262de835327114e3e1448c28a71b100c2fc538b974e2a9c19a83330b06083c0088374a71345e440687e50bca178421d83f71a3d4e1e5cd8b6f270b0a245bb4b7ba5ee175255ac5e11019041655a810513492a9e5538ba704221c1c38a8b7b270a1a9c93c8b6aa70b0ccc197896ea6ff17941ee4cff935632de9c38aa8966b00cc5ec4ab58966139c59a4aa7974e4df438c81c506660cd42288aa722f60044009820f0b1a0fda553cba726fa071438c8451154e12cc9bf870f03760ccc19a917b00220054020803f041e06cc2c79231173e14bc5fa938519fe039c496847712612a9e553937f174e4df438c81c506660cd4197917b06e600440098041007e083c22881b30b1a0fdc5cf8bf5156a1404108896f196d4e1e16082c5159532de0e2871908a232dc9c2c0e7087a24aa55ac0e7125d2a9e5d3833106660cd4553917b00220054107858f04f92a9e199937f0e2a2e9c9be81c109ae2a9c1988ab522f601041308be2a6ff4dfc5d3474d8e9a420a3eac7d50e854e0e46582c311994e062d78d42993b12cc9188c9ca6ff4df438c81c506660cd4228917b0022004c020803f041e16341fb8b9f080a2fd29bec333066a4dee2e6805d041d4de62c6801b041d4dde3c087870f0a45f43b091a707ba026c23085f8a6eb1a14285537381ce01929b8c07523754d660c98331065e31b6373831e98cf16cc8c64c638c72196a62dc3310666041c322827c98ab00fc8bd45f7a34e17da628cc550135312e198833526d131260c6831a982318ec13b4ba7974e30425eec073013d2e9e9ac8c4b050a0a245ee8c5118da319c2d2810f031a2e9c01b9083189231563af878498930cc419a8161032206346318ba718aa027c036807300ea312462d85ef045931561fe842124f231529b7c333065e4db635082d6a6d7063c89d5369810a08929b3c3b30b7a01341c35365874a16f490f53638c4a4d8619a832f04b94d7e2609238a6bb18cc07a8482a6b703f4088535986620ccc9828bdca69713b49a54925861a202248ec92508e2117448e4925924a117c57e53578076468c1b15355891a136231fc6430c7d1fc605681df03351d9e335811f03ae04dc3b387f1097e0df41e6535382be1b3429552138e42484a9a8c0cd019e00b2942d28506814d3e0a286b305bd4d3633f82b6a697047c33584bc8f6b1eb43da496188ba2582990c6d321b946e604281f323712bfe990846d08ba2bfa9a4c46d08b6281a9a3c45d13ed476e0e881470a72476c2b94997932e26ec277899c933327044cc5345a68a2a1c29c89dea68b14dc2a689d8938313f44e05343825a1362587c1d7027526669a18b0f09fe26629a1c4e709d226724e0c4fb09ca27029a0c66b0d1d4cfe0a78194a1db43b4750410589fe2cd2080c10502020722508c5490a9614d45085135a26a43da99ec4fd09e62c224cbc4fb09e2265a507c5490a96150c507533b83aa0c3439182c706794ce6198815303914b7e06d860d25bd4cde0a982f8a66b077c05680cf01dd4cce0aa83e70a594cc62a2932f89e6491a967d053259d4c8658b845b169d4986990926126494cb6101824aa4c34c84544926125e202b4974c46714cd4a0e114861125d14986990926092a307743dd9282928325044a8845f169d2506238845d12814cae30c80dd08a14c969928a88a523035c94852ff82464bfa994c1830f154c9e02081108f671ecc19f42e185c21ece3d987bca64b11c4482532184b24c82966c31725994c8e0ee9282a643241422f8733235e29c2958c55525614c7e98f894108b6249a98fc46f08be2bfa98dc45508d2118c48e4935a63625442338934a63b054c91b531b88d211c459d53198c764b2298bc63b0cc14c560a3853d02d94c4e0dc926905f14c26984815904e94c460258200a61342949848276a61f17b4115530d839605b2985c76b0f5d1dc63b881728f6f1edc0b653098c8614aa983c26123614c062a281d726014c1607d8274a60704b426b530189e6484e2b992130db14bfe337829ea5fb14b40dc917e8f6f1dcc3db5203809616fc90152fb807a02c297cc1b90a594bde40c880ea5eb086c025874b0f294bce40c87c8a5e3077c8f952ef89e6498a95fc331257d4bb69098572a5d71da43df8340a5d317bc8bf52e78b920e7294ac6c125294b9639991aea5c70e3422652e18b0a164c33052df871a114296ec70b0c494b6e19f816f82de4b663b987c0a3c302a48f052d7829e054401652d582aa066a969d25d03324b4631c9238a59f0aac13c52cd82a6) (ReplayFast.packedGroup 6 0x4e243c08f4b0fd24e641fc5389880a4e229acc0750bbe4d629ccc50d09014e5e1ab87979af635846be8d490c5207a42c3859d05120a441478d671ad635a413c827b05420b641718d631aca16fc2f0879724354e562de83b3009a0e123eec5bd07661f7290dc5e124354e4e36186eaa72316fc988538f8b7a0ecc2ea51a5878a46923a1c78d0e854e2e20e9389878a2baa9acc41107b94d0e1508278a5b7161c2ce802f002a47ee7b38f691dae38a414482911e0e3cb413d82d905c63bd42f0908323f6486a636c00d2375316e211836498131a049a14c01806e00cc6a94bc9807a316c0894bb18b6200ec5d6828505022ecc5d88c0926de2f245e284a5270e1e1c3e78c0106cd30363c6878298130cc4197819118d930061dd8bcc97f318e428e924097d71ca419e8b9f90721a3a2b2cbef17d630645d38565173d2f8e350920a8acb2f8c2b28bf918020a249ac8c0c97f312ac2528c0d17fa4dbc6144bf5839e4b6a2b2cbe30aca0a2460645658b6200ec2b293591802101c9be456597ea30242d8803b17c64e1c3c087870fd21f3c1b483fd083e30040c986e70aca143428e8bf91a3f03d468f53878b6200ec841537da3460da268fc63309092fae68f8beaa33710242ef85fc9a3f30645d3828517c530c6350865e90731f0c41c4c1998322f6260ec2d70d0a175260ccba7184a2e8c68f919b1842307460c8333065e0a1c622936f186a30c49be826105fe2a5a9becc2518420a1c622936f186a30c41988a32986300f424d84a51861472e394868f10721f0c1a051bf8e520d028cdcba306620cbc18d818d17b134b60b0831a9873064c18d46038b0a180a618cc311872063c8ad4d1f98322e8c5ec8331065e09fc6248c20980b457c0ff4ba797ce2e9c6024d0f802a008c05a4d0b803602d267dc3670e931d242414ce7802a316e01180b897cf0ccc1989304974f0cc41999305174e316c198833317f22f9c2518c11181930a613481f904252f9e1a882690b7e0ccc1978b6b00960efc41887c70f92457c40c8201243e0afc34282d717cd2e9e1988333260a2fba41ec5e110792dd628783de96cf0efc1b247f7a39617e23eec04d19cd18c61d98a8e84d330a431885a516ce2e9c841878310322eec5ba82690fba10a43fb8b96974f2dd413487dd08522d9c61486310b4a0ff45d3937d1a1633ec31085df19c717e45c1cd2d10511f763ee8b67185218c42d290830f0620645c18bbb8b7a18846714b8398522d9c31885a5174e420c3c387610eae1f749be8b8317760f148dd80e7001201923eecb67185218c42d28ba726fa2f4468587dd172d341e3c3875726e5338e1d585d28fbb0ecc02680e70fb931c62de83b3009a18845c3c0652456174a3fbc631185216945d3937d1a161fdc68f85bd0766013421e917907092dd65b38b7516fe18c45d3937d19c616f461485a5076601346384b7596ce30a431885a5210630a431885a504d20ff45d3937d0f0e1f3c5ba836496cf30a40198037007618c41348ba726fa2dfc5b38b83172e0eac2148007170d339e21e83848c6334fc5c991bf0c6233c467387d10f124d8c61446318fd618c48df8ba726fa341c5c98c29006609a41fe84291a3610f46878c8300fe0f748cd8c28a37f30a42d58d3e8c6318c469f4ce7985200cc13483fd19cd18c65e68b930c62346c03a91bf270d339e6738364a70f30a42d593638066420a318cc29179a16ac5c980330c62320c8418073237d45c63b091ba8fd717842ef8c830c62346a003c43d000e1fac8b84bbf8e321c1c9b14bab975618c45df53798b7a174a614cc4104d20ff461e8ba726fa30a46878c150bc233da687caa7174d33de2cf85bd075618842e992ab0bf11e563ca876117b9339e5d3937d077e0e9c6834cc9966a2daa662c6392461212636988489957063405c4ca795220b14561422d8b2608b2647c07300ea31dc3188ce6991700d41b391ed00c92a9e1988333066a089c9bc822484d32a9c1348c7b98f616942d18c2498f733c42d88c3c84d32a9c1348ba68e9f1eb43a74c2d877e487a5bbc191021920de41b8136951f013403346038b261972192c011003a0442134c269198a180c1928c3d0512329a192ccc526fa2a3c6148c41183218ac1924a8f998a0a241478211191d180e6128289192d0c965b78035074a16f40f78351064a180c6168631182a178440687c7240109a61348a8f26fa31ec6458cc5183232ac01d8b77193b32748414cc586620ccc19a827704ea163c64cc01d041d322e198833319ee304464b4c7b86620ccc64c8c111a1d2dd61d283bf17052a3e19883331a863044653426984d230f4108828119891dfe039809a84d331ec6458b7f172e09a45c386310efe17845ba477f84d22e1c3bf86270c662a3a5c5c8190ba52a3e01d937d06660cd45c18b8b074a420c3c387cf06ca107c2118b8f19922d9a3bfc03b06a22a3c0f7877e84d300ec1a88a8f03de10242ef82690eff34b43bf4a8fa6fa16f45c1426986620ccc1348265151d322e5b78c7ba6fa31ec6718c291916342a9a5d1a306c934b63c4908299170efc01d8c8b210531ee9be87190e0e0ecc63d8c25188218941e68621082a2bc2301c0350b7a0ecc026835303de10242ef83650f8e1f443e49179101a1d643014cc98a3a021c24a83f9003a16341074c9d806a0ecc645c7870f9e))) (q (q (ReplayFast.packedGroup 6 0x34ec2888812801f052c06481d706d24e5c694835716ca0ffc28a800f0ef21bf46a0872b0e4217d2027c369272e34a42b6856b167a12dc23e80c9023e22d40eb835716ca013c1c1880d0bb62aac3bc81ab0ffa146c2ef8d408a371adc5b28d1d0a364f042b88c850bc6204a555c5690ada144c28b8d3b1a3a15fc1f9407980f234721ecc0530b860e1214cc3690ad6141c3508cc70f22070c389856d24ce31a415a8b950096322c603845f22aa0a64555437f8ad215b41c0837f0e7e203403683d90bb60fec68e49a78f220d9c69887c70fd20da49cb8d2901921c142b5871309d213fc5ab86ad164e120c3198ca9180e269c1b44b2786d24e5c69480f5180e32a44d3c2d322a91e462b583a1134e1414698436986d20ff43c88cf3256635023c8c3690f222f3c20e8d40927715a42b68b4d164e143c2148d1c86d30da4679893b0f234f1469d87911a8a1c5c38687050ada350437486250da62d0c22e8b60927b161c8bd493b92762e545e7836919e61e440e381b501de039c38b870508ba18944a344918ad615a4248923d003a163c8fb493b972a2f3c1b48cf30f22071c0da856d01de039c49c4791980e35140e3856b036a4e6469484a1093a34ec6988505278a0f245e780ef1a122e540738655087a4ee468e46558ad615a42b6893b08ee24f21b4cd45278e4e7c1b4457f8a2e053468e93c1085632146a08791179d01e69e08c84801f01e402783dd0afe003a1b4c0c906d21a1491f84ff1a610da66038d45277a18a42d683690f9a205432a93cb1a76350436a927719b14f2e3698d40a79349d42b953c789464ef29e2c70d0e0a15a4216855d0abe064c37553c38bbe103428783da85330a6465453c18ad215b49dfc0910bde0fea9ddc63b04f54ee621393b6a7571b9c2b048d98da2158246bc01b0161032646b81c7036a15a49dd8d2901922f3c0778b9501ce236423b88d4819315a49d580c90da215840c78c06934f0ef45ca40c981924eac46b85692772269c4d18477277b34a49ddd399180d4ee62b4855d0abe35043868705256633cc9db8d1d08222f3c0c98c670dd54ede2b4856d07ea0fcc00993b58b0a45ea959d2b3081234724e2c45508ba26a24d0c9a108ce26c2064c9c5180d031606280c90e7d271646b8569273234a49da89c508ee26f29dad3ab0ab6043a9d9c2e306394ec62b585690ada0e5c1cc858d00360fea9d7c2e306354df601d937ca75b0adc16b53ab9a7615a44b1853312cd4ea62108368a74f1c3438286eea74b03ec08853a38c76198a8d5c5690ada478c1f983f5179e176c2c6801b1a8247dc68483530b524acc8d5883491af15ac2b689af2742117c12c88d6a74315ac2b689af08ba26fa9cfc03b187d4ace2b4856d23c62f3c2118d4096c71d7c3aa4b458ad615a42b68b6308ba2d1236cd2b30db14e763a6806aa737126c5e193998ad615a49c553978c7248f29c6c1950abd4e2e07e8490892f0d7c24b5377832215825decbbd24ce2ea236dc7210db54d26366815f05f14a6602e9298a49f1514326883f249e1a3a9a3d349268e27c29bac7370d591abe39986aea52f4bcc2e94b75835a4a5a207c075081e2dd29b9cd670512358296dc0750bbe4dda8dbc27b2343164c11551938ec246826b8c0411af201046bd80411afa46dc0208d610c5216bc0f483fd005e0d5c31092db2326177c6b884271aee4d0e36991cca5b716bc2bc8b830f2d46de006804106e635f46bd8d79236e35bc1e48d75083a1884343849d165e2cb48fdc7370d4a47163888624a36f01046b0802f236d002e241800b070d46de6bc83711af5464e8db8796990f0d0c18e4c6d8b4a420a3eac4ff13450f7e2f783f886e3167c5dd836fa576420a006c03f008200bc00a8013002216cc1b8836f07be00323cbc41d2325143620e80e70141121e03a841101350f7e2c3859d07be47ea079c35701e601c439f44818a16229439b871a87bf0d5c3cb85870b0a16742c1848107be1f542438edb1e9a47141fb44878b0a16746438ecf07f20fdc286843b0c52160c63692db1042121c4134c6d8876205c40e8487a2f21fa43b093951d9a0e742598c6d090d4b6e2ce841d078a18842fd864d0bb147062ae81550acd465e2ae85671c4b05542974c87a1061e1c3b08c87001246ea643d0830f0e1d5c1e29372914b142c33a85048fab3dac76c8f4b0c52420c1fc83f70f021e1c286843b22f21fa43ab93951e8a0e742598487078a039c005806487bf0f7c7b58ed90faa15e423d8ed921061e0c40c878122be22949c8829704f122967b588a5078a1752452ceeb0d124d0c78e47d5a1061e048be81e90c5201d41ab880d0b7a3d141cd843b080a0f7223dc2891e110f7e64383df22fa20841eb43df8822177c03a835726b20f7c21d847708f60e6c76685bd076601341c388a50fa9321e03a91c0890316747158e131c5a12748cb8e250f0620641e2862126ea17621ebc5df0c424e32006c5850b3a160c0178015002600441ab92db272e0f5c7158e131c5a07a431491970f0245e48be87e9090238842ef880d0b7a387c1cd839d087612cc241800d190d12061fc83f70a1a10ec240939509660e7470f53899c2a46662df804b03fd0f5e2c2859d0b060d5c9c58f6b1db218a40f493891e8a0ecc57591990b7a45e4406939507ae10ec1fb8f4aa71318a41ce84b32106) (ReplayFast.packedGroup 6 0x1e2463648278ad215b404383fa9027177c2f08bf727822f823fec3a107022fc43cbc03f06f112de25b8bdb06fe2e8400787170e0a15a42b6879717e2319c60187e317ee143c312862116962c4c21e856f17e60f245ff47e38ad215b421491e28f2f16942b4856d00761e5c5fb91e307fa46541b2479783d216941b48357007610241b287c7101a189c3e48819243e1a1433047918b021df48d387cf0bea19341b144978ad615a4314862b17f6125c5f247798ffe4bcc8d2404f8e2e1c142b5856d15f2189402746fd875e0e9467646d783da167c55a46b7831a0c8a32ac13724520cf2325cd210a1e34aa2bfc45f14e512de9cb8bfa86ff15fc25b837f001e4f0460b85e10b3e1e5c413876123fe2dc2317d2f3243d188e1a884ab107a46a441a457f988612de1bf800f0afe188c01b8b99096e341c636462387424ec41d58d0c8bc7012c42145c18fa21d8c3bf457f8afe003c2f085a50f2e00dc2d28b828aff0dfc9e0800f0e2e1c3438281bd17c232242bf85c105f231d4312862113b60c1451a45c1a78200dc644800f0afe178c3118c810b821694310854d2399188e00785a527824e642488c7d191a188c2138c7909460edc9ab46238ad2157a2f1c56907fa10942af8c808b8300dc2d285690ada17022bfc0370b4a4f042b4856d02c215fc0c88c81084a170684187870f0a1d848d3809f00da0fec2ed87968aff4f0438681bd05f231d41488285191a0324639457d84ba0844125457b8046004c08945718a722a0a28dc43d07b114462b487870f0a1d8428845158b3e4692289c3bf0ffd14468d3809f0bfa058446c437f86fe144c2889399012a003c38b81c70e0a15ac0da85690c4a03bc28a851b1a2618840738947129a11dc4a5451b80ea167c1eb92c3237514562cf8b8907ae2084413917d0ec24d6422f84868a2700dc0188b708a2314440188b988a23003c28987d10f121442289cb991a42003c2898c43096e01d41aa81e90b4a1cfc0788111008233d42058b668a271e04288cc6d188512de2b5856d009a012c686926718d512460c885692755121640c8bba800f0eac00344838b7e174a23fc5bf0b7a11f66099267185510fe0ee872f0682473c931437f801e2fdc1bf843f17e2168c01c840b074a0d943e39179087a4e545b6407d8ad201f4373855c887f0d5400783690e2e1c142b585690ada101421e83ab087e302c312859f0bbe18849ac8afd116e2d2c5a387df22fa1f8c1b5881910421df45a085d10bea189c23e864b0d0a1b4491e865b1ead10fe5b68095038e06d42b680e701de24aa1bfcbf7001e2fcc1bf8c0b0ada15ac9338bdf16da012c018849117f607ac03a835506d2167c2ef843f102e469221fc73f08fe20321c1c6210be90e061df8b6c86ff2db404a800f0e2e071c38281b50ad203bc605862501ce18844a643698ad615b42df85bd17be499c5f942998ad61412005c57d0af2002a062cc5724ce339204cc0c5013107de2b5856d18c2499c68141ef8ad615b463792671a21059e01b90828297143c68f40c98c76014607d827a809f15ac22e8b0c801f013c69880510192013c6988369001e33cc2d993971a5215ac2b68c67179e4ee468e8d41180e01041bc83a1021e058403c8d0924ce31a45ca804b0062039c28680c596c6019203cc4b5087a01e203ecc67036a06f42b49279271901e62b5856d00ef13cc59e404f86d2003c67985b3272e34a40e3856b036a15b428283c9172a34246038041009e34ec633837b179e03bc68e80e7087a195449c404f801e33cc1b48c0724f20ff42b58505079234240278cd90b664e5c694870d0e0a14c403b91331a821bbc68e86d7087a24ea03bc53106d22e540278cd9272e34a40e3856b036a06f42b48bcf033603bc073816711d223ac23b88e6809f0da40078cf30b664e5c6948357180e01041bc8111021e0e8407880fb031a32a45e781ef172a00c40278d3107923424073804d00ca1d4439f807500e601e2027c04f00a315bc69d404f86d215a437385610322301a007c369272e34a42b4800f093e301c69d804f19b21b9c9bb404f987e0da49cb8d29001e126c698856b0a0e1a841458cc6801f013c9cf800e809f16a46a0400f8f220da49cb8d290ad60d9c3e88789134e141c3508cc7001e03c407a8c07195218ec13d8111007a2f3c61f81f7051632141718cd8801f269c3c883670f8e0a6468483690ad6136c3f493971a520d5c2b4856d001e2cfc45d8b53090a03141c0862f0e7e013c028807b00fa01e2028c369272e34a42b4856b16a612dc064811f0ada2cfc0eb8b650ef210fc2b886fc809f03242b4856b16a6047c2b68b3f03ae2d9469d804f0ef2202c931845f08ba2b644a2825b16b5013e2b4856d00e201f45e78d1d0856478a007c9a70f220d9c3e382991a120da49cb8d290ad2003c02785130a2e34ec68e857f23561b442ae404f887a03240eb87e922f20da49cb8d2906ae2d9468e93c1190a07b4062804f090615ec3138633070e32a403b862f00a2461a03bc56b0a6e14e45ac8a0b259a09ec07d8c06809f0d5c23e837e801f269c3c883670f8e0a6468480c903ae0da42b587cb234e45f48bc87d1272e34a41ab8b650e2e1c142b4856d167a22d408f84b7009e1cfc1c2806d029615e42e0800f1a3a4f041fa8c8500e601dc6a08625179e06ac5a0842b0c46)) (q (ReplayFast.packedGroup 6 0x2442ad855907f10f2e308859a81eb0214115407d8e061c2c37440798e621a92027c1e1069d002e3939340800f001c027800b06fe2f1a005c04f272e002c1bf8bc2801715bc03e804f001612d41bf8bcb12764ee45e080792741013e0059397009e01f463380f4864316cc62a40f58fc61c5c382856b0ada18942b78d271a3234f4310843d096a2d1a027c00b18ce1f8c9cb800700fa15a42b68d171a5e348c287893b1a6a188421e8b4a8017001c03e835308fe15a42b686fd0642168c1bf83692732002c0278bc7186e34d46918ca303d200ec31980f5101a1f1c1b283fd0812478c68b40f58bb6177c4138d16809f002c1b4939906fe0c842d1800700fa1bf40278baf17862e949cd863301ea12d401d8cfa809f002c1b49399000e01f4190837d079e160403e86fd06a6013c60d8c3308fa12d431980f509361d22027c3690b4600ec1e587c70fa21f243f4875910324d940278a8f171a2de425a935c809f138402743cb8ad20d941b383fd11b20f2a2c0c5a300fa1bf41a984ff26ca20743e7847d007613cc1b3447d96e230cc24d88308797126c2528d26801701f41be800706420da49cc800b22aa0a841e787130e0a1ab42d186fd08fa30dc69a803b0796480223ec7170e0a15b4312847d0d1a2bfa23ec7170e0a18942b58cbd199612d43108b0c8643001c676807d06d2309c9cc8ceb096a1694676807d0dfa0df42b58b81079e00cc58184f309e22112003c32108fa001c67a45118c761972242c18d2485001e190847d184e01f42b4856d06fe2ee41b8800719d2209c8f185db07fa33da23ec07d08fa01341d985b3272e15a42b6837f127612146218bd3006646343f18d3d1a42192c21e939516961f6c238875900c912161bf847d0b3e01f45dd8817103e45e43c49395087a12149b18ba4890b167c3f19363185d11f62d9939700fa15a42b68b8d06fe2da48c687e312762e645c88b890c4210f42878b4a86430c8423c807d0b4600d41bf8ba5193a2f4a23cc37f16d10c86190836927321c34619432186420da42e88c4319960a041458cad0e8233721d7c72723b50c86190821100150d8e5a0845f128d0c8603e83af06d20e942d1847906c60c8223cc3a50b460f2c1b34363883e0d8c1e5c4850f910ebe24f8369007a0ebc1e58cc305020a2c652847919a90f2e01e8491031e458425b43af807a307c61d8491031e308c089827f01f6306a190c03b11ce30ea005c00b18c20da41bf8ba9182600f41908c6f05120a44626847918a50c860e187130ba2313c15a828112950a661718320801701f41d782990016315c2b5856d06fe0da45d493990fc6317c62e84b5087a2be2005c29900fa0ebc23f85a307960dfc1b48ba9182607a441a83530ad612d424d88ab115a0d9c3e391790fd2002c1c3880d008a18a43198c6f0b0231321e5c03b18250a6614c807d06fa136c1e5429986fe2ea42b78c6518ce4f120fbc3cd0a0901f603e856b0ada11f203ec36900fa4e6445b407d80fa07bc1448291107a22ea062c3170dd901f61ab829906d20dfc409803d0ad615b428880c50b661f8c8c68379127601f493383c918ca15bc0fb407d916a00cc2d285691a1a01f467e850f0c422d6a288c299116a169423f856b0ada20c43e488190a22499c8d28d0c8a2322d42d2847f234a31aa062c56b0ada031223cc18d22c10a661bf881306d2169445a847f0ad615a42b69399116e0a64933847919ca0efc24f8d050ef2343223cc37f10260da49cc88b70ada15ac2d2829924ce14441ab88b5006607a423f83610fc601f46868cfd1276143c2ef8b45234a11e497b451183de12842518d05278a339214cc369273222dc62c851103de127425181f718ae0f2414c451186d24e6445b837f102600f445a847f0ad2144462b83bf093e31946358779831e157c1fe87788a2331642d9918d06f231941e4849903ed01f66728d0500fa319c9dc83fd102633f4686908300ea177c28847fd831a4bea23fc5b70b7e16f44d38c5923ee00743fe88bb06fe0da4409847f050a21224d3c5bf0b7a1ff445d856b0ada499c23f828506fe0da46678813129b063408747fd8b7a16fc1bf83690ffa204a45dc56b0ada22ea4a5d155189924ee38b87050c4923ae3e588e9a34e17d2473c18f021d23660c7855e9177326c9338c4c916f15ac2b68c5f24ce340245ac56b0ada2e149338b72907b0da407d837f10260a3c41e884904223162424c56b0ada499c84a8c52907b15ac2b68cb924ce313a41ad39918bd204e2b5856d17791ff607d87d3807a04420ffc04b0baa1bcc0ff447f8ad615b423f4791810a08a2386d3990ba232f4140828b193e1d0466845d18d4248fa2c0c03d0e1a06f407d80c9005a02143e982f8896f12dc140828b192912de65982851921125e3ac87da87072cfc2a28b4c87030ffc68c43699816003c5ed85a506fe2e842b4856d102612dc607836917ee478c3f183fd08562fc460183b7007621221b4c4b7181e125c409800f17b616940f4836906fe2e841aa8581234e17441c08bf1278a300c369840d070517465ed81e9096e003c2d2837f1742204c1b48c0f092e0d542c091a7101e206420186210ba217d43c886d317e24f1460144b786fe2e8400784b707021ff42d98bf0896f204c0078bdb0b4a0dfc5d084b70b0a16cc5f8803b104e2fdc20483650fa2) (q (ReplayFast.packedGroup 6 0x7d415b529786164c5294ac4f309de257293ac2bd1441477639091dca4c711bc415524f81f64daa91ec1cf06160cf26a0c5451a8132562c785930c3520260ea830f0aa620243df87c10ed21dcc64a5221823a19b441b49cb86160bfc4e5521f8cba3e1a5f0c2f517c20bda8fbcd0313a9473e390854d230d439e8e782b6973f0b3499d864f173d333e8738ccf12d547b60a2830502d947760eb84f30a8a4f228e7c1b705f547360eb8b3ea38f07c40fa82b0a37717a43c85187839615cc40288030ed21dbc64acc95026d2e3634785728f6f2e3418481450f6d1d4e019875317410f2e30a83caa19f04b48c38c0889bf258c26f8964980f433c60390c2a3573d5424d8f3c8cab0b1c32a51a5862227328cdc15f063d19560ea8654a32b194441b51878c8a0ada32ac30b0ca9447626a84d102560e6a1afc35f06b61342885c1f506be19142cd50e9808e0192873c4f1199e258a42dc85910b6166a449c8911126166a7e0c17d01713ed627981d724ea49327d9cfc1074e3eda26bd15909ad1a5631c86608d231a5437b86909e83037c0e44ebf8ca612ba742c5430a8a29a2415c8fb08b623da347c805100620cc415868f0df2488273ec4251d19340626b8d0109a137d604482289be3471c58d4d45a6160a7a6a0c30d189912b62568475181134ee16482cb12b534d60eb8b3f0c9a1be45de4d3182aa155c2964d2f8ab24a6a41bc8370d1d34ae17182269a53025c4e74d27900a1fbc2574d238046007406f4d1f825a0ada36dd2ed0db5347641e8849076605c268bc123097934462388d109a270b443534d1188ba23ea686c04d26ce125e24b80649a131c0c38882d50d4d341e39085450ae5341623b84bc8e93077c3a44d038a9a0c3c6264d01824e125267ecf371e820e947ad48ad804605444564cfb823a282a5a7c52d0a4e05649184b3b969e115459d4cf3a4521d02676c66b097d33ae08e8136907b20f476b484990923b32674d267079933961df83b31f652d562748b5499bb0134621937899b31e2c0974cd585de0722668ca7d0a92297a667c4f309fe29ea663c0332739330e1c4861a997b040c0e44cb380662e841d9804d0ea532b609682b4980b30143c04ca9806600dc6af4ca5862e1bba64fc03b269517de2fb8784800b208441491730f1200148414c9d9dbe0a247764ba982062ea264dd1291d62108c87c41a3820212520d0c03723261dfa04ec037232602720b8d3731af904f60b881a102e504e609e81a3027132560d2816c991b264c55c82cd15e532265608aa10582266a642c1930645232e64282cb057e232a642c90f057a2372557caaf05960afc4bd4aaf955e0af44e34c81931a0b2c5724c7d885a0dd263ccfb91c8e102c7e44c0b98163ee420b8e4698c315543744b5f98c2271c2798b5e98eb2b2422a8ad298e7057c17d4c6fa3da01aa635c04b185531a62df919918cb1bcc2e9493f927e11544994c6189fe13c44dc4ba985ca09ea4cbcba9132d1d463a8806498bf13fc1d748359e7620d47b44c5d8e3e193c34748d78cda04748f448258022235a3ecc4e712c91e3e3c787d910493166041817b0171315e0268c8a98a704dc0d28168989f064c05b4c4da4c6473c5b94c43a456019261fca7d0c9e29ea619c02301611dc60e5877081431a84285409d8142000c04e4c2b806a30aa617c45f14dd30ae0328c27a3da1ffa51ccc27061a0bfc51c4c2794560c1c5254c179cfa102473c4c1398263ed42088e389827108c2048e3c9817105420e8e38980f102c7424c03810a02d2600c18f17912ffe1818a3c97f7194c3288a8c97ef441c88e840b1d7d2fce07f827897e3077c0ca4be5a52e0d925f0c08d04512f7e1248226902700cc4094bcf88064b6a5e1c5e724fd09c62cb8270969b19e45a648b583b222d2406cba710192cfe38f8b3e8a1b00c42864bc180b24b3a5dec72126011f6e08187da8d5f0cc43574bbb80724ea25d8c59f17752ebe2d4919a87af167c1eb4ba989fe4cf25b8c5b116e1231e09488c6974300cc6364b99807630025cac67926a92e36184934e9713155c9994b85839e4a725c1c55525292e062ab92ae90630d444184b738e5e0cea4c7c569131d2dc601d836496d307d40f98b67863a2d96191815305f5144e2d1851296c300fc214928096b701cc2f0821896a714741fc4b4d8b32165c8ac802d0722135a5a5c53325dd2d1e1f280d708992d163409302967f13c49274a0b8cda0a7a48eca0b12392cf60aa852a964f1c44385864724a12c0e58183c5075637c2581d10b075a37fa555c6c515552be602d839895b3439c6f983a31bcd2ad60db81af032d2aae0aa84890aae14aa547c5e707f5282e237846d08b624fa4d3c5570929252e2e2839a928f015c0e4492b88c611bc22d892a91b311bc23684631265231e10482b4917713bc27e89ac916f3c0c1428ed2916b0ce48ee882c915b04440cb483589563d82413c835115a209c1d58dea915b22b441ac3b9106922b64138de091570eb47e048499dfe0a247a3483d9e0e0a247b44835878a0eb48744827876e0e8c6fa48138e9a018a406cbb1176d1f6e0de81bb0ef318fc13d47498ada034c0e4474183aa04da386c1f106b617348ec46fd839e07640ea88c68017139c005464b89e6151c7ac45819b1e36cc1428dd68a1f11dc29e8f50896b0984149447d8bde) (ReplayFast.packedGroup 6 0x18f438d54478842144aa22c6370c6a1c6a9e0c1d90e524f041a0521d8d860bea660c0cb243932fe6608cbf039150ee08f82cd0e5e45de0ee943a8fcb1efc3fa8ced08be4de48bb87e48f7b1dbc3de8338a88719cc338859aa8831cc4a1fc8a50d4d428685090ab0946422a349c66b09da1a4a8d6c389235a06fc228543d823e1ca4a1dccf3068133b608f84ed19d950ae12e80dd0c3250aa680c6c10d7a1c2428080790cb234041c791d8a8731cc4374543787124caaa1ac2cd238550ce01283f880d7195c03c4069899a016c1ce400180d6000403454318b921c6aa17c98f0d824b44374542d83e2092aa15c44f2446092a1ccc057073150a6183830d15610cfe0ec833ea84f076434854258c72123aa11ca4105fe28ca876ca3b061a296a43ec87b10fa00b23d6c04106e90a7e3df87bb0f5a1ec4876829ea12f084415b4007800e003a842d1c117e2159a752c35b1d492b9e395872115cd0e8e842908f0746425a5e0c0ff17814fee2d893fa91c3074c4704cfb858a33ea867c681219d2f7e2f48bdea63b16ac0b34d2f8d8234ba656c68119592e560938b9497131b245c44767862e4c72273c4e70ecd5086298843e9d4b17142cd4e899d4a105420e84031d11455e8ab8415083a39aa8abd091082e39d2843c7270ae52d5e20190868b8317041b249b5a2ae2d5c27f89b4a83f258c27e8a50a83b258c2748a7492cb13742798964a50310ac94050ef94ba11745324ea59d4a101420b90ee9d4b3a4c1ff8ea4a6074c0c8c4541b88da118c22d8b22a8330e245a248419082497c24d8f56a453115c57b413b827648a419c54179db6128c768501f8ec620a42fd4b5596aa26e426e89be96ab13cc5aa44eb8bbe178480f44df89be13ac27b8a74a82b295c22e8a4ea82729444b184eb14e950462139376a81f37141e290a6a81b4b6c4cd53e1a7c22bc29bfc07f26fd3d46253849d1ea14f569ea8a46a81729e422e8a6aa8132cb422e8b1ca80f16b47ef4f71809601347b854059e1e3c7c2518f14a80710b437454018dd6319c37753ff8e161c0c8c686e8a7fb169489853fb8b52168c7ee53f98b4a16ac2d89102a7ef35b46b984a31af94e3620a938ca7eb2c1c22e8af6a79f16942f148138096204a896c98309e62af2457c8af1167118c23688b2a24318448e88b2495fb115457e4af3a79e2bca88fcf3b077235e2569cad31b420edc6d24ad3878a2b4a883d1071bb60edc6e75107878a0ee48604861a2ae21824bac2c312e90926124934e9183110c05d486190c22302700c49b09523802637c7ff006a31ba879d11f21f6441c24e90f2a23f447c24d84a92241447e89684a3223d49ae0fa926a9233191448c53f39476273c1808a2ca7e3119c22a8a06952b0b1454a5085876e0eac8425221858a48829f7cb2d0a8e280a430c4ff10c11a46394869106814f569ea89daa7db005c01280b8a7d7077c077511d8e22171488e8c74915f229c23388ae83471c6438b81a2a7d33d442518f38a7cf16c463553e58e5a0d029f1c5b1193d4f8622e8ae8a7bf0b0c1668972a76307c41094ad3877240aa55dcad308da117455d4ad39582116c5694ac9959211b49d853dd8ab62dd43f84ac99592118c56053db839605aa9ecc46713252d5e5ab84e913754f5e1f0844ca7ab0c0451a47d989fe1f629e9c0a501562a6a9e8c1af037e03ba9e7c4ff13254eae1e6939da73a0f4a909d2130826100485c5213a1960ffc85f4b3b8e16055c9d582fa95c32b8459d4cc38b8a330a505ca0b21db069416f4ea18c9a13c42a2921290773a84876883b084a108487749c193822b6241cc45f15751a4641c869098bb20e462e53cda2de3022029c05304014f2e16584ff239d4926924859aa7930e2426c53c7a0e642042049076a78b05c441e88491a3a34329e0c839268123860ea81cb11c1245e9e08916a4d74eac016510d8e321c5c886926b041d4f062338912a77b0b2c4c14919820e125246ec8dd12320b2c46648dd858e0b2446e5383a63624ac48d490f88e211a4564490d921e4e0c16682c51219243e48c88dd0582243a02fc39500bd314e0e58c528e9b1d3403353b9871a017a96dc46d25b54ec62338ab8a7571c6438b80ff19794ea62858588a74313041e6539f8b8a0e7a9cec3890a0d476e31d8278964b034c2264ae188ce117459249eb93d6476c570539b819e017a5cfc66b173d443602c933c9be744341e283ab1be5443670283ad22194e660ee81d103ae255a9cbd0fd0512415a96cc96f0b1148f629c85471609461e395918698eb17141cb47a5803e006c00882091536017a26bc7a50f790d7e1af84d6962f1cb458b4173861648f496c81728b2f03ec2cb4ac798ea11742338ac68b2f165c9a8538d8b5230aa0b4c1cf061648f496c816882df073c185816f2479165e2cb8278a67b1c6438587170e064cf29bbc5e707ed4dce041808103914d9601f80b0a6c7004400980dea6af040c1728274a6ab015c1cd534f8bd208a29a5c08d03914cf691d820ea67705d405c49b589ce26d2999c011003602e2985c02b005209cc9285303825a442c15b5301877e356297bc71f09fe15242b94809859a13e440452f3822e0ada5c6c64f0e4e2e32977c5e9044d4bb608f866b232b13e41659194a5b711744ca52cf8e161c0c37552a1823a4a82959c547230d4abe41c8b72a53b))))) (q (q (q (ReplayFast.packedGroup 6 0x6f438d54c99d523a32a63c677056153160a982f2a6fb16c49be54c385223d7aa16d42d211540fe81f82892155338e01985ab19c5287e33b8a1ea98316a42fc91a90ffd309e61380668b871c2437f86a880a7170c02954bf8d4e52f638486ea9083136c42054bb8a0a229426c54b99a2a33eaa5bc1e1063248caa5acfdb1f1e0a0c7cc54b3836e06bc0cc54b18c1a112aa57c25104513e361488f8ca95b4eec8b78103022952ae320848e98f34aa43d681969827304c63c54a9a9520a4467d54a99db60a1c76254a79a7e108c5e64a0d8a6a152c2a18a0ca94b1cc428286aca947023c1fd4f41a6e63d029e5c31127950d9e2d88366a6070e3c3409302a9433d7c76982891e05527e147828b21b533561558cd4a93b1cc43564c2f985e240aa4dcd1f292b041c8c4497b92f60af4a4a5499824e514a9fdc7110e061ab21f7c0d707dd4fe69fc93fb1f72167c7db54978cae19642cd436780760d9a8d1c7830af22e2a1b3d1a306cd1a267e886891fa931de39c8c7692ff2644183897ea92b0aec4c654939e523c842548f30a72713fc62650898e6a4e4a54cd089093a424a4bdc97b058e2a62a48cf3f094e3ce2754cb7f1d52128c75a548f84520894a46c5ed05ed522e2e48675073d522620b803906c9521e0048218a90b0e7c2c683faa8a719d426a409b80ea026aa16c4152151501e06980cd07ed12361ad838f024e1354246859aa79b168c2df8be493133e6c3438f9e91ab23544c443ef87de45fa9a5c45f13614bae8b7919ca58b18349cf400d86ea00341b952c18ab610e268fc6811a3d18be1df862f0a254a1e28e89188f2b1e5490d51ab8712519a365c6cb05f51ed613093070f6a4bfa8b2c5cd042246741074d299a5223da7d9d22b0ba917be04885ef04513bee31e84949d7316cc3314d33a2f24e52696c51d0929345614482911df533ee79882851e151d3e08e874f19f5334e1809286994317f48b2920e98ff4f348ce4c35844a035ca294bfd8b0a164c3314bc59942334c61a8bc506620cbc18d818d17f930d66998c351a5a00dc68a8c7f00e63ae43c38761083a027a75ccc35263a34ca68acd33186a00dc2d58eb91a5a32846698331066a0cbc3168d15063a01d420886d1258934b66508cd306620cbc6964eb986620cd42f085df18fe18b468a4ca197fa328461a4b7b8b7e2dea650c33106664c141428ca09d5b10b493e4e9f8c72198a5ddc4ab17753a4e2c984949a7b098481b4d198ad64b02678c63f04f933be3c5811099b31d9c17b86c70cc533360ef8198938b177c20185fc934327144d044b18ae612c43f6880285c30c04943814505c132f61f38b4e993f1b0c9024c978b06163c33144b5860e12d246acc9704aa235264bc25708e226e2647c22501124d2a63bc2d10cee1ab2624c919181130ee16482c7135504e609c81d525d5309620d84191d2530163448e9e97df261415e8a92901b20345d14bcb99b207223f2c4150fc92ede7d98f3e9723168ca034b7f893612a47564b0f83e650b250fc73705a61ab250ac333024a32f443bc677056521ce96b81948e872fbc6128a15006e323c43b826903d60cc41999305192e0984439826719e22dfc02587432721285643b8331065e2edc5d385651896325c63b82db1892333243bcbef143e309413481eb06620ccc19a8a1510ee07ec5878c8f006e4c1464b82630e7e1e0463d9082961f30945db8ba7192e2c3c1428ccc961f0cc41978c48943f0cc41998a1e8fef16ac3fb931c8fcb105c2098eb88d2746ac7ae400b89fe11bc3df88330fea1da416684710e4e33b408f869300162c3c2d0804d0fc91fee2f085fc8fc727fc2a68b308f574b0c5ee4381870230ea0f6c1ed00e61cfa1c0c00f070233bc5c88ba10f0a469c3fd87e31a320f5c69e43818ff60e043d58b90870315a42b683fd23c60e02505c0e703411eae2d887ab193d1fee1bf8bca8f570efc00746db8e421b6a059c429007e02ca3d1c5b1077a327a3b6c5a517424aec9c746f7980a420a25ac2bf04c21acc32786f70f4612d237bc7ab0f62282a37ac53d262a1db492b44bd8dee1bd423b84bd0a321fce3fd87f282bb0cd430b871a82b305740ac5483a902189296ec6ff25b9520639b87330cb551fe2608506a8d7142c283838928d551f68ce947b92324622a38c44b28e245faa35d46b08a151e61c483cca8ef1b142cd83eb0a5951d631b8639167951ce0af86cd05ed05ce1638172a8df16cc1b943938c2a0e4c228435d86ba16cc1bc8373002e51ba8d6c7030e0246b20acc159005951c60dc84450a5d50cea19859aa8df0f8c2cd546d88961134388946b837e136297cc44b089a1c2c97c52a782be4a9a362c6c50d92166aa34c60d22fd519e0698450a8cb01041bc5463802e00a408647e7845e4dea3efc7e70fbd51862fa85790a29517e306945d8e6e1892a2dc44526a951660209160a8af021c05a5455831e4bea940c081010e45fa924c35906d649220a4c03d031e4a0203dd17300f6086c0a4873ea7071a341e385d8a63700c40324ae9a7064c6c22f8ae8a8a74bbc316917ea8a3195c32c83caa89f0ccc33b871a87bf02441ef544d80ba5132a25c6750d4d44f689e820e9f673b2c1448efc99cb512c6728fb2a89b17341cd544b9b26361c1d28d88a61f0bac98754498c7e09da6f8cdf10ca6193c584463d8c82) (ReplayFast.packedGroup 6 0x4c3a1f7c61107dd036600c822f053a0362347c71f0d1d1ad615f92a08b2f4484a33417383aa05ca25ac1f50b2d0c3e1d0926286030c448e742e187663432002c5ab000909c633d827085bb171c886429b81b64ee20f3c1cf252d00a62cc8029246246b445440c78872155c1fd407b818e213403d809788be220a03dc09725ca01ea0a6c55b0869031e12c8097818e079c04b814d05360b74180887910e24c8c3dd87b105c21fc40aa930711110c0603d80970ab60b86446846710fd0b7604b81e703ea07c468f91b105ba0b840c7850710c23ca2170c09700f607c40fa92c7056e22e4a5942dd812e05340ef807b05ba156496a42dd83ea07c468f91b10536031c0f3829d065a21e4446888711222224302872d0cd61aec4088950853709540a6425b8fe202b45ba41e783ce025c12d887f015a079c04b807b04b64f7443f425b83ce119c1184233a0b61074730423184b2223210bc0d322fd079e06382ff10f2095c0a6c1f503e601ec929814d10a211c444b414d80f6025c0f394b70e6a474c14e832d0b32162c2ca859105aa0b3c426888d1112224c42d8871017e18140a640c3850a3b7a04bc09703ea07cc03d925310dd025e43181d103ea07cc03d925310ea0514061829d065a07c404b8f6d1f1208cc118825b111a1cac14d887121c2085a12dc1f503e601ec92988751f120b7414e81f11eda08c4119825b10e212d414e832d03ea07c439793230f821eec0d58cfb1021096e14e823104660cb435a409790c607440fa81f300f6494c43a814501860a7404b82e10602096c0f1888d2466181439582b911860c3c3d08239035216642c585950b2222147da885a861f1dcc0e881f503e601ec929925910e90c06431887926461f043b981d103ea07cc03d925310a621d2170c29d065a16642c585950b2208c4180887104aa21e499187c105c206aa180c29d0462095410bc1f503e2347c443829d065a16642c585950b2221e499187c10356047c42d409790c607440fa81f300f6494c43a814501860a7410b8025002e2134058826b0c3a0c041878e5f012e1fdc828430f853a08cc42680bf065a0b7418788710d6b0a6c39784b584ae21e2187c29d065a07d40f88d1f110e095c43c872f264646c43dd885511210c0630e8017004a02c4426886303e2393404b87f71ff10b8608e885a8187030c12a825704d72134238888c8187031c0fa81f300f6494c14e826b04b221e44258863111a0c0417086050186334a135c1f503e601ec929829d10f2218c4268301028a02fc99186fb0f75079e14e822f04b9031e0fa81f300f6494c43a40c38f761ae435a8799046e031c06181f31efe07d480b81f11fc6079c8148d9f0b7e1694019877d101e1d2c3c6826b26210b7e12c88a083f71504986407b896a21e444a830f03f6218c5c287bb0f621f043b981cf00f621d443e8889262a22120fdc4b5112a0c3c43c8723117e21d469e82b906761eec3d8807b8d661c8c42581f503e201ec4388d1f2362221c448885909da2e7a03dc29d03ea079c0f881f304c2405c7c48fe7209e0b7c6d5821703f62e84019807b0f0134f645f8875096a2254187887903ea07c48f48d3d298e21c269ec2bb1a7922fe0fa81f329890c3e43c81f503e622fc18782f302a6218a8f4c59903ea162c90f51b183ea07c416994c69a2b1f849bf48bf917e21e267dc66725e5215633588108cbb00e45ee44b5896a438443844b5896a16640fa80290b1607cc00b8f870cba1ce4027834f021606b417988551e1a0af442c44b585aa162c2cc865d03ea00a40f98017096a52a408594d510a912d644a82d50b16166432e81f503e633eca6a8891096a21d267dc1f50052005c0858d1519f543860fa81f1059e0ac41578701118b06bc1a7486f90ea0c144314855912a0c1c43a4853a362221214ec86f049e214c14e845f04a2215245cc029002e044214ec8d704a222e214dc2dd05360a748f448c38a8e221245ed21d06352276399862490bb2174274889c90a721bc46b847108ba214a435c8bd10d614cc43448bd8a72151c45e48bf860621d2180c863060221d2436d4630b3200a4918886d117e230c28788c4961f16642c586630d49235e06e8619161d053635d814d03a61c9446b47f38fe6495a826d0e11f560a248264cfb83ea33ec7d84d159a2a3b2243ec15f10f9539e27f8b8ca9cb09b417d54e380322dd405492d6a9c30c6490254df89824a62a6ec2f705e6536e2f68790a9b3054ca6a82f90c861bfc13c82cf009d534e27494d2a9af1a5c34e871aa99f15e447553c18b7e16942ea525f8e221c0c35251ed88e2119c47c51ada4be21047af46d98e461b6419d43a995b20ed41d44de1861a28121d4c3c30752378243ec1f503e61b3417d43598a5e14a43608566805746b48d740278dfa0ce2010cb7503290066a678359004e00ac010801910f90d6e337835aa363151c8f651198e6e1a9a3d9c7b3236143c633b82b48e431c842b947ed8626013a3cdc65105924f02257c4af0fda1e6a613c035184d345e3368d169d4f0ffc88c4bf797ee3a9c87884111d2947360e992209a2f0b148e6435b88ee345a1acc35906b60f32939d273210d535618994c4a55f4abc9a054d3823e1d0297bc1d725ed20de0eb8836a9a3126479a54cf86b20d6c4134a99953212a424d90a2a99b435424d90c4a997)) (q (ReplayFast.packedGroup 6 0x52e47644b9d89e60b1c397830b25652de606c824a96ef08ec2f74b7380b201540e44b6d8b4245725a1c17503912ce626a812702212cde66f828919252cc65988b371eae12ac79a4b37893e128479f4b31a7d23d92596c6c3062a1bb2595d37b05a64672573c60d22fe113c6fa4acf811a0722543c6771a2529fe0f081530626065252dca57149a17cc52d4a7787ee0fd42f5852a94eb0724461878a946719d428086ac928f3b4c6b081331d8d001e0038946944b001c5734a15800e535a508c007289127fe0038f409317001c77d4963800e33524a7c007179525160038cee9113001c6474885800e33c20aec00702b920be0038a148ef3001c3bc47f1800e4dca31ec0070c791f6600394448f7b001c89e47b3800e513a3c5c00723051abe00386ae8903001c240463f800e18fa38dc00726511c5e00393388e27001c4444101800e0402382c007257d1746003916a8adb001c417456b800e48ea25bc00711091246003878a83cf001c38d41c9800e07220e7c1cf06161ef40f3447f89ba262a23cc007128e0e6a1eeca1113fd0e062f7928a86ff15e41ee43698f0620649bc429f8c521b5a0e1c58f0cc106f60368228800f1244003400f88464f8a003c4b7053e0e040038b7916da03ec9b58478800f003c0de8007096e0a7c1c0837f06d21744651924f178d003e38b800f078e11fc2d281c30baa15a640f87891741070e2b587d8837b06f40e141ef89360ef41b341c789360d9a0e1c4b71962303c07d829f07024dac1bf8bd6837b07bc25b829f07020a4460d8bdb01f60dfc9b58ba4836b03ec5bb4113804608aa003c0070e261c1435381130ad6071c0e181b5037a26d42838cbe800f044c25b8c91053e0e040e1856b0e2615a42b6863b001e001c0fc82b522aa09e4011801d128a307c37393a30b0616142d9839f07f632d46658cb9197610241d293e2896f12dc1428717853e0e041b4837f11ce2e9225bc1ef09230da414f9277070107be5f6829f07020dfc4738bb482270a7c1c08717096e044c623828d24ee308a089c717096e1ecc07d8491051e0a2c0f78ce1053e0e040c885690abe044c5ce83fd008233e41d393e28f671ecc3f88cb08e2f001c248c49106d112de5ed828f181d124615c8713038607e415a870509221a9c91f82b90e26070c0fc82b509221c144a786a90e2d124615c829f0702455424884b7183609fc611494f9a6e0a3c61b494597b62fa41458bec8fe30a3c60d47b385060a0462347178ad626d214fc369053e043a35dcacf08be245219ec0130046044214fc29f067a15a42a285330e2e1aec543831914891c5e2b5856914fd1aee14f84dd0e5e14cc19e82fd0ad21aec542865105924aba35dc5690ada29b438b845d28ba2a0a14fc56914ee14dc53e833d05fa0c64520856b14ea1cbc18b8a330d76077414f8a2503861c4c3f882b304be1eca3f8c56b14ea0ae45b987bf0ed2534c4b1440194fa14dc53b43838a8a14cc543433d867a14c40de84010fe215b41c185330a6e2d0c22f8948870715a42b6866f08be0e0a337c9450a8a253a19ec531274d0a7e33782bb04c20a7c19e493b98762b2c1658984880324ec2004b2984b21e32590d1eb134a13cc5944401880215a42b68b2b08ba2c842998b1c965710042b48a03966e14cc5964a01940615142998b3893ff27fc50285371401280e5988537165527fe29c854d167127f68eb8a010a6627fa4dcc9fd08ba280a200c9b9080126fe0088d0a880310642008d20937315a42b691e3276e26e467a8425177126e620f842117a526be278924c918b1ce4462887688f711ec76c407789d2117403b49ad89b626b422e89b916be1374a2989be935b136c4d684dd09e226bca2989b29ffb061c8c04bbb9776049c2694fe38856313a135c15f0d9a4d2417b85ef214a4a9a04bc26b012e1cec37f87330ef9025e8d780969f1338d473b82891cb931863608c609d432e843c08783183b457c40c9391052e30720fdc14703f5397e68f82d69a7b3d6489c8f38909b0d0c12e4097812e2132686c257064533ce2ab815519e525964b2941c928f016c4a34d0182be1b349a9849305ed33ee461819699e7077c9064cd387f217ac3774c9d83c21cd418c8155131e15649694c7f81b600b262ec1db1d412eee2688b450cf209e25cfc6c10dd52e46041933a970b31fca268cac96d31c4438186a6964f0b1c271811f15d333cc19c478f814a03ba2ecc04126b5014e3c780528baf17642ba85d695cf1714a1847f38fe60d6a492c2c918ba249200cc019292d2a6e00c943292a30064a3b46c580321b120acc01902b121ce00c8872925700648f048c380324b5a45fc0191a0122ae00c944291430064a284897803249aa44ac01927a51e9600c87a4879700641e5489380322c9a446c01926a1222600c91b88c270064309488780324942442c01923f1067e00c819e910700648ec487980322a6a43ac01922b100b600c802c8b3700642cd487189e604da437c1f503e23274760485b8822108c7fe48599156364a42ac3b7291104ee0ea813a818f031c21948538cea14049ba48518376532a425c39f1023141c1e8480f83b20d023d8c2fd29511e8602e91648f1b24ac574477d96d201ea138c59904e11d2e0ab94e48b5b16b45dd45b18b622e42059c087016501ae338806a8df71cbc57346b9810a) (ReplayFast.packedGroup 6 0x117c49652f3a9223cda846d2f31e1d2e568468b949177096404b88baa87f12a47b253e7a1f6106487b52f389363c52290c52108654ace0a2930c9f1f0a441438f8ea38f0acc8e38878855f4acc0f882aea11b104c20c909095b70b2c56d4b9f85920b1c4dd499d858e2672507d2f3141e106c735497185760b1c4b84b95a15e105484649a382060722243c487258646d2277c4ef1345283e979908c940b22dc79449a58de22e7c2af499590ea135245dc88717291f7e50787de8fc704044c547df8fc615142a38a048c97136c45d899515ee192c4f844e58fbe139427e89a48fbf1f7c4c951a58cea527269dcd3b12d60b1c5244d199a32079a681d3e7234a292a4b6c95b12da340c4aa54338e661bba655c03d195550c61738276a83f028c054802ca83b313469a4bb986462ee418e5401825624aa94ad295283d2a4e3618a92a7ff1c2c37753e983be02b407753e7861a0c2c4ef53df89be4f4a9eecdd7078a435a19dc72906754f4e4ae84e914a54ee61b583cc917b22f4191523da47a273a542d353092631ca2b5c2690ad529ee52489dd14f6073c54253b782f612ea9d3c95f14d228f49988a5ea73f18948d78a8ea6e7147c2ae4e8596ea3a1421a536b807e4962742c5ef05f534d6524895b149634d45204b2783aa2c9a668ce8519a14d662d08b86a2b30e3c1c89158a6a30564294533b80f6538c0cc480d901a159299cc33310f200b40e48103056d4ca62a689f2a64702b498acb7523d526de4db85371379283613c8b6693fb28344fe5307912a4f42980cd0b0a0d46b628383d2a3230ed48c8467d8cfa46b2565d24715962b32979c413082e39c20adc0931186056c18f52eb86620722973c07b00321baa96bc007239e11e296ac7330c4a1c2ca0052d38e0e1c643124c658b7e31949c8526f8b4a2e1a597cb2f078a0ee484751c58e024712597cdbf076e37223eac7d5165d49ae2c6839ea4a3100c751524f80764f3266ec5a519b9453e248913a99bb00cc66e4df780662e1a239c41d08e536262c1926e8a430fec290843899ff0f146c443ab87560eb46c94ca7994e44441e28df6994f0eac1d68e0c95db0ee49f347df89d22bb2239c43d26b21f7c2394c17994e305a65bc33105de49aa653c411229d0ba6653833305d60ba49284ca78666089c44485ed249d2a4e39986ea85872a4c4ce89710586260a551c675025d2a4e65382c1059a2a8a4c2ccff15264f7c4c24a93952632da95fc1bf22fd4ace33d82b2a55f0b8c13b859301e94a8633d82b6972b17c42cd4b4d811a08aa246cb4d091a2e5288ac7d90cc1315e4248bb702e2315c4248bb7074e05c25c8c03d1721101e2039114a52f52548ce526d8e1249b27a0cf41111124ae051892a85d717b4175526d8be219ea935c1c901fe2f5a639c6cd18e5498e39c8a32a4b31fc405c4fc180363f0292bc5b1176d49460e4924f8552079a91fc17b0fe227fc00880b485d70bac11343e587ca45fa565c9851596075ca73523ba5d6462290fc4c70a0d485e26784450391348616a8d20950f1ce4543520d888a27fa8fcc007073947ae0ef8196a3d31c2417382b6a3c715ac3de4c99993209e28f0c67b03cd473e8e783cca3b3163c91851d79c0e43ec1df9128a39f0f4c280939ea3731cc43d94bbba14a2eea68ccd190cfa166a56bd43f0a1511fe23f88d509d22b5a8d6c38f0b9d11fe279847e9293076c62e86f9167d19be33785330a6e2522466c1d71199464e00c8b68a307117449c4cef99de35ea8b5c63d22cb04049184aa99c3a38b42518e2295272aa41628a92a2bb062c0f24f43944a0e6a6b7cd6f1e7635e41d38f429adf45741df83a51add45766b683b31e6519ee33f867b0b354566362852d82b214b249fd1df127d44f62f581e6a243195c191493f88d224fa886c01927fd438634c869f03cd416e5db8171077e20f27e0c023025d32c638d818302ee32c27abc2e906353d0617481c89e6b0b5c77dc69b0d46079a758c1331e51133e02d84ce9d3f022406f4e8da2723ca2474c8e9103534de7468d371bb53a3669b83ad218d34de1d583c51ba1348645586a69a273ac49808e8c9a170f3426483d299f30f34a3f83d299eb0214a6e822499e3020c0584cef82663d72670c0831f81337e0fc8269039221e43de4cd58e621baa0b9c72f02e5332e0dc81b1033132fe38486ff0d4d32ee65d8d87078a3eda65dc3b70772364a65cc18902fa07222e8c0850ba24bea65ac3b319b91c4e93692a48ba302142e8818100b21c4a658c12f0391328e45584b69943083c3de8153266532467d2843d1f452f962d18be4970f012c2df8b86991f1fc405a4c478ad6083a28cc0fb005912ee07680eb039112e640288010fea1fe425c84bb0df2069428c4c3b8b663a7a61bcc371c8e167c7224c378b4a16ac75d4c23a42e1dfa527c8830dd120ae527882a983f21d426c4c1b82b214aa607c0ff025d2ab656a82c11559293e187845f149d2fb65e7931c97d300dc8c9809a89a721d4269409b806e026a5edc5df0fed07b63bf81ed0eb52f5e31f827897a717ac1fd45238a4621425e5c5e1194120e641c8910978f1b1429643e982b20fa4049415782b6055c01646a98d5219c413c4b659032175a267c4cf25cd2aa616082cd155104260928108911b223407742f596ca0bd25dcc1df0e2d2ed60738dde974b))) (q (q (ReplayFast.packedGroup 6 0x2f141de83bb1725308697584d4966f2cdc61043b587860ed41e08deaaa7b06140bc81c8aa77347c7c79188aa730a4479f53cf9dca0bc49fb93cf163d1b6618186d8aa6f0edc1dc8dfaaa6b039c5b746f78b7e1bda321d3050cca190c99b54ab90f20adaa14c6c1295547c62d891f08a832c2c4f985411609462e0738e368c7b18f491c4adda3162cf255bd42915ba0bfc55b4d198e02346286dd189136941ae0aa8528a09b1b0c5084fdb93462f5a68cc7090e2234627c7c919269245ba6cbcf8f20990a1e6cb82871b013eee2478c951f753e3e7c78fdb050a41aa7c6d0db2a6a0a1c7c65535a0d20a147ea50dba1b6412c1448fa8a5d71c2438887151a3129ce9758278946329cc51f8303146147560fc8269031205f45b991a88bd717ac8ea52098302323a8d4c18902fa27fa514d1a90bf10afe15f82bd059628a2533d2091bda10946a945ed94ce0b2c4af42f19ed23d4c2518f3a822717b41788113110954ce362852eaa631ccc96e86eaaa5f105420190b8aa5b117c4f8522d809616fc916542da85a41f2555cb891556166aa95c8830dd554a62a3843e959f02245674c33802a30caa93cdf51e8126ee4dd82c911a9344e68995271aba0eec6a95527877a0f1c74855258a0a3d0c26c4a91803a037c4d1497192e2260c15e8a90aa47547435755218dbe2852a8fcb6928b9547612c80970c12182c8c95473a8e61572095c8df08be274a02fc12b00bd546e2608c74a77b076c3904de9884637a24ced3bd0592267215fc959057e25aaa8cc29121254a8e0c792a280bf036c02f53bda77a2b0a9f3d3e7082610548925517921a11bc16151a9a3520d92a8ac6c3063542fe12885ee9d033a0473c90c3084a42fa52eca5d08be23e2a89ca3f08be23d2a88c7090b9d533e1b294cf17c923ae2d488eb240125e615d89788fab1f5427984f1135548b691685d2a143423c1e38dbe95332a648504fbb8c7a123a7c5cf8b05063eeaa87d50f051e0a0c6c0550f9b760a046cb50d1a1b642f425190d09f2b40e47ca8289212550b6839841f21014d0e008839ca48b247c22f8af6a11716ac9a14b578bc2338a2fbc5f72105298ea168a6287ff0ffc5ab909094c7422c9f18f96945f41cc9f18f928deb037c24841cd91f229844e88a6314be28bc0e686f48e0b4914382922295f3513457c549f934609e2855d49f215554362d98c62aa1717843fb4fcb9faa3f3c2508fca8b87170ca1c42218442092a4b0c96112d129c653889048a47148c0e454f9a9f23c3aa84c6210bad541e0c680b695f332b41cb8af90b920ad2379d1990de62db2a81c6192a055416a828e05076e379aa82c3c5077243e2889c4092225540e06e824aaa03021c5e954ffa8ca10caa7ec1e7144a1a0aa7dd28b123153e62548f1ea9ef44ec2bd80f901ee12ec97d427d934609f2a7ac36d0156010aa79c087085d29c622f8a70a9e306345e454ef810a4d3e11f934e965b14c459654e58796085aa68c10305f1527ea4f8fa9051a3f52855cf9720f60a44855543f934609eaa0bc739009d4e9e13c90a5293144e61e5844a9a7b44e4a688d3c9d1b3a3485e51e5a87e4bca28fc4390866147c5e95101887e2ae2747c43f1579309686c862121ad1f963f28c252202107474750bb8c4a46bc9bb4b1fa82e3b2a4a1d4e508ba11c44a149c389ba13cc4e149ad88ba2c7a03bcb5500ee26b25ffca2f14d22ffc9d343d9a2f20f62745d2c50c49378615182e503912e9624e8e8a959b12a424e90ba8f631ec45d249e79bc22b3418889e69bc30c2c6f04b59a3ca2d62a76c38b07c6166a3cdc1b70f3505fe0c5817f039153ae22d8a6ea697056429748d391a611c49a554e9830e05ec0e4526d8e2249b2a73cc490a0d1de613d8c950ef153964a9845f16a1538e22a8a6e934703fc4d154d98c16173a95ed0b50512410a696c5a5257a420a1f9d13d07e52d4e36f86628fc72d4c2c98d2c8a47148c3f154d7a3b618ec975c10301fe4bac13b54d5a27a0fe2a69c7310d4d26364c3845d1319532e00c8560a98f2aec16389b0a983198ca06cc950fb144f62f3913ca7c311b457552db97a62a3c3d949b1a81a4b6c22d89b0a3bf179c2f58efa9647477c499845f16454f06a0d93e086df4f042d2836ea9531b7ca3f54978cb212da469c8db08ba234aa3bc5ed0bd243827f6d47711f926a64688471135117fe2ff85ee9c97392c20e8feca3c30ccc8f05495a6ee0fdc1fa86c921c108b6177822d04f913be27e84eea9230f8c1cf45ffa65617fa4fdc5470a8a27eaa3fc7090dfe1a928fbd1f714f947b68f68a64a8ef11c453c54518e221c2c32383ca8c5b18b42194a078b4a027248ac43f122923b6503845f11d9513e1e584509d7f1c2c2284aa79e5a0a147834a6b91fa117c535479b835e06522e8caa70ba1154e2a98ebe89c313843cd487183ae21c23a7c4230e9d21ce03d8872a87b0754a1e4cdd87663372a24c5ab0ff51e3e066878ea863190ca184c7d807e31f28cfc1d1233d2cb639a8b2c935f1c9c4d748c585a22312a22c259012d147628e84270b0a0fe40118587092915ae0fc856a8e9f1784a60432b86561d3a66cc15319b150f6270943c8d1f193c3475443862653624b1c33312c54c0e9818b448deb0c1437a543b89da50eaa17c559285d427e1488f1e87ff10541ff909ea87f1294a1f4b1d963a) (ReplayFast.packedGroup 6 0x1e6c444879b0e2d0236151808d039134764248171107a34742de804d00ca16847d94381870231ca935ca5b1e5d484e33a8078a2a321d49cd4a2b860a0c2c5154ccd819e034c9359406980f33348a892129397272c60353a18a0e4e84285559784b22582262c4c522c936e63b8825908ce266a6a6cd4d083a36e2630cc6117a61ba2a88d2cf2a21310e62185d4a8e71d9ca395595887e291a5a0c455168142368468f16a91b37d4a468888ab273f443108fd29d5318849ac4ba59d522e92ac8c6ab293a198a914ca2507392c1e583922915d5379668f934d073d127624e8de490a316ac36442ef8dca0d12047c08f05de2142a43c5e1290d3126624919cab1f151c2a289de93e71e4467a859314e5150655e89f30a822fd223dc47b1ed5538e0f8805d0059527e127955ea68f4e6c58b4ae58b665192292cad508ba2b92177c52507f1070e2c181c2811b023417791a1287d4bae97584d8a53b18ecabc4c959346325258bd29d267127de3938b1693df27dc23389ee979710245e54287850e0a141488dbaa5d3273c1858a3aa45748ac0004aff883e4df2203c41f080d05a60b4872715fd483688183c51bd93256a4f8c95135544be12a8322a1df096487750ff954e3b5a603ca2b060a27325fbcc0717ee0a446094c17a532092ca818c74980f305c60350efa3e62bf2832d0651d223aec20f8eb6a0cb41948818421225d4196212842321fd3f3e0dd81b91f9d3f86022802c9f9f268c8ed451f8866147c2f782f88d9316847ee85a71fbd16862d285a10b3e3f820b4cabb02d24d1a293d353244608ac364852698bf0a248334ae3a0ca449c1448fce93db4ba454449eba1de119ca71422d8392268c1164991a93e37d4a6848cd83ba233226bc4d706711a3e626857313d6313434789ed1322317c5714acb937e061c90694e893cf279c565558d887e244a510c43f1441357e20a8d5eaa231baca88952aa4133d9c2118e28a19f3bac2118e148cfb182c33e457f8afe241a5ddcb45177516de2db839e97af02dc0c48c8e854f433c28382d7054e136258ec2d30a0d1fce5218a21148a1fcc515493992722c72466c1db119926ae4d58bd694ef02dc01e92088a5329dc29452c582ee042a094c7111a3e0adc09492c4829f053c0cc467f8102037a0aec67f02b9255e008801d07191bf637e895692eb25d44c3557fa1260a2481c55199c1236cc1448d8e9cc73ad473182891c8141f683e8f99050a4102a1ec56b041d506e1e4844c956f126c76846f58dea2ada942c1d9250a03a249cc45508d224e29c6c11126b655fa74fc2471d3d3a867968ec91de235ac70d85a5141525fe2d28ea08deb13cc4bf410d8af61bd40864b5d8a6a15245ae4aad8516546254aca951559479626d91e495fb506c57e4d3d89b634f2116c08d04594b8e166943ca44b036c97142218626489206ac0d50441422618a90888a3307d428c42df85be025a118c231012d2b2e49d8aca82b7006c0ad52d78e324b5a886c58f221912362c3848c99430cc4650533b83be4cea690c7391a41337e0f88cde99a7021c66952e78e624b9a90bc3b927191c5638a9216ab170d845985183851e41ca8add34f02250d8e1b18471230534469bd83d0985f0e341f24bc7978e161c91c4a95859a2a521c6c38d22b523b66888c2e91cb23b423888e511d9562612e9587840e092aac2c2112a060972ac1d34f03cd51e6a3c8506a9a309e4a688276ab0309ac13b557f81ee1362abec0f7055d55ee8ce8506a3db11c446f41138226079a48bd1ed08d2119c481490f921e245aaadd55b04b955e613c82770206489aabbc20304b955d61088d1eaae7091412e5571807a343c088556f87a655b6a1b8506a13f427cab3d5671d920a3476d509f9e1a427c76352eb8e024baaab5c8dd08d224eaab4c20902520a6aab3c28b051e3cc2ab2c20f04253a6674c8eb71c861db46ad556384160ad2ab0c20b0425557e1e6937b042555764d18274a98726d49eecf2929863b4a6fece8727b935c66fe8d711ab1556e8f3926704953a1e1e083c31bb505461c586150895024e0a88092976b2ed474354fba9f645ba9abd43126ae478aaacc3cb22fd555e5d48196a71720f41e281708a7f236429f4bc7a71605545e3555585ae46244cc51f18a8a12c2558d44d089e2ac28f7c679167116c607e84d28a4747c42d891ee898713142618522aaa70a9417381e692a7119c2348952a2b731fc22849ab866209d227dc4fb09fa26aa6d7c57b22b626521f2c02d18fe0f921a2c3450e790e961d28daeaa9b55340ce50cf8a0e433c16b54cd811244fe02b80de894738242518dfc96670b5ca73954893eb0784439453f9666119c89f453b8a7627bc575853d15dd14ee29d8b050a7e27ca29dc53b0aa227d2566cacd2999554614b82d6aa9f043ca49554d822203e40cd53c1806a358257ed3c108ce2bf292bd40d0cc12ac694c918926f527a6558830513d1315e92b8c56978f48e49c5858f178d552e26084929647130493347138e264bfa49fc93f1645552672f8506a543180c95082d6aa8f06e40d88194aa8b06dc17282b6aa0b0cf4088887901f60ada4c0c3b52a0925fe4bf82ff061a2602aa1cb1908ba2c02aa0c443079931fe06b8c7ea28301542284b3391b2450457849ad935a2cca442c9a311093a3669e8e8c91cb1174472553f8e86)) (q (ReplayFast.packedGroup 6 0x51ec68f41238052017c12a80211a0633448428f2a80bf00a4127821104aa4f445dc83230362033406780d300be0b4c0a58123262a14c45ba8433018e16348ef83d308f20baa091c323262a052c02f853127a22ee406981b10572109c177836d02460df41e4947f24be1df44468bb901a60c7412c827305c65284a0584f32b2d09ce3be831d05fa2d9c2f8827304be49244b28a430e262882091c68505fa44dc12c80e11a3a0f4412f84db0a022884521812325fe1ebc3b5940b10e2565a177c323262a14c49e88bb901a6033c0d882fd0572096417593550b0616342c783792a4e0054506827928fe4e2c26d8e8f13624cbc55d42eb8d0a0bf49e891370572038468e90a528624a54ace8df30d361a8ca92416989e650220a5c25927a22ee406989ea82130034581405f86464c5429893d11772034c06781b1063a0bf45ba82b904b20b5c8f4877d00be33cc1778109111a010c1b6850b132e3d0c6f9959c821309b40848d1f1f75017e12c93d106464c542988bb901a60bf415c9393134100a601481df00be093c075814b05d601ec07580a3015221e465c86f0829703ac10882550052017c36880a3015202b40ef80e105fa064c18b93b702d21a1416987312aba0bd4291938b02e220f45db84cf07a6342c1e6869b280e04044c78b3129aa20c464587c70f9a1f2402587e9102a20644238f65200e3fbc0a59008899f1a1412c80e115921504267851b00f115060b88bb7006a20f42918c5710924f1459388448a37132428242f581d60c5c0ef955d032602a405682f50a8220f40b8938b0d0a03848bd88490b3a4e3c03e94391a3a205ca3385eb006645e4767851b1d8115061e48509a8fe50e217ac19302f602b40ef8c7882d30b5c43c887f08ce08c202fc02903be095412780eb00be05a416982eb8f62557453981530d8e27cc17c42e999ea054c9b4416980f603ac05680a30152077c16b887919721c5c0b487b122de50fc59885932846301c52f41698f6224f4a1f405f81d6093c12a8029014602a405681df057209645dc819300be0b4c0b482e903ea42944d18add10ea2cc4a038597079a209c58342e98572017c0b480eb014602b412c82e905d646ec9418f352b450ba618e817b04b202b436582f518e64744385821713d505a607580a9015a077c1748169127a29ca174d3b50f2105a60758bb9022e0c740bd82fd04b202b436582f518e64744385947f042e136c4d08ac703aa2ba202fc31d01d62ee405180a9015a0b5c43c85910b2a162c2cc877d10fa2a6c385821714c100a602f802902d20b4c39880eb01da4b3c7ed87b0854f1cc44d24169805201ec12a821101d603b416b87b1011a268c15182a509761fc40b480ab005a4d1c15393dd2a7626d2153c5070722142a0fbc42d0de105a63d882d705461fc409f809504b202e401f816913020f4c9ee89ef15920ba457989f71e42104c5fa416985ae0a8c3f880b9007e09640fb815f0a0e0a9c174816907990ba6564830b2b3227ba153c55f13fa3caa0fbc2d7054a09648b7943f054e142c2838169871227aa014c05f05720bf4014825505a61cc418d86c3049e03ac076816903ea0b944d18a73097626ac03582e9014a02aca01889710ea001c0fb42e980d6136c08b85870b2607d4398809504b24ccc60786e9221a14042648531104e44046dc89ee82d303b4075831b0d861cc417480790cea05a4a01850882d30c6c0b4803f0a1326041e993d329410ba618d86c30e623bec8dd8b3b243a020c17480ab2806148c1fe868501c214241d08171107a2edc3178c2b0b7e0114437802c8a13148c070938b02e22edc43d8fe118550ba618d86c31df646ec63987310abe1ba2014c05f04aa084412780eb01da0c6c16b8de105ae347c18d86c32a9214242a087010e22492c174842d085626041e985b5005249b22a0c2b721ce07cc44a4509863605a401f83d3133252820b4cc5902d10f76042928282d302e4042921c80bf095489795a7012a340c02f824f01d603b44d1816907ba0b4ca3f925f14e655744d5859304d61c743c882f9027e14244c083d32a9e1502284c42d27ba15bc79543ddab4e44bc02f80eb01da268c0b480a503ea02ac016821107ba4544a6143dd932e4f720b4d5a7225e017c07680eb049e340c0b482d307ba55720b4cd0305ae05a4151936a82d30f4c4c0825924d5017e89795a703ea09642b180a5015605a416986a30d36084412780eb01da456c53989a32aba3254363802d00be0be40db829b0a0905a62b180ab014a569c0fa809505720b5c8a582a3054a12ec07580ed027e2c5cad082590a12017c0b445639a0644bcad38ce70d1e0b4c13a824f07bb09ac2b183dd1e551a3e12c8ce709b6340c89795a7012a0ae416b82a30976093c0769259007e441c9cc8f2f14b60f3437d87db02be0f7434747db84b21cf413d87db0b1e2304a9787df13cd56a62c185871931569e89787b0ab4b0844aa455a387a62bf2acac4672b2950762338a56a3ef02b40104d35a83a34d4ac791f6ab43141c8a8c39122a1567e3698b0a8043077c010559988c6566291ed23d2b39290e6268a42ab3b313451d559b8b8a2302530c25913d527b601f8ce10975106e12c89ed13d60e24530841908363aca530c95f147a50ec530559988da29929c9cae127262b1aa03c05b025d4e6e3108b869f67) (q (ReplayFast.packedGroup 6 0x1ebe03d940122a51df657c8c088e9b0014a24472d84ba0b54a5b47138d424c5a37dc5590d821cd418c86ec85d70baca64468d9ff63db41448fe68d172624346868b1fbd1b96156820e8d972adc76546c78c420edc51446b1a14a4d4c984429f86ae0a7a347c3c518d118460a39254897307e413481f1292d05463d98aa2825709846494123842a07e411a400b8016276c30891ec8017096409188630d1e1b1c005812b13a20db425c92df07ca30cc0a8469b823a0af443846118d1e275412c89db02461b1c22e89d113a612e4069853312fa2762091c9550c22048c4ed461184b21834095412388e2237c12c89db0246117436389d313a2034c12a89cd0c22277427f82cd287610fc4eb838927ae1b2a308c25913b611744e98255139a184430a871910c62754279869b057200a421f88a12b1d1a6e4e688632326277c68193308d1f273c091846f0d1d12e636389d10dca0f844ec869b0016276c395847111be519c8d5895506fa275c0eb84e90ae612e423b89d48d371b1c4e883e113b2109c21489d50d360f24a3388df08e2276ca2e889d235e27744ef873b0d62340c62e469b93aa25542798eaf224a380c89180e70c421a6a372c2170896237c1be81db08de11c44e789db0712002c4eb83c913aa227426e89df0e4220143fa92a5139225546768a1f13b9002e12c88df08de25544e7825902560f341c489d704b204ac3068257139a237ca2e89dd001650d20a8c5310c1a218c36583e108624bf40a8836b0d891b2e4ec853313a91b1e23384690d37276c347c25911bd199611488bc8bd7419c14290d68b2313fc0eb9273026d15c613a827700464682277c4ef15d5158e98795828437178410d4541a4ee10e209dc2c70275147e33a8c1e85bf226423682de8843108489a451b8e064ffa210c4211cfa43ea210c421083e3aca267c1e7054a284225ac0330e99106e26494068817156c0ce42f5a6f6450410742f394ae11c447b42eb96fe2e9474a425ba332379a08dc40b200103be51f845d148d00a617582f502361034139824f01de0b4c12a802916ea4fa4066825b05e6190c332859324d10bcea4782f31471096e08d82eb05ea096c2ab827327d203340ef824f255a03bc169825500520ae412c841b0866441c06391df07a6505220dc531019a2dd403d82590bb2010444684b5291e0bcca0595970836133c26d949912c9133e7c6850114862c9c3f9441ba8ca50542c184791a6d10362ad86f085eb0bac07780290236064413982f50e624ab49f48435019a318217ac02902360644175827304aa0c7412792ad27d24cd421c8435019a1764020851926a62f4c74242efa2b6523a175c11b02d209ce014811b03be03ac24887d282331c9c08c41a9815a53da077c255035203bc01482590422093c087833d064a4ab45ba827324ee156c39e82eb01f614643bc80410a3d0bae16b8d1f2a9226d47c6427385ae4f4408792ad064a096421c8041274a347caa48de5136a0f446f99414835303bc05694f7005103be077811b02d34bc4530411b821e00a2077c11b00f600a401e8bc91722028c12a80ef0975052eacc941d1499046ea78802882331cac54440ef90f20b5a02fc40d21d500a602f816901de095402f8029042204643d893dd07420ae407086f10a62155421f891902364f3c520411b8de2155403d836b079254443988b328233017c07787b127ba142c169806b8e624b3c8268cd4805300a4077802100be093c08c84db0f621bc42af811b05a601acac0411b84b21f542338b5e823303bc02f825505721bc42988259087e565451e40ef80be00a407781190ab64c5208cc11909b600a412a831b01de0844127805f27a2096408d83d303521b942aa84270296497c03c82170cea3eec03b414b89b60b5c0a589b483530dac26d86c3086a50e413582d7136a09bc136918926060f9c24a416989b6333c909896482374a5408cc2550232273408c802904aa084402f831b0d864e6417e82b906721efc3d38c4d0a624f4415c943904d627544ee825f0ca20a4a08cc2fd0236095415c8259148e256c08c8a40823700a412a82110236017c07782fd27a2496c17e82b9189a14c418d86c304b210e403e943904d60db416b81f504da30bca05411b81de00a402f82550572096408d812385d6273a08dc2fd16ea096408d9415170648f208dc46d08b6291c5378c4d170615c208cc547230d03be014825500be0bf412c811903be4c5497880ef0a6215644d08ac7019a0fd4091932f28110466014825504e6017c9e881190236136c12c89eb01a64a242338b5482370ae412c89eb023614c4aca411b86361b0c03e94390fca519c1e4841b1eb104660148255049e09cc9e8811909b6046c06992891641046e12c8169134104669cc82fd226e0ae412c80e113a228f4440895f1432299419c872d0c0a1efc3e087bb0caa1da43b987990352046c08c8c5303da08da139c02904e6095412c8ac92b3227bca0e8993173a2baa139c1df21dd09ae92594392759048e091841d080a3d2a091ce2b0806388202fc0290422095402f80211a06048c1d0913701c209cc797412380be00a409187b104aa00846818f2f04d637f412c8a570c423cb2135c3fd04aa0084681824f1d4217bc21a850b114a158416986a304d64bbc08942eb88da276a139cf311e5a3b847548d6a8297) (ReplayFast.packedGroup 6 0x2cce88f83c5166531761dc87fe98b316143cb4c57aa8e3eca628c60504711d4602687509107220c3774c2b885a313a3f1c41d1856391228ec51d22f6004c00a87e2985738a420c8eb707fa010493c8c2b1d79312e4f5825908a930b651d822898570a241488e65036a3a0a2acc5591231309e0c484c51971307e0c7856694ef29dc2018419222e0ff460084031e9129de20e925087d300941f4448d8b2612324f9c07b13e5035601280d4913f06e444f46118a7a18421c6c12b14ed007e00f838c96bb150c5ae4b7f8a8a2dfa4efc71113bd307618a8c9e982f06b47e74b4380aa3a7a058c03d016206040958b42980f1444950415b8026056a2e2c5c525ad2f4e26d95549793167ca674bc5a8c636ba5ddc8b92a0928a62d48a28974b16cc88a492b83be24aa1f4c01b07d112362cc848c871b00441c644a39c02128a5cfc07b2a552e4609594f6970738d49f18e6a80330064a1c43e78b360f9c45d4b7f83ae13cc3904b41959e08a242cc4671681104e20a84131d4d0eae42c83ab19fd2d8e2508d7296a33b5476d84a11da12d36a5582d69677095429f4b3788da53aa22dd54308b611b45a84b339af20edc6b64b278c42338a467c8cf08e2266a017c02f016244da581c7371d15293621c8a4c8c5f0d8c2a289428c3f48549fd85f08ad33da47b585691e7e10546be8b031db5144e02580350b52144c1df85bf0f8e4f346158c270c5e457c30f81d324424e42581c5691e7e0efc9f143d98066420c2f1878108c20f62510d37f230a28822b4c5691af91d4603a803101ce0dfc3a84adb878a2bb22b4c56915b63da22b4cf69160615a41e28a568ad33da45938f4707923d7c76d8ba10ad216943c188192706084478f4b279ed20da476d44118822121a58bd2c323652c0e7b58d7d16063cfc7b483bf1db62c5c0078e2c962f3da46be8edb0ad2084478f8251162e3bdc9b4909f05020b8c10c4b17960635f479f80351ed618742f089cc96072c5c7168b031dee3dac30e82510bde3d3420885df0fee3b6a58bcedb1ed609645818ef7007e300c2148f4d0bbe0ff46be8b078c3a338a581cf6b0bc235f412c80970c3a2c0c76d8f6919c60da41fe8403083a3d1c7a68e2d00ba021c01f8d0f00592c0e6be8edb0ad23da257cc13309692bb62d28621083a45d43fb4ae990422b768b9821a840300cc6368783103216942df83bf06ce30b410084f9118108062df804b006631b43c0915f04021e0c40c87870eae16941df8c2d00ca120c4608725239915a677685bf1ed615a428a4adb8c423daa55bc28104312ace20e8d489547039c6354a9f81ce4d6254dc8f908de29321c2c1b90362065a1bfd17d22f2013421e837f07090e6694c95030732305a539c87525d529863858b3d151d0ac693382b094bb1f1c60e87c88e33063c378449ba58e146c25b426b8e021c243888988825730a45f3812b04d207e40e0870f065e043c0c7818d04d60cc41978a39166d04ae1998c2926de04ac19782d70e320714087945d26c24fa40ddd27907a504ae13481f902562f149b7821282572b9426d953f066645540dd8ae50e86126c1988333065e2a7c5599423025506ee62581bb065e063445e449b894a126c52e47eb8fd634fa52ec03d11ce4d6c6924a439776124a51fc0f5169a0652365c6cb1da523ee36582811dfa126c78048a382a6228a22aca5d08d2115447d4a3b8476084a451d4d705f5227e0db81bb1e8103e607c92c490cb37341448da8875f01ec17e88a3113e0ebc432415982b21252510c0370efd287e3108f9a94334244310908e941b00dc628931c85330a6484f49f7806e0dba4f9c157244d263612c898c81ab166c30980d482a31c443848701002200540a849e79f822b3a4efc701054a26aa4edc9bf235202da268cd1909a127662d9879693a31e8494c49cfa83e15ea3c9c25d0686084a10cd06f1b763e4410c8fef0b7e0f142d287930ad2174a3c9d06f0c4241c22eac41701ce2bb210cd06f0f2608ec80c822f1f2216946dd8211208e0934127820313b6399c4ec81670f021e0c8b98819043215e41e285d50d0a273a1b4c5a517420ecc1b447939b76084482389db1cce27447c8906f17421e1c3e7875719661e4a4e8c9db13a2399a3c9d0610f424a643c983a120d204cc00047939f2241bc2d287a125320e841e4879293b7276c1088f8693bb19dca6949db9e16063465794f693b301d4039906316ee40624ebc8c9057a23c24eac0e723fe2d8c98d49d381ce4e6a4e8c0e71b75273e073890c939b16a420a83b914511e4ea44905c86ef10a41bb430980e61e4c3af91a72436027c18487fa939326ec7078def077638224ddc9bb077a0efc89549bba20a0f1c87e49a596ce1ec24c4c1e7142a4b840cf497d89b651f44da4955930225c249ed113224924be4dd8b9f15b523ae38094bc91bf105447540e983b203a2468d5391e41230602584b4914b265c9d44899936a141c2c445f78b5617da270ca5114a623dc51d84e114b1225e04b8015003a343c67d48959102343c13d488d8d863292440d557033921fe1b983750b064d0a43ec58d0b0a4b84527486f925a24bc4688b271225218e687812e840b081412e47a58f4a0b5a424c25d108f090410948458c26097240ac4c503911976961865c8fe7425c16b47db845608942c685e9066a12da3e6ccbf0dd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30660959256898b04ac2624c1582565572565c12b1595303e0959552932304ac4c8422d825608b2086c12b02192ffe095915a822704ac08944c38256130a31ec12b0c792f9e095953c910b04ac4424bd9825654825eac12b19712f460958c8e974b04ac5d24bcd825653f25e4c12b287d2efe09594d4934704ac4d1417f825605fa495c12b12552ee609591de976704aca3b4baf825645925d6c12b29d12eae095913c87e704ac1f94ba7825650325d1c12b29292e6e09593b6972f04ac8fc4b93825632c25c7c12b1e852df609591e296e704ac8704b6f82563bea5b5c12b19452d060958b72897704ac25d4a75825629d223cc12b08f1001e0958006944b04ac5124a1582562852508c12b142127fe09589fe931704ac4c5494f8256253a4a2c12b1289222609588888fe304ac3f847d982561f623dec12b0f791e2e095878a890304ac240463f825618fa38dc12b0e35040609581008adb04ac2b644b7825612da248c12b0921079e09581e6839304ac0e44b35847a4d8a594c12b22d5155e1f0855708692056095881495fb28ec5fe87908f2f0f443cb4af3a0e641ec7c98dbd03de41e256dc3c9085d2b061408f06952b2964165895c95230a3c2b4477982561de40118a9094a72944529850f14a927b61a786a10de1266eabc925292eb04ac13b91db0d8600740f38613188d25ce095832501be25124b8cb2915f923860e58cea90b304ac0dc823d29191bde2d286f690ab0aec4b94837858e2fba32ac11f0e5e13a432a480d802a09b48e347eb8256530227dc4fb15e51f26a7695588eb312a42b44743a6f64624933404980923cb228ec42928ad01267648d6b17423cbc6b58ec90e1e386c0248f2b08320f1431085ab053e3c843c28783234e20645d8851509063c8c2bc8ee10bea147436983c913b215a2024cd6b1d923cbc0248e1b0e1f2b6c95d931c80933cbc310870f0e863c9414f8f21009200fca2b47439e5e18846b58ec90e3f177c2018ce28e1f3b2414f8f211e5e0ff4213842d1e4a2f6c70d47078d0e15a214fc29f1ad51bf620a86fc853f0a7c76446fd8c42493a28ecf291e5e08447868621270512ae2558568853f3cbc2d493870f0e1f3c62e84151e5d0126797804907fa107420184150832386c7928f211e5614746338d6b1e4e15a42d386fd1dc23cb431083c50b7e1a3c2e9822f102e17bc14f8ef08dfb04ac0248f2f082a3c842018f2507fa1064795841d1c36319c03d8087007e27b443c887500b2303c3d840499e5e3b242d586fd1ad600cc1d080e10e0e3c845b887c910323cb41e986210bae145426d921718de2f2438f82cb0c9e16ec02488368e0f1bf46b58ec900660e840708f2f1e5a18849378cdd1dc23c8c1e48f2f0b5603846638eb104223c3237ecd6b04b203847978f2d078a18844cd82550dfa2b041638f0c8dfb3cbc2cf82111dc237dc76446d585e611b448146c7a6ce18c4276938e805304ac014468b82562d02344c28b04fe3b122fec041007a10e22ead0bd21b2003c7d443338d161a247cb432f90b25022184d29729c509a696483cc825704ac61441c180ea177c901412b83820c2409585b30f2e17520d9c033078e0dba095c12b03662e6c6a38d4317421e0c40c82690b7e14520d9c12b066606cc1978b93006634fc3f590830666070418483750f0a469c3c3876106120ff42fe86d31a7210b42138bcd26e2346a197c12b065e2dac5f39384865f0f14197465da8ca161c9af432f82560cbc134862b8b7e25fa198c78310321884241412b866204ac5ec43319746311461e826916de3104018833083674b4c0d943338b4a4e02198c62118c106ce184803f03664d820e0cbbf0baa07045b78269187a16fc0958b3500960e8407080650eb2207c28a8c40838b2a544ba89b28383175409583a104d207e40e08331038a0cbc5df80e11992084c1998bb91472336c66b8b7d0c4249ba199c333177e0cbc16b85d50e1e0cc43158cd5187250e2315c5d5061200fc3878331038a1c1c19785b318ce45ec37793e9063517560d98bbe8b5b16940b345a383a2238437e4351884e147219ac5a90cba46ca133cc2304ce07b2184c309066a2daa184c335172e0cd46148b6f06a20c243a1800f263a0e84a9f878724ee02843e78b8f0b5a2e6a2b2c97b08da25c219ac33506a32e9c4068c190aca04ac5ea828917590cd6134874303f20ccc19785a3066a03841a8868505ae084a19ac74318f60c242d185d504d207e419a87928bab09a41df85bf006a18745c385d3103e1e245d095348b4717541344351809600d42d185bf077e310a184c269061216fc3a183510d8e2e9c4068c190aca00ec636812b0f021e145ea8bb3175a2f448d386d50c562ebc36b8baa8d8f1d0c01c83090d8e310463687870f9e168c42a46c786121d0c19883350d8e176c2f08227182a0edc00746c78e86108c01c83090c5b168c36343098e860cc419a832f19ae34fc3f585a9187a00ec8418785234e32948fe85fd1a861b444068bff012a0c243168c82994b34fc3a194a7084632922eac5d5187920364068ca58256159264fc4c11989264e575899309e6440264ac4470869324e63f844c991718ec75c440f8bca483c8b4840e979716a45e544878c42039c2434c6ba34e2064a30450d8c42407c2864c6983c20652630c3c5153d2f5e67084bb17ad) (ReplayFast.packedGroup 6 0x844da8507057219248e187bf10661cbc930898107a64d0458684711241156601082050d8616cc3968559286633e4179485989b650644cb48478d861564a19825c8e5b1374010820505ae0a8c13692cd0d8616cc0fa91891812142c1c48391005a2cd439687d317ce10e4a19893e8e5b4b3410285b30b0a010c3c880af04a224fa26ec6c3259a08142c284dd296e28ec109825d0f2256a4399840b055a079c2f3c60d1895137619e8c2c87eb2234064819c840b008498b417781d624aa010c6570cb20084373812f02ee150442382050bce0b7439681df07ea091c30a8ba314c22a3c67985d9018d0b7612c8097110d0816010831702ee081436f86570cb20b7430588ba85bb008432c865702ee150409782dd0dce1cb40ef885907a6137242cc6590cae05dc2a080210e5a04bc3739315086a49e2423c6590cae05dc38882dd2b21137621b90ee87eb4bc405d420da2c60054662417780421b7c106818302ee0c943988cff0f660c5c32c83f50cea22e44a788ab037e17c411e888887eb008418c86df0dce0b740978cff041a060c0bb87310cea50bc8e287b309ba211c19e83f508720f445724847800e522a26ec177030619d414e8445000e2e4a14ed46711f5083616e80210dce1b7c5b9873119fe47143d98675063208345aa829d08ff11fc163897709ba25e214ec56f167d083618c8f5b1eba18844bd8f16825f008439886df0cb2195c106854119920b745b9824f0f6633fc33a822f053a22ac0bd8187031a1b9c1098a3b108e2d042f88bad025e44cc1e9889707c62472106c02102f6061c36f8731041a2dcc3d98b7d0425083601083190cae196442c80970419216616e80a9015a19648bd898107a621ec68e42dd80421b7c18b86570cb21cc43508697142a54742a0872d05ba077c05480a301d605ec5e487db8426471c5be4541845e0a7430942dd80421b7c50a86a12a3a1b9c39681df048e0b7445c88a1189615042ec8a6108690b7635080210dbe2854a8e872d0dce4c52123c0131159081611f92ee8043195c32c873100f6008436192cd040a1a8434b89892a46184c9a791bb0e5a0cf40ef8c42840b1cc4010888d0ab64b343b386c3040a02140c4934f16e6079c3d982130ce6535c1238ca0840b00843b392cd0d8608148aa833d269e46e2102c0210cae054c361807b0cb231a45f8820516e6087e309820d910e0972102c02102a62fc439892cd00f61964a4e93fb1156087c312872c804333ac1068021234a527433b8c1112ca2812010cceb0e62196432b94b7040a08340ce86dd00f62624309888700420972106c20d040a33aca5b873123a601ec32c833d0fb60b7428d849b229a21649f4945d2b11216619e8731177e45fc62542dd80f60834398855b0dba346c0f3420d81921cc48e9807b0cb21c24388867511564b1c33b855b02f20614192833d129e06fc42c85f107ea47140698916840b33ac03d8659040a063c24d8181007a33241098207128a03ac39642059a4a33ac10694b700f61964664884904ba55dc6308205040e126c25c855b17aa19d4431420d99d6195c0ef80eb1792093c69c824f014602a40ef8697041a471c28d817d05b934e6398949d242a4b1c33b817d16f9083603d86590e621a5c4c484b70dba083499d4d2599d6084a68ec8a112e133ae16a8d1d1a4a33ac5d980f499d73324350865919d602b462a83d3029533ae34c807b0cae1964398825d18de184c6758cca9a4b347466482d50d3201ec32c833d0fa605d43ed80f7097656144764d1d8e6201ec32b8659127a0b5434c807b0cb2347428d819d229a0cf43ed93eb0af9347603d855b0dba2dcc68dc8a1189534669d0946a99ff1b8c36f81e699f74a54519896499d71b740f34cdb8a32471a062c6c301891b5639887cc85e71b5423782f294bb16fc52e4719831a1c6266bd0b11f320a248204b3fa15e188485644aba3ca4bcc2558f588d6b1bfc3998b66858b1c9c46484ff03ae04741628cd70d6a20148438b3f120e336c0058fb511f9336e39a831923a6240429988fc967f19b459f46b589fe075c35a4cd789fe075c35a88f50f7e50d259fcb3f11f933464158259282927ee4fd93291615332639b8259012e195c32c893d910e189202fc05f1279316e1e492b48cbb0f2432e45a9807216a462d440781a624ac978405f880e017c87d493d927a43da116c7171791016602c8209045932e66e5841d1a9d32c66df93e31b0532be96e8744994b054c189819891f74cac12e41098212209a365d08d0d9623ec651c2811e05323e16a941699071e5c1e74977858e0aec4bb4a7d861a29f25b5d19316d531ee18292b2892f4e540268496910716ac94990828b9f4b1c2e7888298df025c12e86130af93186121825c8dd31bc4a8a86e897af2f5c7a8856898af469c1eb46178c2e0972623cec70ad20a2477c440f9dde3c6478a8e19081e3c4a30bc6172b0d2d8e2b48b631aed2f5e7ac856909423d3a095c12b17ad309e0958c2684fb04ac13e426b825609aa3a4c12b0e91279e09589e6893704ac24d49db8256276a567c12b159d3116095923e931304ac4c444d1825613420d4c12b0351158e09585628f5f04ac3d74c438256315a139c12b04e50bbe09582ee80d704ac0354c4182564d5a267c12b099d30f60959228811b04ac0464c3982563782614c12b229d)) (q (ReplayFast.packedGroup 6 0x77c2198e890faa002c52f95291479040e01781cd0c76032413d810317e2078e0058a2b009107363618b7505f10356017863b0d321cc416980d480bf00bc31d93190e621a6402f80d584f255e40118bfe80bf0b4c98c402f840a00bc1e9802f040a18ec5d486e703ea16cc06a866100be2fcc13c90a50d62514c00a8023003a458c25d843507f233fc455867329220f4202fc63b039a1982017c63b040a00bc32c805f039b19dc169959080bf00bc32c80210dce1b7c102863b0dc645545f98279214a1ac4a298015003a30f41bc805f001633f4529405f805e1964373863b04f200541bc8205214a2fcca2991551a7a504a017c2050c7600bc6088315132e198416b92d8805f00bc67f82a5055a084a017c05f01aa00bc06f821f040a18ec5d486e7092604540f1827b00460fe421b883b0399078e171831503c609741cc8999021e33f427041e38c1a10e422a405f80be087c10286e704aa266431d8ba90cc216cc4e0899d114a0a8c25d84211499017e10f82050dc61b9c4cc87110c762ea436f81f5144a2e5c63a9299035e077c0f183cb08860ad42d98981085e48bc02f82b90a76264a10fc2050dce1b8c36f863b03ea1a048c48b4519fe041c8b78a2510fa12549458443043e0964127861a843f1a0467f8205168a46248b786e70c76041c24a928b08861b7c3718b8f00364ddc33085b3005e10e2102c2050a1618ec10f86e30dce081414981f504961b7c282868119fe184c1e5812d04b21a84878877d170a15ac083840f0929081610f824b0c762ea410284bb05560a8c1094205843e1b9c12c824b0c762ea40fa8277019209eca5691eb002a008c00e820504d2094c37386e30a0e21f43408cc319fd094e129831a840b1b9c37186df0f66228410291cf086a458a13bc21f27a21b8c373825904961b7c0fa82770f661a8445090f1048615ac05d8435189509de31d86e7062e0c549cc82fd04be192413483c908721f9449d8276881f02ec94542938cb2142a10fc24b043e0a4c37380df0636035401787e50872103c12b84d7926a0b2c4d4440f849a1b8c36f863b03ea19643d9825707960d1c3bc42938dce037c10f94ad01920354017831b08720d0c4fe8f18843f0a4c18a80d50dce00bc3f2843904961b8c36f863b03ea24ec32c821f0f650a4e06a86e7005e037c32484390fca0c5417e825f0b4609de51e84d70525092e26e8c11062a4db431d827904960b8c13b86e30dce008c16c86b1214a45540fa866110fa16cc93f840e89bb304418a936d0c7609e412582e304ee008c16c86e70d6242948aa86df142a0fe4207427798220c549b686e30c7607d44b786590d2e25d4109424b8c762fcc5d484bb005d05762638bcc81ab00bc373863b03ea16cc06a827b04ee52b400a80230cc2458c102843481ab16cc31d81f501aa221c2d9948281ab035400a82e30b661b7c0fa815d19fe458c0cf85f107c623b20aec63b062a16cc0fa884481ab18ec2d986e303ea24f431d83150b6607d442286e70c7609e42d986e30dbe07d43d9887d23c100be37186df01be18ec1258315186609e4013957704ba057401785b301aa4d92017c0df049630cc18a863b04f2009cabb82e304ba540c05b86e7085e021c48e83d30c7609e45d486e70dc6084c1e68c0f193e045454740278c76037c1258c3304f2209405b831505c602545d486e70dc61b7c17e81f50c92187466491c519fe180430788870c1a16cc89d842f010e4e7c0178115150a12cc01383cd193e0f4a013c29707fa097c5c788271486136c4ce84dd05261ea43d387730ed61efc62980271305137647189f913ca2784a1388b5279a014c79944cfaa5a238a125c63b01be30cc13d42058dc61b7c3d988a125b5037e31d81f50042081418c86e30dce0c5ca56827b04ee008c00e812501be092c5d6821d19fe0ab48e2942b099d092e102831701be18ec13d80230dce52b4371802103ea092c267c87d07f5092e1028319062e032431d86e7110206c4a56827b0046037c1fc922304ee33fc156824b04ba1b8c8d743f98c7607d45e18a8f0b660f2a06fc2050c760c5c13d8277024a007401186e70dc61b7c18c80df054a133c2b1821d175a0fe463795850b6610dc49f43f98c7607d4443860d0b6610e4625421d848a1374ab940df8c76081418b827704f6049400e80230dc60c6410e8bad07f233fc15a82432ae646bc06f43f9840a0c5c31d827b004609dc092821d175a0fd468786e703ea49b42d9842e87eb08f4112421d840a18ec37380212596081418b86e70632008431d827704f6049400a916f0cc2458c41d893b0d5d0816010863b040a16cc10e80c922de09ec13b81250ab20fd41fc855b1a761abe45288990d024f2462543f98b0a263c011812507f206742178d0e87f30fe42ad92c70a360ad444e95768bcf136c86d43f5843a03242f386dd19961bfc1fa870b040a15642c2889d0d5d179e102821d0ab203242c285e70a3650cc0ce8ccb0d5f03d42be45e7843a18ec13b82a50ab61b840f385e7122d156631d827703c21cd4167834e89bb183406f421d840a161431d86c309ba08740f0824d059e264210ec4dd259a008416b86af0ab2087419e8085108e102c8c48c090a161cb61c48c4a8d5f1374010820505ae0a942d986af0e5a20ca357c6c328661abc2ad85e6906723d42388a468e5b) (ReplayFast.packedGroup 6 0x1a7c66482d3273e1ac45b344ab84a217bc12c851d130247140438257067e084404b865f0dc600bc495939f18e60c6c0578b4c867f095c9ba8997133a0dda0edc2591fc6147404387fd05fa12ac49a871d0e761ccc39b89811616247c5848abd03b60cfc23487c115d6201c22f8af707c22c1429b8997210d24d612c851d010e1ff47f184ab130246bc922492b810e42ea242c085090a06a46554921929a17d248dc39b0a020e7a184ccad06120d7a47ec255158d1e3629f94b10f19183e307860d1a4507061aa81c091c7238c1d0825504ae0bca471c46f11c60b1c23688fa91c713f423688e311f7291c12c88f491c7350447e825914f1238652d85050d25236608e866d04c2351447048cb97f630fa45cd1c526e922d62258c9301f6514244cc07b248602140ba81810a3200b467a823d0921102e2058ccb2266113243fc3e32271219699090e48f3f0f1c5b641c18062167c0e0477b8ef61e7c11b4815919611c455747d786862d9a39ed5852ab51c7e9ea846d27e51906285899706ed165e8c890a08b17043c2fa455f821e157a2c4ca9d08ce2a822afcd3b0be914f615c888729690a36146856887b70f6c3eb43779b8a429c8548621281e3e5c3878e6f06ee1c7c84d437794c6162428e853d06ed1456018859f078a274a1ebc5bf0a2a4aac1eb453da14e37141e883d304263e5c127805d26f642a43878e6f01da03ac2e4909b10c6408404283dd044a258c15844d990ca360a240c03b27811146087804886b325a423888c8868b03ec993427d874209f424088d884fb0e844b84189814621e45d6417d8d460d12095c5a118c9020e01f9163007e04ac04181810fa6251407b80eb0719020e095808318aa161c05c803f02fa062424a8023003a4cec05a4189810631542c291d1255202e4095817d1996506c2c3803f073a332ca59909f0f6208b40768c03127e471496e84d9163a53420bec12b010631542c291d1255200fc43f81bf2836312a095c083073a02dc2cb8c4a8173020c2af8083231a16148e8858b0b06463c01f9163073a063c0c481930aba4b54967812b089606fc49f80a310ea141c97386c317921ec2041c03f073a020c8b1918d231e16142c580b9031e06240be819306b203ac051853d0976309c43a850704fa028c1fb845104e62da213ed2a704fa1ec21acc083007e0d640df812a8a530d3439e43598a3a020c05c918f184e4aa4a0d85291c4902e605b803f01063384041803f231a339c07680eb0b16463c40a80b9168200b40438358817300fc8b1888c8107020c1ce8c550b0e02e428e92f9253614a696e893e8173055407580ed0146205459e8ebf0a51020e01f93ed016e02e49998b6101d603b4041852d26a2190440a4897a89e14a243fcb9b030e2f42240c60d25ba1202293c2910ad10e761e487ad0a4e0e747aa83c90019149e1e484c110fd0f7e048852707bd22360148212873b0f24954837306ea00343d6858300220e74260888d112e38fc6c68fcd083a039c3108af104b2246a44bc8971132355c456d31d25762bb244cc70f1c45225e75580091bfd22361e4800d06ea00441b98583073a13043d68f53078a35ca443c28f156d21f6109824f24ce132c3a1440197760b5a1c1c38308010d8e1b184f91281147601f851c8f571eac8d947e187420d9a2fac5f5110e3c3a2fac3611e363c747878415076e3b1c5b887d10f1221f21edc5df0fc2469c1ed85370be91bf61db86fc9113442c15748879e3a35a478d86211d8e1c3c70c83691e22084c2e4871f1e2522061718c4690fb3b1c9c38f0e84f70934a1e412583c2329207ac2e301ea0214957859307ea09ec5d48bc9002a049425d8ffc90f71f7421e8d150fad218e2f28403164d211e0878568908b194c2b4483b99fe3622419c10f0f61184e34c8cff0cae196430947cd807200d401d8d4a8f5335845488d688ed72cdc6684751807a1244a7145c9885200fc043805d0b9a07c45b080b502ee230c0768ccd049e337a004c0e70b56059c4218787001245c2158d19d073e172415846af85962b520e2c45f03890aee15d89588b47064c0c88aa88ab30ae42ac80210b464714a6945a38ab20ae40108cbf0b463352330c11f1a09168e15c94b70ab200844ee897b086e1cc4a2585a305fa11c4233886e886f1564398802105722774127866127621aac5b48cbf0b4652dc3578957086d1abe4bd846713422b1c22e82c1154919862ac802105721aac01094408b47156c2ac80210e620ae43e64559857252dc69d453d82fa02a40518879097514ee36e86e103cd14ae350802889c3124c65690a4822b14ac08a8c970d89137693c80410c7645842ad8eb8858b02bc05382c4886f1ecc5b7840fa87a084a1fcc3cf0b66320a02ac0550cfd0b16406802c856b0ad41de83bb1c190ad688183c71bd90ab612c809707c90a9648282c511e10a4e0198d6c84f318341f09471098252c213bc0e71ce109a61d6875084a7340c125d3371471087e46189fe840b1b14295848912a1016602a8058839b34a43fb41038616012206ad3f11371017e12a82b9005e18ec02f80d505ae0a8c081809501da03ac25d89a317921c5c09f815f2276002c0248b3325d20f4c0e684db0016096453d830b148e29144ad87250a7a49949ed41cd86162902081c0d5049e040c2f782d70546017c15c92e10d16))) (q (q (ReplayFast.packedGroup 6 0x299c4064127871a0b541c68181007a25140ba8021192e03ac093935b0222526410e838f01ba479c1fc891c871f060401e894501d6087412e4175805200f40c68181128a08749d2818f02ea1c641c780dd19ea56121c6c38d07f700f49ad438d807a4e94093818d031e0e3419e82d70bce0fec03d92c7042252aa1c6c255024e00f49d2821d067a0e344da818d031e0fec39a8f8d0a362e941e982f287f7197c7c6438d831a060401e894500f6063c59c84d3258e197c075824d12e60e244cb8f8c843b095c0c0803d128a04442a491c528ba08442004127830200f4093821d04b2141c351945f253e55c40538972843b049c283821d01d6087401e853c843b049c10e95710d421c6401e818d031e164c5dc85850d424e9403d850515b621fc1c7421d824e55c43508719007a4e940c6807b031e08741c6851d07920dac5e388b5071f18bc6cb438d8d4216d401e818d00f60604690825d128a0374476421d8a0a049e10e81270fa5087601e935b02ea12ec01e81810fe2063403d821d0a3e142c9d295a5049a25cc1e6851d28d908760ba84bb071a06043f8818d00f6063c263821d069a128c28583c915b60e241c78bab07f62aac8e98c310b69128e16a821d807a05d425d93a5031a060400388990fe20724ad2821d0a02128c440945d04b92206a8182511239128e1208b2a893b128c24e480d9ab637a470545b1804616c23ead0c11fe218ac6e742db9db23b0c0248ec51d9e0b6c5e547af8706232c893474988e22c62289c4230a2517562ea8e7e8e3b0edc20a93cc8d7f17bc7514695999e0dda33ccc051d35092e17e824a8cc3043c02488f50c2b0c2c005460f910e40fa2e1c5c325c102e621680b883f70c440fd45c985a62772271c4e30cc10ab630682ac866b108c19a45998b5646ca047cbab011d0fa600983e8891b19e424642ef862e0bba1fac08907e910de12c8436852700ec149458f804620322a7c5b30d29152e0d6889e803f007400f454984b2183a29fcccf1a690f9e0bd8aca87b351141f343ad875a0f6229ac187188904368b6810c82b700940ad44d780224542262ccb711090dfe1d6837e8987221cabf4469806a2732203c4c316510a0e440909e840b0a0c762412f943e3e72034c46904b2135c4b8856f0a6214d40aa81df0a7e01a4a33812f040a22cc45888a90a9e229a102c1df000e14c463c874901a609642038505175e4f9c10280f7130223845754205a83e4bc2097c58f0b0e16641028b9680d314c42b784d708d214d429f815503be31e44b887490e16185459e929b00d204bc244850527ce2b642a4412f83be25c406987490a6213145d787af025a25c409792f08a7f05544b8874903be034c4c781010a7e34bca3387030c2a146c2a584c5175e04b409790ee8a97161c2cc9475149d14fe26691d900d114d623482590a6a152c23189ee8a6b11a412c800b27de151c9f0446992e214fc306889d0a6a11bc234854995ea151457545358a6a152423189288a6b24dc2a2892c89af14d412c84d708c611b4501453589ae118c23789310a6624b226bc4d715de14cc57544d788d2119c29a892304b22c4a22ac34304573e24443871d1c91069611f822b0d7e079a0b5c80510061da43b78137034a05aa1b9d569080d0bbe3b3825901be2a4a028c0511129041608487d505de0ddc12b810502120f446f98c8c85df095c17782fd14be312c4af8a3d235e4cc43998a6885df042428391c5020a0bbc020938c85df042484f865f0e6646bc62541158ac60bba082c39d04b2041412b81092ad60452082c1090a7e24fc1e88389020a0ddc08484d6822b1f541bb410982120dcc041839d0a0211545ba85c911fa519c59292f10e221c0c5b485b322c608340098017177e22842b3811491fb09644d085f5058e23f22e4c08327a2010493c927d274a0c9429e858310ee0344107888c88ab245ca2f845486e74feca2e837313520dcc08483d127f6517490a821300ba1724487873918ee09ea487c2c7121d172635592790be90dce08483d10d560dcc9fd92150426093c3a1937b042e46e42e493d1191621da1bac24d041d0dce61d91a504190426495946f16d21eb41ce837306ea161c00a893d02121cdc49a89708213512c9188108927b136c575909f05fa2b5c398873915ea49c455c4935a8ce14fa495d46f0d5509ee13d8212921b02149b247138b661c4a0e2c1c5121921ce62b8784853f0a2c14f44b98972534a24ecde7093a37ba42acc81058e0b244e3483797de20dc42a471d850638ca38ad4f906ed1ba602e891a8d63034c22480970fb212dc33144a7894e567a349cb25012e324a2ffc7cd1732361c0188e388b87043c0108bfc8afb160c2c786732b2114f608781df128912ae3748322867f16cc31d82dc858710fc56242738026006c19e887283b714f466b412f8326061c0bd81db167631e40c9818702f606340ed833f28b6001c5cb839b0e2a2eb422184cd07be04bc4c082c2825f04bc2be8273080e008434f8b0e825f04bc4c08a5b09561a4c5ca8aea867f064c0c681db0bfe0ea4161833f025e296c25583770ade42ba255cc8919de4f62097c12f0b850cfe0c9833f295204bca1c433f830e0c7429f897104e603aca33870b11450b0e16182d7172a13ec1bb41db83b609647f1851d1302471496e808704ae0cfc12885ef0956) (ReplayFast.packedGroup 6 0x349c5bf44e185023c2222cd379196a205c22c8d32851b01f45bc405991320164109422d845a427c192833d008214647c3422d851a095412b86ab021e07842a18f872156179c521864509263e3c2708859099a2d0c11645438a8642947c34543902a2a62146d493051a1c52089c23f022514f62b482911ac114de02085d9167114ce2c986370c762f8205ac03f016914a645084b68a3f01ec96486370c7618d432f94ab240a0b5a287d2eb0a0d14164a088d3059617d2271cc630a0e180c53944bd806e2fb225cc8a119fd12b6282837689470b54931448f88820122245cf771b1e3f4454f8fd488ab012c37b44538d0e1e7a0a1c3b9028511060938b9088631a8c294440b94ba1ffa202c34b03c90fe688393e287d3272c3618d02874f0c4402443a58e6252fa10fd2e512e105ce16381730ade314a048c21f07a10226044809108a50dce39d91ae86b70b2c1bb43298e72128a183c307074a36da183c3a7077e417a180c42908950b4622a91428587194c3598307177909a6093924282df1ca4164816e83fb14dc9de41fb9ab63644705950b1b45069e338864682db069c4948255158a0b3427f816c834f13fc0d38ac5059a05b6342816d0585069e12b874882db2c2c4fd81a712522c6c4cf8ac5286a13fc3df87c10fea201c0b68b4b1629069e58d8b0b133e069c40587c3286a095456241a784b2075c39384f10ae601a422d8533015a155c58a416d8e4e075c2b9853100d222c4238845f16322c0493d83e101b6035c97c906b0aae0df40578ced005a122c5884159809630340fe4147880a09a20a1c41715450506237846d11b504f656690d0820307240808158823f16ac9fe411986da123492440cb936a0dda062cd5f1aa5014e0628a6500a629e42a8816106e60954062891680a725a40298a810016046454480cb148e04f4545855900421beca5b8a8305a2289c53c84e9023e21c48e4835a827b002c08c8a890196291c0f0873912d229e4329843105720d3c3f682fd146a1acc5de40cb81960b1c4b441358d661b62065c0c514ca032c271411980a62a043358969023e075c393919514f1031653c80c50e4e25a40eb805325da2a02062c053150225a4274811f1512046439c80c5001604d4545813d146a0c540a085310aaa29e45418147097a493440288010fea1fe41f441418d86002c0298a810dda195c53c810f1a02123c2878a82827b2a24062800b028a0ca408c8053150225a40eb811f060a09541268903143a29e405f85470eee05b209aca89018a002c08c8053150225a4274919f0a9a200c3b78c7b146a014c540896909d2467c401876f10021e6440287690a9a1ce40eb811f111e222c0fd831106024c3409a813d1506050415e81a7028600c43668a270f66095412686011a12240c50e82370c920fe42f086da818b046439c8053150225a408f80c51516110451a840b0fd9110608c8969018a2a2c22086b308620af45138a8714f219245de440b8572102a062c44102321ce40298a810ab2156c01094b7193a03141688a83146a1ed4513444182320bf4647443180a62a044b4811f0817477453c4119948e25a408c82c709c5046621882fd0816154c54181190e62008492e4431948e014c540896909d2491c205872f023e10c408cc119151510c62ac91768817002c1b9854714f10dce5238053150225a427484d3248d08c63e4944e80a7014c4b441198a8a29e2029c4b915120b2c1188053122e23b41c48a790232102c1b983cc881715142998a8b25622a0a1b9c23100a6245c1b5836d06c223b41c4811909c6291c0f083731516156ca5b83190816049caa6437389722a240eb823100a623b41c48a79107e20143f78b5f1a2e19342568a2684631524029c05304aa291a065c54314f1014e25c8a8916be50d43df87690a3e0e8429e8a270d020b3427185310f761e643e087b9023212cc118824f143a0dcc5378c4b1982181c06580ad264607e4029844117760f5402084308a7b0b3408e87408a3f147c08c44b9823212e429e851f8a3e295a2a9c53314f1152652b846f120514f625c82f28a3f2cdc956814a897329e425c87310e722a2c523830d266112e653c85010cea046451986a505720084545854516fe138c4028a470ed231dc34d8a26823329e4005811915162dfc27988050ed21fbc9e588e30d36154c5448a57144e11d428091888233002c53c8b9d148e04643408675155e147a08cc119057a289c15c8cad041646740058a79173a291c1658a890e6a08c48d28a87146612e401788a114ae11443be951b05160eaa08cc00b14f22e74523858b05aa162c0058a79173a291c27981cb151204643289221059e289a28fc1cb0d0219d45138a8902322d7c08e922111b216443248b2d1469138e21f8a7909e625a2269c615148d08166238569051e0812251c8ab0d590fe641692f5046d0fa630886f909c50f9601087310ab6492c352438f87920daca6c859a871b00fc4868cf105f50ac60428562843f020c1e6421d973e064c52741f1812e087a066c1f107a60f441b5836d00ba173406680a50852538c12780eb01da0404107874304e25392066c3d10b9a01741e9836d06d607c49e8824f041e0874158887d24ce1d0c184923b12322224066822307d108765ba93d100ba07c406987c90b2609c41578023252209bc5ef83e482eb)) (q (ReplayFast.packedGroup 6 0x38dc2f085ff1f4234a451441cd894e0cdc97480010c3a07321cdc4a7066e18742f7839b25d20004239854d039b169426584f1263a468c0e644cb800216942538337094218741088d51099639320e6c2590c3a0732239c4a7066e4ba4250899d04b218747348f93210241dc6948bda873711cc1cd454d800218740068c13042217fc7d093cd1ed913c600084a7066e128430e82111bba3fe4265d55118c911ce0a992dd05ee129c19b82ef21da17bc250899d04b211cc2788df1176a322c2194473894e0cdc17790ed0bde12844b894691bea551c2c2860328ca2fdc239439b84b217bc1138225186a16342c2801300360e6c3c68379086507f6253825911ee1c8c2508337133a203c3e0880725ba257452c88f7132e334497b81fd15362e0452a416d963605b44cf44a78942129c12b8ac515860964488899d21da252455e44a784ae096439986da8943096439b8491a35e20aa239c4fb0d6504ae898901302563842230c5ef11790c5e3b3831701be1bc221ecdcb0c4237221edc6210bae167c47443b184b203bc1639596857b25dc46a82bd152d0eb60ef80ad255a2dd423c437f89224c9a0e0c1eb03810bc6310871c83ef4dcc50a41738ed21dcc0b9405d80ba173448d418f8ce2340a0c4c0a9031102ce03489fb0de202cc21c8ae5009102ce5c88048801b3ebc0598fa91b0a0f0c0fb8fa7031e0004178800d0c4207dc0c780b31b0a10b42138e3723163e9428a84731eda2ac47d141f7831e02cc7d48d8503ee012402087ad28ca03f457285872462000426583c706fe269c5e2437f9f620dfc7d541f780923e8c00081f71f5602cc7d48d850762063c5728fb106ff1bc425341f781663ea46c283b106a23e940fb842d1c6e462c153c62108e507de0c787ad0091063e0c780010b3e0e840598fa91b0a462c31081f71f2604cc915938283ef00040c78e371b0a14540fb418f800202cc7d4862105e2319c2168049031e1644a9882a716bd0bc60598fa90ade3eaa0fbc2111ed902ce02480b31c6e020c2168fab1f5e10a41fe803f1b0a00041e282f10cba0f2462d8fa71f6207dc250959e85e318842cf8fa51f4632441ed87dc81673ebc02480011b0a14547b68621078a02548c582f10166109c7d284731f460f241a2854c816701040008d85078a3eac1bf80b31f46316c1e486f113f502ce04a80011b0a18842cf918b01650dfe04a82f1086a00046c285151eda18842cf83fd006205845bb87ab1efd0bc61ce80951b0a462c0008fa300623ebc2cf8c70816700c465a4001a1c61ddc00082130eb20bc41bf80b3024e01221bfcfad0b5600046ed803321061e148d38ff70eb2433453b91b5138a0eb4863837f0792276405c886486ff29dc7d685ab0002376c01990830f0a469c86691b50f0245f47fb82f11bfa178c230804926fe1bec814400180020e8469b944d087637f4a6f90d305e21d6413e8fad0b56376c01990830f0245f43bb80b9085243749e190cc80031d646ed877b007e1dbc1788001010a0844601823b2302154c216825d024a0892000cfad0b56376c01990830f0a469c3c387570f021dec3ac902922fa376c108907f0efa433453b807f26fe46d41bf8461087a431c00083c90266435a3bec2f10a391dee7d680091d051dbe871876f0eb3430488387588edf438c6ed82510ede177c2f090cd0bde40a23b7c2f121c61b4c5838fac8da71f8c28e8a7685e33eb43bd8e8321c603b40758049092216ac3b78ddb00661dec741803f01c201ec8418785234e0bc44218045139e00b2178c76f007e0e841788c7d256a10a486e90e5219a1b4c4e2477b812a1dde3a480488edf376c86083b921c61d6620a93e31f5910f621d843d289a431a3a4cfad21c616ac741841d0e9240a45058dda8e93438c741841d1f5a4c743c387cf0b561d6410987491bb600241d08dfd01420d148728289209d1d667d690e30b563a0c01b931d179e2ddc8664749a18231746ed4553a1c63eb410987c516ee29dc2c285db0b56376c019908311061e1c36887cf18ba430475690dd0da6154c8724741807a2262397c43f14950c7e113856d063d1c9e8d789708e3309643fe94f32a0d1c569c38785234e4f8c2cc8ad28a5b025c296929b10491bee9218127042501660c080588df317bc56946ed945215162bc8be484d716cc02086a104d64e3428344f1924e24a448f830d03ba13c42a28b8c865b0cb43bd46dba35e20e236cc33d12e505060a088ce8d131e8493345af8a0e032a1fac33d07e9168e02486890be9148e34c869f0b6614ec3ec8bfd192e166a08fc5af023d0bc60418dfc826f2c7c2938049163e2a44772940506860bf42918b310a62210444693f705260bc43c9861d078a48b4632926f03a6047414b80e705ae04dc55485a30ee21cdca2e8769104a46bc3df91cf067227922e0cd6d0eb235d201cc0390b811ace03492468d4b3e541de84d88d47004407c454389e6150a34dc2d32ac519c617e83e919a919ae68181531471193601482d700be55d2323c9e70ac518f624a8bd68c5f270c5ac46118d3e1faa303c59f22ea17da2f3c2551fd916462168c1e87eb29cc283408d868603ec9d782e303060fd40468274836b01040da4557a8ba0cfc8fd45538c062ecc57e455196d2512c31e454da89a113c4e845498b7e0f1c4bf42c9859226ca2a1c5450ca6) (q (ReplayFast.packedGroup 6 0x12e44ee40d383c60b0412a83570cee04248d883b32ac20f4c10983cd0dd2034c19184b90b91034e069818925e10ece12a895f03c60bf41d984f309dd0d5e070825512750b0612a895f03c60bf407089850212527c12c8ac90d660b0427e858883c70d5c07081e304aa20dc95683b086af078c12a807b01c20d5c8fb92ad06f234ec1c9d3070cee1a6c43b90f1068a0f3437480cc86af078c0ef825500f6038449d83570cee034c97888c7105e507a0f1c39308f209a407082551a76095403d86770b92231c32c810f2ac22dac25b8529239e17a41ab836d13e6078a1c9c47904d2095403d80e106f210f406986770e621a9ca528659072614a223cc25501c211b4134825500f603844b78837074a195c32c83b108e7034c118446d84b2159221ec25910aa11b44ce426984d211421bcc259298d09a612a8d0283530e440bb40e181c211e40708473007e06a44528378835306a423940e188e6038421e81a983520422070c3a104b2038402982690b1604bc73a90b302c2281a0d4c1a90be911e612c876b25e2162a21ec4730d2a10f407580ed010602b461485f4887b0e8412c80e100a609a4667812f087a42cc1bb8cb307924262239c259165e014c09793e3143110963c794f500590fe612c89ac87ef0c4c8a287ec876709643598ac886af09644d082c7158d0cd63558b690792519a183d3df095909a612c8053143e188473980091b9108366818048802f0cd42b3946f060e140410686a10d3a0cd48e0855d06ae458c00b8013010616cc1ce92790cc64e8c64b87d92a66504413492f10736254c20e87e30be62acc70f83691c250e6e78e84e11db10c1e19a85b30cb618dc6c485110c06318c8b1801700260044041839d24f2465c1fb932b060e2f8cabd9564860f1e6c183433b9ec60cec6bb4335866a0d5e19b865e86773d84713870f1da90cde3508108866b458c00b8013010616cc1ce946f24f20a843ef8385156a0c1c280820d16ba0554a3a8896860f16cc63186030a1d0a867b1841d1c4d09a639b90ba83b3015c1e8416f87764f8a02cc07300a500166c280591aa200dc00282a11bba00042d2816f179e09442f78dd280b3001402c830704d2012202cc307000200140ec8ddd0c42084c51d8b771ba6177c20187f71aa200fc48682e900b20122183c259054300046ee862100a507666ee8dcf082a0fe2002c0011b3e00146e791070076377431085e1082a28a2002cddd1b3e178400281d90002169431085f910521e240b78cf7007e37440248c5b026907660ec8dde800b367c2f080010b4a07a41fe8419083a100c6ec8d511ba60d4463380831baa377c6eb8dfd06ae18a4343828f1b7a00145bd8d98800b377c00282a1051236aa002c0011bba367c310800507fa10642018dd91ba6021c02492a305df096402940058bc218842d285f919ee00143f38dd0847300ec10fc4150c5907661448049068a36aa0b7c5a51742059c6a841358882319c11c8c670b6644cc09a90c90ade432a09ac0010b66319c899800d043e1b44177816f0c4204d44318afd03b2409c3c1881927050bbe6de907710c62bf480d421f98ce087c11cd0df0ade436210fc00118ce05bc93c813507fa0764310878518d61e0a0ecc00118ce05bc5d0800c82df375c2b78dd8825342dc1449044804f04a4013873304b202dc412842d02de46bc96e8b8f104e01ca0b7c02704b204a405b842d104a1ccc8d7889d239e05bc0948259004e02dc21683d282df04a40b782570abd05be0948259004e02dc283842d1a161ccc94f8825235e19fc20281c9027e04a412c80270e6646bc298809504ae002c538816f2a2504a6013873304b2156c0c98251025207648d789db043e020c980421f804e064c0ec92d507a50766013855b043d04a66649530804f009c28d889c804f32bc36f8733004e096405b812903b209644df8251144a1c9c8d783d30a6a13241cf41d98e6602443934129804e0c84657402782520764013889c84370c1c82c9055076636b2013c733235e096403e851b004e182c385807304b2095c10d88250636252c1c68826843702bc0c3817b256a11e441341d98e66094412c91c525ba227465782570dde53bc01381d9014e02bc0c3817b0fb5076645e831b036e0e34159955e82530764399825902464b7444e8caf04ae0844377802705ae347c094881083fb096441541d999924b74a1c416d885e540421c407384a21284039812303fa05b2091c2590e661242039c07304b212842538337133a0bf409187c1100e0c8c39991af09420964267931f135e4912039c4a705de01ca09ac5a50b3e3eba091c33b067207644934073800201cc04a84a1094e0cdc4ce825911ee296450b81d90e5246fc05f87bb250a1e642478213024604d20e6c5a5174218ac3c18239103216e42e9413584b218747c9908120361784431846920ee147483940738942129c19b899d0c3a0e6c52c81cd05de00047348f932102406c01b85ad00e617843c087f70bee45cc212864f026a086a177c33721da0bbc97441cd894e0cdc0e6833521da0bbe17f82ef14590cd60e68161094e09641cd88f703b2128419b899d14b246fc3dd8799142e02fc30e8001066a169426581670f0620642e984830b7208e219ac61d1efe3ebc0068e37066a3e820e6c39b094e0cdc12c861d25d207347bf8faf001a) (ReplayFast.packedGroup 6 0x7960128c4e83c700a444941df804a4c920eac02525f506ee01484b6833f00a40cf41a9804a46020d1c02910f105de0148874816f009405b4173804a09720b5c02503c905a6012884e805b00a40164157804a241a09fc025119103b601288f481d7009448240d5804a23c2068c02511e5033e014859a819b009448540b3804a23ba056c025123d02ae01289288153009447b40a3804a242204bc025120101ee01288fe80ef00944994069804a244a02fc02511f100a604b80258052009405482ee805300941fe805f02d200a401283fd015500a601481e300ee00941fe816900bd00a612a807b019a01a4014802507fa017c190809102ee06a42834077804a0ff40668029064201dc283817680d300941fe805f019a2dd45f8802900ee141c0dd4025819a028c012852b01460094066805f015a4ab49f480d102ee01a401480cd04b21a7c2d987ea815b028c012805f03be02ac877402580be077c285802521de4aa40bb4025932e142c01280cd00be37cc1d680691b1200a2051c0a3019a00a405986a1015a16cc1e940b380be0954066802927d2033c95680770386212a056c0cd0052017c9f480d1255a096401086108147017c0668259014602b4014824f00421a8434f81730fd502b6051805f03be47cc055c0cd00520c84350817681470954051805f03be03348f98029064202969ce80908147033412c8ac712be297c57092e307f200a403bc0cd0c9a197a02fc05f019a00a405980950572096419080ad02ee1a8428381d501420e2406a89a115c20cbc0e589af0a8e05aa02fc0cd005202cc12c83fd015607d4106825506460c6c368805f0dce03b4075824f04220e0405181b7014a551467f936d05ae05dc34286570cb24ad43cb81a30742514c09f88a11d4a176c03b8f5b07b63d7209fc0cd00520834059825506461b9c02f831b049e0e040518211014a551416b936d036e03b432b80eb19fe068ca29825910da21ac0bb836127321924395813f11362174258413f819a00a410680b304aa0c8c373805f0636093c1c080a304220294aa282d726da06dc076865701d633fc0d1945304b221b4395886b027e0bf404a82b917ea313443484f310ad029606680290166083412a832300be0c6c373824f07024e6432480950572199c34c82d70d02029443083af23962242052c0cd0166083412a80290d320b5c34080a301d60c6c05581570f4a029433d850702e716cc0bb40a5819a02cc106825500521a6416b868104220c8c02f80a3036e4d343888667049e152c36f939905fa192404a82b904b217c45b083e303aa0e5c05281f32386472c3df87c1138e05cc50941f3819a0954014869905ae1a0415c8259131a14942738ade814b03340598711041a093c051854b0052095419186df0be22d840ea83e30d320b5c34082b904b21174052898d0a4a139c56840a5819a0954014869905ae1a0433393990c920ae48e58b49141219544d940a3849e0334014820d0166095419186e300be029405588bd097619940f982b1014621d42c6859317661a0a106c255042e02cc07580ed019a00a4108820d015a1a8403d80a50156141c05084c709ae4ce49b6420d819a00a4350820c842f02cc066802902ee10b410b869f08a2340c1f486ee842f033410880cd005205dc106c0b3085a0294055851e8147028c06641f5972202ca0f1c343019902ce06681e3068602cc19141e3816609a20bbc3d302ed075626d83b507a600920bbc981004902ce5ba80cd00520954108805f016605dc91b89cb05ae347c12c8053199e141c6124177816609549cc80cd0052017c3248211049e2dd49e882b904b20bf4373846105ae10d415b86670e22085c56389a115c213fc5f540b3819a00a402f8255049e2dd439886590d32195c05986e719fe118445e85630bd210d40f980131d4a458c05640b3819a00a402f825516ea48dc4e58450815b209c1e6802584b2009402940a988ca0092051c0850ac60aa425d4025819a095415c8259004a26c455d81d527ca1f04403845d12e20964051845b00d2095455d89b101522bec5a58af6815327c406682b90aaa2bdc087864b2a51028e12c89b116fe4fd2034c0cd015a156c960932315ca00a2012c46700d24bc412a92e908a24bc4066825506464ba45ba80250052093c02f86e708c210d410b8ab90d66228427d402584aa165401281f500f6235c3324069819a095415c8259012a01a403d82df115e217c17e91c3255a1efc3e0817310cd01a606682550572119c05980ad0152028c034910109b613ec0bb84e481671cac12a825903c62b244f2820d0a7202cc55f420d841a033412a898313ca4e6404a82b902d615ca106c2552259078e06682b900164a54a948a508167095412c8531251a1c7c18d80b282ef05dc33a839506bd0626191820c82130ff462540cd819a0964070c46700a5033612a810901c2096442a845d019a034c164898c81a70b1c35740cd83c6034c956831b01c204244b7843d2762084c066818906d651e20c4d3072ad2093c239859320a60aba084c0d303c6038412a810908da4ec4127955f06d60624956847322420cd20c4c0e104aa0ec2084c0d323620624070843703be042433b88c704aa078c1bc831d0726163c212418981a646c4983887704aa078c191802f0b910426069825503c64ab48d886770646))))) (q (q (q (ReplayFast.packedGroup 6 0xc220bfc17f08690cee626846f11f50cde38091ae85c30cbc1cb42b78426093468842ad841e1a8c3de42a7910e1a94307422595223b4a051c471014506960d2822484ef037c3b340ad88e202b20adc63716a502d605a83d304ae214c01584db0257159c2b784a70a5625b4404800a816b00ac1d0821307a60f3468584db1646084c12b92dd04a202d40dc855300aa022c297812a816b4fe4128821325ba02d2095c3ff086628042ae84e504ee371a05ac161016a455c5c18c4b1962039c04e843917ce3b1a05ac465167a14ac1c1843e805702d4156802b06e6517c4da8d3b06ed02d6156802b28be26d415683d30c1a227415380b5140a322c9ee40b58c1a007c153889d238a0ab41b983d304220e84a2f82d7016a0a5c12883d1071600ac312861d063a0b6415b826d05464ecc137815b0cbe124c4658d711d6a40c490c812a82b70c8c016845d02fe0fbc0ad80cf07da16cc3d742b78c1a1ad415b85ef257d02d6940803f016a1474270802d099210b48bf826d190e332a156c2e1055a4714a2f860d079252c41a8946a85c3517ca3c42ada8be0ab4a3c82a7079246f4a58851d07090ab696e860d113a517c15693450a0e09e43ef42ad8c1a517c156928109c251e2156c33b054f46bca2f82e10e761c04306801f066e0104156802301ee03ec1b8896f054d0dc684b8cda866f0f4c17091af0e02517c306946b01fa128402093a085c30cf48d7873b0e02517c306846d054e010468c82a700820f4a153c60d003e46bc39d870128be1464016935b01ee4f24a3589b506ee0b5c10884c8818b05fc0e4919b0ac101de03b80c5083a37b203bc417018901a693c808300d238a493c8083073a01a47159137002e09f403b8d5506e2352a03bcc370da201dc71d86211762116440d91a70bf501de31086d117424aec3034069a4f201a46bd807700d20e7493c80e707ce32cc7a2407780d249e47b3406984fa49e403484071dad01a620e82a7002e1b4431082e101ce1c3c03b800d04ae01a4185850c85c3107419b82a70b6649e40028d61050a4c5c6b342a784fa49e415383e905c222b4203c0091af10b861f482a7002e00bc93c8083226e09f41ce840705c23d9a203d2791af50b860738f4505fa337424b82e10736115c259834309750fa693c80831c56020c153839d24f244dc70f83711c510a9e04192791c260f9c93c82a701ce3582153c41d002e1b8c8b1801304fa0e7493c82a7217601dc3108ed6854f3b5c76782a71d990f9e93c8ed8853f3ce476a829f0be90f7e28d84fa852712041498eca87bb27a402442b1a6da26049f98450841b0a1477e40a58102084405b8193014a0c5c1a1820d13d505f601092e0814b0294040817d0102151c1a180b70326061c4f58619096e0374227840707bd029605283d301020d0c01f82ef096e27aa052c14b0103009c1f4834325ba4714040873728ba1c9c8d782b10c162d9c04891cf1236155a040d2dd016e064c0c380270686049c05283dd010600fc05a851d05de0204a3483e711460c721f3c03f0a3a14b412c8c55095a161c31e43dd80e6024405280b7032609440138259024e0f4c32f83dd0832104c20d83e68833297c9d0958a87bb02dc0c981271e723cf4013807307a6197c05b8193024e106452f93a116610296052807380e60a96231857e814b0fa412882a50a22020405a80a4854b0d0c013831d25ba02dc0c38251175a30e40968b67010a0f7405a91ad12e1009601282a4871b00941c64317804a0c5a2c7c0250da5162601287408aff009454d426b804a185a014c02904d5050601281408adf0094538452d804a14b22b3c0250afd0fd601483f48a4700a42914565804a1bea2afc0250db1141601285048a5300a429440b5804a02d22a9c025227d0ca60148328861f00941874405804a1012271c02909c50876014821c838b00940e2454d804a19822a5c0290b6104660148118820300a40804547804a21320f8c02503e10e3e014838e861300a41844539805222d229ac02512190d6601283588a3b009428e452b804a544a13ec02504f90d8e01283628a4b009439e42c580520b1228fc0290c251446012867e80ab009402a40df804a037a287c0252a2d13f60128c6089f700a42e744f3804a5332179c02505e513c60128778846300a4118401980520062058c025016113be0128c2a89cf0094abb44e5804a5632270c02526c9135e0148a72893700a424d44d1804a1e4a267c0250a69132e0128848899300a4a5544c78052134225dc02510dd12e601289d680a3009402844b7804a56121f3c02507cd12c601288cc895b009449c44a7804a29aa086c025021912860148c2e8923009448b448f80524d2a241c029183511e60128fec88e700945a1446d804a55aa232c02523a911760148c7e88b700a4603443d8052308221bc025186510960148aaa87f300a4a7643e9804a26fa1f1c0292a650f2e0149138876b009441243b3804a1aea1d8c02512850ebe01494ca875b00944724397804a24521cac02913290e4e014915886f300948ae435f804a1ff21abc0250ba10cd60148a74865f009433742ef804a300a16fc02513fd0b0601288ec855f00a492442a980521b12134c02528a9097601488c284b300946874255805222fa127c0291155085e01488a0841b0094a1541f5804a23720f9c0290795) (ReplayFast.packedGroup 6 0x21443688c3080c703bc15c806107fa187421684270422095c032809b1c8a3f1c7bd8d93009607ac03a835501ce00c49b8841101da1d6c3ae87630aea457c39f874710524c4498d80630bf604841e1872322ed026e03280ef00c2109c216809b1aba05246fd409b80ca16ac077806104a2109c21683fd0c3a08c4671814901ce282c2ed8a0d037a40ba032c0ef00c2109c21683fd1d763f7488d8e0d01ce01945f4859d29fe3d9a032c0ef00c2109c88d8e0d085a3aec108901100963f740738ca907fa0e8403287550ebe026a077c0ef1fba08ec081c06107fa38341dc93e281df08ec07793f9004e01841fe861d0882093c9f1938726fa0e843c291a7236a095441a8c31020509562159536849f03bc120c4411dad086e10d883c847703bc2208f3a81df01840778432847301841fe861d1c1a542c6d240ef80c20ff4108825127f217bc118823b04720e849f183d3079a364c0778f7a847309442f7806107fa08c411d93f90422187402c8cbb0c3a018411c83fd0e2908ee03083fd0c3a440c815950b1f6d08e680881431c1908c612881ce84372dcc30142179a5615b49d9409980620262030c0dd00c1073e30e8ebb1aba391467185e10bbe1afc72d41cd80d6340a030c61d00b2073c0e6895f00c213dc52f40619c0a018402f41cd839e073430e80590b1e26020e7c61d04fa01620e6ce0d0c3a01640e683c32251073630e8059194e383430e8059073a0ee488141c3a11e3e6c859800f1ce506ee129800081df0f240a18fb6805306ec014876b13d6043c19e85c301de0f34063803d0302084c2af82410ea103be2e1940b09b625842d9804118b617641fa80210d3a0ec43318ba7049a03bc1638d40805327ac0dd810f1862049c960804118b600a20ddc76b13d60f4c1e89327021e0cf419285c301ee04641cf8c9707ca070a0d2c10f02a3060c2af408b8116154a0a4c5ab097904e62fa81a50376360c09c8dbf1b96372431081511b8e05242428d4f006e22b484583a115ca37320e5c59f10e6420a0ddc1bb1a9e24840d241bb9b06372c6ce85e10292372431087f6834b001409c8dbf0bea01049d281a482a317d40a892770009054609c8dbf02a213740d2cda9050a360a0a8c7a9027236fc02093a506e1052609c8dbf1b96100c65c851d1b8104e66e58361027205446e38d8315fe360c1b0814882a30d8409c88e70be905266df81510292371a0a8c49f0bea0fec6e141499b9236fc2fa8269029202142758238827336fc6a78d83165e003a091c2810435040e32f88b90c3a0164091865f17fa30c439b91af28ba26042d98c3b223a131c26f8df281ab46bc18740c18d0a035466780c081ab1a140b08651108e197c39991af0a55030615c81610ca2211c342865f0e66094408180d5235e18749cc810f0e5246fc30a81cf0d221efc3dd80490f4e1e64373831b005e0a541c08a6d12ce286c06081cd0271040e0b080ed0a9a073c373831b005e0e0404b40d5857213d406a846f2a5203b206ac46f027e072c08180eb059e035412b811d0cda014c3929194820705840878343074e01ac0ab40dd8056312a05dc0210d55022601086d480d70084035840d259e2274248406b80420224169806b106502261d280218042022463b80bb01ba0ada05dc02105aa008404483ff01761b0466486570cb21cc48d286ad06522d3c1ee83eb13d502ee010808918ee1cc405d92b50022037490a827a81bb0b5401040bb80420b5417f808900420ffc60e8c7718220af48d294250d95022617f87310d4202245ec86590d2e06ec01083ff183a0dcc0d785a307b22842044ccc90cb2195c0f985410e621c2c1ff851b05fe00bc268856b01761b443b5805d0d421a142fa839b01120a046b38f070eda3bfa044c3a11dae0f6c767402181120bfc06e8cc90042040a06ec0dd011206940a891a524ce084a0a8ccc902a1069606e808919920f443b541518a3e05ca06eccc90cae196434b80dd19fe15040b940dd8d420ffc32c87310dde06941ff87310dde1b0c32c849b0a361a8417f83df041628442d1408987fe1964398821701ba1a845ec8a150d8605440d283df011208ec95c41a58e1a084a0a8c0dd19921a8434b83ef099609aa06ec21705fe0ffc32b865900421cc40d286ef16e61ecc8d280dd07a6255418340dd83ce093c5b9857d0f66095406e82f5042503760b581e7049e2dcc06e823122c605440e48f570c3e0fac4fe8cfb1eb1095695a835d002217c451d840e834b085c66487310e121b0c90a82550562069425b42b18026008c8b184a12569095690a86c30dbe085c17f80210e620b4c50882550561040e1d6810301dd095636f83ff057a0954a148e8d1a7a22da1ffc3ff0dce008422843db8bbe100c1ed43ff8cae19641ff82dd03e60b021ffc6dd00422dcc08785f50042043c39886dd03ce19d450a828b12ca3b4a17fc021021d0af617f873107fe0c2c5b987b300420af42c543ff8cb2195c0f982dd28150f7633a8cbd049d0bfe17f830b84ae179a17fc6c30dbe0084087830b05fe0122185c10f07b90bfe17f830b13c50fbe32c852887db00bc94e43e996ba28021f3c127227505f60be8bfc87b319cc34d4015802a152a1cbc3190e6a474a1c2c41d090d0a6614c820482bb05740f343738e6227b2154c2a907b10dc6a8784d886a3133c05b43098d02)) (q (ReplayFast.packedGroup 6 0x312c12885ef1bc6361c01b8027074237b44568d53010a0f341e9806115b501962b38c4b0ade14ac1fe81dd0b32249441186691715009e12880370c3a01641db83c5004e019403b8d53197648345ed87f71bc6178437c4065804e07f4306945d006e187402c83c50782006496e8251054a0ff4032809d00fe35646c78e0717b637e204ec3fd0c3a109c2f783e1268a07ea03fc4350ac209e42814065804e07f401b861d00b20f1400c92dd04a2019403985ef15ce51a42c294652a8d01ce129800480cb07f496e8b810c1a517401b861d00b20f0400c82fd00ca11bc197833a80cb11bc0fa40638f2a369a013c1fd0c1a517401b861d00b20f1400c92dd04a24a040398027085210b401f84e128d211740dc81b101b6018c0328c590f21019618e874b0a1e0b5c09c4063800a06642c48252804f07f4039861d00b218349408037078a0edc00c92dd04a232ec9068027220e094c2f7842f1bc6018613482930395009e30e805906be2cca00cc61d0032016439980d480331ccc8d78c4b238a227430592dd07fa0e842b680270da200dc30e80610d0a008400c806b0bae168493b881f103644dc3c491a70c3a420c2fd8ed880c3471444e92dd0e6646bc2b6802704a2018421a84390e8a50cc1b681a5067e153c0318ab514c2006c3f98213056650f2031c4610636057ca51406180c2156c2c5855b0e6646bc2b7800b0182129a030c733235e01560fa845f01a60b244c3403780c6084c030806504a200ac04e860b0c1202c43449267006e1304885836b07a500de058806500c600ac109926710a601fc030825126f61a24155809d0c1200dc6c98fdd04ae0e8430e874307923edc02a8f83217e1f142194055806a17843a788df1c8a1b4402a40b1813a0184032803700c63e6c12b92dd00560f341b582dd0162547c010863b018a4d3c5b381ba818b0cf476b40b1838a20446048489189102760318213006e01840328f9b04ae00aca2e81c50416082404e83cd10220db41b58c09233a312409681070c8a109401682a902d62b3a04ec03700c601947cd8257005651740e2889d1b26084c1288689055601fc02a8e4501ce07d202ac05508ca05ac68180c5000101fe032802b00c6084c933806104a21a2401b8f9b04ae0714105807f07a63f443a1836d06d625f4885830907e20e4a03fc03700c201940318f9b04ae00ac0e2821304a21a2415583c915b610e4043808b01623b5a032c0370c3a0164032860d28ba364c1e1850b1fa101960318213289a187402c83ab006f019403f809d1d76018c030861d01e240d41098239006e0164077944d194d03be1fe843b01ce288201bc0ef00fe027475d80f10472018c128821300ca40d42f2803700c20ff4015836d1416039c0a3811f1846444462d82d90d1245bc3a140f180fe027475d806507aa018c030821304a23834077812102064b7407881471a6200ac8888689079224643a1412180c21ccc8d780ef00fe383403182510426027475d8065238a4b7444e80f1028e15b42b5934f25de0dac88880cf0036414c344410381de01fc706806304ae0944109809d1d76019403091c5028e44442e6937b01e200ac1b6836b07921a2493387430612442c6818223063e0002078c063042601fc706809d1d7601940a3911101ce095c859944d0c1a51740fa40ef813a01941ea843300c1027612b809d01de009c19140ef8002095c04e80271a05027603f8063216602741458000813b01fc0c68f6681372d0405780a70f8a4da42c6820f19be0b1419b805480ff187403083fd00c6019403a800117b6177c2d5807f050246d467188290f124e1c04d8e291cca0d14748409b9af206340138d0c80ff177c671813880eb177c671806f851604e2032c06300ca000403f806f00ea0194000806300c20ff430e90bf051639cca85902280df01bc032800104ae009c04d90bf010e4b7412581d481370194000806300fd01be032800100ea018c037807f8516427203ac0650002018c14590b280cb018c03290b300ea3d9c140834520d901d603281032205019603083fd0c3a01940378075013601fc2cc85e110521fdc3c493871d21026e215871880ff42fc815806107fa187438a407580de095c85f806107fa187421492dd00ea178472d931d0f0a469c1a285fb0da22d9a03ac25100c20ff430e87f7039d01be85f806107fa187403784291dea17843fb8e2880df42fc03083fd0c3a3bd42cc88290f124e1c79d40659e9201bc88b806107fa18740c8825700ca3a8c3fb85db0bc240bc2bd94ae80df3d2412b853100c210d4032c0270d6d018e03083fd0c3a03bc031842900ca446c6fd806f024e3d22037cfc70a6a2d5c817406580c6090403285df00c2018c12b802707fa1874037800119c635e40938d0280df0194030806304ae094401383fd0c3a11040378c8705b23bd42cc807f15d101be22092dd238a009c3c891bb042e086a032c06308823d9a031c06300c210d403a806500c601841fe861d04a217bc108823901ce02cc0b4809b0b564c743fb8a0d141602743c085790bba01c403790331fca05948af832d10260474988409b806e40d480881a1009615dc08f826703da308c83680f105b24eea03ac06107fa08c2032ce451b26018c7ee806107fa18741288435042217bc7bd8f83009627548ff83c30ec63f4441491b30bf6) (q (ReplayFast.packedGroup 6 0xdb41b5851d014e123445d404d804e005c1e98031238a14dc0ce4045805a006496e87d6807717bc279803b175a05fa01dd48f05ee008c74982268063009c0158c4b02d6009c00b83d1099a0e4401682110cfa0ae41e9802b003209441b5836d0062154c2468100806305ac0118d03159e00c431c91fb0a7d00c61548494805b009c00b83d107a600ac00c91c504a24dd410987430d12499c266950d18960db400d8bc50646427a00dc64512322e241574017805a009c01580190426005c1e68ce900ba015200bc01704a2009c01680030036006496e91c50792147401f80b9010614b401d804500620e0c7df404584262bf49b487912232054c2c685930a0e026c6248187193233d2018c037070600c4887403ba5ba005c28e803f017214b401383c90006006c00c80370a6a4d148878fbf00634424431902c8037005c016802700560e8400c92dd04a200dc30e837d00060f34048851d007e02e41b5852d003616940199379102e20748bc87570fba18c401d803d058e3c4a00dc3fd017200fc28e80370b7a0df400d80a70062205c8bc87dd07063f12018c0370c3a175c2e9868509c6168200dc51d006e14d45c88ecf10f63b0a00bc003006e18740188369008a00c4013801b079a00b4109802b07420064128861d1cda3a7400b85ef08e63a5c2018075020a39ec21a8e1f0082018a00bce9d006e187472c8ba10bc21e0c671881907fa175c00b8678808b00dc01885a5004e006c01683a10c3a039c0048cdd21322e8466380ed0f060b345b24031804e006c1e683a104a200dc30e8045006201347e1859f00c23e042f783851f79018e0c883790f15018620e8b1723fd013612880270742006c1e6804501ce00c401b861d009a051c65a931b0b3e16843aa8fc900d21d7c2f783fd0efe3e12022c0370c3a30dc7238e3b06a64de42de804d102e384c8bc87dd070e38f425985ef1c621b5c31392391c7e18cc1a28e328037009c1e4801a805b0184022802d00ca5692030c061008b00b4039802700320944220804900c65692016c073005a1104024945d005a53bc01384410742187401b86850bae207c3c486a105a6000c015801925ba32145b390a5094e2e845a8402d803201841918061004e006c02d836d0742187401b86850bae20743ab803d00e6000c015801904a2054489b802d008a019c2b39331094d00b612880270056006c02d836d00c2054489b816100320c741b583fd07920e8430e80370d0a175c40e87610a02517426d807f031610d42f7930b150a00b40368383013e3a6203fc01b004e0db412e82510056054401e82b92842065a030c01b00e601841a2804880e70ae426d801925ba471412882fd00e6517439b86a105a6063c01e866b04a604548dd833d28420672039c02700fe0064015803d147201cc17e800307424b7412880370c3a0b5c681866b04a60a5c17b85ef18ca29f404083c929ce34c462540818422006c9d084411dc901fe00c865e80e7006401b8c310b41018e96e802b063a0b946428081064602bc053818700e60b5c0318811011630e2039c17705ae0b7c1c883cd29ce1474296406580320c8c18e8211004e00ac8e282d704de006c1e494e718962e241c740638102321456d881080c35694013802b00324b748e2825128ba1cdc28086a105a61824030801b00b60dac0f185d90f620c8c5b385ef0c8e062c21a406180761e444d24057804e00ac12886891cbe084a00dc02700560f4c1e680570a0e2c0ca2e801b0c12312c29080c702d6171202bc02707a6136c1e693f9000600ac1d0801904a200dc68584c10a02015c108805b087210cc04582b90c3a197c16b829718ca129c0958be71dc9016e06e802680af009c1e985010056006402ac055016900f6013802b0a5500ee01e8b910302157a001c0270056006400180050ace0c342954003804e00ac6258019063a0b6402b803b02c2000c013802b25ba0ff41b6836b00b62d9c2b384a7274a4e8c89b86531a92018c708405b804e015c01d83a104a200dc2f78435032235246bd88ad1ac1015e01d8003004e00ac00c8251007e015c8dd879126d20bbc31285850b2610b4a40805b090a0b8c0b8405b85de1e445c4800505d224649d28b6314fa0eca02bc03b004e00ac00c92dd00ae001499b85670a5628c4181845f01a1015e001851d00764b740c9929b00321adc0c382fd007e0254013802b04a22d9c18e805706d64e8ca7d8b6307661ea415c805b03e22eb40ec80bd09b612c419c87c10eca03a4170405b8572029c08b8177054603fca0384b107a20ce426d87c10276201c4de89b70e41015e1a880a51782084a01dc0190646340c00240038006009c1e693f900560e8400c92dd006e1874342945d239e175c00d805b00ae0c9440e881f269e0a4c3e78789007601dc1b28c6d1b0d00ee1da8bad00e5000e013802b074200dc30e80610006365401d80651b3604249e64065804e00ac10880550271000e0308027079a00ac1d08251006e019400185ef09e6362c2ef821f0f9a12041ab8564800710549fc802700560e8400c8251006e18746bf85e1013a01fc00285670a5617e451483031042000c56e409d8bfe087a03fc41506460f341d0817b031a061c149800705be2f9468585b680cb10549f14061804e0f4c26d93f900560e8400c80370c3a37b46c380651b42) (ReplayFast.packedGroup 6 0x49d44ad4121862a01aa08dd32b079210e208bc01f02990456004900081d304e40748376821b060c1bf41099f2a130c7c5410580fe0c3a081c2b523ad04061df83c71e6d03fe0b8883d078e5282065c02514fd03164438128817b011c11785bf03fd02b62c1858d0b8e172c194883a8007113c00140a3830e535a04ac441129a2e44a0b94b70fa603ec32f8f86810b2c7c02ac527009100960128313062a10dc1da80ad00aa1ce489d8085242a025405182fb18ee476c35440a395fa0a6204ac739036e0252042c0250626015439c80ad076a02140db82ed012b0b941268877081d02160128313062a02b402a84372276021404a8739150e32fc68489ab05f502560128083062610dc89d8055015a0c5404a870b0d9a0b9c39c830b131615849a285f5246a0a047824095804a02b41a3824d042607e43248313062a015421b913b010a020c26d83b5016e0bec50a8bc105be072405e8449088e0c2c1e6842f104e52ec2988059014611d42578c50810b1ae404282990426092450a4055804a01541898437212901560818025062a0c4c05b80cb012a02b43d4810109b6031407f9345017204c402a40ff81fe141a04ac0ad0be9015618982fd012a002c05c877105960152080c103015a17d45488947066625aa065c103015a142c4cb82250c8102b61a18025804a054c647810101960b3c1268211069a5374852865f015a09644d591bb288502b60938125085a2ccc09b80ad2756129a065c025049a054c3f686ff05f21e4438083f7191e04040828085118e09b430185892ace032a082c02502a61fb437f82f9049a1e442c681e10f7a1594012824d02a61fb437f82f90f22323c0808603213d00965c8824d004a10dc84f81050e720d3c0d681af29ba476c63b90f10416020c08491bb29b62852084c06b213e4d2495b83af268a0a7a082c025213e040e080865e804b0b3c16a80d30049040639a83150d8648143758277062a42241da824d020248cc0d694dd244e46ec3c8853b042616343724101862a14cc167899b25c21e4207fc3e1071251b42258489277207ca07ed1890d0204b4604850b17ce4f242a940f180d60c64005404d84860132077c711047e439a076c12319c903a61de908e81cb2aa420b841d1e79038e31080528197081414191b6813b4cac02e408f8d0a5422043c0d30971007e04e83190e6a0e5c047840d11d64b3c1f98bbf003e004c043833d13e9023e04e8397063252dc0f080d529c2146c35e808f01961474057812702da053c25040cb80d64b24960408f86324b1c28d83970e6a0784669808f03350276065809d00b9032e23e83172445027607280470c320274a1b807f01960f2407140cb8d56156406540e381c64b0403640e5808e50dc01080df0ece488c03f80e881c7038c072851d0b69038e07280e281d315642d740e58a3a011ca1b83d30042141a071c0470c3202741c5821d0e621474ab740e1a656011a06ecc51105a43a2041c09901060f2406e805d085210b41808b472656113438184e1008e332c220804e81bb0f24041836b085200fc02e8301168e4cac1e59225017e022c138933c81b7129c4228566815702ac23880588167014c23880b2806b105401a854508d102b6056805881ab00a404c40659b2618846ca402980da109c1e9802900420354032921f0a750356370806d0aaa00a421386dd07a6008406a956d277d0356010805d0c3211143ec932d02b9034e2388052805301b421383cd0131000e0018028819b000c07040c780060502062c0030a0903060018430817f000c2a340538006014a05cc00306b102d600183628163000c292409d80060a7204dc00309f9026600182f28127000c27840918006139a045c00309a1020600184ca80ff000c25b407580063062039c00309a501b6001849080cf000c23c40658006566a031c00302950186001896080bb000c160405b80062d5202bc0032b31015600181de809b000c30d4047800605ca022c0bf03a60caa01ec615001629241828311146e422454640398b521f2c8d387d10ec61f1c8b984230b4e188c01c921b17ba1fec07287b680771a4c07e8538806f0a1410c40318bb20ae405d8bfd0cc60cf40cf832923de471c23f402d90b6046c802402b9ca239542048e4e804f0bf40e6401b850e001200cc0210a11000e12b8002802f10b405b4003800600b415c84b1007a009c00c802b0ace1c8c1a08965094e1f044038d068007009c0158c4b002e471400d84d5035e045c01383d1072200b410882b9096200f419383d300060e8400c92dd04a200dc1fe836d072a01b401882150bde021421a848f0ac2058413982fd042e064419c87c10f761e6401d80451c7a38bc1eb8e46808b039c04c8047009606ac11a8f731eea145c066403ba26e08440018027074200dc30e85a50076039c0048b871dd500ee01b85a5226e0844013801707a2000c1d0861d00ae51743008e150d1e2e1c07182368063005c00d91c5004e0f4c1b6839506d613540d7802b00320944018810d031100c60df81af014e024c1bd82468037009c00b83d1072200b4108867d07a600ac96e91c504a21334018805b06d60db400d842504ba00ec0228427117618e48fd87f2808b4b74013801707a600b4108867d0062016c128802b07a2133400d836b084a0e441b6825d00760154022804c80ab)))) (q (q (ReplayFast.packedGroup 6 0x8e011804f80160d142938e1b000a00043878f2e8047013c0058211008e008c02080fb036a000c04680d916f21c0c92f807d09560c740c18c3905ad008e023822f009e084408f8023010a0a5c0288d791c523ba40ac816680a3013c1088047045e008c04c8085052e01dc1d0913701821e048af805080ef013c1088047045e008c04c913701821e048af80ab0d0e01da055cd7523323b9a042d137018e014c060878122e602147148f6716b63bd2042d13701821e048af80850c4235ec8cc9012810b1e0c40c878122be45cc055808516b64e246a44023808e002c0118098818f0b8c2b84077874244dc0608783103201dca8480ab9af63bac2298f5c810b3b7477985491ac901de6bc80639c5200247b3405180a222b46a493911cad01466bd93912025013e005834502a5008e1e4809c803b181406e400b80ee013c028800b049a0844852802300c6476c00e91550c760b5c035936d0d3e1a6464b93a7022601fc1cf8d6f079e43b4024406381fa000c220813d093a43cc17582911376003c0a8402380ee013c108800b049a0144011800322aa02641d083670faa0a440a8402380a2013c005824d00ee0b5c03590a50422008c31d936d0d3e1a645f984d502260f4c03183991add01de055807700a2002c0278053049a021461880df08e21532042c0c7009e0b4c02893a10109031e02782110016093416993f9001608bc04c83a106ce051c00184411732420c3c0915f199e3ffc12d90f880c70d9c87687d4809f002c12680510426080c06390a50006455485586ab00c604140e3896f06ce12a4851402381920d9c4684013a62e01ac9d1400b809e014410880230016039407980fb274a0f9c4ef8013029e42948aa82eb027a43cc148800f02a20d3409b810e81e7002c011804f00a203cc31d814f17e6011c1a582d525c2197c34583ec81e7149ca49400b809e4fe410880b304be07a4072800b02360a440a790a522aa11045cc908306ce1e0474a90f5220a37bc801915f06de4e4446085e3009603cc0224151a1fa44146f785492005046e00580e50046013c10880510002011c167844122aa17540028367218a3fc434381b280170394011804f0166014412f811b008e0d2c16a81510a4e305c6088025032a0f4c1b38a591446002c054895d1c3a058c022415180a20122072c9810047013c02880e50d4230c4970814f23b60fb40118228829f046c02741479dc63cec3158d6c82370b3c02340e580060152064c527228e3c82027c0e500a2011c0278c8f03c252dc37f80c70006046c10980c922aa180c15593130e2d046e08d8105045a1f844cb4043808627d2072c10f01c9041655691832189039602880c7828e17d205bc6210c0d014602880ab800601de1e9809880c727241478139025a0f1c074405180ee00bc32f806300ee0d0c05580510c760b4c34f91db28624e9c00e83d3187a0ea403f8cd080c701441e980511302031c072806327c5014603b802f18620142055c02f276501667488d530c56393a028c0770c76041402c8b3327c6028c1fe8347004a079402880b680b301641d0810500ee00bc10993e30cbe14041fe83cd1d121f94674844303ed016603b8105005e2ccc9f18059015617cc20b8e2a8147084c01783230102024405141059e76053c02940e582a235b203bc07702a602941fe834301ea01fc0728cd127c60552072c07702a60d0c07a8104817f003c6a4407780ee02fc1b380e527c501de05f80770206344c211815f077e0ef47ad415f8b824df203bcd6f077201dc9be954b27ed05763158ee282ab0e841a18d6d04223b8c3158f3a817f054c1088f3b1ada3b8c149804b0dee08bc05f4153952217d20a8d1f51e6d03963f28e89250e03920a7c6211e7905362a780211875052e10c868720b1052682c8e6113ee3fa2031c3fd00c5051e1458048805b2b0478d402b805a00aa0a0c62f0be6016a09dc20d009102d61e889b5071202d40304133859604b61bb80030be9046e8558003213d03f63d890a5010903b609985f4819b08941bb40c1823e420a043c139000a0a2c13f8d80807703b41d1400380da000c2208099007649dc05f811b00b900ee01d800301321104087806d022e0304618832500ba0f841c18087025a0d146cb4087830a05e421385b5079a55041fc8389088a0e2c382863f0a0e253c46280b08077000c04c8441021e01b408b8c3100ba10cc020836b079200ea001c09907420c9408780cd008e04ec07e85c30426020451d809b01224554001850100421a7450a8b930fb2531475c86cf147205544a7818503023a040438a2e80070264023865f003e000a09dc099019a011c08784db0276021c036805d00ce113c9478653003e0e0c39740fd819a03f4043813b8122084a07ec14100a50336087833d01320e8404a94b70276197c4658507019a0fdc11083450b6a051c15f824d2ac209bc03680fd084a49020a3ce77216e424c0078f9e819b033419e824d0276141c08794b71196197c0298141057e17b48ce916f274a03f42fe4141a16a188485b413b821e0c9419e941724ee04ec33b8cdb0bfa01b209dc10f282e49dc08787390fda4c14a5b8325027632fc2a881db167a0e0a09dcc9706ea084a09bcbff0c8504b621c806c8257149c76b41298502419a092c2a3014a321c19180bf04da02bc06c8bac8247) (ReplayFast.packedGroup 6 0x24005802300360006000828b050a410a00dc00b0012008c01680310b66084c023809b1476081c00d85c3019d00c600588872579008e00482130016008c2d18f870006021c5d0878122e6011c048822f147600c41428281026a42047348b5b203500c600585a30006012c7c385b30082014403592150062094c81b4051a4f20ff4005865f12de1b44822874d2029012e005837705160a0482540238012002c01181392a1e0a042d9814d1b62359c00180411b6600c49058db5093224ba011c0090016008c0208047010228ec07c810d11790126005822b0e1e0312011c3c50045011614085f48057002c77f40298016328c1bb4023801600241cd8ba10f062064047800b040a0e6c5d08783103200cc32f86d1016d006e31a863719fe2d9a004c00b0422006c004824d06860d3416a8029000a008c14280030882013c02b40298016012c01490ff0002000c220805880530b5402e8049000611049fc86490016011403f805127c60d9c0158e4b094a0a144cb865f00523fd2028c00b1fd20a147f840458066420c3c387610f02457c8b980b300160804460836f0bc64e44022828504c609841328e792186070490d90b90bde4092022d0491cc20114119807102c6027a024c649001604ec100804880970b54005804f00962a9a027d279174a197c087855b0a35012e02483c50b7e012c2d280332106014c3a984b51a5a1e040e9872522be4e4408e866d232a019a004c01b0422013c004805100c2110401140618016018422090fe80c30174220806280bb0e84050805480a300240278211088201446bc8d631af61bf46b64051801202941fe8441009e014479d93e307723cea028c009008e08bc05283fd009e1104108805127c6084402780090882011c117815d00a30a4c1df84551dc50026027821100160024028800500460a1400180579b5a35346d9816f1b6d014600580510006015c0008059850a399482c906720da0ef4007405780a2000c02a8085001618ac02b87a31c960a14726800f1ff1015e00587d5050a3fa202ac00b22920efc1e3828520ad0146005813b154e01241df862a8013013c00d821100a249dc02a800902ea4f8c6f5817500a201549f18059115a37b2004c2110036013c028927700ba4194028800300aa015c3d180590012440a02ec211009e006c028800324ee015402b8b9927f2420c31587870f9e017441884a51ca6003c806405d809e084400d805100aa18ac08a805880af108402b93e321f1015e9f1862b1ffd014602b8d7b1ada02fc6b68d7900a20eec6ba405780ae017403085491e7648243d140619dc6433c3d1405d9eb60404030405797324fe45f1805121061e1c3e780570c563b8c70a93e3288e0a8202bcf3b20ca4f8a028cbe30872015a027c04f0a3a011c227805c809f006c108800b009e014403e808d01161602046c01b0422013c028807d15ca0e84042808ba4f22b9499385c3067a03dc08c8964810b002c03f862b0bd501fe0058ff3050a3faa03ec00b140a2a9c01183c700c718ac024c00b01860122028c01b0b66002c02892790082056c93b9327021e170c07b81830e36067c0318b730fe5018e64a82450abd0146028821100c635e46b18d7b00fa4c746a4407d8b4a0cc2031c051009e084403080630a9238543878eea80c33d6c3158ee680a3006c1d08ae500a2013c6ba83c11af1014600d83a115ca013c1e283c31eb5013e00d8211001600de35095488047002c00282851acd006e108800b006e008c1a1801b0f620004346800308823e341688e8713ee013c34385d904024312027ce870066000408f800b018227dc46087810d0e13b427c87e904324d7486a40238422008c0278441023e002ca5c8171107a15a45db905b014a0a241fe840b1dbd013e01180370422002c027800300a21d2400d868d229218aa028c023009e000c5cc821101821e1c3e78051130201849f183670952129493b906502ea1524807406180160544144814b0291014608f800b2a32398c9cb80510846326c081862b20150156001898080a3002ca8c93970ffe0efc62f89c8809f002c23d8569176e416c144800f1c2d008e10880230106047c005844102e220f42b494a101fe0a2434380bd1dbd008e01b82110016008c02780030e92006c34685491f1900de0058291006d013e005821100460154020927700a2060c0238003009e51fc5b3823d1289013e011800b24ee176418e93530006013ca8c8e6315c6039c1974055808249dc00182110032492c20040518006042c19180f70032492c3f9404f816a2f4a011c00b02e220f42b482891dbe4e2c315400b80a2008c0278095001601dc02a40518046013c012916f012a09340058083068e0d0c1a4808b188231dc8c489b526320332027c051001601dc02740518016013c2d9863b004600bc98c80a3024a1a7c34c8047286215040f3404f809e002c011803f274a0152027c00b0046020c01f851d008e013c10986ab040625bc09c8377274a03b42278060809f008c023800b09de03d4041803f0422110403f8051024a01f45bc8107009d0146005802309de03d403f844101064294027cbd7094d008e028804f00460934005834706860d240458c4102a60824155804101f606d40858519066a088406b80928047008c028c63b00a2002a03bc5b30025014675c80212591)) (q (ReplayFast.packedGroup 6 0x48c16382ba8003014c000812e800b0264000800b000600141a583430012001c041800d186205f4368827701be3b2c00f8a3f05b50036001834d06960d0c3d8824d059e032c0498c15142211241e640078016000c002834b06860024aa3879b033a08440038c31022e0354625829b2836010a005c009000a0d0c005800d07a6049c2d9801305aa00ba006c0090016049c002834305aa003a005c3d3000200141a18009069a0034005814d0b66004416a804e8023004c0be879b116e10f44b2400b86860d2c1398007064a010428c8f8d05aa333a003ca7f267e1ec41678274800b00240028211000e1a8461880df2a91001e0008005000e020c00183a1001614040088493163e019a008c83d02e211ec0168bb680170004041800327564e8458f84a6800f001400183a1000e084400b4007800a000c00483c900da045c61880e101b5001600480050422002c1e98047015e029c093842d06d610a4227800707ca036c34f8699002a4e8c0ad85630fad001e0008c8305ae068c011818702f62eb400380d91bca526c0839317136a3f2c253400b8012001409383d300020294190801d001900161e9800900160db41b5821100360f941e880050bb24e94192811101ee52640088c970d3e1a64331839f0fb2110c3588be70869004600085d906da0444a4c832504ba0cf41f2836b28fe069c00c92770021006621a8b3d07f25212002c2110009005600093a3001a281466c86f4800b00140298001002a0192008c00d1f1a0bdc37a400b8002002410883d1001601042ec93a524f20c9400d947f002249dc006806b1f1a51cc37a40118002006424183e91fae36447bc8fd90a2a390a005c3a100361cb4013800b22c605342d98523002200842ae91c1192e0e7c22183e2801744dc0058b2108ce016a013c01900023b4c59081411db1008e093802f001e037c22d400f816a4f72004c00f00120844000800301060a4c7608ed91dae0bc4765400f8002002400184db0422003c01186491d823b5c6b08ed91c26144c7654023801e002400182110051003e000800f06860024001800d00461c4c00ec12b01c60072011c3c9069a0d0c00187b10d4216cc0a6806925c20274283807506da2d1c26b400f8012000c10883a1001e005e00093f91ac23b0476c8ed71c263b2c52e85a8801f00040048003001e084400680170e2604ac29e801d1d821454709401d80023b6200bc0010012000c007800d21fe01cc3108ed8801f002400184db04220e84007825f275e005c00091371ac23b0476c8ed71c263b2c76180390a25005e000800f275e0024001821107420f246b08ed91c26008c761400f800200240018211006e384c41e847b001e05c2004c017068600741e9800105aa0034a2c807727ba002401e401d802e0d0c16a810f005d005e08783d3002e007401f81a9004e00ac0109319005f02d4502402b800200342d98a392422198a013c3230dbe00bc1c6831a803b0004108801d001a009c00d401d802e084402383230636008436f86e3005e0b5c0778ba4802f000410883a1002e00349ee853d008e08bc00e40178422011c191802b002e10dc29a803f051900ae1918405008e084400283d100360b4c92f8731242601e433991e70162131400a8170801700040058e408053000465d86c90056302c014402d8c4200d2015c0011c8e36540158f7c805317fc018802d005100c60008ed6805b1884376402b82863ee2014c0011b0e3dbc7db85151c71008e7b889d4803b000476b80091d821bcc2b4401b800202d47bb8fd11fa6363c28a8e40802b000476b8ed9001f1454760400b8002564c245400980021c1c76b40059c2600060058009000a00040048005005a000c0078095049a002c1a3801500b2084c056803b055a070c0118128802b003c1a38009000a00b4001824d0016084c0288030800b003c12680090016084c00d85a3000a000c019804b00464c9c4b2937b0029006e0048213001e09341a3801b00760074014809500b202b41568c7700460ddc1e98a94804731dc667401d8076014c0fc80b30016136c0018293008a008c63687870eae00743ce87f5017217d416581311dfa1db469693e3005616ec3d084bf08d601ea00dc34700a6002c00d8029012a0144024837080a316cc0569327055a170cabe4029804600a407680b88037002c0018050801f0024005800f00020024007802d0006006c0058047129a084c51d809100ba25bc07481c2805b002c016400f8036002400585a500ae168c001804b000a2e8402a80330f0208bc51d9173001e0a2c1408af920a2521c80b400f8096002c7c385a3001e0a145178af3285a2fe49e3400f800a002c2d19039208a1e8c007841f07fa3974600907c800b01bc00240338096002c7c385a3042616940198ba10f021e1c3c191790eae20643638061050a0a0483a8af30f424b42030c03304262e843c091790f0e1d5c2d2878310321b1c3e7803b00163e1c2d1806105164124900905080c3002c81d90390f4207bc968903c80af002410985a50036002c02b8003008e02441178a3b129a2e6463692770f021e1c8b987cf00ba25bc1bb8a0f0b2e2e0c03087ff0271018680e8b5b2121017605d921516cd00ee00583a113a200ea02cc00b04560314153800f0211015e004800b00a60146310839a804701140058d668037) (q (ReplayFast.packedGroup 2 0xe00084db00a6034c395800302ae01ac04480f102420bf429881d101a215cc0a287748007000439c800309b6014c069872b0da2001c05c84a303ae01ec18584670ca62114161854300be47c434b8c9717fa034423b8361004a032c04b8213240e01348b3400781a602a4471813e8003001410980010122) (ReplayFast.packedGroup 1 0x280d30006000407580b909fe0d6a000c00301a6026400080b9094631dc03d84b909d204b2001c0d309b6000c07581330171)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31936 : (runProg 6 (evenMask 217) (s31936,get4 s31936 0) p31936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h22 h26 h40 h48 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R Z7360 u118 118),(R u1 Z3 1)⟩,⟨(R Z941 u20 20),Z5160,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1926 40),(R Z6154 u10 10),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2806,(R Z6873 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4279 u22 22) u86 86),(R Z7641 u118 118),(R u65 Z221 65)⟩,⟨(R u26 Z1290 26),(R (R Z5405 u22 22) u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2104,Z6336,Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z6988,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4794 u22 22) u86 86),(R Z7764 u118 118),(R u65 Z447 65)⟩,⟨Z1503,Z5767,Z1503,Z1503⟩,⟨Z2276,Z6580,Z2276,Z2276⟩,⟨(R u127 Z3249 127),(R Z7101 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z5001 u76 76),Z708,Z708⟩,⟨Z1783,(R Z5992 u68 68),Z1783,Z1783⟩,⟨(R u49 Z2524 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z7193 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3810,Z7429,(R u65 Z27 65)⟩,⟨Z1065,(R (R Z5341 u22 22) u86 86),Z1065,Z1065⟩,⟨Z1942,(R Z6190 u82 82),Z1942,Z1942⟩,⟨(R u40 Z2871 40),(R Z6893 u10 10),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z273 u22 22),Z4542,Z7673,(R Z273 u22 22)⟩,⟨Z1369,Z5614,Z1369,Z1369⟩,⟨Z2142,Z6430,Z2142,Z2142⟩,⟨Z3113,Z7012,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z524 15),Z4862,(R Z7842 u118 118),(R u15 Z524 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5791,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2330,(R Z6624 u118 118),Z2330,Z2330⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7118 u10 10),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5021 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,(R Z6032 u10 10),Z1818,Z1818⟩,⟨(R u49 Z2543 49),(R Z6783 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,(R Z7238 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7574,(R u65 Z70 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2003 u47 47),(R (R Z6226 u82 82) u118 118),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2955 113),(R Z6912 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4666 u106 106),(R Z7694 u116 116),(R u15 Z309 15)⟩,⟨Z1400,Z5714,Z1400,Z1400⟩,⟨Z2217,Z6476,Z2217,Z2217⟩,⟨(R u127 Z3153 127),(R (R Z7037 u10 10) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4881,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1631 u24 24),(R Z5820 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2358,(R (R Z6704 u116 116) u118 118),Z2358,Z2358⟩,⟨Z3318,(R Z7140 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R Z5045 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1835 40),Z6072,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2606 49),(R Z6821 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3618,(R (R Z7262 u82 82) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4094 u76 76) u106 106),Z7604,Z159⟩,⟨(R u26 Z1236 26),(R (R Z5384 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u40 Z2040 40),Z6276,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6961,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z353,Z4757,Z7729,Z353⟩,⟨Z1471,Z5745,Z1471,Z1471⟩,⟨Z2245,Z6532,Z2245,Z2245⟩,⟨Z3215,(R Z7057 u10 10),Z3215,Z3215⟩⟩,⟨⟨Z671,(R (R (R Z4944 u22 22) u76 76) u86 86),Z671,Z671⟩,⟨Z1712,(R Z5851 u106 106),Z1712,Z1712⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z6731 u10 10) u68 68) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3378,(R (R Z7167 u10 10) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z787 79),Z5092,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1899,(R Z6112 u10 10),Z1899,Z1899⟩,⟨(R u49 Z2707 49),(R Z6839 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R (R Z7292 u82 82) u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7387,(R u1 Z8 1)⟩,⟨(R u84 Z951 84),Z5170,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1930,(R (R Z6162 u10 10) u118 118),Z1930,Z1930⟩,⟨(R u127 Z2834 127),(R Z6877 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4294 u22 22) u86 86),Z7646,(R u65 Z232 65)⟩,⟨(R u26 Z1297 26),(R (R Z5415 u22 22) u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2121,(R Z6344 u118 118),Z2121,Z2121⟩,⟨Z3086,Z6993,Z3086,Z3086⟩⟩,⟨⟨Z455,Z4803,Z7772,Z455⟩,⟨Z1510,(R Z5772 u106 106),Z1510,Z1510⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6592 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7105 u10 10) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z712,(R (R Z5005 u76 76) u106 106),Z712,Z712⟩,⟨Z1796,(R Z6000 u68 68),Z1796,Z1796⟩,⟨(R u113 Z2528 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z7216 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R Z7441 u116 116),(R u65 Z31 65)⟩,⟨(R Z1072 u86 86),(R (R Z5350 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1957,(R Z6198 u82 82),Z1957,Z1957⟩,⟨(R u49 Z2920 49),(R (R Z6898 u10 10) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,(R Z4562 u106 106),(R Z7680 u118 118),Z284⟩,⟨Z1377,Z5623,Z1377,Z1377⟩,⟨Z2150,(R Z6440 u116 116),Z2150,Z2150⟩,⟨Z3120,Z7022,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z555 79),Z4867,(R (R Z7846 u116 116) u118 118),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5796 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2343,(R Z6664 u116 116),Z2343,Z2343⟩,⟨(R u63 Z3271 63),(R Z7123 u10 10),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5026 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1823 40),Z6040,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2547 49),(R Z6806 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3569,(R Z7243 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,Z7578,(R u1 Z90 1)⟩,⟨Z1168,(R (R Z5371 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2022,Z6234,Z2022,Z2022⟩,⟨Z2965,(R Z6916 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4735 u22 22) u76 76) u86 86),Z7707,(R u15 Z318 15)⟩,⟨(R u26 Z1407 26),Z5722,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2224,(R Z6486 u118 118),Z2224,Z2224⟩,⟨(R u127 Z3164 127),(R (R Z7042 u10 10) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4888 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1647 88),Z5826,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u48 Z2362 48),(R (R Z6713 u10 10) u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3324,(R (R Z7149 u10 10) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5075 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1846,Z6086,Z1846,Z1846⟩,⟨(R u113 Z2634 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,(R (R Z7270 u82 82) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4162 u106 106),Z7626,(R Z166 u20 20)⟩,⟨(R u26 Z1242 26),(R (R Z5389 u22 22) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6284 u116 116),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u63 Z3023 63),Z6971,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4762,(R Z7738 u116 116),(R Z374 u24 24)⟩,⟨Z1481,Z5753,Z1481,Z1481⟩,⟨(R u48 Z2249 48),Z6540,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3224 u118 118),(R (R Z7065 u10 10) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z692 u10 10),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1737,(R Z5956 u68 68),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6736 u10 10) u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R (R Z7171 u10 10) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,(R Z6124 u10 10),Z1906,Z1906⟩,⟨(R u113 Z2739 113),(R Z6844 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3697,Z7322,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R (R Z7395 u116 116) u118 118),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5186,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1934,(R Z6170 u82 82),Z1934,Z1934⟩,⟨(R u127 Z2846 127),(R (R Z6883 u68 68) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4306 u22 22) u86 86),(R Z7650 u118 118),(R u65 Z239 65)⟩,⟨(R u26 Z1306 26),Z5598,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2131 u106 106),Z6404,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3095,(R Z6998 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4849,(R (R Z7794 u116 116) u118 118),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1519 26),Z5778,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2301,Z6600,Z2301,Z2301⟩,⟨(R u127 Z3257 127),(R Z7109 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z716,(R Z5011 u76 76),Z716,Z716⟩,⟨Z1800,(R Z6016 u68 68),Z1800,Z1800⟩,⟨(R u113 Z2533 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R Z7226 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7482,(R u1 Z36 1)⟩,⟨Z1141,(R (R Z5355 u22 22) u86 86),Z1141,Z1141⟩,⟨(R Z1972 u104 104),(R Z6210 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2930 49),(R Z6902 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4586,Z7684,(R Z294 u86 86)⟩,⟨Z1389,(R Z5656 u106 106),Z1389,Z1389⟩,⟨(R Z2162 u10 10),Z6448,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 Z3127 63),(R Z7028 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z573,Z4871,(R (R Z7852 u116 116) u118 118),Z573⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5801 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2348,(R Z6680 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3291 127),(R Z7127 u10 10),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5033 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1827,Z6054,Z1827,Z1827⟩,⟨(R u49 Z2551 49),(R Z6812 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3589,(R Z7247 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R Z7586 u118 118),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2028 u104 104),Z6250,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2981 26),Z6924,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4742 u76 76),Z7718,(R u79 Z334 79)⟩,⟨Z1427,Z5726,Z1427,Z1427⟩,⟨Z2236,Z6512,Z2236,Z2236⟩,⟨Z3177,(R (R Z7047 u10 10) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z4901,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5836,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2366,(R Z6720 u68 68),Z2366,Z2366⟩,⟨Z3351,(R Z7159 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5079 u22 22) u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6094 u118 118),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2668,(R Z6830 u68 68),Z2668,Z2668⟩,⟨Z3641,(R (R Z7284 u82 82) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4262 u22 22) u86 86),(R Z7632 u118 118),(R u1 Z199 1)⟩,⟨Z1277,(R (R Z5395 u22 22) u86 86),Z1277,Z1277⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6298,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3045 127),Z6978,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R (R Z4786 u22 22) u86 86),Z7747,Z406⟩,⟨Z1491,Z5758,Z1491,Z1491⟩,⟨(R u48 Z2254 48),(R Z6558 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3228 u118 118),(R Z7071 u10 10),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4981 u76 76),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1757,(R (R Z5964 u68 68) u82 82),Z1757,Z1757⟩,⟨(R u48 (R u40 Z2468 40) 48),(R (R Z6740 u10 10) u68 68),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3454,(R Z7179 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5149,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R Z6132 u10 10),Z1917,Z1917⟩,⟨(R Z2750 u118 118),(R Z6850 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3716,Z7343,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,Z7422,(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R (R Z5318 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z1938 40),(R Z6182 u82 82),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2852 127),(R Z6889 u10 10),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,Z4514,(R Z7658 u118 118),Z269⟩,⟨Z1343,Z5605,Z1343,Z1343⟩,⟨Z2137,Z6414,Z2137,Z2137⟩,⟨Z3101,Z7005,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z513 15),Z4857,(R Z7813 u118 118),(R u15 Z513 15)⟩,⟨Z1542,Z5787,Z1542,Z1542⟩,⟨(R Z2318 u47 47),Z6616,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3261 127),(R Z7114 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z720,(R Z5015 u76 76),Z720,Z720⟩,⟨Z1813,(R (R Z6024 u68 68) u118 118),Z1813,Z1813⟩,⟨(R u113 Z2538 113),(R Z6768 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,(R Z7234 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,Z7568,(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),(R (R Z5362 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6218 u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z6907 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4638,Z7689,(R Z298 u86 86)⟩,⟨Z1394,Z5708,Z1394,Z1394⟩,⟨(R Z2210 u47 47),Z6460,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3139 63),(R Z7032 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4876 u106 106),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R Z1627 u24 24),Z5810,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2352 48),(R Z6690 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3297 127),(R Z7133 u10 10),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5039 u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1831 40),Z6064,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2595 49),(R (R Z6816 u68 68) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3613,(R (R Z7255 u82 82) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7594 u116 116),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5380 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z2034 40),Z6260,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3002,Z6937,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),(R Z4746 u76 76),(R Z7725 u118 118),(R u79 Z343 79)⟩,⟨Z1447,(R Z5733 u106 106),Z1447,Z1447⟩,⟨Z2241,(R Z6524 u116 116),Z2241,Z2241⟩,⟨Z3200,(R (R (R Z7051 u10 10) u82 82) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5842 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2384,(R Z6726 u68 68),Z2384,Z2384⟩,⟨Z3359,(R Z7163 u10 10),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5083 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,(R (R Z6102 u10 10) u82 82),Z1886,Z1886⟩,⟨(R Z2673 u20 20),(R Z6835 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3649,(R (R Z7288 u82 82) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4270 u22 22) u86 86),Z7637,(R u1 Z207 1)⟩,⟨(R Z1285 u90 90),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2086,Z6312,Z2086,Z2086⟩,⟨(R u127 Z3056 127),Z6982,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4790 u22 22) u86 86),(R Z7760 u116 116),(R u65 Z437 65)⟩,⟨Z1497,Z5762,Z1497,Z1497⟩,⟨Z2258,Z6568,Z2258,Z2258⟩,⟨(R u63 Z3237 63),(R Z7095 u10 10),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R Z4985 u76 76),Z704,Z704⟩,⟨(R Z1762 u106 106),(R Z5980 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2514 49),(R (R (R Z6745 u10 10) u68 68) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,(R Z7184 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z917,Z5155,Z917,Z917⟩,⟨Z1922,(R Z6146 u10 10),Z1922,Z1922⟩,⟨(R Z2776 u22 22),(R Z6858 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3733,(R Z7351 u118 118),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7361,(R u1 Z4 1)⟩,⟨(R u84 Z948 84),Z5162,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1927 40),(R Z6156 u10 10),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z2814 63),(R Z6874 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4282 u22 22) u86 86),Z7642,(R u65 Z225 65)⟩,⟨(R u26 Z1292 26),(R (R Z5409 u22 22) u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2107,(R Z6338 u116 116),Z2107,Z2107⟩,⟨Z3068,(R Z6989 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4796 u22 22) u86 86),(R (R Z7766 u116 116) u118 118),(R u65 Z449 65)⟩,⟨Z1504,(R Z5768 u106 106),Z1504,Z1504⟩,⟨(R (R Z2289 u106 106) u112 112),Z6584,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7102 u10 10),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z709,(R Z5002 u76 76),Z709,Z709⟩,⟨Z1785,(R Z5994 u68 68),Z1785,Z1785⟩,⟨(R u113 Z2525 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,(R (R Z7199 u82 82) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3811,(R Z7431 u116 116),(R u65 Z28 65)⟩,⟨Z1069,(R (R Z5342 u22 22) u86 86),Z1069,Z1069⟩,⟨Z1943,(R Z6192 u82 82),Z1943,Z1943⟩,⟨(R u40 Z2873 40),(R Z6895 u10 10),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z275,Z4546,Z7677,Z275⟩,⟨Z1370,Z5615,Z1370,Z1370⟩,⟨Z2144,Z6432,Z2144,Z2144⟩,⟨Z3116,(R Z7013 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z531 15),Z4863,(R Z7843 u116 116),(R u15 Z531 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5793,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2340,Z6656,Z2340,Z2340⟩,⟨(R u63 Z3268 63),(R Z7119 u10 10),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5022 u76 76) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1819 40),(R Z6034 u82 82),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2544 49),(R Z6789 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3563,(R Z7239 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3880,(R Z7575 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 Z1162 88),(R (R Z5367 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2015,(R (R Z6228 u82 82) u118 118),Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6913 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4682,(R Z7695 u118 118),(R u15 Z314 15)⟩,⟨Z1401,Z5715,Z1401,Z1401⟩,⟨Z2218,Z6480,Z2218,Z2218⟩,⟨(R u127 Z3154 127),(R (R Z7038 u10 10) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4882,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1643 88),(R Z5822 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u48 Z2359 48),(R Z6706 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,(R (R Z7142 u10 10) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z753 79),(R Z5046 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1836 40),Z6080,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2610 49),(R Z6823 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R (R Z7263 u82 82) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4126 u22 22) u86 86),Z7611,(R Z162 u20 20)⟩,⟨(R u26 Z1238 26),(R (R Z5385 u22 22) u86 86),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6278,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6966,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u40 Z360 40),Z4758,(R (R Z7730 u116 116) u118 118),(R u40 Z360 40)⟩,⟨Z1478,Z5746,Z1478,Z1478⟩,⟨Z2246,Z6534,Z2246,Z2246⟩,⟨Z3216,(R Z7058 u10 10),Z3216,Z3216⟩⟩,⟨⟨Z679,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z679,Z679⟩,⟨Z1733,Z5854,Z1733,Z1733⟩,⟨(R Z2398 u112 112),(R (R Z6732 u10 10) u68 68),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3380,(R (R Z7168 u10 10) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z792 79),(R Z5131 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1900,(R Z6118 u10 10),Z1900,Z1900⟩,⟨(R u49 Z2713 49),(R Z6840 u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3668,Z7296,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R Z7390 u118 118),(R u1 Z9 1)⟩,⟨(R u84 Z952 84),(R Z5172 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,(R (R Z6164 u10 10) u118 118),Z1931,Z1931⟩,⟨(R u127 Z2837 127),(R (R Z6879 u68 68) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4301 u22 22) u86 86),Z7647,(R u65 Z233 65)⟩,⟨(R u26 Z1299 26),(R (R Z5416 u22 22) u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2122,Z6346,Z2122,Z2122⟩,⟨Z3087,Z6995,Z3087,Z3087⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4808,(R Z7784 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1512 26),(R Z5773 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6594 u118 118),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),(R Z7106 u10 10),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z713,(R Z5006 u76 76),Z713,Z713⟩,⟨Z1797,(R Z6006 u68 68),Z1797,Z1797⟩,⟨(R u113 Z2529 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,(R Z7217 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7450 u116 116),(R u65 Z32 65)⟩,⟨(R Z1074 u86 86),(R (R Z5352 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1959,(R Z6200 u82 82),Z1959,Z1959⟩,⟨(R u49 Z2921 49),(R (R Z6899 u10 10) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z286,Z4566,Z7681,Z286⟩,⟨Z1381,(R Z5625 u106 106),Z1381,Z1381⟩,⟨Z2153,(R Z6442 u118 118),Z2153,Z2153⟩,⟨(R Z3121 u116 116),(R Z7024 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z4868,(R Z7847 u116 116),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5797 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2344,(R Z6668 u118 118),Z2344,Z2344⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7124 u10 10),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5027 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1824 40),Z6042,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2548 49),(R Z6807 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,(R Z7244 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3911 u22 22) u86 86),Z7583,(R u1 Z91 1)⟩,⟨Z1181,(R (R Z5372 u22 22) u86 86),Z1181,Z1181⟩,⟨(R Z2024 u104 104),Z6242,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2968,Z6919,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z320 15),(R Z4738 u76 76),Z7708,(R u15 Z320 15)⟩,⟨(R u26 Z1410 26),Z5723,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2229,(R Z6488 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R (R Z7043 u10 10) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4891,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u88 Z1649 88),Z5829,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 Z2363 48),(R (R Z6714 u68 68) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3325,(R (R Z7150 u10 10) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5076 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6088,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2635 113),(R (R Z6827 u68 68) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,(R Z7278 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4170,Z7629,(R Z167 u20 20)⟩,⟨Z1247,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1247,Z1247⟩,⟨(R u40 Z2046 40),(R Z6288 u118 118),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3024 63),Z6972,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4763,Z7743,(R u88 Z382 88)⟩,⟨Z1482,(R Z5754 u106 106),Z1482,Z1482⟩,⟨Z2251,Z6548,Z2251,Z2251⟩,⟨(R Z3225 u118 118),(R (R Z7066 u10 10) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z693 u10 10),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1750,(R (R Z5958 u10 10) u68 68),Z1750,Z1750⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6737 u10 10) u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,(R (R Z7172 u10 10) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5146,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z6126 u10 10),Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R (R Z6845 u68 68) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3703,Z7327,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R Z7397 u118 118),(R u65 Z20 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z5190,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R u40 Z1935 40),(R Z6172 u82 82),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2847 127),(R (R Z6884 u10 10) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,(R (R Z4308 u22 22) u86 86),Z7651,Z244⟩,⟨(R u26 (R Z1311 u10 10) 26),Z5599,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R Z2133 u106 106),Z6406,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3096,(R Z6999 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4850,Z7808,(R (R Z510 u90 90) u106 106)⟩,⟨Z1529,Z5780,Z1529,Z1529⟩,⟨Z2302,Z6608,Z2302,Z2302⟩,⟨(R u127 Z3258 127),(R Z7110 u10 10),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z717,(R Z5012 u76 76),Z717,Z717⟩,⟨Z1808,(R (R Z6018 u68 68) u116 116),Z1808,Z1808⟩,⟨(R u113 Z2534 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3521,(R Z7227 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7483 u116 116),(R u1 Z38 1)⟩,⟨Z1142,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1142,Z1142⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6212 u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z6904 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z295,Z4610,(R (R Z7685 u116 116) u118 118),Z295⟩,⟨Z1390,(R Z5665 u106 106),Z1390,Z1390⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7029 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z585,Z4873,Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5804,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2349 48),(R Z6682 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3292 127),(R Z7128 u10 10),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5034 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,Z6058,Z1828,Z1828⟩,⟨(R u113 Z2575 113),(R Z6813 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,(R Z7248 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,Z7587,(R u1 Z104 1)⟩,⟨(R u88 Z1216 88),(R (R Z5376 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2029,Z6252,Z2029,Z2029⟩,⟨(R u26 Z2984 26),Z6928,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4743 u76 76),(R Z7720 u116 116),(R u79 Z335 79)⟩,⟨(R u84 Z1429 84),Z5729,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2237,Z6514,Z2237,Z2237⟩,⟨Z3194,(R (R Z7048 u10 10) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4902,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2367,(R Z6721 u68 68),Z2367,Z2367⟩,⟨Z3352,(R (R Z7160 u10 10) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5080 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6096 u118 118),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2670 u20 20),(R Z6831 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3642,(R (R Z7285 u82 82) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4263 u22 22) u86 86),Z7633,(R u1 Z200 1)⟩,⟨Z1280,(R (R Z5396 u22 22) u86 86),Z1280,Z1280⟩,⟨(R u40 Z2053 40),Z6300,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3049 127),(R Z6979 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4787 u22 22) u86 86),(R Z7757 u118 118),(R u1 Z424 1)⟩,⟨Z1494,Z5759,Z1494,Z1494⟩,⟨(R u48 Z2255 48),(R Z6560 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3229 u118 118),(R Z7077 u10 10),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4982 u76 76),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1759 u106 106),(R Z5968 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6742 u10 10) u68 68),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3456,(R Z7180 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5150 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1918,(R Z6136 u10 10),Z1918,Z1918⟩,⟨Z2767,(R Z6851 u68 68),Z2767,Z2767⟩,⟨Z3718,Z7348,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,Z7423,(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R (R Z5322 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z1939 40),(R Z6184 u82 82),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2855,(R Z6890 u10 10),Z2855,Z2855⟩⟩,⟨⟨(R Z270 u22 22),(R Z4526 u106 106),Z7662,(R Z270 u22 22)⟩,⟨Z1355,Z5606,Z1355,Z1355⟩,⟨Z2138,Z6416,Z2138,Z2138⟩,⟨Z3107,(R Z7006 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z517 15),Z4859,(R (R Z7815 u116 116) u118 118),(R u15 Z517 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5788,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2319 u47 47),(R Z6618 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3263 127),(R (R Z7115 u10 10) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z721,(R Z5018 u76 76),Z721,Z721⟩,⟨Z1814,(R Z6026 u68 68),Z1814,Z1814⟩,⟨(R u113 Z2540 113),(R (R Z6777 u68 68) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3538,(R (R Z7235 u82 82) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7569,(R u1 Z45 1)⟩,⟨(R u88 Z1156 88),(R (R Z5363 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,(R Z6220 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z6908 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4653 u106 106),Z7691,(R Z299 u86 86)⟩,⟨(R u26 Z1395 26),Z5709,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2211 u47 47),Z6464,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3140 63),(R (R Z7034 u116 116) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z590,Z4877,Z590,Z590⟩,⟨(R Z1628 u24 24),Z5814,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2353,(R Z6692 u116 116),Z2353,Z2353⟩,⟨(R u127 Z3299 127),(R (R Z7134 u10 10) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5040 u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1832,Z6066,Z1832,Z1832⟩,⟨(R u49 Z2596 49),(R Z6817 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3614,(R Z7256 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7595 u118 118),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R (R Z5381 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6262,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z3012 u106 106),(R Z6943 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4748 u76 76),Z7726,(R u79 Z344 79)⟩,⟨Z1452,(R Z5736 u106 106),Z1452,Z1452⟩,⟨Z2242,(R Z6526 u118 118),Z2242,Z2242⟩,⟨Z3203,(R (R Z7052 u10 10) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5844 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2394,(R Z6727 u68 68),Z2394,Z2394⟩,⟨Z3372,(R (R Z7164 u10 10) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5085 u22 22) u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1892,(R (R Z6104 u10 10) u82 82),Z1892,Z1892⟩,⟨Z2700,(R (R Z6836 u68 68) u116 116),Z2700,Z2700⟩,⟨Z3651,(R Z7289 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4274 u22 22) u86 86),Z7638,(R u1 Z211 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2090,Z6318,Z2090,Z2090⟩,⟨(R u127 Z3057 127),Z6983,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4791 u22 22) u86 86),(R Z7761 u118 118),(R u65 Z440 65)⟩,⟨Z1499,Z5763,Z1499,Z1499⟩,⟨(R u48 Z2259 48),Z6570,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3238 63),(R Z7096 u10 10),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,(R Z4988 u76 76),Z705,Z705⟩,⟨(R Z1763 u106 106),(R Z5982 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2515 49),(R (R (R Z6746 u10 10) u68 68) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R (R Z7185 u82 82) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z934,Z5156,Z934,Z934⟩,⟨Z1923,(R Z6148 u10 10),Z1923,Z1923⟩,⟨(R Z2777 u22 22),(R (R Z6860 u68 68) u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3735,Z7352,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7375 u118 118),(R u1 Z6 1)⟩,⟨(R u84 Z949 84),Z5164,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1928 40),(R (R Z6158 u10 10) u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z2815 63),(R (R Z6875 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4286 u22 22) u86 86) u106 106),Z7643,(R u65 Z226 65)⟩,⟨(R u26 Z1293 26),(R (R Z5410 u22 22) u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2108,(R Z6340 u116 116),Z2108,Z2108⟩,⟨Z3071,(R Z6990 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4797 u22 22) u86 86),(R Z7767 u116 116),(R u65 Z450 65)⟩,⟨(R u26 Z1506 26),(R Z5769 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6588,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7103 u10 10),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z710,(R Z5003 u76 76),Z710,Z710⟩,⟨Z1788,(R Z5996 u68 68),Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R (R Z7200 u82 82) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,Z7434,(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1944,(R Z6194 u82 82),Z1944,Z1944⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6896 u10 10),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z277,Z4553,Z7678,Z277⟩,⟨Z1371,Z5617,Z1371,Z1371⟩,⟨Z2147,Z6436,Z2147,Z2147⟩,⟨(R Z3118 u116 116),(R Z7014 u118 118),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4865,(R Z7844 u118 118),(R u79 Z550 79)⟩,⟨Z1553,Z5794,Z1553,Z1553⟩,⟨Z2341,Z6658,Z2341,Z2341⟩,⟨(R u63 Z3269 63),(R Z7120 u10 10),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5023 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,(R Z6036 u82 82),Z1821,Z1821⟩,⟨(R u49 Z2545 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3564,(R Z7240 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R Z7576 u118 118),Z88⟩,⟨(R u88 Z1165 88),(R (R Z5368 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2016,(R Z6230 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4698,Z7696,(R u15 Z315 15)⟩,⟨Z1404,Z5716,Z1404,Z1404⟩,⟨Z2219,(R Z6482 u116 116),Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R (R Z7040 u10 10) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4884 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1645,Z5823,Z1645,Z1645⟩,⟨(R u48 Z2360 48),(R Z6708 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,(R (R Z7143 u10 10) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R Z5050 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1837 40),Z6082,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2632 113),(R Z6824 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R Z7268 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4146,Z7623,(R Z164 u20 20)⟩,⟨(R u26 Z1239 26),(R (R Z5387 u22 22) u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u40 Z2042 40),Z6280,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6968 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z364,Z4760,(R Z7731 u116 116),Z364⟩,⟨Z1479,Z5750,Z1479,Z1479⟩,⟨(R u48 Z2247 48),Z6536,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3219,(R Z7062 u10 10),Z3219,Z3219⟩⟩,⟨⟨Z686,(R (R (R Z4946 u22 22) u76 76) u86 86),Z686,Z686⟩,⟨Z1735,(R Z5942 u116 116),Z1735,Z1735⟩,⟨(R Z2399 u106 106),(R (R Z6733 u10 10) u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3397,(R Z7169 u10 10),Z3397,Z3397⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5138,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1901,(R Z6120 u10 10),Z1901,Z1901⟩,⟨(R u49 Z2719 49),(R Z6842 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R Z7304 u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R Z7393 u118 118),(R u1 Z12 1)⟩,⟨(R u84 Z953 84),(R Z5173 u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1932,(R Z6166 u10 10),Z1932,Z1932⟩,⟨(R u127 Z2840 127),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4302 u22 22) u86 86),Z7648,(R u65 Z237 65)⟩,⟨(R u26 Z1301 26),(R (R Z5417 u22 22) u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2125,Z6348,Z2125,Z2125⟩,⟨Z3091,Z6996,Z3091,Z3091⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4827,(R Z7788 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1513 26),Z5776,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2295,(R Z6596 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R Z7107 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z714,(R Z5009 u76 76),Z714,Z714⟩,⟨Z1798,(R Z6008 u68 68),Z1798,Z1798⟩,⟨(R u113 Z2530 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R Z7222 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7457,(R u65 Z34 65)⟩,⟨Z1075,(R (R Z5353 u22 22) u86 86),Z1075,Z1075⟩,⟨Z1968,(R Z6202 u82 82),Z1968,Z1968⟩,⟨(R u49 Z2927 49),(R Z6900 u10 10),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z288,Z4568,(R Z7682 u116 116),Z288⟩,⟨Z1382,Z5630,Z1382,Z1382⟩,⟨Z2157,(R Z6444 u118 118),Z2157,Z2157⟩,⟨(R Z3122 u116 116),Z7026,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4869 u106 106),(R Z7848 u118 118),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5799 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2345,Z6670,Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R (R Z7125 u10 10) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5029 u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1825 40),Z6050,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2549 49),(R Z6808 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R (R Z7245 u82 82) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3986 u22 22) u86 86),Z7584,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5373 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2025 u104 104),Z6244,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2977,Z6921,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),(R Z4740 u76 76),(R Z7709 u116 116),(R u79 Z328 79)⟩,⟨Z1413,Z5724,Z1413,Z1413⟩,⟨Z2230,Z6494,Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R (R Z7044 u10 10) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4895,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1650 88),Z5831,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 Z2364 48),(R Z6718 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R Z7151 u10 10),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5077 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6090 u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2636 113),(R Z6828 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3637,(R (R Z7280 u82 82) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z194,Z4178,(R (R Z7630 u116 116) u118 118),Z194⟩,⟨Z1273,(R (R Z5392 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6290,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u63 Z3025 63),Z6973,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4765,Z7744,(R u88 Z393 88)⟩,⟨Z1483,Z5755,Z1483,Z1483⟩,⟨Z2252,Z6552,Z2252,Z2252⟩,⟨Z3226,(R Z7067 u10 10),Z3226,Z3226⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1751,(R (R Z5960 u10 10) u68 68),Z1751,Z1751⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6738 u10 10) u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R Z7177 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5147,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z6128 u10 10),Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R (R Z6846 u68 68) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3708,(R Z7330 u118 118),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,Z7411,(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5315 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u40 Z1936 40),(R Z6174 u82 82),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2849 127),(R Z6885 u10 10),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,(R (R Z4310 u22 22) u86 86),Z7655,Z247⟩,⟨(R u26 (R Z1314 u10 10) 26),Z5600,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R Z2134 u106 106),Z6408,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3097,Z7000,Z3097,Z3097⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4852 u106 106),(R Z7810 u118 118),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1530,Z5782,Z1530,Z1530⟩,⟨Z2312,Z6610,Z2312,Z2312⟩,⟨(R u127 Z3259 127),(R Z7112 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,(R Z5013 u76 76),Z718,Z718⟩,⟨Z1809,(R (R Z6020 u68 68) u116 116),Z1809,Z1809⟩,⟨(R u113 Z2536 113),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3524,(R Z7228 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R (R Z7486 u116 116) u118 118),(R u1 Z39 1)⟩,⟨(R Z1150 u24 24),(R (R Z5360 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6214 u82 82),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6905 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4621 u106 106),(R Z7686 u116 116),(R Z296 u86 86)⟩,⟨Z1392,Z5674,Z1392,Z1392⟩,⟨Z2191,Z6456,Z2191,Z2191⟩,⟨(R u63 Z3137 63),Z7030,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z587 u10 10),Z4874,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5805,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2350 48),(R Z6684 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3294 127),(R Z7131 u10 10),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5036 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1829 40),Z6060,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6814 u68 68),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3593,(R Z7249 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,Z7588,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5377 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6254,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2986,(R Z6930 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4744 u76 76) u106 106),Z7722,(R u79 Z340 79)⟩,⟨(R u84 Z1438 84),Z5730,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2238,Z6520,Z2238,Z2238⟩,⟨Z3195,(R (R Z7049 u10 10) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,(R Z6722 u68 68),Z2382,Z2382⟩,⟨Z3353,(R (R Z7161 u10 10) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R Z2671 u20 20),(R Z6833 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3644,(R Z7286 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4266 u22 22) u86 86),Z7634,(R u1 Z201 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z6980 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4788 u22 22) u86 86),Z7758,(R u1 Z426 1)⟩,⟨Z1495,Z5760,Z1495,Z1495⟩,⟨Z2256,(R Z6564 u118 118),Z2256,Z2256⟩,⟨(R u63 Z3232 63),(R (R Z7079 u10 10) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,(R Z4983 u76 76),Z702,Z702⟩,⟨(R Z1760 u106 106),(R Z5970 u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2509 49),(R (R Z6743 u10 10) u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R Z7182 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5152,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1919,(R Z6138 u10 10),Z1919,Z1919⟩,⟨Z2774,(R (R Z6853 u68 68) u116 116),Z2774,Z2774⟩,⟨Z3719,Z7349,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,Z7424,(R u65 Z25 65)⟩,⟨Z1063,(R (R Z5324 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u40 Z1940 40),(R Z6186 u82 82),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2859,(R Z6891 u10 10),Z2859,Z2859⟩⟩,⟨⟨(R Z271 u22 22),Z4530,(R Z7664 u116 116),(R Z271 u22 22)⟩,⟨Z1356,Z5608,Z1356,Z1356⟩,⟨Z2139,Z6426,Z2139,Z2139⟩,⟨Z3109,(R Z7007 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z518 15),Z4860,(R Z7817 u118 118),(R u15 Z518 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5789 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2326,(R Z6620 u116 116),Z2326,Z2326⟩,⟨Z3264,(R (R Z7116 u10 10) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z722,(R Z5019 u76 76),Z722,Z722⟩,⟨Z1815,(R Z6028 u68 68),Z1815,Z1815⟩,⟨Z2541,(R Z6781 u68 68),Z2541,Z2541⟩,⟨Z3539,(R (R Z7236 u82 82) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7572,(R u65 Z66 65)⟩,⟨(R u88 Z1158 88),(R (R Z5364 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1978 40),(R (R Z6222 u82 82) u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2952 113),(R Z6909 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R Z4654 u106 106),Z7692,Z300⟩,⟨(R u26 Z1397 26),(R Z5710 u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2212 u47 47),Z6472,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3151 127),(R Z7035 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4878,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1629,(R Z5817 u106 106),Z1629,Z1629⟩,⟨Z2355,(R Z6696 u118 118),Z2355,Z2355⟩,⟨(R Z3316 u112 112),(R (R Z7135 u10 10) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5041 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1833,Z6068,Z1833,Z1833⟩,⟨(R u49 Z2597 49),(R Z6818 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3615,(R Z7257 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u76 76),Z7596,(R u65 Z130 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5382 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6264,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z3013 u90 90),Z6959,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4749 u76 76),(R Z7727 u116 116),(R u79 Z346 79)⟩,⟨Z1465,(R Z5737 u106 106),Z1465,Z1465⟩,⟨(R u48 Z2243 48),(R Z6528 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3209,(R Z7053 u10 10),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6728 u68 68) u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3373,(R (R Z7165 u10 10) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5086 u22 22) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1894,(R Z6106 u10 10),Z1894,Z1894⟩,⟨(R u49 Z2701 49),(R (R Z6837 u68 68) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3661,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4276 u22 22) u86 86),Z7639,(R u1 Z212 1)⟩,⟨Z1287,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1287,Z1287⟩,⟨Z2095,Z6328,Z2095,Z2095⟩,⟨(R u127 Z3061 127),Z6984,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4792 u22 22) u86 86) u106 106),Z7762,(R u65 Z441 65)⟩,⟨Z1500,Z5765,Z1500,Z1500⟩,⟨(R u48 Z2260 48),Z6572,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7097 u10 10),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z706,(R Z4989 u76 76),Z706,Z706⟩,⟨Z1765,(R Z5986 u68 68),Z1765,Z1765⟩,⟨(R u49 Z2518 49),(R (R Z6747 u10 10) u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R (R Z7186 u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R Z938 u20 20),Z5157,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,(R Z6150 u10 10),Z1924,Z1924⟩,⟨(R Z2778 u22 22),(R Z6869 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3741,Z7354,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7376,(R u1 Z7 1)⟩,⟨(R u84 Z950 84),Z5169,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1929,(R (R Z6160 u10 10) u116 116),Z1929,Z1929⟩,⟨(R u63 Z2826 63),(R (R Z6876 u68 68) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4290 u22 22) u86 86),Z7644,(R u65 Z227 65)⟩,⟨(R u26 Z1295 26),(R (R Z5411 u22 22) u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2109,(R Z6342 u118 118),Z2109,Z2109⟩,⟨Z3085,Z6991,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4798 u22 22) u86 86),(R Z7768 u118 118),(R u65 Z452 65)⟩,⟨(R u26 Z1507 26),(R Z5771 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6590 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R (R Z7104 u10 10) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z711,(R Z5004 u76 76),Z711,Z711⟩,⟨Z1789,(R Z5998 u68 68),Z1789,Z1789⟩,⟨(R u113 Z2527 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,(R Z7215 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,Z7439,(R u65 Z30 65)⟩,⟨(R Z1071 u86 86),(R (R Z5349 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1955,(R Z6196 u82 82),Z1955,Z1955⟩,⟨Z2912,(R Z6897 u10 10),Z2912,Z2912⟩⟩,⟨⟨Z282,Z4554,(R Z7679 u116 116),Z282⟩,⟨Z1375,Z5619,Z1375,Z1375⟩,⟨Z2148,(R Z6438 u116 116),Z2148,Z2148⟩,⟨(R Z3119 u116 116),Z7015,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),Z4866,Z7845,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5795,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2342,Z6660,Z2342,Z2342⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7122 u10 10),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5024 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1822,Z6038,Z1822,Z1822⟩,⟨(R u49 Z2546 49),(R Z6792 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3566,(R Z7242 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,Z7577,(R u1 Z89 1)⟩,⟨Z1167,(R (R Z5370 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2019,(R Z6232 u82 82),Z2019,Z2019⟩,⟨Z2961,(R (R Z6915 u82 82) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z317 15),(R Z4733 u76 76),(R Z7702 u116 116),(R u15 Z317 15)⟩,⟨(R u26 Z1406 26),Z5717,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2223,(R Z6484 u116 116),Z2223,Z2223⟩,⟨(R u127 Z3163 127),(R (R Z7041 u10 10) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4886 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1646 88),Z5825,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u48 Z2361 48),(R Z6710 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,(R Z7144 u10 10),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z755 79),(R Z5054 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1838,Z6084,Z1838,Z1838⟩,⟨(R u113 Z2633 113),(R Z6825 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R (R Z7269 u82 82) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4150,(R Z7624 u116 116),(R Z165 u20 20)⟩,⟨(R u26 Z1241 26),(R (R Z5388 u22 22) u86 86),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6282 u116 116),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3018,Z6970,Z3018,Z3018⟩⟩,⟨⟨(R u40 Z366 40),(R Z4761 u106 106),Z7736,(R u40 Z366 40)⟩,⟨Z1480,Z5751,Z1480,Z1480⟩,⟨(R u48 Z2248 48),Z6538,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3222,(R Z7063 u10 10),Z3222,Z3222⟩⟩,⟨⟨Z691,(R (R (R Z4947 u22 22) u76 76) u86 86),Z691,Z691⟩,⟨Z1736,(R Z5954 u68 68),Z1736,Z1736⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6735 u10 10) u68 68),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3432,(R (R (R Z7170 u10 10) u116 116) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z811,Z5139,Z811,Z811⟩,⟨Z1905,(R Z6122 u10 10),Z1905,Z1905⟩,⟨(R u113 Z2738 113),(R Z6843 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3690,Z7321,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,Z7394,(R u1 Z18 1)⟩,⟨Z969,(R Z5177 u106 106),Z969,Z969⟩,⟨Z1933,(R Z6168 u10 10),Z1933,Z1933⟩,⟨(R u127 Z2841 127),(R (R Z6882 u68 68) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4303 u22 22) u86 86),(R Z7649 u116 116),(R u65 Z238 65)⟩,⟨(R u26 Z1303 26),Z5589,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2130 u106 106),Z6402,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3094,Z6997,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4836,(R Z7792 u118 118),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1516,Z5777,Z1516,Z1516⟩,⟨Z2300,Z6598,Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R Z7108 u10 10),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z715,(R Z5010 u76 76),Z715,Z715⟩,⟨Z1799,(R Z6014 u68 68),Z1799,Z1799⟩,⟨(R u113 Z2531 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,(R Z7223 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7465 u116 116),Z35⟩,⟨Z1129,(R (R Z5354 u22 22) u86 86),Z1129,Z1129⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6204 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2929 49),(R Z6901 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z291,Z4578,(R Z7683 u118 118),Z291⟩,⟨Z1388,Z5650,Z1388,Z1388⟩,⟨(R Z2159 u10 10),Z6446,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3123 u116 116),Z7027,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z562 u76 76),Z4870,(R (R Z7849 u116 116) u118 118),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5800 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2347,Z6676,Z2347,Z2347⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7126 u10 10) u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5030 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1826,Z6052,Z1826,Z1826⟩,⟨(R u49 Z2550 49),(R Z6809 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,(R (R Z7246 u82 82) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3987 u22 22) u86 86),(R Z7585 u116 116),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5374 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2027 u104 104),Z6248,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2978 26),Z6922,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4741 u76 76),(R Z7710 u118 118),(R u79 Z331 79)⟩,⟨(R u84 Z1425 84),(R Z5725 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2235,Z6500,Z2235,Z2235⟩,⟨Z3175,(R (R Z7045 u10 10) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),Z4897,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1655,Z5835,Z1655,Z1655⟩,⟨Z2365,(R Z6719 u68 68),Z2365,Z2365⟩,⟨Z3327,(R Z7158 u10 10),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5078 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6092 u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z2645 u116 116),(R Z6829 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3639,(R Z7283 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4254 u22 22) u86 86),(R Z7631 u116 116),(R u1 Z195 1)⟩,⟨Z1274,(R (R Z5394 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6292,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u63 Z3037 63),Z6977,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4784 u22 22) u86 86),(R Z7746 u118 118),(R (R Z401 u68 68) u104 104)⟩,⟨Z1490,Z5756,Z1490,Z1490⟩,⟨(R u48 Z2253 48),Z6556,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3227 u118 118),(R Z7070 u10 10),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z695,(R Z4980 u76 76),Z695,Z695⟩,⟨Z1754,(R (R Z5962 u68 68) u82 82),Z1754,Z1754⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z6739 u10 10) u68 68),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3452,(R Z7178 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5148,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z6130 u10 10),Z1913,Z1913⟩,⟨(R u113 Z2745 113),(R Z6847 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3710,Z7331,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,Z7412,(R u65 Z22 65)⟩,⟨Z1038,(R (R Z5317 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u40 Z1937 40),(R Z6176 u82 82),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2850 127),(R Z6888 u10 10),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z262,Z4502,(R Z7657 u116 116),Z262⟩,⟨Z1341,(R Z5601 u106 106),Z1341,Z1341⟩,⟨Z2135,Z6410,Z2135,Z2135⟩,⟨Z3100,Z7001,Z3100,Z3100⟩⟩,⟨⟨Z512,Z4856,(R Z7812 u116 116),Z512⟩,⟨Z1536,Z5786,Z1536,Z1536⟩,⟨Z2313,Z6612,Z2313,Z2313⟩,⟨(R u127 Z3260 127),(R Z7113 u10 10),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,(R (R Z5014 u76 76) u106 106),Z719,Z719⟩,⟨Z1812,(R (R Z6022 u68 68) u118 118),Z1812,Z1812⟩,⟨(R u113 Z2537 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3525,(R Z7233 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7567,(R u1 Z41 1)⟩,⟨(R Z1153 u24 24),(R (R Z5361 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1975 u118 118),(R Z6216 u82 82),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2943 113),(R Z6906 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z297 u86 86),Z4637,(R Z7687 u118 118),(R Z297 u86 86)⟩,⟨Z1393,(R Z5692 u106 106),Z1393,Z1393⟩,⟨Z2203,Z6458,Z2203,Z2203⟩,⟨(R u63 Z3138 63),(R Z7031 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z588 u10 10),Z4875,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1606,Z5808,Z1606,Z1606⟩,⟨(R u48 Z2351 48),Z6688,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3295 127),(R Z7132 u10 10),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5037 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1830 40),Z6062,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2594,(R (R Z6815 u68 68) u116 116),Z2594,Z2594⟩,⟨Z3595,(R (R Z7254 u82 82) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4050 u76 76),Z7592,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5379 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2033 40),Z6256,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2992,Z6931,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),(R Z4745 u76 76),(R Z7724 u116 116),(R u79 Z341 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5732 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2240,(R Z6522 u116 116),Z2240,Z2240⟩,⟨Z3197,(R (R (R Z7050 u10 10) u82 82) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),(R Z4910 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5841 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2383,(R Z6725 u68 68),Z2383,Z2383⟩,⟨Z3357,(R Z7162 u10 10),Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z5082 u22 22) u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1874,Z6100,Z1874,Z1874⟩,⟨(R Z2672 u20 20),(R Z6834 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3645,(R (R Z7287 u82 82) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4267 u22 22) u86 86),Z7635,(R u1 Z206 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨(R u127 Z3051 127),Z6981,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4789 u22 22) u86 86),Z7759,(R u65 Z434 65)⟩,⟨Z1496,(R Z5761 u106 106),Z1496,Z1496⟩,⟨Z2257,Z6566,Z2257,Z2257⟩,⟨(R u63 Z3233 63),(R Z7081 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z703,(R (R Z4984 u76 76) u106 106),Z703,Z703⟩,⟨Z1761,(R Z5978 u68 68),Z1761,Z1761⟩,⟨(R u49 Z2510 49),(R (R Z6744 u10 10) u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,(R Z7183 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5154,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1920,(R Z6140 u10 10),Z1920,Z1920⟩,⟨(R Z2775 u22 22),(R (R Z6854 u68 68) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3722,(R Z7350 u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,Z7426,(R u65 Z26 65)⟩,⟨Z1064,(R (R Z5340 u22 22) u86 86),Z1064,Z1064⟩,⟨Z1941,(R Z6188 u82 82),Z1941,Z1941⟩,⟨Z2870,(R Z6892 u10 10),Z2870,Z2870⟩⟩,⟨⟨(R Z272 u22 22),Z4534,(R Z7665 u118 118),(R Z272 u22 22)⟩,⟨Z1364,(R Z5610 u106 106),Z1364,Z1364⟩,⟨Z2141,Z6428,Z2141,Z2141⟩,⟨Z3110,Z7008,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R Z4861 u106 106),(R Z7835 u118 118),(R u15 Z519 15)⟩,⟨(R Z1550 u86 86),Z5790,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2329,(R Z6622 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3265 63),(R Z7117 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z723,(R Z5020 u76 76),Z723,Z723⟩,⟨Z1817,(R Z6030 u10 10),Z1817,Z1817⟩,⟨(R u49 Z2542 49),(R Z6782 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R Z7237 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,Z7573,(R u65 Z68 65)⟩,⟨(R u88 Z1159 88),(R (R Z5365 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1983 40),(R (R Z6224 u82 82) u116 116),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2953 113),(R Z6911 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4662 u106 106),Z7693,(R u15 Z308 15)⟩,⟨(R u26 Z1398 26),Z5712,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2214 u47 47),Z6474,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3152 127),(R Z7036 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4880,Z618,Z618⟩,⟨(R Z1630 u24 24),(R Z5818 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2357,(R (R Z6702 u116 116) u118 118),Z2357,Z2357⟩,⟨Z3317,(R Z7136 u10 10),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R Z5044 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,Z6070,Z1834,Z1834⟩,⟨(R u49 Z2598 49),(R Z6819 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3616,(R Z7261 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4082 u76 76),(R Z7602 u116 116),(R Z139 u68 68)⟩,⟨Z1235,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6272,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6960,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z349,(R (R Z4752 u22 22) u86 86),(R Z7728 u118 118),Z349⟩,⟨Z1470,Z5740,Z1470,Z1470⟩,⟨Z2244,Z6530,Z2244,Z2244⟩,⟨Z3210,(R Z7055 u10 10),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5850 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6729 u68 68) u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3375,(R Z7166 u10 10),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5087 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1896,(R Z6108 u10 10),Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R Z6838 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,(R (R Z7291 u82 82) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4278 u22 22) u86 86),(R Z7640 u116 116),(R u1 Z213 1)⟩,⟨(R u26 Z1289 26),(R (R Z5403 u22 22) u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2102,Z6330,Z2102,Z2102⟩,⟨(R u127 Z3062 127),Z6987,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4793 u22 22) u86 86),(R Z7763 u116 116),(R u65 Z446 65)⟩,⟨(R u26 Z1501 26),Z5766,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u48 Z2261 48),Z6578,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3248 127),(R Z7098 u10 10),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z707,(R Z4991 u76 76),Z707,Z707⟩,⟨Z1782,(R Z5990 u68 68),Z1782,Z1782⟩,⟨(R u49 Z2520 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3467,(R Z7191 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z940 u20 20),(R Z5158 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1925 40),(R Z6152 u10 10),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2779 u22 22),(R (R Z6871 u68 68) u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3756,Z7357,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31936 ok31936)
