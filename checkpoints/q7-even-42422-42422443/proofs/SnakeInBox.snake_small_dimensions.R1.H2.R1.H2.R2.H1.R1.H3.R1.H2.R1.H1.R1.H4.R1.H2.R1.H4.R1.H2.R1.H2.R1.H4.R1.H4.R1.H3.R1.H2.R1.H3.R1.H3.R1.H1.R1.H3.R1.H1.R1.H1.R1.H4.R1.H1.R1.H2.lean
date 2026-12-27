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
private def s27644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 16040452239) (lf 9297978763947629002798) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 97859890610184) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306159701) (lf 972880879511109668) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1171471) (lf 112161125466188) (lf 1171471) (lf 1171471)) (node (lf 66524816023577) (lf 963875879145603136) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002144061472918) (lf 93461307228172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 7969876243231931924530) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330573028832560988168) (lf 900799095949033488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806492703664705568800) (lf 9150666042126304673878) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718556701) (lf 909835981346619404) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 9002983994349209714758) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214797329) (lf 981894675969933336) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 122606955855914) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044900) (lf 103364025974844) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3547567))) (node (node (node (lf 1335435) (lf 981874338628845584) (lf 1335435) (lf 1335435)) (node (lf 92487031319406406267060242) (lf 9298122879135705120814) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7583932433) (lf 891810587452260360) (lf 7583932433) (lf 7583932433)) (node (lf 8121147507) (lf 111057922768932) (lf 8121147507) (lf 8121147507))) (node (node (lf 7600842263877932630150) (lf 900799095143333904) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109995) (lf 9150512912042392404040) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 882796790993436684) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792886373586534460) (lf 882806689014251576) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 9298086833846011674640) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 14966489100) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 120953259130892) (lf 1056857) (lf 1056857)) (node (lf 3293449) (lf 1098997064119681112) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 1135020364117164056) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 1004413780866187334) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 990910675210174552) (lf 15772246187) (lf 15772246187)) (lf 3490127))) (node (node (node (lf 2617319431) (lf 927831143905607708) (lf 2617319431) (lf 2617319431)) (node (lf 4094107685) (lf 8855364996966898057270) (lf 4094107685) (lf 4094107685)) (node (lf 981902380672499858) (lf 107759119400968) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393833) (lf 6936777503711955402790) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 9297861653864642740240) (lf 12013723795) (lf 12013723795)) (node (lf 532541) (lf 9150512914241415659596) (lf 532541) (lf 532541)) (node (lf 50033349713947) (lf 1098971775351734284) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056831) (lf 882808888305942588) (lf 1056831) (lf 1056831))) (node (node (lf 121508719763613) (lf 1080949679992307736) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630687948871) (lf 134155384815628) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990891) (lf 120956211920932) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 3959808043) (lf 7379535384781250838556) (lf 3959808043) (lf 3959808043)) (node (lf 5167996941) (lf 122610042863704) (lf 5167996941) (lf 5167996941)) (node (lf 7449731119) (lf 91266444738596) (lf 7449731119) (lf 7449731119)) (lf 3490145))) (node (node (node (lf 9740205143287027277828) (lf 900827140072210486) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 135801968320663) (lf 9150666026733141884986) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9932406796) (lf 1761367) (lf 1761367)) (node (lf 141303956054201) (lf 882798992701292586) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838675991) (lf 8043600150440423374864) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898730652) (lf 1080977167783460942) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6241869909) (lf 101162317971468) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 9002920942854914785348) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 918836583665713176) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 122606955348004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 882803393432158258) (lf 6778560549) (lf 6778560549)) (lf 3424565)) (node (node (lf 7315365925) (lf 9298059818845317169180) (lf 7315365925) (lf 7315365925)) (node (lf 59929625468941) (lf 118753161478152) (lf 59929625468941) (lf 59929625468941)) (node (lf 1990771) (lf 972875381952888868) (lf 1990771) (lf 1990771)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 900815588623450158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 108856349065224) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566565) (lf 1098981670956531748) (lf 8389566565) (lf 8389566565))) (node (node (lf 3154239495) (lf 1080977171206242382) (lf 3154239495) (lf 3154239495)) (node (lf 16711622839) (lf 1135012667535818816) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 107756703219724) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846250171) (lf 945853785531105330) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 9298059812248247402512) (lf 3959660571) (lf 3959660571)) (node (lf 17248559293) (lf 122609640030271) (lf 17248559293) (lf 17248559293)) (node (lf 139103053652125) (lf 972888576092618764) (lf 139103053652125) (lf 139103053652125)) (node (lf 1157563659344281792) (lf 972888577434910794) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 270353) (lf 927853678659469336) (lf 270353) (lf 270353)) (node (lf 57730333745161) (lf 122607492726834) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860028488) (lf 972885281584382020) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 1116999919636250640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133603213598867) (lf 7527136373262611120182) (lf 133603213598867) (lf 133603213598867)) (node (lf 12396716463577138528272) (lf 1098976173398310920) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7986667575) (lf 1098993765584617508) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 963849490866044944) (lf 1140973577) (lf 1140973577)) (node (lf 9224227824150620029082) (lf 1080973869248577608) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136354006221000) (lf 91266444738572) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224719069) (lf 7969939296925250109496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129505521677) (lf 1116971880478834704) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 105014769303564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 134148204068876) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 10847144912193109418018) (lf 138546787287064) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410282221707) (lf 1099000917913403462) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930637) (lf 120956212052060) (lf 68727060930637) (lf 68727060930637)) (lf 3277139))) (node (node (node (lf 4765048839) (lf 837765199141748782) (lf 4765048839) (lf 4765048839)) (node (lf 1387141674337452068) (lf 8855419040162426601526) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 51133264076883) (lf 108858631045128) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305946681) (lf 882796793678037030) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 7527055287578597376016) (lf 14161436819) (lf 14161436819)) (node (lf 8389140541) (lf 1080976068271833164) (lf 8389140541) (lf 8389140541)) (node (lf 12765696388745191309338) (lf 945853783786012684) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093889000144529899582) (lf 8117540273311982485564) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 990895282853224602) (lf 1080959575597105176) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 98531217821732469624815622) (lf 122608701046852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 765703206050545702) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 837765199679471754) (lf 7527136358968959959068) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625469003) (lf 14966161512) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194287) (lf 828755793682972708) (lf 16175194287) (lf 16175194287)) (lf 3195235))) (node (node (node (lf 5033271307) (lf 927847087293972544) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 8043681241621995257920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788950) (lf 101165002326028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1121531563521802424) (lf 972870985248866346) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14429642899) (lf 837748701165731856) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 9150666037728258162766) (lf 516155) (lf 516155)) (node (lf 51133398294605) (lf 909830483788398604) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067577) (lf 9002956971651933814852) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 918839882200645656) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 122609103093796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 97866467835954) (lf 7449944167) (lf 7449944167)) (lf 3506487)) (node (node (lf 1351139265865924644) (lf 8043699236229295472668) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 13758972100) (lf 134148203315208) (lf 13758972100) (lf 13758972100)) (node (lf 7718199347) (lf 1098976173398310948) (lf 7718199347) (lf 7718199347)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 878287698908119056) (lf 1138821) (lf 1138821)) (node (lf 12953444497) (lf 8855355985369596788782) (lf 12953444497) (lf 12953444497)) (node (lf 5302231057) (lf 6979616776) (lf 5302231057) (lf 5302231057)) (node (lf 139104933028069) (lf 107759119400996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 119857706909780) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550665754) (lf 918844280784126024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 118753161674764) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366109) (lf 97863783481394) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 8855355968876922372112) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 122606955347976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135028616763637916) (lf 1098989367538040844) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3219847) (lf 8117540285406610391122) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 1080976068271767576) (lf 12953329809) (lf 12953329809)) (node (lf 13490503876) (lf 122608163848252) (lf 13490503876) (lf 13490503876)) (node (lf 7449960523) (lf 972888580119265354) (lf 7449960523) (lf 7449960523)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 112161125400600) (lf 4630585349) (lf 4630585349)) (node (lf 1089973376418857106) (lf 9150449851752004452406) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 63228026183699) (lf 101162317971464) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130743) (lf 1098997064119549988) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1134986279256260624) (lf 1204243) (lf 1204243)) (node (lf 4362575931) (lf 8855419050058031251528) (lf 4362575931) (lf 4362575931)) (node (lf 136354006221000) (lf 828755793682972684) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153060609606975708) (lf 990893080071340088) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280076) (lf 9150566924451595370512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 122608163454988) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 97866467393572) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 11745419399) (lf 1080983764853276696) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478226456770) (lf 122609103339594) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8389501005) (lf 765703198936973348) (lf 8389501005) (lf 8389501005)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 900827139535339566) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 8855301948771138011194) (lf 1499191) (lf 1499191)) (node (lf 64327672045651) (lf 115455700910088) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 6936777505910978658346) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10470203538) (lf 8855220860888101011472) (lf 10470203538) (lf 10470203538)) (node (lf 8389107741) (lf 9150548943038434689100) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 97863783038988) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 990895279363031100) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 918834384642424856) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 122610043224152) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 828755799857102890) (lf 7852597349) (lf 7852597349)) (lf 3391789)) (node (node (lf 8633913991695749628042) (lf 8855301932278463594524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315497029) (lf 2416017416) (lf 7315497029) (lf 7315497029)) (node (lf 16040911023) (lf 945849385739436068) (lf 16040911023) (lf 16040911023)) (lf 3178857))) (node (node (node (lf 11476885643) (lf 109964249694280) (lf 11476885643) (lf 11476885643)) (node (lf 3825655833) (lf 7600977398250670227520) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 111060607123468) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 1098971775352274986) (lf 8389615731) (lf 8389615731))) (node (node (lf 963870385950048390) (lf 7527136352371890192400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 1117010363385823316) (lf 1564859) (lf 1564859)) (node (lf 68725718605853) (lf 1098981670956531724) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 9002983993249698086980) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 981890277923356696) (lf 1826967) (lf 1826967)) (node (lf 57730333745223) (lf 12818677796) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 882806691967041592) (lf 6912794663) (lf 6912794663)) (lf 3440955)) (node (node (lf 11142328850567594852390) (lf 8855364982673246896156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695823) (lf 103364025614344) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 990893079265738788) (lf 16443662515) (lf 16443662515)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 900827137522073616) (lf 1138823) (lf 1138823)) (node (lf 16174817425) (lf 981880382318870574) (lf 16174817425) (lf 16174817425)) (node (lf 7583948817) (lf 828755793682972680) (lf 7583948817) (lf 7583948817)) (node (lf 136355885498596) (lf 108858631045156) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892706443) (lf 783705503086870544) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393267) (lf 9298077857433082495048) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 134148203511820) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419772) (lf 9002857885863061717048) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698127515) (lf 7896134284241535614992) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 122609640030216) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 990910671452045324) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 1098993765584830546) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 963883575726948376) (lf 352291) (lf 352291)) (node (lf 50033081278475) (lf 1004421477313478724) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 990907376675291218) (lf 16040943819) (lf 16040943819)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 131954482479128) (lf 13221666949) (lf 13221666949)) (node (lf 7852204083) (lf 7600977392753112088630) (lf 7852204083) (lf 7852204083)) (node (lf 133605361377491) (lf 103361341259784) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 7248609316) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 7600761199080276983824) (lf 10134659219) (lf 10134659219)) (node (lf 8389107771) (lf 9298276015816687157320) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 972870983906312204) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548161054572732) (lf 1098979471933669432) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506572230805) (lf 819740897712504856) (lf 121506572230805) (lf 121506572230805)) (node (lf 918844288368394372) (lf 122610311200780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 108861583835172) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 8486322024707295297670) (lf 8855220867485170778140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1004423677276291154) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 909818389160312868) (lf 7584210991) (lf 7584210991)) (lf 3539291))) (node (node (node (lf 40133852274697) (lf 981880387217866798) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107957911) (lf 918836584202731578) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 1098997064119549960) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775325369) (lf 828755797172748330) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 7379517363785671557136) (lf 1237015) (lf 1237015)) (node (lf 139100906021021) (lf 9298239989218691383372) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956933029675162) (lf 909828284765110284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 891820485338775620) (lf 2056415) (lf 2056415))) (node (node (lf 516111) (lf 1080963973643681816) (lf 516111) (lf 516111)) (node (lf 8486466157489772093634) (lf 134155385077876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693637) (lf 93468421357610) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 4093992973) (lf 7600959364060951412764) (lf 4093992973) (lf 4093992973)) (node (lf 7315496973) (lf 101158827950088) (lf 7315496973) (lf 7315496973)) (node (lf 7584211049) (lf 93465736462372) (lf 7584211049) (lf 7584211049)) (lf 3342697))) (node (node (node (lf 1946296333) (lf 1117002671837872200) (lf 1946296333) (lf 1946296333)) (node (lf 66524279136281) (lf 927847081992372288) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 9932963852) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 9002839868166017318962) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846089) (lf 9150449830861283524624) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 1135026961187029076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389369933) (lf 990899676335603724) (lf 8389369933) (lf 8389369933)) (node (lf 8657969217) (lf 1098986069003436100) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830105) (lf 918844280247222296) (lf 2214830105) (lf 2214830105)) (node (lf 7047028805) (lf 1004418176765280294) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1098979474081218616) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 11745452175) (lf 1116978477548601372) (lf 11745452175) (lf 11745452175)) (node (lf 12322920480632667160590) (lf 9932996616) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16846315699) (lf 882808885621522468) (lf 16846315699) (lf 16846315699)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 96218744414351) (lf 8855274920576303972398) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998051014) (lf 101158828146696) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867093) (lf 990895278289027108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 1135019264605519907) (lf 3154255887) (lf 3154255887)) (node (lf 11511308769138242404376) (lf 981890277923520576) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9076798001593970114710) (lf 97859890610188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 7969885250431186681906) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 8043681215233716191248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559225) (lf 9150666044325327929434) (lf 12953559225) (lf 12953559225)) (node (lf 139103053766861) (lf 990900775847247884) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249018097) (lf 108858899759174) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346521) (lf 1080973869248479256) (lf 4362346521) (lf 4362346521)) (node (lf 7047159881) (lf 105014769844266) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960349040712) (lf 103364026007612) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178821))) (node (node (node (lf 1597579) (lf 981891930814890000) (lf 1597579) (lf 1597579)) (node (lf 102816619585683) (lf 9150666020136072118318) (lf 102816619585683) (lf 102816619585683)) (node (lf 925769) (lf 972875381952888840) (lf 925769) (lf 925769)) (node (lf 8121147495) (lf 972892974139195428) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 918813493921251344) (lf 1187857) (lf 1187857)) (node (lf 138001260044443) (lf 9298086864632337252424) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973286937) (lf 891803990382395404) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 882806689282687032) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 963849490866536464) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 12818087948) (lf 1613893) (lf 1613893)) (node (lf 1585337443753328672) (lf 120953527566348) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3326217) (lf 1098997064119713880) (lf 3326217) (lf 3326217))) (node (node (lf 827429) (lf 117653516222488) (lf 827429) (lf 827429)) (node (lf 129206509478091) (lf 1004418178912763974) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126030764498567338) (lf 118757188763736) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 89620667334684) (lf 4764803079) (lf 4764803079)) (node (lf 7852236857) (lf 9150512902146787754038) (lf 7852236857) (lf 7852236857)) (node (lf 1089988771729391762) (lf 107759387836424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621122665) (lf 801732000385220646) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161207443) (lf 6862972500923845558288) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 9298086866831360507980) (lf 4362575901) (lf 4362575901)) (node (lf 12765696388745191374922) (lf 828760191729549324) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007735) (lf 891816087560699964) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730837) (lf 1116978477548142616) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 14966489124) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925315) (lf 9932963876) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 102816082649227) (lf 837755298235498524) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688581) (lf 1099000919121363032) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194347) (lf 91266713174052) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 1138699) (lf 1080971125167358006) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 7527172407557188288576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 91269397528588) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284696) (lf 891806191956049962) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3691175955) (lf 8855256889685120040976) (lf 3691175955) (lf 3691175955)) (node (lf 138551150198940) (lf 1117005965339295822) (lf 138551150198940) (lf 138551150198940)) (node (lf 6241869901) (lf 1098979471933243404) (lf 6241869901) (lf 6241869901)) (node (lf 1958079) (lf 7969939303522319876164) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 1080966172666970136) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 122608163455012) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 891810592686915634) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 7315169293) (lf 7600977378459460927516) (lf 7315169293) (lf 7315169293)) (node (lf 121509793849541) (lf 120952453169160) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 990889780730806308) (lf 7852679251) (lf 7852679251)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 1581231) (lf 8855337970971087274030) (lf 1581231) (lf 1581231)) (node (lf 8781650092016033906830) (lf 115454224138248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566549) (lf 909834881834975268) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301723143) (lf 1080977173353726030) (lf 5301723143) (lf 5301723143)) (node (lf 16711688377) (lf 8855419045659984740416) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603545) (lf 108856349065228) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846119099) (lf 8117540267814424346674) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 7600977371862391160848) (lf 6107144219) (lf 6107144219)) (node (lf 12953526433) (lf 14966128703) (lf 12953526433) (lf 12953526433)) (node (lf 138553297944780) (lf 990902974870536204) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162371) (lf 9002983996548232970314) (lf 3162371) (lf 3162371))) (node (node (lf 532513) (lf 112155823800344) (lf 532513) (lf 532513)) (node (lf 119310502125765) (lf 122607492759602) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 990899680093896772) (lf 1925227) (lf 1925227)) (lf 3293509))) (node (node (node (lf 1089541) (lf 1134996725959720976) (lf 1089541) (lf 1089541)) (node (lf 837769598262853778) (lf 7600923349557583544374) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728595) (lf 882806686598234120) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 990910671452045348) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 981863889643962384) (lf 18143082815497) (lf 18143082815497)) (node (lf 9224227824150619963546) (lf 1117002666804412488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564376776) (lf 91266713174028) (lf 14564376776) (lf 14564376776)) (node (lf 141304224719037) (lf 9002956965054864048184) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478020867438799962124) (lf 1134986279256752144) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681115941660810297348) (lf 122606955347980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 134148204101644) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 10847144907794593103878) (lf 1080981565829988376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 1004418179181199434) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533805) (lf 9932996712) (lf 8389533805) (lf 8389533805)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 864786796906020910) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460931514418) (lf 9150666024534118629430) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 48933972369477) (lf 108858899480584) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 972868786225610790) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 7600842263873569800208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 1117004865827668044) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733439179) (lf 972875381952888844) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 972880880585080892) (lf 2105595) (lf 2105595))) (node (node (lf 990895282651873428) (lf 1116988373152940056) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 118211393167559) (lf 122608835264582) (lf 118211393167559) (lf 118211393167559)) (node (lf 8929278100447367282850) (lf 846767999343362086) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 1053944579064422562) (lf 7600923335263932383260) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688525) (lf 134155384815720) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 846770192460890148) (lf 16040943823) (lf 16040943823)) (lf 3228003))) (node (node (node (lf 5033287691) (lf 927848738507571264) (lf 5033287691) (lf 5033287691)) (node (lf 9076653868811560468630) (lf 8855337980866691924032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713690646) (lf 103364025614348) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153058410315055288) (lf 990885383758381098) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282159239) (lf 8855274904083629555728) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 9298239990318203011150) (lf 516151) (lf 516151)) (node (lf 68725718605909) (lf 972880879511109644) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 8117540277710028996676) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 927847081589604376) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 122609640030244) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 97866467868722) (lf 7047274567) (lf 7047274567)) (lf 3326265)) (node (node (lf 1351139265865924620) (lf 8855355975473992138780) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 14765629642) (lf 9932406792) (lf 14765629642) (lf 14765629642)) (node (lf 16577896691) (lf 846777889042399268) (lf 16577896691) (lf 16577896691)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 1204357) (lf 1204357)) (node (lf 1581201) (lf 927837186387722286) (lf 1581201) (lf 1581201)) (node (lf 647241) (lf 7248052232) (lf 647241) (lf 647241)) (node (lf 1135043461982863588) (lf 107759387836452) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745239183) (lf 131952334995540) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550600218) (lf 8043699260418551283784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106505241) (lf 120952453365772) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329366077) (lf 1098976173398786098) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 9150503874056812068880) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 122607492284424) (lf 565315) (lf 565315)) (node (lf 138553297830044) (lf 972892974139195404) (lf 138553297830044) (lf 138553297830044)) (node (lf 3285391) (lf 972892975481421906) (lf 3285391) (lf 3285391))) (node (node (lf 105563922071696) (lf 1117004865827602456) (lf 105563922071696) (lf 105563922071696)) (node (lf 14497161414) (lf 1004411581708681284) (lf 14497161414) (lf 14497161414)) (node (lf 7449960491) (lf 111060607402058) (lf 7449960491) (lf 7449960491)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 13086916632) (lf 2483134469) (lf 2483134469)) (node (lf 8929061901273685835922) (lf 7527172402059630149686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222141603906) (lf 1098979471933243400) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 120953259130916) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422773267) (lf 6420169578360718196752) (lf 3422773267) (lf 3422773267)) (node (lf 4362575931) (lf 9298140907827865796680) (lf 4362575931) (lf 4362575931)) (node (lf 16644776136) (lf 846770192460890124) (lf 16644776136) (lf 16644776136)) (node (lf 1153060609606975676) (lf 990893080339775544) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10478164998020038606860) (lf 9298140877041540218896) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907571875973) (lf 122609103093772) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 101165002326052) (lf 1925349) (lf 1925349)) (lf 3522841)) (node (node (lf 15503581351) (lf 1117024657037197336) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 122609103372362) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824881924623630630988) (lf 846767993437601828) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 927837191689322542) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 9298023806540972556346) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 990910671452045320) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 8117369126630537445418) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10000416900) (lf 9150368766067990708240) (lf 10000416900) (lf 10000416900)) (node (lf 8389107741) (lf 8855419052257054507084) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 1098976173398310924) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 103361341620284) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 927841584031383576) (lf 221207) (lf 221207)) (node (lf 118210990497927) (lf 122610311659612) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 846770198366617642) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 4093992997) (lf 9150449837458353291292) (lf 4093992997) (lf 4093992997)) (node (lf 5167947789) (lf 91262015340552) (lf 5167947789) (lf 5167947789)) (node (lf 16040714415) (lf 972870983906312228) (lf 16040714415) (lf 16040714415)) (lf 3211625))) (node (node (node (lf 13624369291) (lf 963880284506996808) (lf 13624369291) (lf 13624369291)) (node (lf 8120639543) (lf 918839882737614912) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 115458653700108) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 6936804531906789441586) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301641) (lf 7600923328666862616592) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 1135024762163740756) (lf 1564855) (lf 1564855)) (node (lf 6241820749) (lf 909834881834975244) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 990899677409542212) (lf 1056889) (lf 1056889))) (node (node (lf 1564815) (lf 1080969471201902616) (lf 1564815) (lf 1564815)) (node (lf 48933166964745) (lf 14966161444) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 945857086750343224) (lf 16040911047) (lf 16040911047)) (lf 3473723)) (node (node (lf 11142328850567594852366) (lf 963856087936303132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302214727) (lf 115458653700104) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 101162049536036) (lf 16577880275) (lf 16577880275)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 927831143100301328) (lf 1204359) (lf 1204359)) (node (lf 131954281660560) (lf 1080959575597416494) (lf 131954281660560) (lf 131954281660560)) (node (lf 630857) (lf 93465736462344) (lf 630857) (lf 630857)) (node (lf 138554908754148) (lf 108858899480612) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222791) (lf 819734300642705424) (lf 11745222791) (lf 11745222791)) (node (lf 103916399583387) (lf 927851480038883400) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385241) (lf 765703198936973324) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 7453367412465659838520) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 8043708236831480463376) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 122610042732552) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 118754235842572) (lf 761945) (lf 761945)) (node (lf 3178761) (lf 990910672525819992) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 981897974504865816) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 122608700686404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 115458653880402) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 13154549893) (lf 136352529055768) (lf 13154549893) (lf 13154549893)) (node (lf 4094058533) (lf 8855355989767643299894) (lf 4094058533) (lf 4094058533)) (node (lf 120410953375891) (lf 1098981670956531720) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 134148204068900) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 702640712344371216) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 927853679062138956) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978123) (lf 990885382684229644) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609204125884) (lf 7453367414664683094076) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730843) (lf 864776894657298456) (lf 121508719730843) (lf 121508719730843)) (node (lf 1026930679425286276) (lf 14966128652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 111060607123492) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 1515687) (lf 7084369465202851627036) (lf 1515687) (lf 1515687)) (node (lf 1679437) (lf 122609640210514) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 945847186716147748) (lf 7449960527) (lf 7449960527)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 1080959579020197934) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802102669491) (lf 9150512904345811009594) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045637) (lf 7248609288) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283609) (lf 7969840210036866383914) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1677910035) (lf 7527091316375616405520) (lf 1677910035) (lf 1677910035)) (node (lf 139101174472861) (lf 9298276018015710412876) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224371956933029609626) (lf 972878680487821324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 7969903274725300846660) (lf 2023663) (lf 2023663))) (node (node (lf 10551816850932691550222) (lf 1116992771199516696) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7896134315035445444742) (lf 105014500835364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693605) (lf 1098971777499824170) (lf 7315693605) (lf 7315693605)) (lf 3162419)) (node (node (lf 7315365931) (lf 900805693018800156) (lf 7315365931) (lf 7315365931)) (node (lf 59929625468997) (lf 103358119641096) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194665) (lf 1098971775351734308) (lf 7584194665) (lf 7584194665)) (lf 3178861))) (node (node (node (lf 5167521805) (lf 1135017070347386952) (lf 5167521805) (lf 5167521805)) (node (lf 4362543129) (lf 8855365002464456196160) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571270) (lf 9932996620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 7969840214434912895026) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598984) (lf 9298023783451228373008) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705601592) (lf 1117024657037197396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6241755165) (lf 107759119400972) (lf 6241755165) (lf 6241755165)) (node (lf 1056833) (lf 909835983628353606) (lf 1056833) (lf 1056833))) (node (node (lf 2214830097) (lf 927851479636181016) (lf 2214830097) (lf 2214830097)) (node (lf 4899512329) (lf 1004421475300212774) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 882808890990297148) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 16040452267) (lf 1134992876326518812) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717255) (lf 134150351650824) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 891816085010481188) (lf 16309182643) (lf 16309182643)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 131403384971431) (lf 864786791604420654) (lf 131403384971431) (lf 131403384971431)) (node (lf 999912930287337614) (lf 103358119837704) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389599349) (lf 103361072824356) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301739535) (lf 113255335444515) (lf 5301739535) (lf 5301739535)) (node (lf 12953526455) (lf 1080969471202066496) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 101158828146700) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 891810589734125618) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028833030774792) (lf 8855337954478412857360) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 141300197728441) (lf 14966489151) (lf 141300197728441) (lf 141300197728441)) (node (lf 121510733389981) (lf 108858899480588) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249018049) (lf 1098987168515031110) (lf 17249018049) (lf 17249018049))) (node (node (lf 270361) (lf 1117002666804314136) (lf 270361) (lf 270361)) (node (lf 5973286921) (lf 122606955888682) (lf 5973286921) (lf 5973286921)) (node (lf 13282196222757368004680) (lf 1098981673104474172) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195205))) (node (node (node (lf 1335443) (lf 1080953530431176720) (lf 1335443) (lf 1335443)) (node (lf 133603213631667) (lf 9298239972726016966702) (lf 133603213631667) (lf 133603213631667)) (node (lf 598033) (lf 97863514603528) (lf 598033) (lf 598033)) (node (lf 8121147479) (lf 115455700910116) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 927820693310210064) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010609527555859234970) (lf 963880277192114248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901657) (lf 909818389160312844) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 9002893914660080746552) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 981863889644453904) (lf 1286173) (lf 1286173)) (node (lf 97926681115943860034904130) (lf 14965571596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 1098999263142838284) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 134148204101736) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 131948912214040) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 1004421477447696454) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584194667) (lf 118757188796504) (lf 7584194667) (lf 7584194667)) (lf 3244369))) (node (node (node (lf 4764852231) (lf 981874339434151964) (lf 4764852231) (lf 4764852231)) (node (lf 7852204069) (lf 9298086854736732602422) (lf 7852204069) (lf 7852204069)) (node (lf 1089990970752647314) (lf 945864778902454280) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 846767996659007526) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013756563) (lf 7084333429808762830864) (lf 12013756563) (lf 12013756563)) (node (lf 8389140541) (lf 963882476215369804) (lf 8389140541) (lf 8389140541)) (node (lf 12765561280206010400794) (lf 846774590507466764) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1007727) (lf 909830486070214716) (lf 1007727) (lf 1007727))) (node (node (lf 846764701413228692) (lf 1134992876326060056) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 56630687883271) (lf 122606687780902) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925283) (lf 9932996644) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 129205167055019) (lf 8855274910680699322396) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710789) (lf 122610311299164) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 1098969576328445988) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 1812045835) (lf 900827140340645946) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 7600959383852160712768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 93468420816908) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 909820590465564714) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838921751) (lf 9150404794865009737744) (lf 5838921751) (lf 5838921751)) (node (lf 138551351550108) (lf 8855401038958056620110) (lf 138551351550108) (lf 138551351550108)) (node (lf 8389369947) (lf 882808885621522444) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 8117513256112264724548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 1135009369000722456) (lf 1826977) (lf 1826977)) (node (lf 4899528773) (lf 122608700391460) (lf 4899528773) (lf 4899528773)) (node (lf 16376438980) (lf 945853788215459890) (lf 16376438980) (lf 16376438980)) (lf 3408183)) (node (node (lf 7315365901) (lf 918820091528314908) (lf 7315365901) (lf 7315365901)) (node (lf 120960038027460) (lf 6979420168) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 97863514603556) (lf 7852679219) (lf 7852679219)) (lf 3506545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89619861536784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433745) (lf 7600977388355065577518) (lf 1433745) (lf 1433745)) (node (lf 647245) (lf 118753161674760) (lf 647245) (lf 647245)) (node (lf 112434676557187077582389332) (lf 945863679390810148) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301985295) (lf 117660831105108) (lf 5301985295) (lf 5301985295)) (node (lf 136352328261814) (lf 9150666030031676768320) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973401673) (lf 111055640756236) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 972875383026942002) (lf 2072701) (lf 2072701))) (node (node (lf 6107127827) (lf 918813494458548240) (lf 6107127827) (lf 6107127827)) (node (lf 17248559289) (lf 14966489096) (lf 17248559289) (lf 17248559289)) (node (lf 121510666272924) (lf 111057654333452) (lf 121510666272924) (lf 121510666272924)) (node (lf 3187075) (lf 111057923014730) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 963882476215304216) (lf 10805813393) (lf 10805813393)) (node (lf 118760746303684) (lf 122607895380024) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742795) (lf 108861584146502) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 872488965) (lf 95668450738200) (lf 872488965) (lf 872488965)) (node (lf 1089973376620322978) (lf 864791189650931766) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 50033618231379) (lf 990893079265738760) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 118754235842596) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 1080943082922508304) (lf 1140957193) (lf 1140957193)) (node (lf 9224227823600260169882) (lf 1135017065582329928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16644776150) (lf 1098969576328445964) (lf 16644776150) (lf 16644776150)) (node (lf 141304224522429) (lf 972878681830260792) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10478164982626875817996) (lf 9150548910053085855760) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 97926681115943859833552900) (lf 122607492284428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876579) (lf 91269397528612) (lf 876579) (lf 876579)) (lf 3408153)) (node (node (lf 10847144912192639614982) (lf 1117010363385823256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416439435) (lf 1004421477716131914) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194637) (lf 134150351650920) (lf 7584194637) (lf 7584194637)) (lf 3424597))) (node (node (node (lf 13355835527) (lf 900815587817930787) (lf 13355835527) (lf 13355835527)) (node (lf 1387172460931465252) (lf 7379562422871689527354) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 64327403610195) (lf 1098987168514752520) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950812216) (lf 91266713714726) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85771907383428) (lf 783705505637187600) (lf 85771907383428) (lf 85771907383428)) (node (lf 499741) (lf 1135019264605585484) (lf 499741) (lf 499741)) (node (lf 138003542139091) (lf 990889780730806284) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 972880880853516348) (lf 2105591) (lf 2105591))) (node (node (lf 990895282853224596) (lf 864791188308672536) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 127007486189767) (lf 122609103700042) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 91269398102054) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 1053937981793255562) (lf 864776895999770652) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710733) (lf 134155384815724) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 882798990016725028) (lf 16040943791) (lf 16040943791)) (lf 3260771))) (node (node (node (lf 11476787339) (lf 1080971125838446656) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 9150485886046581620800) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 107762072190988) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410180837560) (lf 9003001993354556440618) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14429642887) (lf 9150422809263519252496) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 981902372551442516) (lf 516143) (lf 516143)) (node (lf 51133398294557) (lf 103361072824332) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056893) (lf 972885278631592004) (lf 1056893) (lf 1056893))) (node (node (lf 1826971) (lf 105558753935384) (lf 1826971) (lf 1826971)) (node (lf 7047028807) (lf 122610311200804) (lf 7047028807) (lf 7047028807)) (node (lf 7047274535) (lf 1098976175546335282) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 1433647) (lf 9150503880653881835548) (lf 1433647) (lf 1433647)) (node (lf 120960038027460) (lf 93468420816904) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 882806686598234148) (lf 16846332147) (lf 16846332147)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 864780748316999696) (lf 1335429) (lf 1335429)) (node (lf 1974465) (lf 9150512897748741242926) (lf 1974465) (lf 1974465)) (node (lf 925775) (lf 134148203511816) (lf 925775) (lf 925775)) (node (lf 1135043461982863588) (lf 1098986069003108388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 136352529055828) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648939) (lf 8855355999663247949896) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882073) (lf 6979616780) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329235005) (lf 7969840217733447778360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 9298077826646756917264) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 122608163454984) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 115455700910092) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 9002984000946279481426) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 1135019264605519896) (lf 303139) (lf 303139)) (node (lf 14497161412) (lf 1004413780731969604) (lf 14497161412) (lf 14497161412)) (node (lf 8255266891) (lf 1098989369685868618) (lf 8255266891) (lf 8255266891)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 117658683621400) (lf 4630618117) (lf 4630618117)) (node (lf 4094107699) (lf 7600959378354602573878) (lf 4094107699) (lf 4094107699)) (node (lf 102158438002440724053245970) (lf 972880879511109640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 120953527566372) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 7379400270195359711248) (lf 5570256915) (lf 5570256915)) (node (lf 499771) (lf 9150666034429723279432) (lf 499771) (lf 499771)) (node (lf 1794139) (lf 882798990016725004) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 9003002001051137835064) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164998020239958028) (lf 9150666003643397701648) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125907840311429) (lf 122609640030220) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 103364025614372) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 12282290311) (lf 1135039055815114776) (lf 12282290311) (lf 12282290311)) (node (lf 8634004080183119200394) (lf 1099000918181838922) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 882796790993436708) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 891803995751956615) (lf 95668451049518) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93696104730989123407855638) (lf 7600959380553625829434) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 118754235842568) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775554777) (lf 801734199408476202) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771907383428) (lf 9297942718657935556624) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557187741) (lf 9298140910026889052236) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956933029675210) (lf 846777889042399244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 1098981670956924988) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 100061195714584) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 14966489192) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258149) (lf 990885386442735658) (lf 7047258149) (lf 7047258149)) (lf 3408175)) (node (node (lf 2885984269) (lf 9298023790048298139676) (lf 2885984269) (lf 2885984269)) (node (lf 7315628109) (lf 93461307031560) (lf 7315628109) (lf 7315628109)) (node (lf 8855513644349823500462) (lf 990885382684229668) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228009))) (node (node (node (lf 13624500363) (lf 981894683016511560) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558553) (lf 8855355995265201438784) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 118757188632588) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 8117396152626348228658) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945346057) (lf 864770298930003984) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564847) (lf 1080983764853276756) (lf 1564847) (lf 1564847)) (node (lf 8389369941) (lf 945863679390810124) (lf 8389369941) (lf 8389369941)) (node (lf 8658034753) (lf 9003002007648207601732) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 1116998268757737496) (lf 1826959) (lf 1826959)) (node (lf 57729259986953) (lf 1004410480183771174) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 972878684514615352) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 11142328850567594819598) (lf 981870486714220572) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731143) (lf 118757188632584) (lf 7449731143) (lf 7449731143)) (node (lf 16577880243) (lf 101162317971492) (lf 16577880243) (lf 16577880243)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 89619862028304) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 1116988373153251374) (lf 1466419) (lf 1466419)) (node (lf 925773) (lf 1098971775351734280) (lf 925773) (lf 925773)) (node (lf 138555110105316) (lf 972888576092618788) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892706439) (lf 837748699420622864) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393259) (lf 8043708267617806041160) (lf 138001394393259) (lf 138001394393259)) (node (lf 48933972287513) (lf 801731996492808204) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852675792889672121417788) (lf 7748515317645549535288) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 8855364976076177129488) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 14966128648) (lf 1630403) (lf 1630403)) (node (lf 1056861) (lf 118754504278028) (lf 1056861) (lf 1056861)) (node (lf 3211529) (lf 9003002018643323879512) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 1080977167783411736) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 122608700719172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 115458653913170) (lf 16846250187) (lf 16846250187)) (lf 3260747))) (node (node (node (lf 1006706695) (lf 783715955829489692) (lf 1006706695) (lf 1006706695)) (node (lf 7852236851) (lf 9150503894947532996662) (lf 7852236851) (lf 7852236851)) (node (lf 133605092909203) (lf 891820483057057800) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 134148204101668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 8043483056850111528976) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 8043708269816829296716) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 93465468026892) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056891) (lf 7969876248729490063420) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638229) (lf 918820090991050776) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026932878448541828) (lf 12818677772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 115458653700132) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 1507494) (lf 7527091322972686172188) (lf 1507494) (lf 1507494)) (node (lf 5167996997) (lf 122609640243282) (lf 5167996997) (lf 5167996997)) (node (lf 7449960495) (lf 972868784883023908) (lf 7449960495) (lf 7449960495)) (lf 3408225))) (node (node (node (lf 9740205143286557491204) (lf 1116988376039227438) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 100617327796375) (lf 1080966172667183162) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262711230546) (lf 134148204068872) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141303956283577) (lf 8117414162626811232298) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1677910023) (lf 7600878292670588829712) (lf 1677910023) (lf 1677910023)) (node (lf 105565801365660) (lf 963883575726997582) (lf 105565801365660) (lf 105565801365660)) (node (lf 9224371956382669815962) (lf 990893079265738764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 8117477227315245695044) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 1135007169977434136) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 122606686879780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 828760197903614002) (lf 7852564549) (lf 7852564549)) (lf 3375413)) (node (node (lf 7315218445) (lf 8043681221830785957916) (lf 7315218445) (lf 7315218445)) (node (lf 51132458639373) (lf 107756703023112) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132323242088) (lf 828760191729549348) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195245))) (node (node (node (lf 5167620109) (lf 927853684363739212) (lf 5167620109) (lf 5167620109)) (node (lf 8120705081) (lf 9150512907644345892928) (lf 8120705081) (lf 8120705081)) (node (lf 8191327264458147414166) (lf 134150351650828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 846774593728774194) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573015638421454856) (lf 7527172381168909221904) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 96718788228421268288241696) (lf 1135039055815114836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389369885) (lf 107759387836428) (lf 8389369885) (lf 8389369885)) (node (lf 17249050873) (lf 945864780378947654) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 109956800512024) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 122606687420454) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 972880883537870908) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506497)) (node (node (lf 11745419407) (lf 8855401011470265925660) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 91262015537160) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 909830483788398628) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 131403384971407) (lf 7527172397661583638574) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998050958) (lf 107756703219720) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131093) (lf 103361341259812) (lf 8121131093) (lf 8121131093))) (node (node (lf 5301723147) (lf 1080977167783411747) (lf 5301723147) (lf 5301723147)) (node (lf 136902151184567) (lf 1116998268757901376) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973401685) (lf 103358119837708) (lf 5973401685) (lf 5973401685)) (node (lf 16846250203) (lf 909824988512075826) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 9150485859658302554128) (lf 1269787) (lf 1269787)) (node (lf 12953559201) (lf 122609103093823) (lf 12953559201) (lf 12953559201)) (node (lf 139103053766813) (lf 1098987168514752524) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 8117540281008563880010) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346513) (lf 1135017065582231576) (lf 4362346513) (lf 4362346513)) (node (lf 7047028745) (lf 1004418177570586674) (lf 7047028745) (lf 7047028745)) (node (lf 13282196226605860044872) (lf 945863683820109892) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3227973))) (node (node (node (lf 1597587) (lf 1080971122617221136) (lf 1597587) (lf 1597587)) (node (lf 133602945163411) (lf 7379562420672666271798) (lf 133602945163411) (lf 133602945163411)) (node (lf 925713) (lf 97863783038984) (lf 925713) (lf 925713)) (node (lf 8121147447) (lf 115455969345572) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973581) (lf 79170474541072) (lf 1140973581) (lf 1140973581)) (node (lf 9224227824150620029098) (lf 981894675970031688) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 972868784883023884) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067049149) (lf 909828287046959160) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237069837) (lf 1080943082922999824) (lf 51129237069837) (lf 51129237069837)) (node (lf 97926090784102505085681668) (lf 105014500835340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876647) (lf 7248609292) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 10846928735012479320070) (lf 136347495596056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 122608834904134) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389501035) (lf 1098997066267263064) (lf 8389501035) (lf 8389501035)) (lf 3162451))) (node (node (node (lf 4764917767) (lf 819750800632234030) (lf 4764917767) (lf 4764917767)) (node (lf 7852236837) (lf 1080963973643927606) (lf 7852236837) (lf 7852236837)) (node (lf 8929206034056095482002) (lf 972886377069330440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 9002857875967457067046) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 7379481334988652527632) (lf 14161240211) (lf 14161240211)) (node (lf 4362575901) (lf 981896874993287244) (lf 4362575901) (lf 4362575901)) (node (lf 12765696388745191374874) (lf 909824986230177804) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 974959) (lf 8117513251714218213436) (lf 974959) (lf 974959))) (node (node (lf 990879889489084564) (lf 95663149137944) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 122607493087282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 134150351650852) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 129205167022219) (lf 7379562406379015110684) (lf 129205167022219) (lf 129205167022219)) (node (lf 42336231399437) (lf 122610311331932) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 801734195516096548) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 2885787659) (lf 927843788759089210) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 900825484228100160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617969311018801217558) (lf 97866467393548) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9445854497302812229816) (lf 8117540263416377835562) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282159251) (lf 7379535378184181071888) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 8855419053356566134862) (lf 532543) (lf 532543)) (node (lf 6241869853) (lf 891816085010481164) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 945863681135755332) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 900825483422728216) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 122608834625572) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 972875385979732018) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 1351112876378849292) (lf 7896125283639350624284) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 120960038027460) (lf 7247855624) (lf 120960038027460) (lf 120960038027460)) (node (lf 8255332435) (lf 97863783039012) (lf 8255332435) (lf 8255332435)) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 734172510832263184) (lf 1106053) (lf 1106053)) (node (lf 1974447) (lf 918829987132964910) (lf 1974447) (lf 1974447)) (node (lf 7583948877) (lf 120952453365768) (lf 7583948877) (lf 7583948877)) (node (lf 139104933028083) (lf 972885277557686308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 119852807913507) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 7600977402648716738632) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 115454224138252) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 9002983983354093436978) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107127819) (lf 7896125277042280857616) (lf 6107127819) (lf 6107127819)) (node (lf 17248559265) (lf 14965571592) (lf 17248559265) (lf 17248559265)) (node (lf 138553297944732) (lf 111057922768908) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195139) (lf 1098989367538319434) (lf 3195139) (lf 3195139))) (node (node (lf 12953329821) (lf 981896874993221656) (lf 12953329821) (lf 12953329821)) (node (lf 118760746303684) (lf 122608163815484) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742763) (lf 1098987170662613062) (lf 7315742763) (lf 7315742763)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 109964249595928) (lf 2483101701) (lf 2483101701)) (node (lf 1089971177395601554) (lf 8855301946572114755638) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 63228026216531) (lf 101162049536008) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 118754504278052) (lf 16712130775) (lf 16712130775))) (node (node (lf 10738606222) (lf 1116971880478343184) (lf 10738606222) (lf 10738606222)) (node (lf 1548349) (lf 9150548940839411433544) (lf 1548349) (lf 1548349)) (node (lf 136354006221000) (lf 801734195516096524) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664395965) (lf 9002983986652628320312) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020239958042) (lf 8855419019271705673744) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125907840344261) (lf 122607894986764) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 93468420816932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 12282355879) (lf 1135024762163740696) (lf 12282355879) (lf 12282355879)) (node (lf 129207314768011) (lf 1004423676739420234) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389501029) (lf 134150351650924) (lf 8389501029) (lf 8389501029)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 900815587818102830) (lf 11208417415) (lf 11208417415)) (node (lf 1387172460931514404) (lf 864793388674187322) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 51132995625029) (lf 111057922768904) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643491687329514818043960) (lf 1098969576329019430) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85771907383428) (lf 8043564121643404345360) (lf 85771907383428) (lf 85771907383428)) (node (lf 1024061) (lf 8855401037858544992332) (lf 1024061) (lf 1024061)) (node (lf 138003542139083) (lf 97863514603532) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 9002983988851651575868) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 900819985864507416) (lf 270363) (lf 270363)) (node (lf 113812943986823) (lf 122609640570962) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315726437) (lf 801734202092830762) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 1053944578863022218) (lf 7896071240443822080028) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241755205) (lf 9932210184) (lf 6241755205) (lf 6241755205)) (node (lf 16040911055) (lf 891806189405683748) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 13624270987) (lf 927851487487967304) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 9298059838636526469184) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415315) (lf 108861583835148) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 93465736970282) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 7379562399781945344016) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 1080981565829988436) (lf 1581247) (lf 1581247)) (node (lf 51133398229021) (lf 103361341259788) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067521) (lf 972885278900027460) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 963875879145439256) (lf 1237135) (lf 1237135)) (node (lf 4899528713) (lf 14966128676) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 846777894948012088) (lf 7449927751) (lf 7449927751)) (lf 3391803)) (node (node (lf 11142112669538808283150) (lf 9298077833243826683932) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14765629636) (lf 97866467393544) (lf 14765629636) (lf 14765629636)) (node (lf 16443662547) (lf 972878680487821348) (lf 16443662547) (lf 16443662547)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 878307490117713936) (lf 1597573) (lf 1597573)) (node (lf 1974417) (lf 963865983540953134) (lf 1974417) (lf 1974417)) (node (lf 647185) (lf 91266713174024) (lf 647185) (lf 647185)) (node (lf 138555110105330) (lf 972886377069330468) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11745222795) (lf 702640708586242064) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648923) (lf 9150503904843137646664) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 7248052236) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658419804) (lf 846777892263657528) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 927820693713305616) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 122609103093768) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 1098993765584617484) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 9003002015344788996178) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 113255335444504) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1004418178778546244) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 972892978165776466) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 117660831105048) (lf 4630814725) (lf 4630814725)) (node (lf 3825623077) (lf 8855337975369133785142) (lf 3825623077) (lf 3825623077)) (node (lf 102158438020455122562727954) (lf 103361072824328) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 1098999263142838308) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 7526974222785304559632) (lf 5570453523) (lf 5570453523)) (node (lf 4094124061) (lf 9298239987019668127816) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278219) (lf 891806189405683724) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 101162318364728) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386186389) (lf 9298239956233342550032) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878649893058) (lf 122610042732556) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 107762072191012) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 15503646887) (lf 783712102706954268) (lf 15503646887) (lf 15503646887)) (node (lf 8634058123378647646346) (lf 1004421478253002834) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 891803990382395428) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 13745036271621) (lf 963865988708352046) (lf 13745036271621) (lf 13745036271621)) (node (lf 101717107957927) (lf 8855337977568157040698) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672078421) (lf 118754504278024) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554745) (lf 6936804527508742930474) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10470203524) (lf 7084369458605781860368) (lf 10470203524) (lf 10470203524)) (node (lf 139101174472891) (lf 9150666036628746534988) (lf 139101174472891) (lf 139101174472891)) (node (lf 8191345281055680184474) (lf 882806686598234124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 7969885260326791331908) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 963870381587218456) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 14966489196) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 93468421324842) (lf 7852630117) (lf 7852630117)) (lf 3457327)) (node (node (lf 7315218469) (lf 7527172387765978988572) (lf 7315218469) (lf 7315218469)) (node (lf 6241755149) (lf 97859890413576) (lf 6241755149) (lf 6241755149)) (node (lf 1974385) (lf 93465468026916) (lf 1974385) (lf 1974385)) (lf 3309929))) (node (node (node (lf 909820593553129611) (lf 1080973874818842696) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 66524816023607) (lf 9150503900445091135552) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 120956211920908) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266907) (lf 828760195219259442) (lf 8255266907) (lf 8255266907))) (node (node (lf 48930482233353) (lf 8855301925681393827856) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 1117012562409111636) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 972885277557686284) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 107759388131396) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627507527822) (lf 1135012667535654936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973286981) (lf 1004413778718703654) (lf 5973286981) (lf 5973286981)) (node (lf 16577781959) (lf 101165002752056) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 11745452199) (lf 1080949679992766492) (lf 11745452199) (lf 11745452199)) (node (lf 61028197556295) (lf 9932963848) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 1098979471933243428) (lf 16846315731) (lf 16846315731)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 107212048072720) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 1135002771931168814) (lf 3959873587) (lf 3959873587)) (node (lf 630801) (lf 828760191729549320) (lf 630801) (lf 630801)) (node (lf 2023543) (lf 111057654333476) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 864770297587499024) (lf 13892968591) (lf 13892968591)) (node (lf 102816351084699) (lf 8855365006862502707272) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 846767993437601804) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852565098911132447113276) (lf 7969876246530466807864) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627467) (lf 9150512881256066826256) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 134155384815624) (lf 1663171) (lf 1663171)) (node (lf 761889) (lf 1098997064119549964) (lf 761889) (lf 761889)) (node (lf 3227913) (lf 118754504409176) (lf 3227913) (lf 3227913))) (node (node (lf 1400995) (lf 1117005965339246616) (lf 1400995) (lf 1400995)) (node (lf 99740291233316286277107722) (lf 1099000917779185732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1098993767732379730) (lf 16846250155) (lf 16846250155)) (lf 3293515))) (node (node (node (lf 1543577607) (lf 900827138327379996) (lf 1543577607) (lf 1543577607)) (node (lf 7852154917) (lf 927841584434233398) (lf 7852154917) (lf 7852154917)) (node (lf 1089990970954113218) (lf 972885277557686280) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 765703203366191142) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 8855139796094808195088) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 8855365009061525962828) (lf 68723570860061) (lf 68723570860061)) (node (lf 67626072694859) (lf 93465736462348) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 882808888037507132) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 963856087935844376) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 14966161420) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 118757188632612) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 7315497035) (lf 1099000918718709842) (lf 7315497035) (lf 7315497035)) (node (lf 7449927727) (lf 990883183660941348) (lf 7449927727) (lf 7449927727)) (lf 3440993))) (node (node (node (lf 9740205143287027277830) (lf 1135002774548742190) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 135801968418983) (lf 1135009369000935482) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262711230532) (lf 134148204101640) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905641107641) (lf 846770195682263082) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691192343) (lf 819734302656217104) (lf 3691192343) (lf 3691192343)) (node (lf 138551351550138) (lf 981897974504915022) (lf 138551351550138) (lf 138551351550138)) (node (lf 1810525) (lf 101162049536012) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 909834884116725828) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 864793387331960856) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 105014769303588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 846774596413128754) (lf 7852564517) (lf 7852564517)) (lf 3391797)) (node (node (lf 4093943821) (lf 8855337961075482624028) (lf 4093943821) (lf 4093943821)) (node (lf 59928551661581) (lf 108856348868616) (lf 59928551661581) (lf 59928551661581)) (node (lf 17181843694) (lf 846774590507466788) (lf 17181843694) (lf 17181843694)) (lf 3244397))) (node (node (node (lf 81000833945388945089052676) (lf 927853678659469379) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639513) (lf 9298086860234290741312) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 91262015537164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 9002857882564526833714) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330573028833030774806) (lf 7600959357463881646096) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 11806492703664705601568) (lf 1135043453861691476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 51132995575837) (lf 1098986069003108364) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050865) (lf 972886378143219782) (lf 17249050865) (lf 17249050865))) (node (node (lf 270365) (lf 963880277192015896) (lf 270365) (lf 270365)) (node (lf 48933166948361) (lf 105014501408806) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820872) (lf 990895282047385660) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522881)) (node (node (lf 16040452263) (lf 9298140883638609985564) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717199) (lf 93461307228168) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 945859281344233508) (lf 2007157) (lf 2007157)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p27644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d163a2815a8e871d240ad473f8e86056a38bc73f02b5003638b800c8e1f1c3c006470b8e1600327fdc3ef076d3fe601c878e85230ba4148429385d20a4a1cdc31707350e7e18b839e886f0c6421b4feb833e3faa7f3c18b1fcd3f661788fd881af145406b4fbb85de3eea7e4c19f1f913ef61788fbc9f8f0c847e34ff78df63db2175c5fb05d53dae1748f6a9ec70c547b141598a0e0562104c2f50411102e28c840a8393067c0e441cd833e07320e5c19f0395135628a84d4866f0c6c19b43b9863e0ee21d9c31f07650ec618f83b08c3b068430e44058a321012201c5190805102628c840884cb0bcc132426985e609a2135c2f304d510fe190843e855b0bc415642a785e20a9a152c2f1054906e60ce81b8839f067c0e74f3780da3cda115c1a1045508be0d0822e888f0c842234441864211021afc31d06bd120e28b84828903145c240447f8a2e11fa131c2f304c5099e179826684670684119422d834208b2118c1a1046107460cf81d086c30c741b0435d863a0d721acc31d06b10d6e18e835a876b0c7c1da43b7863e0eda222c321088911ee28b847a88fb145c23e431185de0c4226ec51509b9136628a84d889af145426b44db8a2a136a797c31f1e5d026e18e809a9f870c847e14fa9833e3ea27aac5171ea93d960d08f649eaf0bcc7ab4ff580721daa7f9c14301a13fc607f87bf0e5f1fbc39747418e82056a7f7c4f51f953fb629e86148f671f0c3d947678fde1d9a7f5c1f900da07322bcc5790cc9026e029857b06c1025e04d809700513fa67bb8fd286570c4c1954fe78df6148a7bcc41d1ef13f967eb85de9fc719fc28386b488870c842214fe1858e3f7e27b8fca9fbb1bcc24c84f71fa605fc3e2812f0e7b1e0439e4fcb83163f2a7edc42d098d3f6634082a69faf17142e1854a9fab1efc3f6c7ef0fd93f4e0bf84f70a453f461e283df1a213f3e36686d50d61110e2fd84429f9b145c31b83510901110e06484429f971bec2918f6f14613f2618f85a10a950aa617882a8867b0f8c19e4fc7817e11127e2c51709593f0e28a8517087d3f062bc85750dc93efe19080bf08853ef634082a89ed31bfc7b44fbb8e020c427dcc32108853ede2b580430b0a3ed602e8fb38fae1c863dd87209a0f341c1f98d109f63020c0fa4faf831a0b642848faa85570bc41554fad85e21a041554fab822e05227d4c5a100ea073a7d3c6e90c0a1a6a7d2c5530b0917362e885cd0a950c9e18983269f473e8c77683751dad3e8e1c0836b1dfd3e7e4a18079115d342e6858f9f19f20f146914f9f9a163e7c1e18cfc9f430e042a9832a9f3f0f24685cd0f1a160f6c6794edd87a60f0476e4f9d8daa1b2c3354f9b85e217b42f882ac9f330f2c1e38ef28f171eec3c54f978d5e185a7cac4990a453e4e38086b685ff1bb4173818b05920bfa7c8c6ef05f93e3e18983d10ab20ca27c6cf750dfa1b927c5c31d0a32145c1b0475b8fea1d6a7c4c095015d3e1e2af855b1df13e1670985571c290bae064844684ab0bac12a471d8e3a1e127c1c4870922262a7b6c2e71ed93e0601883289eff0c74026809f06c13df624384911351089e0148f39044e099a7bdc5171e7600a408981769ef3109c20a890a8ea71ddc0b9c8070ea5058e0b18173015d3dde3de87378ffa1cda7bac67d0cf6152a7b9c5990ba93dc633f85070d6d101e28c809f080d3dbe3be87c18f861f027b6c18b06013dae33c811105211a2617886891ed3170c3724f678a2a0bc434586e49ecb17ec064822e829b17ac2a5862d0c31052e0a5815d02993d8e2b8804906911c763fb871c9ec31e0c3e8832b0c0e16127afc607155919b634086e48cd319b436686689ebb1bfc3584f5b8cfe1ac27acc29b02ed1f7e3f487de9d5b176c2c14cdb9bde336c7564f578c7603bc13347978f2e1fd43c14cdb83c6336a7aac63b01de11fa7a9c4c902b61ed43fe87408fe31cc43e187f081af19fc26c40d181ae004c0684f4f863e3d3a7a8c7a901993d3e2d0807507691ea605d80b902ed1d2e3d4874a880f174c2034f4d8a32174c20546bb83b6375219cc31b06711ae635c86cb0d753cce0d08f329e9714642034f498e9e1e4e3dd87929e8f1fd43cb478f86360cf2386c70d0f1d3d0e3c787a98fea1f423b5c31b1e851c6638c876a8e271c4c3d447d38ad60d1a388c7110fa53d162c285290c191e46388879086770c6c19d474d8fee1d327a1c56306791e7e05e80d48e2b1c543cf4f418fea1d2a79fc56d0b093cf605f80d49e7703a407680289e7303ac073802882b319fc08c84d882ab05640aa867505261a743b688070ff128c617382fe8c3b02f411746178c3a14d430b495b92b628c413f8273129928c64ad8a3104e225d24adc27d04de09ec4ad4f37833a080c0e44f358936126424389ac9e6702f42f8822e9e63057c0b3814895a3264c2488ad09e5f045408c83b69d770f7c75d4ebf82c205a40a44e799cf23af41c18ebe9cf30dec1bc8c369ce7067429e82250371377e73c8ddf1ce539fe6628c87047e33c26efcddf1c1208dc73f4e799cf2090c11a82411bd13a6636986cb022e0aa26efc239048a377a739ce731cf339e411e82471bb939e66fb823b1cf139ce6f58e73047e3a62796c42711f93cae20f89049e53012c02781769b33112c22a8d989e4f3c9c016802f18c13c9e5f58033179d) (q (ReplayFast.packedGroup 6 0x41fc85a903114c20a4c21389310cf223b416d882911f123b65308427142a411c84d907f216a0a4c33c88ed206224c428482b5105223e40c78fbb1f26082c142867b0cfa4294472822d03960704728482991da0ad437b818b146242a43bb88d30eda174c2038f6b1f5223943aac1af041119e681889311052142434082d9022e3ef435b8f930d9e23e4204834b125a0bac49482c109c210b4763429394c2411c50a90b5213640c404f90a50b72109c040850912620a4c47682d91d7d0a4e0e08679022207cc3aa876f056a0a4a530d047142a42d484d90310a1224d458181891602027c5118ebf05b20b6c53090a915192c068238a15216a426c8188b03126a142483f83ef07d60e9457d8ffd09c242cc1a5838b1602121c8348c529ffb06245118a5b209229848548a8d031e0b6c7dd8f93050a19ec11690aa942b40b450a4a5b839a172c8304a15a16e411c85a818d083a105456085091f5e02bc1068a5b01023afc1098a1503820abc53e85b91ffa07ca85bd047216a0634574840d15ae14247d7820d14c202bc51181c101023afc109903d055e2a347fec17303161ddc7fe50b5a16a24d420b8ae8a16b109c20a891ea167174c04f8408a0ff41fc49a8423120d41fe21384251569403e04c900e81cb039483f50b18566070480f50af827a1ea2856c03901a542ae5118a611496070415a8e51843e3942854c1c1056619e40888ffd0526429e3b78778a14b109c469506da0da0ca2823c217208d428e3a981f2a0930b6482450a183163ff2823c6ff041e085485088f911a6062c82f891f011a103448985090bbe1b5c35b82af05b23ff447690470eed428620b841f042a083c37f90a3214e4284852868105b21adc2848f451581429e7a28a7ca14b3d1452d50a39e8a2852850c08303121bfc15981c11ffa1ddc0b981f30b6a177a818c50320612a86550891f0826241a550c425082e2a8284fc40d083e106c47f509ba13624d420e8912a13b045c7de509b883e109c56b50998be2410a84bc5f10c31425608584ed025d424e83d812320420aaa3b4c1691fd60aaa314c0e50c52056c3b48254a113422408e822aa12301040d650899eca4224116508f8b3e073a846c179025d422e339869ca11317e426c4f6b843e3daa841c4f5030a420a843c0bd045542160778480a107126c7c8c5231f221a6a0aac1c102a94206190831f09ad41fe3148254a0fb08e47b5507b875241e609084daa0ef0e8483b4fb19f6204aa83bc6cb0d9e136c0b48f4a8e7b1cf409850758e5e1cfa839c16909b541c638887c6a0df1ca43c6506d8b0a41ae3888784a0d302b468c506789363f9a832cf910a45418e1639052a0c316847a550118cfe404282fc6ff1e8941761a78404a0b714cc2a08618a04307340e485a12041416633e81cea0af1b5c2ef50558f6a1ef2829ca310262414639d877ca09f044c08a8028a09b04640a4504b8bde3efa824c1171f59411e0e08173207941161f690438ac61862820c6cd0daa1ada81fc6330dc917d62fa86e4a07b17040f94fab831e3eaa81dc59f03a1406e165901aa073158c19d503794621a7481ac7e10ef140ce0e08292a06319fc817c119202140b60c68f888fbb1c443ee502b9e7209a2814c68b09b9409e31480e508d540961cb83ea84531a1408d82290559408e39780fea043048c26d473d8e7a200a80fc1110cf20a4a65cccb903c639a280ecfa907d517262e485dea0371bbc51850198232136a80bc57b06bd40560b480aea027042c2788673099140461d084daa01f0e9403b500d8742101a0aac6750d3a05543fc817303e5402e1d0900982461a2c26d500786961012802c34b08121b6c240500382fa1be451850018b6a07ca7ffc18b0df628c43bc875103ce0f640f44ffd8df628c27edcf7702613ede33f84da9f631cdc39647318e621df27d0c10b0ce63f6a3f2c7c10fc93e662e081f49f2b1c4c3c444c78ce6131a7c8c7e10f793e061f783e90742143a7b4c15b0f993d862e384089e8b171c2ef480b86961202404c6ed100f13f42914805819217ec11847fd801e006c06a47fb8d36155c34e47f78aba3d82113c2f3044d1fd62a88f448fdf0dd47db47e98de63e523f3c3cd1f311f8e0188fa08fa719f47b4433d863e0cf23e1c2ed1f611eee1738f908f6f0c4c7c04781862a1f4a180c2e7060107ce17681f286930c541a441ad832e06b20d4c197035106ae0cb81aa834f065c0d341f585da07d20f7c2ed03dd0e7618b839c83e30bb40f842218336088217ec2e705f90bee17382fa85f30b9c17c432986260ca2192c31306490cb6189832c886b0c6421a4347862a0d1a219c31908651d0e3c087428eff1e043bf47338f021cca0adc7c302b51cee3e1873a8f431f0c3d047758f861eda398c7c30e6100363ba800c8e531dd439447238eea1c8a393c7bb0e4d1d5e3f187568f5b1fbc3d647618fde1d823d8c7ef0f611f863fe87fa8f6b1ff43da47ab8ffa1eaa3b7c7fd0edd1d7e3fe875e8ea31ff43a847cb900e1f2a38bc8070e2d1ebe40387ae8edb201c3b64763900e1d8a3e7c7e10fcd1e963f487a48f371fa43cd47258fd21c923d1c7f70f451d263fa87488e171fd438547a78fea1e9a364c80b0d911f3640486c88f972014364452f8f9a14ba3e4c7cb0a5d1f1e3e4852e8e931f1c29747478f9e14ba0adc74702b5) (ReplayFast.packedGroup 6 0xa247994bcb8a2e0d8c8bd84ab17811a4e3498b3b07b22f22349d175163a2cec3498b9b179605d40b280af015a1b8436884150bbe249a8c3c5170a2a11047e1801b0a7a3e2a8bacb1d16761a4c5cd8bcb02ea059428c80af015a245a5e5cb55179605d428b8165229e2eec228844d178a2f04255838b167602bc5d38b1d015a24641f991751761246628b85150a322464216891a8d272f2c8c391570d2545762608bb1230645728bcd183170101ae0358045073a14b40064693a2b61a4c31f8fc5094a2f02349cb55179645e42f1855d065a1e243e7860d23122f145e486931fe62e3a8c4c69117913fc67f88522a30f114c8bc425384a62e228c2c0ad07e6246a8c1c5150a32460603a85a1077145fe2f88230a2eb0f8c8ba517d8d5e143a8bbc68d0a1d456e8ad817502ca14548bb8bbb167602bc58e80ad115610b4453517b86fe2c728bccbbb22ef453c5aa51758a2a14641d983b1002245ce299878ea2e3103420a8990a2df262420e899ca2db265c20a89a48117021c045870aa2d70a5416f516980320ee28b3c29505b94596135828ca2c70f741965161817a034a8afc5f10c35457659d8b8103ba2f2281ec08d2079456e28b85191332456c20b82171151456e28b8519133210544d551598a663fe28abc03716dd428e04685c121454556392871ea1a3062c37d867309ca0b148689035a06a1a6a8a9c4a117820e1c58d5151817e111a8a7c5170a2a452a8a6c5ef1f85452e05f8440a2930c8417551478286143a8a2c63f1f891a8637686a0a28727ec27289f4a2831a2c09182aaa06f1bbc3399036a02f014c80b50bb89ea180c3f48fd50c9942e685d90b913b144fe381866a8cdb1bfc336513da0d6160a80ac15d202944ee02481aaa1a701a41e590d29837075460d4bef97de08fc5f5512f8a82073a895c2951f5144a6381866322431b6c2ef511d886a001c1a447c78856137c3e34bed8cfe13523e3c4d5096e0f2c563474d894a262a2a6c5a1076d0cd601c80130022158c19a83332242153488e45a5896644cc38186e48a9b2fb429a9129225615342c0c1e31a8d1536299854d0632178c0f181dd225e34bc69681cd032e15b402081ed03563d043a687d10f8e16943038580a273142c08c8512a26f142c289913582321372899c4b30c5e12aa898c23f1ad544be0ee8d2f03ee0732890c013223a2fb4890912998f631848948c7ca25b15b402081aaa25314d4123823f18d6319c0eb912918c9448629a9121225736bc6a2823f1ad6077c0ea8d831ab244a614a8230a23f01a42c6911e97db2fe45f58bfb179e14d411f824717de2fc4118829503ba2fb2893c56b06ea010c1a34b3d8ad60dd459e51258d021aca848c56d2121448e2b583750b093ab61c38eaca2430f641c38a90a23f0f341ce511d9b56350c0f18c78a2370f7c19450a58c76429288cc39506b1445e019802f17b93e567ca832ca22b1bd417e91138fe61932888c7170eed443e32f8f96a0a705f4829510d816e17a421b510b8cbe185a3f9c77f0fe54426146863f0b09441e37a8300a1e314cc87850eb9e8206aa869c4b7073d2e0e1c390ea967b010c8694b2986ea43ca593c56b0bb60db42c14b2396462c9c87d8b2903aa078c5c14b29964e43ec5918b2903ae2cf2882c56b06ea010c2ed910380b63ecc2c150d387e60d1a5b8c3f300d20e72369c6e30da6434a5afc56b0b052c8e5918b71220607745af5103a1f62c9a875c0430ad643aa880c5ef1f7143fe018832b0e3a016a87ec0310f1a1e14391871100ba09e47d250fb85e20bcc17a90df8396437c0e450f987023e9287bc143019d43d607090690fe31fc407f50f380860172878c5410c2943be007801b01a543b600d81b8a1d71e0402d84190b0543a62d0807503a11ece3d987cca0c3179483885848b1f163c3a44ad195a241844c650e7932643968728a3c95a311842478ad0a1cb09d413c8a76a1c7226c13b889ea1c315ec02981b8a1bf14ec00c81b8a1bb18fc25950db8bde184a3acc73b0eb12d6e2f8822c964f2c9c5ad50d98cbe0a3286bc63f051943561ba856b00860d22869c5df05ea0bbc10d4b7f817e034a593cb7f03c62c9a7e3c5ef1f8d11a624a8468a1a30b143dd50cfa19e109c20a88fea19f241420b8a9ea19b14f41ae90cb887a120a2fac5f90be943260c68148864f0104018805d0e3a0c9a863c62501c2061407f872b0f5e11ac19f8390a18b048c34584d89f231bb47c850c3811e024401450c1821219d414850bf8c7209aa234c0e10c4a11a285ec7670ee142ee211841313e142e620a89de9fb705fc08584e71fb6148a85bd0b71d6e192479250b78c8a192c75c4e519ca2269c24b8984a1572abc4d6c4a3135942a62d586a0a14b03bc241507f830a040a557d07f155e12944bf507f891e12444c249ad894212344d650698c4a1932089c11302893b7676e8d0aa0c3129456840c3818e030c0bb50479e1234741e38eee9ffb13e427d84e313fd25164a284f909fa24f24a2c99509f62512763c4a309362aaa728c4a1093225f2629c4f909f613cc4fd4b0383060b14377827b05f9247e20f840d123d2c06178811702ed298608b82aa942b063404880ae926304641d384da925b105c53e446782d20cfc1fe84670856135a476c4f51053126c7e546798dee16ac33984e50d390a4e8238a152136))) (q (q (ReplayFast.packedGroup 6 0x220a043c5170a3215b42b58b7701362e8201fc3dd006a01142a98313229e145c28c8069016a2c245df803f08b60e043f180870f061e343c2870d1e823d1c39187290e220e7c1ce80ab097602945d1809b16f215b4020909103560c9c2c285830c4e16e406f8643068502962b5804307ee029205ac3dd006a113c8698797065900fe8a78b18800f022c035800b008a453c293800717562efc03485910b2a2c648a780ad007d02961a4858500ba190432187b308d100fe1ee845b010e00d42a9832d0f1a1ca405583810f0a1c44584807f024e43e487f86410c8600fc7b440878702154c01e80a4800f14ac293808b00d6002c1ee8035008a154c28b8519089e0cb43c187a704a62c1c5da8b170702021c8868433086e002400380b5086a118c5bb809b07cd029605290fe81570f7401a8129015601fa1f3c17502ca02b41f380af072223f2231c3810f063d041ee8035212206ac23190fd011a18a221ac5150a3212c2043c381160e0f7401a8553089e0cb43c287110f063d0438685270a2e146433b84b9010e449c5d0809b16ee010484881ab064e161487f85830c4e16e406f8643014a02ac7b4408787022c1c2dd84b90cee0f7401a8553089e0cb43c487cf0f1a1ca43c187a70e1a14ac272860d0c82190c3e687a1010e0fe426484650979021e04384348993147c0ad44bf8e661b2225ec52b0a4e447221ac3dd006a139c21a44b187ce2af2129c06b0b1a2f34295806b0116094c005844f07ba00d40228553065a1e0c3d384b7086e10cc0588f4700d20e6c10c85970f0a1c443c487cf0f1a1ca42c585270962183434a90f916262c5458884bd052a00440e744b18c8e18fc242851709620f9c28a90c7131d12f60668125086b105c03f400ba29e01145ca8b9f172e15442f18451097a10d425b831721a61e7438a87130e8e002c21b44bd8a2e14642b6856b16ea026c5c94463825202ac032c06500fd10d62c68b9c84a7022c03580450da21b743318253172a2e7c5cc864508ae0e6425b914f172d0e6628a8af6868712f425d8f6884a71b7403586d10cc6022c0228553006a0e648b187830e1a0d0c1298645086a2c6c0209153015a43fa21ac045086a2eb459e8b1a886b145c28c8b7b01362e921a1c04517860df401a85530732458c5da878d0e461b74368866304a610d41a1853d08c612948798b1e88c7145c28c9119175110d65e185170a2a2efc1fac4b7091e2bb21ccc45b08aa2f0a129c253176a2f0c22a914f0a2a2efc1a2c4b715ed0d0e28b851522a1094e01a85530db21b4428a845b22c61e243e7825315ee1394273860d15fe27e42f085e50bc61ad416c810f170d094e22d85530a2e145419082eb017e111c2f0860d0d222dcc11f8b8a81172ebc1f5914f1772011437086d10a2e14545e383cd0bbe176c5698acf085a2b22035c04504a60d040358b6d03c62f1a035c08b229a1b641e583e70686154c01a834506f20ca43c3806b17790d1622787c686872e740f18b648117022c5d9406b8f3601aa1a0c3eb1fe90cae25b831982ea059428a851915be105c057892484a745340ba816502da14545a98b4d028e2d3c25b8253161a02bc05688bc84a72d345a9914d169e1b6427b83eb0f8d086625b910c82e317c4087c0bd0461022e0f18b6880d7163486981e316d501160228b8f167607945e44065a2aa016a023c49b15b9011634980451736158c8a68bbb06322d5401c833b01a60d8c05880bd17122cec0cd8b1d005a011c5e0838b174e02b4021805b0e361c2c034806704a5011e023851b1789011e34985150d5e143c0a18b54808b1a4c8a68bbb0a2a01142278b55178a011c5c786af228d011e5b78693229a2eec022844b1782145c256865f04822e32022c04722ae0112023c55917910116349914d1776145c8ba84ad0cbe2e3402280b1016e2e242f8823116762dbc0ea824117020a545c74045a2ea2f2c195878302e22e9c3498517090a1e9c8a68bbb0632145428c804515be223c576843701160d0c2f3870b00ca011c349914d1776145428b8aed08c6456c070851915be0614585874307ea14743644065a2b6145428b8aed01c2146456f81851616011c3a187c51fce105c20a8a83124a086457a404780ca2cea022d17517960cac3c18171174e1a4c8a68bbb008a45741f9915b030a1e9c3868693229a2eec18c8b0b1762460c5c08199011601ac21a85290bc217a41a48b89021e179c0238f52821f145c27284e715e627cc8248231017a2d52035c319085e0d02022d17517960cac3c18171174e456c34985170f0e1f7c7a3870d0f1a45345dd83190a322b7444280e108c6011438583470a4e15bc0358bb123062e040338b3a80d7043c8ad81850d2645345dd831916160ef425f806b0e861b245e486f70dda16ca022c693229a2eec28c851715ba118c217915b01c222140c28319161601141a2874922ba1d0c0ad87b9073216345e443998cee2c2c5d884c9230614745c085930f99094e8bc8bb0809301242b8834682e31a4c28b84ad0cbe2e345e581710dba146404d8b7d04d22c7402090ff16aa105c7998253147d0d0628a851906860d04385874900c60e642c583b9176145d65e5832b17821e0c3d38693229a2eec8ad86d10a2e1b7424884a515e219ac8bd84350bd22e245aa91750d2545ee349914d177602dc5aa8b8922eb) (ReplayFast.packedGroup 6 0x2c7e14b8230963b128c2528ab4906f20dc7284b1b8e36016a58cc5ad00fa31ea58bc6e90c0a193258ac65f0ac92c4e07f8b1182a604aa587cfe71ede1452586cfb300b52c2e3238f22961344b46a64b07835e09a2582c65f09652bfe018805b0e3b1c743db4af7822e0aa2576c78b00892b9e10285d495cb33a41e28ce495bf2b7c70583cd19112b7e1ef83c519192b761e38cee95a73be478783c71a552b3e060822e950700c41c08a3f808244b4193c32700b527e60c6814493e744f4194493180320732497c0710399246e10281ca8fef0c4c3fb4919892a43d245ec5991ff5089e2a382268e8f18cc3a34593830e164a387c6e90e1d223e37590a8910f1bb484148858d16424a25fc17f097d04c627381308cdb0bc433648838a9e2c9a41bc4a51d8d20d62768fa08f3b15843ce45bb81d616ea3f1c2c720051f7601b91168fb718cc86547cd857e43023e3c50512611ee60be901a8f67140c80847a78a0a40ba28ac6fb05f5056628a81588f3b00dc19447978342067c3cac2df05ca1e4608b82ac808b154c022474989960eda3a3c5490a8e3cec014835309011d0e27090668e670e9404c84048e2b18ec842470f893242ea36ec62704a91b263648903082e2a7236cc615219d1b4608c84d88d931094209891a8d6b1b6c36b85fd1fad1a5634a838706da311234acefd06de3142321c6830c850d6e028835a8d273e8c6238365187d19de0b3815f028d190e08c84390a0a1362320c01b01d24332314c59907711856212842308262472306c505088918062b9835c8bcf01340bb45e588361094209890a8b831094211841b122116ee0da82688b2f125c251899687f302342e083f88b2b359c11d8d3e8b270be43a987c28b23034c0a3452d831a02440bb452b8a5a1644295836d188116462c8852d86f614b22c8c52b1879163e1b78e188aff358c11f8d8e8adf35a411f8dac8a5b0e1c1b78ed88a570de41b28c488a5317d411845198a3202540bb451f830603fa264c19d063a15ec7ba44bf89ce148a25ec835106e152a217c48f085d12ee24d84f71b4112e610f824a8963168403a85090a0e0eda234c5cb0a9511960bf86fb20c5118e36786d70d6110d637e86628867063c1884131821604c2218c17f025d04c60bf8130885f1bcc83443f789ce24921fac5f10c290c9619283e7800e2c9459881e1167d0c961928007035a2c9459f823703ae2cb459583cb852a05c2192c325000e2cba1cdcae1082e249a1ccc29505c50da61c884aa868b02b403f434385b21ad2196c78706571f7c2d943279e821c6a0d5c0410b0a1d2c0d543258cbe3f12175c7230f29094e12b822c835b001c590419981c60c920bacb2b23062cca0b2c1990a9e163a094c27b016b03fc39882fc81632ecc25b8bbc800f02d405880072306049e0ee8b6081c741ac7d240b596e602c60039183014902ae10d81bb041102960f181d51709022e00f801101a9021e2a78eac808b0e043db400b824a45da003c007001601147f98b9103be2dca022c1e316d207940f183cd0b1a001c0058045010e01142ed854f0a2e145428c8b6316ce050c04d850f16ba2c3c346856d070e16cc3ee8582810f153c1f9911f0f321c44593406b8ada160a01fc18b0df60c047b78fe6801701145a6800b007e2d242a98035078e0da419487830e1a0fcc8938b0c807f0c5c022808b0dc21b4428b85150a320f041f9836d007e2d5c2ef854f0b1a176c88f8a9f110e2b9c57287991e8e1c5419787110fb61d1c570857f0b66178421786010c7e1a347e186131b3d00fe586817502ca146405680af1215002e5a680451696002c5ab85190a2e026c5a28b0d008200b48c38b4f032e01a418b808b0a9e163401f87d11d5900fe38584310e91002e58680450dc205d436881650a2a02bc5ab85df015a176c4974007808a145c0b2816d0a3201ac0038b53169a2c140a38b59062e01a41e5855100162d2401a845b22c61e0c3c687851e823d1c39187290e2200fc242808b010e0e7c29685910b2a02945a5809b168a2c34020838101561c2c7d2805d035a038c32086470c8612fc07f40a596b22d4c5a4845b0aa200d48b187831e8e0f2c034808707e60e6a043c5170a2a12dc5a7832105d6021c5a3408b8a2e14642b6856b168a026c5a54087847e2d0a01fcb5916a62d2422d80450da21b7428a8b510cc6191401f8af680172d6402286d10dba002c5a886630c8a115c1cc803f89ce27e2005c00b169e12dc0ba81650a2a00fc58680af070e021a01fc17502ca145428c838b16962c34057918480170c6c03483170a2e14541758b471f8611040cd853d0162006c7c58b0d169600b41f980430e1e1e44893400780d605d40b285150a32022c003914f001600fc0528129071602bc05a8ba316320fcc056891709c2246a05ac06b0116001c005803f014a04a405a8451024d04a628b84aa824f05d40b2838b175202bc58f83f3015a246205ac06b01160cac00540a5a29e1b4436e86630a3614545e18bb708a20d1201fc08b00d6002c8a79145007d021e0568902807f145c28a803f17862efc22483f4807f01143228bb708a20caa005d14f17562ed422886d90da20f5c3588bb307d61a445664007811601ac02286d90da2453c00583130aa600d41ee8007007e2eac5da844f0bc60cb43c180870e921ac41f68bb30d22)) (q (ReplayFast.packedGroup 6 0x38ba8bac3d9077e34228b1c3e31f8945767288982a1f343e454a4d4983aa35228adc0ef0959455e0208326a2ab2b2420a8aba9c53112c714455d8aba38ea8a9c5551e4945462ac85531c71424e2aa855b0ac23bda77fcaa9082a2a6a54fc40d153d2f5677f8a9692a72f540eb8bd084ef09dc4a94e6f83aa39ba60dcbe71836304a65cc1d719713c6678f838718ad08161028fa29e270fec7b94ef983a63b32773cf131dde3be42268ee69e273c4c22584591e313c4e79184531e2530662fd9092949b30640eb8c02938327044e382bb149945362738ac693830b1c15989c0a28f107420689f0a28b09e4515513d99c20f0475350f39d6e078c6f950b1959213dc4f54773a16207043b98757207925d64ba84a521e544ee2ed911d99da078c7024e5f99de397c0ea8e06a233279424d893c938b0b1c15989c4a22f070481e5113831a02ba886c6db0ae62f0c7f844318216139c21850fd8df20c0287cc415151d43d613b828112a129ee0ce81bc94cb29ec211841514c929ee535841314f543ce24c896ca0eb43cc2119074a193405486450f394ea106c53550e382f204b2578caf10922269a869c3a10809434625284991edd433e1c38be0a0e30754715502f82be05bc0574eff894a25e276ec391205e0e521c7c31d06360e3a685ceff15d12dee2b98b7a909b213483847e78ec212e236ec6dd02a60a421f0c603093213d47c843dd9a163b743f383e107ba3b7a327c6050c9e2c0a866c60521a126b64d686928fe7105c532464f8fe6193a865c8052149201e37484a5100d02d624a80b49f9b3f342a54bbb8696120a58bcbbb162d2dde27b8b76a18f0d2c85250c18fc21a5a85dd0bb11ed2c4639d8b10a177107447850a984fe259a849c0c90889422e84588f904fe227a845c27b04fa22ba472d09f0bca23f246bc427083e29d21abc35721c60a0413c88d686af23e4457827511c901561ab8054962705e4589508588262482841c34f00a939462118e50a0eb1074531506b8966336a833c6f505f941962368390a0c715cc1b0502f869612b2811c5f1045d406e04a84049dff107420a8ac0988f3bfc1c3836d188d3bfe62a836f1dfd40460c5817f030a24ea801c95b19b53fee37b8bcc9fe315cc1ac4f8b8a623e2a48cc6f5030624627f3c75f0ef11afe5e086be816b038405a4fdd8df22ad209ac2c31ad2414409a46e3817a1b8a5a1cb43082a10745384f8b8a661752371d0c30a8e08ba370c6e30dae1b843678f8a9f8b16641da4f598dc61b8476c8bb71eb13f0e007801101413ec6062829704553e96026835c9f47166c0e64fa180e205da7c5cfc103713dbe24789a29ed303bc5df826a9ebf0e045f04f538c0e273277ec6e9094a13e429148878cea0af44434bbd8c0a1bcc5de4ed98b36072a763c0e10c4a2f1624f827f17893ab630b8f229ca310544bd4b9181be2e42705c6d70d9e1aca6d6c0df2045367e27b8bcc9b1f0b0c84a4c3d8dda30f26b4c17d05860bf25d9c4f517652dde13e8b769ac714f42a085d496b305e417e877b0efa1cbc39d8b588fe3037c31387f0925f142423142a7854e24bc1544c518dda13f45e64c25984a09aa624c281160618148894c4582120adc0974c3d830a126c27a8ff0984b059c1564bfb869611ea5f7c19d034209925e6c1790a461efc3de872f0e6e2d665ac80fe977b2ef429144698b9e11a25e5c6e90c06193256ecec515ba3b025e4c27b016b060c05a4bc58c0e1fc205ac2c301692f0e23f847b01da0d725e0c321063a11ea5dfc1a1064217ec2a546bf9e761202329c5ef0c31193e32986bf0c9d2ef63df87bd0fda1f843268bbb8d863e9a5dcc2d90d652e562408b9508f52ede03681cc95b73d7c55c476f8c0e2b6a3a0c76f0e812e7e3f687e1173d2ed603e8104973f18145cf4bb3858a2c3a5d8c5090d6d2ebe08c850509b52eb628390189197103446547f18fe219325d5c2950395283620b841f14192ea63df87ad08b92e9e077826a974b41943504ba38ade15fc1ba82e29743010c86a82eb85d6016a5cfc6990d8619325cecc11047e30925cdc6ed09ea148a5ccc18d0a312e5e27e82cb161d2e5607484448b23007c08a85909727037c36e4b91843a1b725c7c4db09aa04747dc4ae995d2103456b4b8d8e62147a5c5c62508d52e2606f80fe8adf15bc6a1457f8afe34e25c3c1791f6203fa5c2c09b07212e062488aee961b010c5868b5e96fb1ea40784b7b869617525bcd07501fd2dde1618b0e96eb048c08d844496df1f447a0857096cf03bc1344b658ac60fb25b1c02f00662f9a5b0c6d70d9e0b6435b45718ae244ea58fc0c5163d1ed63da87788e7b042c39e908a85c72fbc5fd413385c6136a082c133029e04d2080c10502a204025aec1091fb92d660a9812e96af1d845aac21d04952d4e11f8cd096a325e45318281152d2d3e5a7827f04e6226a5a7c8e504e222ba5a6c4df07dd292e525827f04e62562525ca4b04e226ca5a5c97304fe2a321e3ce13192e0f1c7104b498b5616b454c4b478a061ac25a2cb45070a0ddc6034b45981a0dec7074b27964e26cc24d8afa968729d42068a7a92eb25d424d8a869677048c1564931926206e2599c04115fd2cc62b6912d165f1d2c2c1491d923a10344884b2d882e29ea595c607093e369a593c4a509322692590c6270e1d0b8e091811905c5) (ReplayFast.packedGroup 6 0x1bf4335525581923d52926c50301ad491e92382712499494e2438bb2a4a303a491b524f8db61b3c3355093a1264274709854f1c2146ee30786110a952c2e5858f1e92ef1c148dd495f92ee0ae44af524d84de25ca925cd7d1af611646c25249894a2c3a892c70122493a7674e844d1d49491e4ac827b145d344e6598d1308a6347a922c1cd0392490e2cf82a8a48315dc3178360a47f0f4c01a8328a47b0f64650523ba0fe349c83f83d119f548e61b0853b077148de317847ea46b025404783b4a4670c741a880e92465232e50688caa46711fc21e854aa407154c2b689f29bef37cc3228df692db480c4b65231882e2672917c8051ead48b62e39062866b0ce419a8336a45714241f74ba78c762e9a071c38101c60112914c4cb1831489e1a591d4a44b15ec0dd8f570371488e7d98584a443167426783b6a43f01d42d081cca43b17cc222521b8ac6186a90cc70d224d485e26584449abf08fc1238d5e9adb361411d8d6ca197432c7ab4bb18e020b6c5d851c9839202648e452158a66150430d52138bde186a81fc5410889145e28b903e846717d4119521181de18ec0d7826aa41f1ea406951719ede0aa4342861aa2df025481790048f5745c48b7445f8a46117c3d587bca41b1bbc08584f120a50a463618290a4170e9c5c752098d023e4a903c34b203543fe2a9838121fd4816298853d0c351b7615c86dca407480c10988a6a407085421389a49f4307240368fa0a3770a1c318866a8edf46ec305876ea4033064852519784fa09ec4c9517587ae0f5467e507f87a60f6477b506f92d209c45144b7d96fa05da65fcc9703a632fa730c3d3006a0ca4837807e879f0f441e74d1783ca32122aec5530ab932ce22584591a2d2f1e1ec83d119ed2e968ba8d1d07823c225cfc19f232d2db631882668f03413c0a246259966398470981d519f9069e7a081a6879f0f4c1e78d22885f1294212877b0fda1ec43978281084e1bcc5c580e10c4a10bc83f855100861e0259cc9e509fa2b323f3cb6d178e078c59c47bb8dde09f43dd877b173e1de23aec6ed174910de2f184368dbb09cc10f86750c0a1b743ae84b88dbb1d8c3b686dc8f9b087c3e687e70ee14796281907a824304848f251ff8e0a19aa8fdd1fb0bbd47f64018698a0af1b2c82b51fb8e061bfc30951db896612b41a591daa3f33d5c8fbcc191ea9478e20191e31e95476e8ed8408a3eb0d2c1c851e1869647828f9c5ed0bde1b428f7c1232052110c8f751f1824647be34582a89007200c3bf8a30826b09ec09a480b8c5e129c40551ed8a72152430951eb842622da8f4c563066d479e2e783550811477e18f856306760cdc00a91dea34b1b3c36691a4a3cb047401451e382d20ff426e51e188fa11ec0b786db0811477e1d1854aa3bb100c20286db23b705bc24151d98cfe1372839c403080a1b5c8395029824640a2341c6830d0e152a8ebc5c71e95475604a8408a3a700e419d47a3802a009406747998f461e628e8c5c7239f1c0c2ef51cd8e0618bc33151cb80721e7a7e6c31b065e3f3284fc64b071216221cfc58d073d2a3e016805a91cb239484f8417151d472676c90e91e95471e307861108d1471617986310dc9153603a854ca383014c8e051c38c5e1992794cf2903713336649823f199947062bd835ca11f0a7484751bf8bea08b256dcadb237b182c3028aaa8be717dc2f986e4a3772b343028acaa3733d0c5af47a58f4a1e1a8dbc5ed0bd61b9234bc681055913ae33984eb0d2d46d60c391b3859228c27ccc08d1f3146c607082810df6468e0c591a28f031dec3d88b8b082e2d7c7a18780a35f1cdc3bc82f8a35b18b4315854aa3571bec0c491a2a3531bf4754d1330cc919467548eaf08a63a7a312c625092a19428d3c62f234b0d2c405816f0811468e5c683009717038424a8b8aa32b086c04f85d323291cc639890fc972b19fc33d86d5094e10d43088b9506a23dd28d0c6fd0d61467e1a590b289030a047fb40618c1e10d202fc62f09010006030800100bd466e29d854123354676298853517862e548cdc44500360d728ccc5770dc9412e0ac867f20961ac28cbc19d041146562038fa90411464e15c82c5149d46460c38a30a31f17bc21f518d85820b3c537473d82f60b4c03c873ca31700e419c4f21837609aa780cf2106ea3c028a8d13913f2144a687c31d1a1d2b9e2cd8ae6a13b15848a84b9384f22e4a48dc59b123519063198640975b19fc5d64b678c762d9a3edc0e90fb51f1e34387c69edf0b6484e4f3589be00fa76fc3d9077e3362687c5730a9533ce68783d107b20efc6794e9b9d360f441ec8cd69d373a8c1e98ce09b93078c6e44e5f8de6148a6e6c3bf1d352bc679a8af1094a3dba65acbff1cbd32ce65981e303ba3732659ccb503ae32225ffccb317fd39be71c8e6f1a4d343e68783c107a63b7a687ccfd077a343a659c1e503b607846404bff97fe321c0eb8cb297ff078c5ff4f699ed23d528c4c4230836104c55f4ae3882a2b8c2528996a30f0d2c38a4a6989ce29a2081c1030e620be28c2ca73058e27928bbc3ad0a1932e665c9176a2f712644cf4b819702269424389aa9703126c5c04ae78aea2b9a8bcc1df197d372e6fa8ce103aa3962193c02d064d2ffe0ee81e51b95254e5ff8952997332e46e981dd19212ffe0ee81e317fd45de7348d1d03aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa1442e882d108e087c7b590bd172504be416812f10ba0494012801504fe03341488539060634d229cc1a10606357a148c1a11aba08fc699412f90aa05b44248109105a0a440bc84f7025d0a4639a876d0e721d9c0b68849021204940128015105a033429c826d050e211c06f821f0522095229cc1a1033a1fbc4238271043e35720b6c1a1033e1c7441e85490a721a7c7ec82a510be05740b4816d05a2205c40c861b034235b4704481985de00547a84817907a0b440d08025002a03346af8d348d3f06840cf871d107a0c7442c810b004a005415782d710be13c4339882d019a423439d880110be15240d08539033e215430d860b1782351c0eb869e863b048c18e4811894a2ef2398c5d31f891a7616d8f928a8f2b0420a8ae88a87005c3818fe48a6f124443944bd8caa196c372432d8a4e0cb222ac56d0aaa16121efc6db0d9e198a1c7c6ef206a0bea190c459089a3b9218fc45708aa1124774431d8342067c34582ac863705f40bd8814857b13f434e4059a34a3d12013d0150289008e0c187310a3d005e6c884bd002e14dc40c4017897a36444178d9110ee0164428801701020234768886e802f3644013802310c2151c11780df030a0af443d8017107e3dbc18d82b510c9005e1ef8017071e2de4083810b102e21d218dcd91004621841ef8547004e08bc1908f6f02b2219443a81110e823daa15ecd9110ee20ec43540599b22083c43b40239bc20a240118059042e0af400b838f007e137c40842bd86360c7415e405986360c7418f80591116406c41382bd87223a7202cc4131b2221da011cde30046150c0e682bd002e0c6c18e8213042a20e44138a4d00b20e4443b4a4d949a30c200bc4bd002d218e27b8c44802f36444178c1b1b223aac6c8838f002e0c741908863214a12aa763c7030cc9218e60d8ec7057a09d44314ec78426306a755c4230a6d306e6c884bd1031254e4a98c1a90c7085c4314e9f8c6209a274ec425103104ae38b8735025539b637685229ca70b542194e1d8c6219926f0cd911bc10176018805c9bc30e3c259801695a72b4c7e88ee1079a33fa6d3c18321f92d6637a828116b1364618d831d0721361e7a191229033206420b842710de49c443b4d5b8de612fa5dac2cd17692f066978d4f047e356a38ec2d50e392236729823f1cd91456162827d0a2921ce070851e90e3061477e483b85920e3c7e584df09ca13f443a9081107d0f7e17382ed07bd20ce86087bc8a7f11246c34537863a0c7c20a901b10dd12f618d831d0a55124e165920c89133a7422c844b1d550e3e25e838f092620bc24488328927122c2498870871f12141c744bd9076223424285470a6e150c29f84bd093a0e3c4394895859642348288b02907736442428bc11076126c44a4d91894a12644194d898ce61bbc34d4d0980f2414a48cc16d0dc921e60f18e00843300dc2b08218903f344c67b421987863e5410c47ef8c62099238ec11705491a4e1238da681ab411c06a8edb079a33da06ac3c501a90f7e6f1885081ab0f7c684401786360c74349838f06360c7400b8ed7187e383c01780d503461c7474f8d9104f609f43f78eec8e3b0c7419090a510e60a241428879057a20bc37a81831d8e21c206ac31b0a8e009c430822f1d0208fc10f8ef11b1203544324017871e151c013831f0642246470e8e230e3a21841178de1043e207c43284b71c563c2c7008d3f004e005c87b4f0b9bc208f42ca80d51c611c761c789190e3a47646c8c38f057a08541098d9110311c761908e230e3a114c438471d8e3a37ba48cc38f1232085c40c9271082e21ba48cc38f10ee0c741908919214a21cc6c8881904260af44178d9785821be40c180e1025136461c7842710ed24662a38027002e08bc48c80d31acd24662a38027045e218429b831f064208ec10f881f1e16497c6c88d7d1b2e12dc48c8da09e17218410f881f047608fc0138017063e0c849378ecf1e163c5425b90f71e3949be430821f10ca151c013822f01ab151c0138537002e186c7b780d4a3b309ec41749198d5e186a38ec26d063a0c848528289050a21cc43c82bd123220ba02ec71d00b94156332886d8daa1aca435c2150579205e18f832123b10af682a886d24e221ac20b8217102d055615e8154a0ab415418e831f082a49ba82ac427102d20d627e817f0dda121c41a90550a4549c618e831f24d949be80d886a9e230b340974de3841a378a411cd5f1ad9207e18f832110ca40a443a4811903e13dc27088112102208a71bc18f05b63eea6f1c20b1e21349671b8de3047237c2666cccd1a492f063178bc09e23083c40b8f1110d610644364f118ba60c7418f809f08153b4618e831f0b8e102a72ecf111dd6114c78e46bb8d763b4472e81d71c051aee93786bb1c6949be0e981e11cd5420608c9080a4db171c2014895894a124493688950c5e2232936c48509222f044464f4d813e3d32935c485007d49a610781cca4cf091c6f0517fa2fe201406280d68bef17dc21f47f18c06127c3f851cd894e473256fd18b028d0f1e56f83c6a4cb49941238d6ca4cb351c11e8d30a43b1b94268921c8f4b1e9421449f589c613ec27989f4a4c71bf4255866aa4c301cc1dc4f6986a218ec7b4525b8c16126c92d525f9b4e34fc11f8d66a4bb09141208ecea4b713d43ae525993ee2a145cb8afca4af) (ReplayFast.packedGroup 6 0x47124bec0071ea114b6003852c8cdb001c33645a5800e16922fac0070be925be00390ae9267001c58040c3800e030a3e9c0070fa524960038fc090bf001c42f4689800e1a223d4c0070f511b9600386e482ef001c0bb47ff82fa0b0c8d787fe923f121c4b748f5880e296a433c0070bce0d723f3cffd10cd149e90f9008873b149c1ce469f923e2b0420b89128893121c24d897e886f2a94248897c87cf14f430c4007800e0f9a192c25121ad0c6605e90f6835b007c0e74007835a001c7f987e682eb1c9c03f4009873e002421b40a594f2105c47a4007835a453c00380a50631001e8a78007166a11242288b37064a2d02093c011003e034a042c2e7010a1a7c0c391108163249427a8932814b05d40589183014a049c5b940b18162078c4c64175967e2c9459a81d7096e05d24c6cb69096e2daa3a0c7412065252e8cb8a7704fe25a248cc2170bc922267c1898d09362b1243ec87d09ea138456a486790ce27bc27289e890fb2b342728ac690cf139c27e8ad49083210427b914c908327a427089e49057278c20a89ea904b12647e9482186720cdc007853106b9193e13f864e857b1bac16985ab057920768988d44903734ac0ea8e70808f124420a8046902b121440a8415134a2c9c2439237135520562428997090e12644cc9237133d204e4098947094a2872409c4990936252a407cd8721a911f648c80e908f92036091868b22820aa490f8f6520510c760f986c520650c6e18e831b0e0e1b2c37f856086373d1418d47f9990a338c11f8cc28f2319fc5a346678c5e199a3accdc703ba379a29cc1dd1c7913c67a0871121220944884431d94f6074c09781ed063912e65d3828c895f36846cc8d8a863b0c0c10d431b86360c7429c84af042a1fe218ec31b0a720c74257c41711110c7618e831b025e020c0e982af095e0b6425c8867214207043bb817320021a6225cc417063512be17b90570ac10c7618d831d082e210218ec19f03420bdc0e982e505ba1a5c08380210a8a0c741dc84af07d6137c0e982af0df63422257c41f082e21f218dc31b0a720854412431b86362054257882b103614e441284b90306203225cc8150dde28c4409905709710c6e40a84af1056206c0e982af025e203c18d82e1063a1e44410877709e2124c5c59036895f207440d81d3025e12bc16b82db1026203c0e0883f0eb240f2257c81b0ff22e4c40984af10192e4e0c586fb1463074c157812f0382428c51844af83a60abc18e82d9095e20a25c6c1c121452e2e0b981dd20792e1e282811916f1179e02885e68e7b13c439e4b79831a051a574c09d0051293627d803e87c306241f0491988f61c54319822e91cb19fc3594891a19647045b3488b8db61b3c332448b84f6122c0708b8d05f1162601c8b7e8b0f1624292858690f715cc8cc48779e9215c243ac2cf1f4d005e00b91ba8d07005c3414121802e04823c0c0170f0121ce00b904e90df005c5ca486b802e46b2434c0172055219600b91c688d3005c23446b5802e1ad2431c0172185173600b85cc90c3005c7eb485f802e3e3242ec0171ef5053600b814c90b7005c7ba4859802e3ce242bc0171e7500a600b80288a97005c2a540ff893603fa2c7c58f182121561bc923e90a7075c0f18c9a90a331fc0ee8db088cb139c232484b9c7e075465541038306040a3e5c7cb07d1212631784a7227d211e0b58918908b0d84421c4ad072520fe0bf88628643115c1904219889e086241ec2af24c920ee02992248bcb1794472482f894e469a05ac6f501691e5e0fd882e8ac31e5c0e942278a92089a2aec5610ab901863158060812f005c0f6812f012d20e61398dac8fef00dc3fb40b5850202d209ac183026920be2cd8f588dc70684371482d8dde3122413c2d118a120661ba8ba0844f18d4113480782f2201a40bc09d21051ffe0be8d8e8f970fbc28283b88ea702547a541f5a1421d4c0fa41d38ffe1f2c0e981d903b6325a3ffc19f17fe1f2c0cf91791bb11fe640a841710d11fbe11f8e7c8f97067c65a47918dde46443dc880e8ecb06840ce82890fdd16de0c7904c825f04bc10685b70eca105c1078824804b009400a80d28ecb05b410788888ebf12645cd471d8d2e0b7234fc6ef23691a6637f85de8b6f04bc0b68539884e105440d44b98342067c3c844af895e21142708842895f139c27b889085232e9c257416d813e174c5cf412f905a0a4425c812f109614e417c877b0e5e06840ce86fb10aa126c29b812910ae037c0b64539825e212c0c1882c897304bc160884a852304bc425827b105905b65d38846825f16dc423882d0a72217413c8291025e05b4424821f17261d943af84b88a7316dc423882d04e20a2c2db884702da21240d0821f0a7237722dbc285105a06840ce8ba710ae0384148816d109200940cf80150fde0994131885d0c3e1b6c0b784950b6e217c71b883d019a042413f8d33170e07546a845b790ba0a44097816d109219d4374821510b61a64416816d10920ba43ff87f90f621f2c5c585b7067e102442946998dd616ac34c45398a7206840cf81d703c632ba29cc1a1033e39540ea8cd0825f04bc148c16d056a2122097c12f10be181442e828b025e217c302885d02da21240d0819d0fde211c10f821510b616ac73b82451bcd04be097883d0bfe1c0416d8e371fc621640b688490516)) (q (ReplayFast.packedGroup 6 0x2022412c6f31049442610b831aa1f7132c1f18533076e007c29a8444924b069449247f184f21fc23e6c11722e104a60c18128857f0afc3e64b59893e2d627b4cf690e29125624a91b0a097141c8254ea7882e2622560cea7082e2b0425289889d4f228c252891294e329c44784d9f848e35e268ec3bb1b3d2f1e5e38eef07a634721dec3d1077a3a9a55dcabb082e24326b9cd731ae12ce610b831b167135ce2258d72a1ef042484650f5892e1122876c26717de21627e8cfd1033a098a875cfbf09b921a65f78868950f09fc54350e784fa09ec4d350e584f626124a7c26f04f6253a86bc0c502ed432e24b898a8c8308ac320822c9f9316546be48e58d7223942864c5390ae11fa59cc8611f9127be0c289688b2f314c59c84f509ee27ba25dc4850b2e25ec54d84bb13b1430e31792568a2f145c37250c183061eee16287baa17b1bfc35b47db8fb6068415650af853208b2851c07307652e6e1728b9b05bd3f8e3408fe2a10b1b5c35b4ecb986a0e1c76546f58dea0bea841c32f07211c7638e82e4a1034314221868a924b2c8c49250718bbe3d143145053a02a0fac90f82ac8917060c2454e558aa2330a1a8c35106a63952828c16700ee21627d0c4fd13b53ba680a8b7893eb08bc3ca4841a02a058c7c48fa08ebb27d4420422189fa1d7205bc0b7044118de31b857c9ccf18dc7744d199cce41c468c504f85e205da750c1d3002e1aca4ffc4e113fd2cbe2b68b2f212130ae615838706f63a82425c84b1b8530be3669120985730ac1bc8c2e8e9b1d345654cbf8a760d8265ec037240532d60eb81e319792c362aa802f1619076665a8cbf03b2077c6ec504d83c607946fd4c3b992230ec675442987b210a2823d21f1b9532c665881db19a93fb62988fec9f1f0e1c6044ef986da0dbc6084edf9dbe3c0c1c38c4a9dbf0db41b78c5a8f4b0f443d28f8e9cd33be473447998b3e072a214c3f3223e1e642144c1b9d9a306c7174c319dbe44f25eccbd91806078c618503583be3382815c1e103c6335272cc1e31d452b9672c8ae496770bc414f8b3aa003078c7164ebb992a07746eb4e59879a3aea72bce5703ca076472c4e579d2e077472b4dcb896632e26e4cba723821c5259fc2f3167d2f8660681e317c12cfe0778b3f1ead32166e58c8503ba3722642cc8503ae32c27fecf5712b53f9629d81cc9fc71bfc35949d585820b3416789d49fb318bc0784a29a1ce28a487a8968945328a48724fd782de3d2a7e8c63904cd3f262d1854a8fb7152c11488628e8f1d1c91987da9e13265c30c43c387863c22344d2551ead1a1634486849bbb37744cc4f958b3e3e5259dc177018217d2345c68b16753f0638285e69bc300646f04fa1800e0d827cac29d03953e362f98fb89f070e947a54811830a20427bdd22f1ea93dd623984ac9ebf001c1af4f598daa0a641354f51924a26327a4cad507b93cfe876822e947b1a9c51e4f3ba1f605845db853b13193ce631c86e49e531b5414c82669e170e441ca84a720c53bf637e897e9d531f84350447d9eca11f2065c0cb00511a16342854a8a2f145c31b854a95033aa4259491f923e25b42488a809dd30d442be4ee5883e29c620b8a70923f126c48f470f830a496a1f0c18907c21b0c38740b181621384272892a9dc3061444f4ed7802e222a407c5510c8e203a768c229055a1a2c21f4eab882a245a585d0b716153a760618fb8947b1ab43724a29947a09e45144e778282064a738d0b32301398e43d835c8c7318e431a854a9cab1a0c71fc12109b524767bc891c9c0b16743724de78c1e0b9248ec41f12392f2e24f8bca9bc7195c32e86e49bc3007c0784d5f92de04f409b8d5e85370a6c16e4ddd853605da6eac28d1b8f196433086e49b6301b40504a5193a20aec52847d59b3235f2195c32b0fa933de68d8f5f19ed36b62be885a9b3f3d3c6794d918dfa1aca6c7c6fb0269362e20988f29b0f1b54365866493f7361c16482c713f5149601880410a49361e54482d3139935b61ba8b0c8a4b016c57f871b0a4a43aa6afc0f102ed3426435885e93e7154c4f94ce99c0a0e046024cc3808215b48814cb799d20fcc6734caf924a06e2628c0bd005131262b1921297872f0c64b854f19292f0e2aa855b1a4d2f0637e8a5590b61ac2521c12109b128d653e8275148523663178bc28beb17d411747f397821fcc68281d51cc51fce0eb81e3196d1f262ce83b88f37239c20b8a548e27236420b8a348bc71fcc477452f884a421225bc68309b50c5e15181d08013155c2c68317096e178c3e4852f0f361c4c0044c3b83c2306e0ef8d1c875304841d480769783322c70d81dd1b9d047e6ea8c9303ba38d208dc11f023600a251ec275050228f2073c0e701952e86305849909ea3c725cfc863015d2e6e0c68932972b02b461d4823904634d25c9c49b04f61bec1618d9e96fb3f241f44b73852a20125b5c09704112da60fb921e9693013c02581769683154479f4b3f853e05da59bc47f01d2034a59ac07102ed2c960c7811705aa0512580cb49152a16c455b4ad5876a0ecc2ce84d8958f05dc439897c8bcf18bc253866a800f001c2f3487b800e21ea25ec00709792a9600391be94ef001c90e4a31800e2df24f4c007241d26660038fa08467001c1194529800e14a22f9c0070be5265e00391b6931b001c794497f800e) (ReplayFast.packedGroup 6 0x3e1658f81469f07100c202804b0dc13cf62b7838705c508ce2e08232896f452c08c84b69e033c0462c4f2d851a3d548554f2ba382101c7964ecf8c662cda148c29105191576767855d1f0906662a98198926f107420f893695d32ba420442f185e208aa250c4a10946264a553c08b1e7a314a549c02915d23e0a479c8f311ed0c1618287088c9b01b4026c04d014113fe14691d9187d13be0c78780846708cc20e8f2a89db1bcc32644e989d2275c54884ed152513a62748aa709de276a274c4e909fe27727c3c25105192a7e87c841d153d3de68d386189e5b405c7aa90e0949f293c15b89cc896f3efc8a5853d096d388e236809a923b24747bc4c3f897212b24b2c16902c2051242cc12701a6216405e826a86ef0ddc61f495f92be0ac4162896491e7105421388f298832adc20a8aa295d3026457448b980961022119c5c11e5a2a52060c0c104651f5625787d48c6f105445c435586aa18da229ce2308a638c21bbc38506ee0e0c6204f17827e04e40bb4f15850e12ca77ac07710ad3bc6843861d0bf22982771c85904d517de33f85f69d9f15747c34321815a321a18fc31f0641297e8c98a890562297a18fc31f1d9e116c7714ecf863e3c547784e5d9eaa2bc2190ce5d06423bd42258f169d1f046426b4e7b8d022a926b1cc1922822012614c43f1ac630a211ece7b1d1e08f49334e8f9d1e08ec7184e7b9d9e39ec11f8e008dbf1b5436d86df0a2d413e827822e9dc7114477142a1884e121c24d88a8835b167c15081ad046549e634184dca4ef1bfc82b86b2a4eb105c4ec4651808215b432846438f8e190c2a5527390b61aca938c4f7007d2cd60368b3499f72edc6ee4cf7817a14a24d3c9a704fa25b253bccf714ee2f941be8bdc94ef0dfc1c48cfa88df11bc53b526f88a635c2513c01b014203024a7c94f12ce09c4513466da3fa19b2932c6a50979497644591cea3fb085c18d85c30b8a3b5a879d2130a25439616488eca1531bbc8fe50a39546105c48448338dda20cc73640eda3e2142a02ac0ed00a941460c48e6c90ef414413e90e480ab027402a404990ee0122828d0a914d901be03783b6a06b05bc8284fb58d020b72783c20f243d3bb67d69141214527ce36a857c865b0ca419689f29d4706240bf889692af09bc4ab474d8e9a126c24c89929d2b050c68b46519f6a160a244c4890ca130a62f9843e982b30541228239180130566148237182929c67798a709b9b003c1af44499202105c54d4437889210da1dec3bd1b9a3a8a734c0a10f51396e72d807d00f622ea72dc9e500f2243272bd0f319bd0d668e083589c4f03041174def9d2a37ba6e8c56321b522360ea888c9af30c247ca86e49ae3374464781dd1c4d2bb66bc8d7086b7176c2c3435996ce0d641ad857704d12a0e8968a830e9e01ec5764ddba25a1d2c5a04c558ba6376a61fce5718aa0de461f4e57870e0dec77643c5878a3c1a0edc1db1cd207840eb8e5a83b7076c7174e17981a0dd470b4df5870e30326edc09f041118f6372887b0c7914e664c85391bb535e622c8d789aa335dc6a881dd18d132c672b8cb119c1345e68b8d99206a37d279bc309060e3e5486f8ed91e6e1b941308ddca0570cc401d4d179b3240ac68b4dd383f63e8a0edcdd303b6380292dc4690ea549567fb87790fc20b2428d888ea47f0b047e5523380f204c2757c0c505553a5692e8e01048638c26f7cdef1d2a091c7575231818208c28bac7050865366666a8deb03c63a5a4ffc469080514fe27b84f513fd12be6cc853f095d1f563ea8ebca003077c6934d1b9a36400478f4ed3a23a3b4a267c3ef07d2133c3e44f7d99f638440f18ef699f300fc5314c3b807e299a60dcc1b1efa30ea1e7c3cf19f13bce20f840d11e533e68ba8ef307b233e2917c5df1e8a3f12506ca0d1191435e86b8415084e24826d6c487093626ba5a9d1a108c636b240acd2b16a6325a023cb81008e20527bec1e510f107665ff81d89c2b0a7416f4e0fa45a177a14bc259052e05da706c5db1c2133d679281e31a5120f641e8e14889b113467a483d9c1e11347064823907a208a579cf7d15e548962e99062a0e341c41f444c58216131290ec34d0746152a90bc89f082e25aa3f8c1670fe1484e0a0813b02ed483e09084dc914b22942139230a41b1a0c26c51d9a40212b28e3c2311ac614a286bc937082e2baa060c0c121ad294623c8471071927164e28a50876338141d851c58d4a186a3a4c7490a82485a827c0c50182413c11651bf9c0a0eda8ddc86507bd46de37e8664a36b25ac20a8972a363299413d899ca35b186c8d3cd63132d38162cc8e04887710ec91b515d88462a42728c7c90c5225fa4ced15d1ca2104c4ce459d8b3216746e3482795b2209c4f54f799ef2244420b8abea1f3462487c51998c22217a452c8ad082a22928bcc8a3084e264279cd179243d31b601b8c6c85e70bcc79c51979f8a0ed41d986871bc52df629d85330a822df2865c4a32195460e1d18360a2f342cc7a749e189ee13d44f05171806a3182636c03318d9453e36a86cb0cc543a62a691f121d13c562278f14a29b24342138ac8a27b27c420b88bea26311a4204512193d629d45cb8ad88fe3057c0a240ff830a03fa374c6e90fe10afe30582be8f03074c3c04b0d86ea2c3279dc2031e75444604780aea15f17e4857480982fe))) (q (q (ReplayFast.packedGroup 6 0x28c2d18229196a32e43ed8fcd18422e042b385db0b0a31ec3eb89f302e9162e1728ee909be40bc5cd809502c20b7c157826d042e134c7d285310a7614f419d8cfb002627d4117914f1e7a121461d899d10522992269c63f09a51336073863f05ca3ba48178b9b012a02440b082df202a20842c5924117460e5433084cc974740bc5cd816118452086073863f05ca3ba48178b9b012a02442c5924110420e2c8a78ba31eca3c6489b4ba3842e40bc5cd80950f2a487c92f87ab0d2a344440e8d948d2b126c8aa458b85be134e79380a317460a5462e4305866a1a52073c2e51dd240bc5cd80950122023c0b082df202a085c051828d1eb215846268b87060a039c5cf803b06620f8c2598e630b161c5414a84d281cf088c0738ba71851313610b902f05ca3ba426f8b9b012a0abc13692490f552fa6230906496e32f0c6958d29195a49fc5f4458b85be3d647938795108e3cf4171856f039a15fc610858b008635b402d85db0e3620546268f4707822dc294ad14f2341239637e88e4a52748fc5a15291837630fa914c2c71685433e3488aac804f06340134f19997e48a423f4df59e32433c0f18df48f2f3e543cb86e49e27254c1c38cb48ae715cc7894d11877e0f646638d11047e3232947d1c915c949266859249168503c602880f0a4ff176c6615243996a0e244a952358fe226643f889329d0b09647425223974e03bc742ce8502ed317662e87f3196a488c4a94ba38afe0b8c2b78ba3244715ac021805b1842488a293c5270d1541963f98cb51032254a74ec62f086932fe0488095197e48d2732c4ad20ca12ca238c4711d3927ce03480671cc9133628589f3205213347b38f650f2e0ab2900c7910f921ac24f9ce05246920f670589f288b3487c65c40ed9ede03b2229c45908a620f287fc40d15c135ce6b98d74a17f2edc92189989fbb38b42ed8e2e9a27176c72a444d9a26113278ec66924ae186a22cc45910792abe43d835e908f2e9c85f836089a731745578cb8860b1ab418243178a1a0f3a039c07309a6211a038c071108e167c18b439f80d20e7a787d2011ead3c162a785db0656220a780c81d1b5d3aee0ce805300513abe1068d7c9d1b158c8e94a7994f210545424e8b83ca3012269c4d3076d3a1e4a98625070232d21f3c53107cd3a16038829f225e48c2241c6df09053a0e3798fdc9c57277c20e89d69c2f3ecc00043db85820b344e343c387b60f0a1b3c7f319720d9c3124c23842e308a1b5c9530c4a0dac3f94ae58392072c00c8cbe95a72b745698247078d2b765728adc98473e2454f44cf8c4a32d487f895285570fa4267921f05550dc61b88c2298bb32d44a983750fe5155e6108e390aae38ea610c5550aa2153c71e4b9d984e304c11f8c5e86e30dc45ce83731841308e7808c231c5638b2611ce17047e308c1ba8e82989b3c3c710823f1d0d1a1e8628fa9039e1a1c26a4b9d973a3172610ce191e0a08fc742437186e20e2470b8c21047e3132715c23f1d1933367458f1d047e38aa446cccd111a047a737c1e5192932d67378cb51d75385e70b838906e2302265accb51cdd389e7138bb71d5d17d60c585f4a4e7487c0ec4cc183ae3302916c0eb072146ce7b3825b23e1462601f88f09dc30f445f34e678106242a4f9c6b313e649ca596c5c51ccd11f638a847c95770d2c4ff48f391e6109c5964917922e2aea2fac1891dc10bc617885f489af2b5426b5143826e0332075c6db174e09ac075922c9a3f003c00d834e84ef09dc4b54c5998b2308c11f8c0c9997347c665823f192144f627e84fb1229230645b84f91181449649281b8a0bb0e2c2024e298c6238a252fc44b1a79257e4af8a5e819721cc0654f839fda436c93c4917881a107c48b4db181a62dfc93f4203840636c2734c34d2261354e69a8d5303aa31aa4afc49b12bd033e0458e69019d138e27184f915f100261e48008946b44f451a481184fe204254fd189153d3d367a68f829ddb3d3c77644af890a12ba063c443018d027604e905c9f570b547d543558b9e0d52875c6ef236510ee16b912481d303a421d4f3b82d23cea103c59b040d31460d08c5091270c6c10b88929e931a0c87547db82d21f6a768c3bb1e911d1e29a8746801311440044ea18dfa3a82585c26d1615031e0638ed08a7f14fc8a14eab9ba642ea1cdc39b084e3aaa946d0e107254a2e1a78a92896f12dc29a8fbea28b35bc3cf8ddea27b0a048a2434f869e2ba277ac16702de3bd231cc6391c5118de89e84270c6e44f2944d12d00820c9e0568326a50f06cc10449bf859a0b0415a89be8eab05bc3aa52858376315410d52839ba61b928fad1f50959294e16082b5059e294a757c22f1d5e08b2940c80d045949fe05c8482a06b3d5c2564e29a06a099a22cc4591c5142ee0d686e491af235c85d50afa15e086a751c1851d450316117822d018a3eb20d7c1af043549f60dd8ba6840f081c5db527b8402086a8c9c1af16cd367e8cf84ac9adf35bc8c98d350486351a6b7cd6f1b3e34ca36fc6cd0dbd499e845841f1295205e0da80eb102d464e12082451b09452e0dc81bca1f306dc1344d959b2a0f0463e4ecb836e06f26bec39121c206f2349cd7d0d2634fa23dcb7b08f530de61b8ecaa15f3dfc04d8208986f0e0c1c28c3680ef045403b4b95972a33c27a8d0af1f623d42843c4691e95) (ReplayFast.packedGroup 6 0x4054106821305be00248a782ad22e60732004c0dd008e1624080818d015e023c816901502862b5414480390dc60834817863f0146198432c8adf0f2e000e65a8953111a0e2c62e87f3000600bc016856b193235c464b8009191904a602d8fb32245037610980dd008e085c0dd820d01a2049c877902d202a04a47f985090e120f2405e8c51238e00e415543c9851a2e9c61f8af1047904a614683ef07d600e490f9161174e30fc5788cb881bb011c10681bb04264054817821702020634816852d015e023c06e814909be04a41e48507076633cc3a6929287930a3410b87090a1607647d191b3039104a61468039231631444238c3f07250376080818d015e023c80a902f0a5a40b4109828d008e08340dd821701460abc0a183c90aba0f3c26682d908c63f3c0e4826b19ee3c4c3d58b430dce18944a9874d0252037457f44cd828640bc10981bb041a0a340c680af011e0f241e782af205a09b410b876f18462d0c2a383950dea30fc5ab877a8793050c01c8c5104d61b547e7879522b20732080c0d1008d039e0e681c90b3e2bda040c59f039901861e48eda808f084c0dd8081008e018424280e7020225d416084cc8203121441b80e7a29e3642030c04704260204030820d0376039c349810102eb49cc1f441018d72140c0e9832f071620f437e84fe81cf020402388230d2612cc14480b58dfa382c73d8d9080c3011c0138081041a02d424288230d721434073828900c24a02073c2170e9a107459340b5808e0204106821304da1ae470584df042e00fc5a192730ea5011e04080b5008e1424774404781ce121410982dd016a06ec1068081205e085c080839509a61ab428183e302ea0f7c21a87530c5e30a40234175890a0a340ba8af089a70cbc242868107d646842b0828d15e208941118f551ed20e9c222410181ce121404082130b3a10dc74e883681cf020410982dd0d0202d40dd820d04da134c08085d9042e274420a89cb0dee24ec1b19011205e3c9c051851f139a137c07385231ea61efc4e9872f101603fc07089ce8bb3084c269808105ba1a0410680b5055e3c9c1368b0f09be147a080c4d30102084c16e8681016a0abc79381010426404410682170a3e137c28185d912e625c44b686f7097e3ddc84a45d984da3fec5e68a8b0de610c4546873905121cbc5c48a2e8a3f028c1f783eb2342487c65c838b17d212b2080c2130376134c040820d202202d41579015205e3c9c13682f90ef61df439787610e763f7c157826d161e137c1b182dd0d02085c05183ef08c646842b08331051a0684111928b22da0abc0808b130a3e054c06e80df211a016c26f871b07d63d0490f85d889a702d426980808bb30abc38e85d9043a42446a482488bb3350c6ab81d518f1134e10982af041a4054136821709a642e43d9859d138e277458784e113b5134e16e82af202a085c2ce84d314ca259c53587b314d23fea269c681161e137c1f591a1208d02d61098081055e085c05a818d1dd240b405784df0a0e1eac5a1808f0766134c4149154816b084c0dd85d901020abc817826d042e404405a8695090a1074206851b101a25044f88491012a40144fe480d890a40bc10b880d012a40145c0469586c6085c34a84df103a107491f89d088b311645d2481d9e4e028c03e8bc318f616b46318c7919862f3a406c217168646bc5da469585ba1a048178f27042e028c2b083cf0d2a459c3d58b4319720e2c62e849520c91a5616e8681205e118c2b083cf23aa459c1c58cb8816b020410981bb0bb240bc05a84850d2a025480288888d2b085c34a87aa816b0b743408217016a27244f5893d082a48fc4f184df08c6468491389ed099f12544f340b5855e09b410b80b509be48fc53a8ffb12d102d6340902f08c6468435885610dce459c65c80b5244e12b205accb906c63c9c10b80a30f562d0c2a38bc9016a039c06e90650c0e0e2c26747db884627aa2ecc0810b160abc109826d042e0b74808868120ea0be43be873b0b3a38ac2ec87db09be2ed23edc21720ea4684741807d18f60f542d68135130517664bc8b931521167679e91671e25162e0c68c228ac33f3c8d0916489a7134c1ec83c11b25134e63d83bf18e1039e7938b710b0236ba040c1bb0426020401389d501ce13361b18f27014613346c140e78102039c4118213004e27540dd8f270146360c2698c370999134e109802713aa08346a9921f07d612cc899850f051219844068ed9217513366c28d811a96344c5f84175a3ee2e9a073c2130102009c4ea80e70d26146c26640e7842e09b4109802713aa360c0738f27014612140ba83f109a635ec89d87a489a709b4109820d004e275410b8d83090a05d404a80e7160249cc82e44cda2a235fa0bac2170f562d0c89d923f07aa209a073c41b186e108c2429120810308340dd8213205e2e6c17282df02c2023c04a80e70512133404081748453129c4204175a02a0fa43e5853b0b3a0e5443384d281030b9477484cd01ce18fc092902f17360254048816101020b7c1578f2704da028c1f1858b06c60cc426992410716453c1ef86630ac21b9c5cf8175037e0a5492f82e30ade308411485d90bb63c022ecc5870fae1c8424d80008453085c53c82fb0eee05cc11485d90bb607cc40e9255143d08a610b80a31436330c0f7417586620cbc1b183bb042e)) (q (ReplayFast.packedGroup 6 0x1b960b186e482ef058c0bb4d9583f23f0a6c9c3a10a0a0faa232c10b08c9276e480807913b5362e6c98d8b0bc5364e21285e295f30e2c1f2453f8a7e139c27b84fd15f1360e1228580944f058c8e3801f144d32be03c89de98af0c4432f86b897c3058c11690230d02006c37285cd195d2a7e0b190ef014227a2342c6d50d09246648c8a9e971305e45c4416982c605a40fc90be978b2f8462b4ad784260a1456b88db084e28ea56bd17905162f1456b842712252f160c280df0c4e360c3798bc51591360e0c28d829b0b0c0c69a4d838de2189c06f8bc5229936060688d3482fb05f44b4495184de25426bfc27b20dd35ee07086fb09222f226bcc013044643b25eac163235912862508bd49acb147c6184d61a43a421a6abd0e11eaa026a56ad0b3243e2b526a9c6450b0131ae6358d829a6b360c69a8c6b83c631aa001c163000533c66788d531c12078c76a4d5383be079471e4cf1993234ac0f08cf0983f058c60f4235848208d46984d4b80720fba43cc8791d9928d65f891548d131a2475d46d3a0860e4213bca3504ee267a0b1c1630da51d261f1874889db189c27645538aa641b24a7d2470846253a42ac55310a9352635186a91249351e32391228b931c0c2e44cf9952225e424d8cf89a7b0ffc1f54d378be2486a689c48f1cbd0dd61c09202828b063c0a2412986ea010c0944d119f52487c8f88e7099ff15348f88fa899f7259491a4ced9db20bba66bcbd11d16304a669c21305b90e76021839c90b7216c35b4cb387b231966328c948e9343ec3c7801100261d22632cc7907aa34841dd80391fea31946944c7d96d232d2636c43f0399319611f8247199e0c6467645498a0e30621d4c02107510d3e2a085488237074c08d416b82d205aa00ec01d069d138e27984e2835b1b2c0d64c5d81024082614c4f51851313616b920889a70c8c26942038096080a553c4851e590cb62a7832c8f471e8c5534859804a2162237c46f1f191d1e2b18f0885df0bbc6bc43a980320ea22a4c5490e8d0d3e007834e835b1b5c0d64c4194f2485a261c67309ca130a61dc2b5203d30de00b91a0874f152c1d38b389853061424d8e6c983f2cd40e64bf1883a43fa2c7c58f1df23e3a5f4cc770b0211446394bcd9a82351c2288d3c8dd739cc2a581b7045d0556375815495d73104209842315d52ed626f83eb0fcd2286450842713052e962138a6a97471c0c7074b1b9f3a493c2d145819b5e160463e439d80d200b4056839d163510860208555005e0e1c3a78f410e421e2c3e8805b0f6e10840354b9b846e27d25c9c0ad16652dc60568e5496af05a40b08146873b3d1c386804307e60e741a3485790ae120a591c6d70da218a2587c09b04c913c63c184f10f092c06820847510bd2bde23e844295bf429c7b5481d903a34fa225c81d046e35842258d64854b045c77882a495ab100c1038404887f07dc0de40c7887e031c2a08bb6951b2bf4213892a82d7059c0b58ddc817702ec8a14a8b986608fc60f4a87842e1eac5a182811a152a0e54181e303c2327a090c12108892a0e72281df19550e661cc8d6e8237046c7d6483f89363fa441f41558b7216ac0aa4a79842e46d2534c6af236d1ce636d86d50d9a003c009873894bf378459a4a559202107c5484a2f817a06845cf813d0f3d285641d901693fb086c18181bc93eb37a466981e31d2527ce31891b693e302b493f49ef900a2e9a4eec6e5097a416c0a649d1890a47e457849cf86ee253a1e2c3c51e35269e4d390e7150d21b6366886c939b109448649cb906e41aa4e3cf85029525d619b83390a6237324b8c53b0a66416c52a490f921a243c451848b11e1259e0d8821a9173086c446c1fd0379211e2e6821a90833c8414642f5839e072429d859b05ea217a41ecd870d610d661ac90a4904f086c40fc28b1c6d0406080881e9043391c6d9823f1c8119266fb864b0c9238ea40eca5f1a6d20367b290c521111e5e1c38b30854744ec2ed82a31cdd1d060d28b23033a466239cc97f1fb103fe06f827101fd10be21784808dc700fc5354695839a1c72151c1e1227501c64cc82a300e2166c15345f3845608b400f912e8bb3432c548459f9bda396466b459da47a39222b0d08f250515761f4851fa43e321228bcff307dd13fe6328c7b03ae3182269cc6d22e113360c589ee88eb1b3c842444d9f163de2174c2e901061d02223c6e504b62a921e4c5f30a2e111a078c47501e10ab6284814a8557438445c81b8820332cc2268cfe81bb39145418ec0808f487c34540038202000c0049113041a0374144804702ea023c80a80390dc608a692281d881c7142435c40098006037402381010286002437e902d22260fac04792008013011c08081430006084c16f820d205a444c50a83ef07d6023c2c4803918a243143e49052800704040c6820d0012000c06e828901c60634057808f202a198432c81d91d564912004c1010006063400480e3872a308a004c0470202000c0a183cf031a083481780dd0c7e028c33086590f2e189465a89530062038c6118c5d0ace08a2001c101031a03741448047007240bc80a80af041a1b8c00190bf03b1000e06e8289008e00e4080818d015e1b8c047820d205a405481785890c7e028c0a18ad500120b648d08999229e000c56f400981ba0a2402380390202063405786e3011e) (ReplayFast.packedGroup 6 0xedc12581c3024e19b40a582ad1eaa429426f848509660d2c91f8a70876f009457884ad183503561dd83b701a9092e28b86810a9242f401280ab02d20a3411185f1088a2d8412d8f6704da158c2f88445043a17fc2e78ff71fce092a2e7c8f320ee173a48fc485230e20da125c2c1049519b63408549217a086a2e7c2331cca469228bc169004a02ac146825904464124340856303423d5485284b306960d4c0148d950a2e38f41f790bd1239145e0558563007505a682480ab0ac6009429981691c6e10fc90f82ad19e6252c68b4169824e31b2055d097004b183c30880ab0d5e0094097891f02d216641a08827031a145c0a285cf1bc22c8c3148b870b121f2a1a0c217063621820b4c0ab05b2009409c86a50c1e18440b485c5167105a605586110c1e009409781690d5e209c0c68341072a19b21a0c6110c1e009409780ab104e1abc1a08ee8923f184430780250db605a478e466d87da308a28bd02d1ee50bd63b580132201009605586a505ea04f409b90ef0dfa37c44bf82d90c22145c3178025146221ac0b785a303f2266228bc0ab05b61a9435781691be20bd409e81370dfa18bc8258c2f12fe145c336812707660fbc1c98e8c8cdb001c9204517826e04f4317851707fa001c6af4517a3aa281217ac16901561abc3528dc70dfa37c4617897f0c5e0b6c17a8b810a2e164648f827b0df2121c4ab45178a362e6217ac2db1b4636942ed92471ae905a605586a50c1e184425e8169025f07b409785cc82d302ac16c86a5097a04e432f91fd0d5e209c0c6814502d2009443282f50a2e162459183ea85eb43bc051863f1fea424c65a8625141e129c4a99063006204a43f941698cbe02ac35284bd23fa209c3578ee8828b00442c8413983f63b62055c60f0c221bf40e980ab0d02412409c865f0caa277433685cd1ba6209c093818d19f504e60558f6f20921a0409c8f33024e374c77e41398156183c08b868103a618440a289f90272371c09fc5cd10c2086a09cc0ab022e27e437e904903a6184492b924f10d607142ef8826815702ac09c9257037a18c40ec843f21bd04e605586fd0c22183c71b813902961a8c0e989dd0b9a2184013821a827304e40e98611024e0bd40ec413982e218bc8208631027204fc8778a3102de05a40ec40ab8dfa074c3078611078a0a2c32b81d30c2239d423a814b1d7e049c17a9113015539d60e9860f0c221a8c6e385cd1db20762702ce6523b537c635586a50dc92d862a48b61100935ce62890ec86871a041a14d678dfa20f2278c56d09e12ee63408bb89ab73ad46f8823f1ce92e6675985db1d61283e06881d9027a07647f9865b1d1a0fbc48c8c23141d29560688e371ffa12b250fca55139b106c4e64a1d94e21a7c1408ea71145286e36586ff0f2927864f08fa11559286638182170636183c30883c590c2177a030c0610789285e1648d8a93470e2c81c43c3806a156488d40618786018477743c5878a3baa424c88910921d322cecb990b391236251848d1345284e4998e04941f3d141194a09a0ae3d72502d0b3043526de1f982ea860b0c14295481d8dae48847a5444b9ae6207422582371acd251e1459174919b171c417481390260c044668427082e286c8e88a12902728244db8a09140a204c4a38d5b143a0c04466841f082e283c50985c70d3210bc01f8a1f142e13941a58a19074249b26adca09143a251c14089b69413286c1808427119928165048301084a23324dbc21514090c06106830092ab176c19646f984f609bc4aa44959dae3422180c4951d5628244a38e8b04f63a2c10b8a1b0df2251c0c183010ef61cbc4db8537142d26de10b8a1b094e45bc20a8a12892b3a2c10b8a1b0df2251c0c18a1d05023b6c77883010efa1f044098495082a285c5098095205a0d2c86989b71ab62862778ca0f042e107450d4edb94123aae10b842314353a4e15b90f69d17084c1068a0485d7449c02182ea9a232a0c63f485b9a2207622bed0410afa216a742c31b043617340554e8383fe086a73dc6b91f6a1ac2697c4ff03ba078c6974e719b4a31d40f18d3e825704ac10d4d5d9a66160411f8d5c9cdb2fe45f585d183c62f3a095c5d1250d03ce079812a99570b3469a4b9987a60f44655416382c62e6252fc16314bd2c060b18b0080e3058c0384b3582c62cd24eec16313b9398e0b18f368ac3058c2b04cfb82c633ea004c16300110f260b183c8816b058c05a4e5f82c63d42223c163088d2abe0b18aae9cb3058c742429782c60a5a72ac163244511360b1844c88e3058c2384e2782c6389a067c163019d391e0b18eaa9c83058c8794e3d82c63c5a060c163018111be0b1846e99ef058c67b4e0f82c649920d6c16303591d1e0b187468c7b058c31e4e0582c648c26fbc163237d37b60b192129bd3058c70243b182c60ec26f1c163234d37860b19196947b058c51e4ddd82c63d7a6afc1631abd37560b18dd49b9b058c7314dc782c6378a6d7c1631b8d34260b18d089693058c5a44ac782c62b1a433c16310cd001e0b1800690f7058c43d44bd82c612f2552c163154928c60b18a3093d3058c4f4499982c62662294c1630a51265e0b18996931b058c4c6451982c614624bec16312f914b60b1852c8b4b058c2d2496f82c625ba061c16301851f4e0b187d290bf058c42f485d82c621723d4c1630f51))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b468c44d384ce14644028ed087671ae41368e371296133c28389d110da16ec01381271ae600e460d84b314aa12b42a480ef17760ecc67944d18d461aa437244cf84da38dc4ad445189ea262a18ec10903820c72011c4d1139224f40118451099d13468f5842709a1114622889d7084a1f6c10b88b689a308544f544518046114445b84d3139224f414084a5084e00fc20b89eb13c60d2c93684d109b226f2268c34b0b8e18ec852875d0b2e134437f86e489b3114445b84d31392008c49e8281094a037c8d544d3842a27ac26984518046085c49e863f030a0314252834b04262724140803f09021dec41c89bd214a27943ae80d10c0e10e436985808047446449e802304da11444f589ed09b227246d384230ef6275c06287b109d20a244de8393067e0d2c27844e989d222dc01189ed03b7197c0014023a23213644e4893d08a227ac0ed89bd04ea037c01144f1a04e279a274c451084e27aa0edc1db09b311444f5821309a7109c45b41dba232076c4e489ed127a11444f587db1c56129c6cb89e683b744644f6845113d6031421388b70c62083492792570ea6487c17281da89170eac2d1445188a2278c8e889ec88a3085c20b88b6889b110c5b38f64888f37c470a8dc681af136406b92050d050f964bf8daf076f44940de437d876e0dfc1be8c5a876f3bdc1c48c42873b1b543178aae86cf2f9c5e881e117b50d6610b831b1525087e10f89f4853f171c1d091e308da49b2130c0ad19b9096e10b831b05be1a143ca425788a21602129c36f073908b689e88c0842327545308a52832309840bb413f858634d2062d147105502ae10980c5041a04fc90f828d04b2096c055821700c2416c0e58c1f0d020a7c0c683e919e61d3460d8b051cca12b426e8bbb0eba151c5a18a3510561eac1608b58827f01840ec40c580c217c432b86fd05120312055c0610be2426437e86570156031611780c5003e391a055c289213101860558061072a018405585f10d5e06842b18619027e2b3c1178f65101a48dc009801f00361dac1f582531be221ac3169183072504fe2f881910c3101862f880ab00c2184409f81918c620a2478e413f81562d6c14a8cb900c2184435285f1045e004c19d8b5b0d56006c0558f65159e48dc557829506ce10da030c0ab00c22d6c16b8837051a400a030c0611be2096c12f81bc80c30184116813f015617c458f86af212e14cc22180d7032208c400f825307da0f740e784a11971064614a90ab197101863558061027e02ac10682132156085c2f88b1f0c3211342b189ad10ee272c12c816322ce32e2030c13f01561aac35790ab0db617c458f86a5034221ec6ee8ff1202e057c0c6819108d20fec134856306ee0f947db806104da13a467c413f8c7637c405587151eaa201435785f10192111480483fb0d4a1aac6e680191f8a18642b183ee815702ac25985f1027e1aac35780ab088e06841db86a5095618ec6f885cd08d203bc10b865f1d3e0d6444889250192134c22240ab827e1abc10b83b70be22c7c0d0825702e208c48bf8b790026007c00d80ab0da6084435786ab095a25c431d8b7b1be1084610882dc81571abc35586a512fe21940558f0b07d61daa12bc13f05b2034416b8295205e1aac357821701460edc35282af0342095c4bf865f0bce219474f81ff124a026c7b983eb1e4e13c483287ab17e2122c5a144f187d641943d58b431af620aa12bc5f10d5e0b6416b80d1052a0d8c1db86d307160fbc1e7894b1aa2095c73690930c4a32d427f8d2f10aa13c442544d39ee64022223c611096504fe1db813f088e1abc05082dd045a0f3c1f784d3042a173e84d827f22f1134e10586ab0d4a17c40d0861112fe08542348307144d111e050813f0be208c400f86ab0d4a068422381cf0a66166c4ee444785ba0c0c642413f845a028409f803b81a200ea09fc44705ae08b435783cf07de0edc35586a50be206844a58611027e25fa223c22d0d5e02841db83cf05ae0a54346879f190a189412b84d3213a32d47438953065213c44aa884a876f2d6c16b90d9052a32145ad82d721b21aac2f881a112b6184432a8be1037908b635785f10342158c1db8231045a45fc009801f0c321dac05583ea878b250c13e893a876f158c2f881a1076e21842b191fa876f17c41db822305ae0a542b186ab0d4a06841e28df10c32277432b862f190a164465c43c58be20b5c2b181a1108d0ede2f885630d5606841e285f105ae158c0d088470d5e17c411785630d561a940d0897f12e20bca104d275116902ae35586a512fe219472840a181560b6405085f10462007c357917f0d5600940d0820912e20ee2104c0ab05b60b640b885f10d5e271c0b0917f0462007c05082531f5208b46f8825f0412086c3558f4484a717c40d088bd0c52158c23440a1815617c416c8231045a006c00f81710d5e1aac35282db076e094c12d84470ac2028479385cf1d0a4a142b183ed1239173e2f881a10d1a175c430856307ba32d43128e87065a480c42540a18402028493d451783f207221dbc0ab0be21abc012904501560b6435786ab05b600942f88231003e004c0d089710ed6073c1ee894b190905a62428e5c815702ac0b485f10462007c299824b839e0762050c5c7014105a605585330be21a040b4824b031e082c1428e26849705a48248025051a) (ReplayFast.packedGroup 6 0x8a182c2171146105c4c485c70d3225a419c8305007d0ce63a68889040a085c4518417119a2622182c4511329081610b88a3084a25e206bc06f0e9a081466d821501ae01bc1c98c4716a1081610a84cd041e035c10b806f037a069410282af060a13fc0df8ad5143a1f9c53882f90eee05cc7cc8e6703dd0c1603780d7095a30bc182420580de12b461780d7040a0c1601c8db0840b01bc06b84b3040a35ba12dc03912f9035e30c821704b60854037926701ad096e0378233123a0e4c1a58ad119b601bc2e740d78e9a336a037c30506721864253806f202a096c20491d5203640b436d86cf1116158c3b582f5002200546fb88650a26035a204c2170f56141c13d878a84b740bc01c8ff51ff2458487789d70a622db404981b90c5101be19c86190636096c48e84d500723fd47fc91610b12222c6c385331bbe10242018ff313da01ba26ac4e904b70c1419c84a7185e1c0c8e891cf20ae3b1c2e285c323fa26f42b1876b05ea26b4008922f09aa21f410a926904b61aea274c305067218641b1891d07e22b543cf4339a49e473c19c917906720c141c9924f239e3e740de805309d228c4382897706cd28c613d88d689d319a47fa850686730c141c98669249e3e740de820d21c23bf48178d3716d90cde10581b8860b13a48f4888b2316186419b83390a6a004c51c83050e0628c448c4305a3863ee41824a39890a2a446b782af15021bf43828a991fde298a518d1d5046513a68f4866886cf13a40de435786ce335c0f181df187105660ac8356945710644d04a0f969609ec13e89b293a718b46a491b692a341bc6bf89509287250c13d89d2941b348c0ea8e6a940b08e464149ff8daa3ca467b826693f30cbc1c649f195da336a4f6c6d10ffa290a4f5c053134d100604a84010636265c42f861a93cf115c86747dd806a1f74603802d1911279606880252429278e298853d0c5a3c724ebc0d1031a27a24e4ce7b05c926f62b185f10681154e2b58552936f00fc5374781802200640938780935b1dac62480111f8a44da102c9ad07221dac30b81bd03b200441028698935b30bc32f83910ed6076400892690fa643c218ec1730eda0c72423c8471ab5269e1ae84a706c11a265b386890d7d1e2e1098b428bcb08cc93685e48ab30e0401885590e9e3d043c587d1065216b403547418e361e0c547807b06510e7637e9017073a1d048e148038dde200c6c44975985e44fa4b8cf3903b1255e1d189fe92ab3b4c49ec8cb200238e2465c1e11cdd23062f880610c351d5e1c48b408e8b1d143ab81f2917b109c4ef48b7969e109c525487b86061e52434d285215d1f962138ab48bbb1bdc29187e50bb92186068850690ab28cc20e8a3690a7185c269484784da17e469242438486160241ec02d0a9e0e1c4f8482b9516300a09bc137027a05da406c5050a4d13fe69784ff1a8a07546ac4685817a42b22e0c363101a1a142e0480d86c624623f3c8cb14191f6e0a587e70d751e7e79387f312a632d417580ad09fd14a66108b2e85331b9414c852884af095c6ce4755884e2b6226bd13109ad1a162e390570b4919b612385808c330e2c8c5866d0c321a146ce4715815a0f5c03f468587160cd2336c38b08da25d2314c003037918661c5833706720cd48c58531001e0d7c23686190c52323c6058e2507b202b42ed8a95042e23f2314c1e318e518661c583350672003c19b853106be11b48c58d9b070e2fca2fcc245173517360de820d013611dc6ab457790b20a322a4d1811769127e1cd849f2169151e429884a8a330fa467980228a0f31a46bb81e31a6513c65df8fd089d3082c89244d9870e26da269c60b0b01133e6f68e988767195c6f8860f0c22173201ac035006200dc5e8431f803249a213bcf5706c215dc587426984fe29f20acc41704ed04561368115004a056461791b682b3045413680251b0e36441368e37022a00944f9924704ca1bf48e18159055e109c20e890e84cb045437e802504da27cc106826514f619a44458d8702b238dc1348d1f07c909a6923841d0f562d0c20a82751471099608a802504da19a4131c025235108c64b58271145505662848115004a1bf4136883c822b0ecc08a85091f9e1b6c366874707dd045613684cf076609a42848159022a057c0a24115822a007c0088e370b762fbc16c850904ce2c1c03082310bf23d7410d818d011e2b1c5bc415984da133c2dd83b30a12056413182671dd214246a58c5084c740bc0acc26d099e0ecc1318e3709a609a416c8509043606bc8c98b0702b221a41328677229200e403089a7095a0c7a269c2690dfe15842848cb922b6099c0308a0884d3142471b90411e623afc0a5826704d202f409390ad222606bc37f8f7120e1098e267826d090a0ecc2698faf04c5134e267826d0766142471b84d30d020b648208f3104d242f40d744d384da133c24282639ef62bc20acc159175a20147d4826504c61b6c3aa43b384da38dc933826d1c6e06344a5820d0766416c26981d9039a049c67d44d3a0b609b471b820d134e13cc26782d90d5e01840e58f5709b10ece1368e37134e252c279818d042e133c1d982af05b2134c2838143027627447e584e9147a04e465c84ad01de14645a144e984da274431d84ad1ce1134e7e782d9041a06342dd814503923ba409b8d730072134c07784d995e2)) (q (ReplayFast.packedGroup 6 0x137c2848afd05920bf60748fca84ef3ba41f58d4b07721f242d090c92092228a0c2c30103da061462e9080830b2a1426f85050a0627ec5c08fca811b084c04681850a3a40bc44082fc830b09dc0c28ae085fb141428184cb24b2121491b8b26811b02342828503073902361098a85060209dc570808d11260bf480489f7138a2974850831d0eed0e7610989f715fa0344172839c8a3b224c43182fd15c2084c54286fb13ee269418080d11b1e09ec6d48d6917161dda0c2c89309be147417e821303090bf60c69113170e1f1c888816f07de22642c4832f0716120a0c2ca85134a061418089f701a20b0c13d82fd0eee05cc81e81bf09fd218e1a583a120e5200e1458fc081d312140c28b271702128c554891b0bfe243457e88930a3625a41cd8a3504260e548898a850662218c16480e910062bd24b4c62f10162fec6248a50923719a41ef8003105e0e6a486c0251d3922064d2821304f62a12429c27b1349207e0ce84b2900f36f46068e2d16e238c23abc6450ead1eee1bd891a8e9b0c2c0c946bb8d1a214a1cec2d11a690d0e37e905483632f340f18be881e303c40bb419d903e009437e819d0db208cc2848343043646542e990b3036606c40dd839c833b1a5c284819c8d2f417c48c440b8d2e24343dd8ac9122e06242e3821514e60b0437d90a10efa1f04403874d0a46137c2058acb0d32415c566887d0c2e1dbc10790190d76487c466474d8d2e102c3a648078f762b2434b821514e60b04850877b0e5e1df439d80231cb600243f1c27b1b1e146c58947bb8d2e175c8a646f184fe1eea34bc217159225a4011821314e61f8c3bb8173202a220456586f1060216e40048807159a1a5c0f981570e9a2f2234bc009159629cc1408301037e070452c8fad0d2e01840018860900f085c56489690046084c53987e30efa1f040048881100e2b2a4b4c21712c340b451a4881842e28d4816821314e6085c4b08a91146a00244408023230a25a40378395094e35ec56249698426000c6c0865f0cae0b948dd8df092c325842118ac892c3085c4e6440ba29a474448b406d80da01d420546eb8e0e3d122fcc7050bf111462288e7e8c831394828462b8c16221a2fec62b0bf9087e320821e89031bac484821314de0a0425284808dd712943758a6f0502120631f8481136d1bae10a86ea89032ab44f0896912122ae44c38a6f090212943be87c112c21d0c559496995722ab44c389690f8a1dfc240821314dd25a610b81850de6126429184cd15d613846c98ab292c31bcc0c28523099a105c6c98aa2928b107450742538782094a48dc3d31725239621284231159233629c81e3198104861ec8ce2818705dc06181209197156c8a948a385ca1e548b08ee891330cc41a78fcc90f3129c3344849a4520312418c1370ff91fe66328d2687ef0fdc45d47e59dc22f723ddcd850a0d1ee66b091308f6b09e45c4479f951a139457a478b860e086a27ccd5d0b02091427c4759935616ac4d746638416204a2fcc86b0cd5173645688b1113a055444c44f1860616da1d4c7b90f6a404a13bc3a1240d089601286fd0a123f3c331419d804a2822047c3930af6014c1ca8331065e0674817820d0372089413b85cd0136355c3448f7b183213c404781c70751089680a902f00a6067404a8d610a82089c7e8801f201e089448d8a92896f4844146429183760a42247c48f20d23f5468942cb896e3a3a11cc5f9059614e411c8758823f047c50681d703c632ea375c427156d1aee0c587ba8d6721e467546b1a16e2c2c66d467d86f20f44901466791964472329c9e520b518ce14489f286b3171c1ac437580620dd22a8c5511a8d145e0fb8e6280e737a403942f18a620bc21d4c01107510d3e319834e860b0b64182426580da145a0bec21704c905e60bc817c8c53007c6bc416b8ac6194a0aec15d02d50a660b78298803b006c00e45cf833a1baa220cfcf16a50e9e88483a680e30574038431787760c5a067c7fd019d031e063844088f747b47c144718db611ea060cb3b01810bc629e8e688533057c238425f85e2097c14c44f9847234c2274c7e5120d13567a586d720311336266858b099a085c26a84fb083638aa26ac4cd042e008c85884f722b9133648c82330b8e1a642668425083e2a6427a8a90899b133427c841b1211133648a84f51219114618182cb8ff217e45028c98857701e448885ab122908160fd81cf0cfa1b92004c205132200244ca845112d20aec011894505963f2c21187ab090a25e41c9834b11110aee15d84cc8813182c4014009801225e41028423132100261028991081200244c98205132211444b482bb00461f8c3be87c1104a262a228c205042645e215dc205205a1eaa004c00908a20aec4b04009840a20c401184cd0012262c109896905863f7c44487ab10ca20ba004c4cd0426008c4b482c7099a0aec4b086810dfa239435884df1f9612140048668899b08148bc44518d020b640128d90857708144c882bb0813109c45142bb93160aec01286fd0812084c4b482b11f96137c2708f5b131d102601286fd090a222400186668577008c147820513220aec21388a319a6360219cc7010876416435943059ede085c0508fe2821f043c4e34205842a0c14136820512d2262c4248339132a13d41648fca86730c1413682051092262c4b481151fc2) (ReplayFast.packedGroup 6 0xa3c48c9109185e473c2e285c3043e44a489f801704da428c15c88d9189217bc402861b1b92467438982bf041214141f742b9843e0a3c88491cf0b8617148948017042a0b7c21b8c1a843f12ac15c821708921c0c48c826d0cbe087c0ce879124ee082436483030ffe362a10fc2170cbe428c1368449051e182c2298d8b1e2a087c3894453890a2eca15cc4ab239e170c2e285c9051e442410b8ed71122428c15c81bd0dc2085487782df1a69113632b865d0ac613444cb9215240a152a218c55f119507462b180d10ca6049c3e681d0885f13347e5429989360a62209c28921f110460e1856087f3126c37143f7877643a456e43d780060a34055927c878b297c2b0439d9b5a2bca1b7c65d17a90406773810103c6114a1b2c84b0a8e2142152c2d50549029e10980a6867f215c256431d83fa06e218cc0530725099618180bd22ce0a5409e82651cb208aa180c03906310bfe2b188c085fb473c4de912885d347042038a1485970b2c1ec83d71d650b2e67083d519b90af613e899e855b345c3258954853313d43058ba918510a1e11b8d6a84872d7c6b687d1082248620b4c1691ade43bc093803918a2377a0b4c2430426085433480d1031e0a1c6ef8def02d22bdc2fd84431ac6113448f84790406284a143c2871eca377a143c8b70911090e925824313e109de2c0824717d509be01c8589166d0926124893b04de24e2124c27b04e226ea0eac3c504fe250a0e0c613030b15042f685f1054d05ee398857282ab19fc8f2413592a632e407c8c8481fb049c2b040fb90ca217a079c1d3208617b42f885eb0c2e3b8c7c9828c81d315041d18aba81c3120c25640df90ca37c2053c0df011a18fc0748ea3117603ec49580a701c2248c07980ef0736108c405890081c313f417b896d01c2124440487bf0f7a1cbc3d887370fc203f408282bd111e16ac01686c30d8a18242ee812908d503ee07d82d701d222ec096c0d1195503ee33180e9011a07b447488bb0e0a034415b8d35083a070420580f30c620a1c6768e1d0c1e1abc0308df11aaa2db492783f702ce0a6492640f385ee25b446f827105162182074c0df011a1c14145820b1ca638dc40988e91256055420e84df01620e6c211840b0f4e0e844808f9d15f241ca06fc4270119029e16888ba811b037c4fb808d124e01e40538a85058e1bec09a9190814f03ec57e812d01be27dc046892700f205ec14589a50416204c1768083083e10942058aa9100603a457780e110c2034416680a71a6a03cc16b81d481f7037c4fb808d124e01e434682d309fa109407d8aa9150a03a440481538f7a1cdc082412d95f6037c4fb82cd025a037c4fb82cd15f60234493807902f62a1413e9067026b1dec3be872f0e761f8c4d2412d934a034437841118956336a074cb2710062e0206fc08d124e044457e80df150a0e6c20f842508162aa44d28153026a2bbc074803f09be04b209ac08d124e1094554841f08160e6c06f8a8502222bf40708491026a14dc0a9c853150904d604689270e561cbc3d787bf030a190457a40df811a249c20f840b01be04444d280e9128e2bf4376808d124e062457d813509be14142918af50f7a19cc3f08874826b2bec4d28afd011a0b3c40885b70f3d044604689270736062420f80df0222102c71b90310a1231344d28af514ba038c0128afb164e082c40981c1050a30ec52388390ee104460468927084a2aa408a89a507362a1410d8ff701d21dec3d8808d124e467c8598aef067e10bc8138afb148e009431940df811a249c2128aa9083e102c1cd80df15fa0b6c28482d9232a086c09a81bb233e12b40128d6681bf269406f82af011a2a140748927084a2aa420f840b07360bfc17e877b09be13943d88af510c60e848398aef09aa038423340df855e023449384251552107c205839b05aa0c0c06f866314ba19d40c7808d124e062444982e9020e044457a850510c60e841658146826b02341cd89a5022a0b6c16c919501d206ec66d412d89ca218c57a40fb95fa13f4376808d124e06244d28b03112a04d413d877b02a602b439780fa814f26940468927031203f4395872d0e5e1cdc1cd87bf0ef61ebc04689270312061457a864115fa09244fb84bf09ce042c360812d014e1c5a124c1151fee2a1416d82ac830b1efc0468927031240341d0881305da020c39f81070f662bf4404905113ee137c26a886320e6119c57740df934a036406f80e1148e2bbc7ab91870696202c8ec850510c502360c2808d12c10616440824913ee02342058185170229320c2c9f7011a102c27d926b011a06148b78a348493084c54241d5821229720c2caa9011a106c205408d84262a141808277030a02340be8faf20623fdc52e8b8d15c102360c2818d04ee04642828149134a2a140c18afd21d60b7c3bb81730efa1e843bd8761031a04642828149055e2e1c18081ed134a203480590c52012087457084430b120e5c13d8249207a02341fc81d515520dbc1b28bdc830b09dc4d28a85030627dc0c28afd21d61df43e0831d1011061654289f7058e09dc180867f0a0641ec850877702e60e74570911708262974554808d03090e76281900b05ba360218ec9a51702128c0468aa884ef2a1457a827713ee0b1c850877d0e7610c213bc31d031a2bd4542830122223e2413b8ae10ee6297218eca85134a))) (q (q (ReplayFast.packedGroup 6 0x5542eb8108830f0a4c15782b702aa085c00b82f710ee098c3be87c10a5e1bfc16882c5030e1d7c50f42d19212107c54c42b7842e005c0aa82f710ee0abc131877702e60adc46382c512121bfc1828f450f36445c47f42c58d1a132a15bc29320ae005c0aa82f710ee105c4bd85c70f4e1a644c090cd049d0a4e00b82af130a005c1498ab902aa23b45554209839e085c00b815505ee21dc15782630efa1f0417286ff1e8a005c10b82091542209422441f18aaa153c703408983de07c404180890ad2440a131c6f505f2061c48341cf83b2055417b921f039e0f6c769826305a2155415b81e305890ade769855502aa0bdc00b85d703762f6c15b8c9e84c7055417b83db002e21dc6cc41cf839e098a168ced30bae0c841e381bb0fba37e49018db2858b3b4c0aa82f7002e175c0dd8c391c8a0ade7c38b2e839f045c82b82a902aa0bdc182918d243e005c43b8217039e132c56d8b951a6e0fa20e7c15505ee0c148c6921f002e24648eb8bb712ca14cc87891d315a6073a131c217243e072c0e491c90a7614cc008801906ba179419d83e8849f2ae4240898682ab005c0aa821514de29b410b88ef10ee46341f08a6682ab085410b86ff0955005e381852f042e085413185f502aa463412787031e8a083c00b82350892415c3cd84f5056e141436888850a4e2dcc08f42b7846a112420486c884c7055410a8522849f1c0c7a28215042e362a0aac7031e8a085410b8d8b042e06743818f450412085410b819d02aa1c0c7a286c90892473c8fe826d0ffd055610787030f2219fc2818611217a230429382dc8213035429b810901aa085c0aa824f083e241a127c10902aa060c875877d0f8221c20aac2f710ee060c875877b0fda2a5c519862717962a42084c18302120b240aa85b1039f12842174155830604241648155237a42a20aac18302120bdc0aa81830212094487587790fc20b2434681cf0d1e185c7928e4f0a52317a0e7c68d15b61a820aac87702aa073c34781bb1d663a5428341cf83763ae20aac68d0c2d042606a90eb0ef21f843bb817305921c0c10782890c623b1c2ff81bd034a0424854866f12fe171c48c41098bfe035416486ef042e16c447e8a070f861b14266869a81ab042402b898302aa218406a870500ae023471b8e53039e2ada0aac10900ae02344c1849b19b6035453583f924e213d44ef8263156d04260468983093605544ef81091fc229aa084c15513be260c1278ab7058a295c084808d09ee20fc74982b70d7a1cd4105876d2066282a162c9df05ae04b2127c983011a055461487bd0e6e277c04682d10a02084c657890482ab260c06a8057011a045455b81550e0a394c0e7c62b14ad05564c1827b14d5035655a898304fe015c4c18b1d20d5015e046826d00ae03545358ff703161df43e0824f13be0b1455a84990ebe1fa455b84e1099a0b6455887c702aa073c6e542c5849e277c13680d514d63fdc3be87c100ae0abc0468983105230a43a18ab7099a2ac437e80250f21093e13680d5011a13dc1fc89828303487c38e40d58606015e02b8983160a060436189df011a015c109881f156e442c3058cf080af260c02b80d5030329ac1278181156d093e136808d0d72137c1fc4181a1ca023206ac05713061b0c4ef821301aa093c55b828b042624140c0808d156a1ba41428a36849f038c0ce8a9523162c745e340d5811a134c5958ab7033a2ad202bc6c313be260c1278a6b00ae084c06a80a11ede0ad452b40579306093c5358213061a1b0c4ef8d351da63a34093865300ae0356145861680af2414346819d1ee22c7461a8ecd1d7a035402b832c849f1b0c4ef824f05620b1452b8ab71ede02ac050424f830617fc046826d05f21dec3b0824f09360dca361c2cd024a3602360cf6f05b2028435c44c588561312280c501020919f60f081df19f90cae2ed85870a9e0caa320c6f912da09c4516460d831a40b480a88668c13176c33e451f8a3e0faa2eed157212111de029857b134d10a60f1858e86e733ac0f18ecc866b22f445a43219c0e17747008c05070a0dcc6ff86091da6190419a85db06e618242ee8c0507c6321c1908dfd107a10a46d98f2b1bf50dce30485dd1c0230141b98d350072462c8e980bf1d1a14d47dc8ed308ee0e24360860d0f451b0670486c31c050dce69a8dfb1da61b0470185dd1c0230141b986091d1a3824361c6b913cd1b062ee8e01180a0dcc3a48dfd190e0c84331c5db08511826769854f06c617747008c050642176c3048deb01f2385c84f46099da6321c602883d0c1119062ee8e010a36380a304c1bb1b6517766438e071a6a3b4c602883d1b66176c1c383210bba18241f18dfd085237ec1c5868505d118262ee83eb1da6301441e8db30bc72da40ec45dd8c3230141908ed31bf600b4703854f220917268048c5d0f3241e22dbca7f082e23ea2afc92d11f115666f28547999e078c74842e185c2072a246cc7903c636aa170c7d305c110de87a848d086d14de381852f9e8a2462291c0d1231a0b9469a451d8ab244b226ac1f721bd132e483890912020b140c5849909ea2ef2176c2ed0e8912ae7a285e28913049c54f44838a7a06dc30e446b942e08d2233c20f21c1114e53f8a4504ea268219fc8e511410afe41d809a8573049c19f42358a5e428a10fcd35046a141a00bc2170892) (ReplayFast.packedGroup 6 0x1f6a063ca7b012a0bc401383bb0a1a207406385cb0915031e7508512815f083404a8a5b1962023e0138213039d017e02f80150036083404a8a5b004e084c0e78c848037083401383bb04262a1c6b24015841a40548178a7b004e0eec10981bd002a2db48708393011e0b2c5bc801b015e031c06f81d0811f06f4106902f002a2db48708393011e032c35784f88197009c1dd80d509f10056047801505fe19a200ac08f094e110c00a80af00c2359a057d01516f2009c1dd859701e5006e80a8b79042619547e782e4802b06f410680150dfa274c53486af1c3a06e436d801b04bd005601383bb0a260054285902d1b0e44d47a784fe811f40bc01383bb1d5e33cc1e78395072218c453484a7197e390202fc02700be28bc01c8ff3079d017e047902f14f6009c1dd821304ce2db431a80af00be3f44543902d24b60eac7fc8316815f40bc0478b6d1eae083429981cd15e212b465c408f841a40548178027077606f46be80390f1e14c40dc852d0ff9017e01383bb1ff23a6a013c213015e017c10b8a0f082a009c03782bd14f101be13d8268804f009c037902d05ba017c057895b019629ec0de808f02320cbc8fa4119a05e205c10681630a8239cc7e840af80de009c02f8213015e046453d820d1afa0cbc08d902d02c6379c094411b80be084c057811900de009c0de808f090a190410b9247082a0abc1188fcb1fc213d4124817d08a502be03787650316017c0be818d023618c42dd8213004e02bc16f81f50c52098a0c5d02f16da084c01382e500c218ca08dc213004e40b43b2863105ca037c4f9406f804e046c109818b0c6201bc3b281d51d960e540de839113d640b417280df0c6507561098009004e0abc104849b0bb1062e02f82131295046e1098009004e0abc02f8a2900de3abc10b9075085e09d42518854804f009c02f811b02fa084c10b8951248e43248168505082a137c118864108a6062c16485ab21ca40dc4cd40278236084c02f821703aa009c864902d0a0a137c05781f5141e274420a923f04d229e20fad02f0c62104c5b68e9f0d0a0e444f5808e83ab046c109805f205a074208dc29303ea021c02f8213023604b40ea411b8426074c31886330b7618440688ecb092a217c07d8f0b0b360744198811b137e34d2149c1f5010e084c0e9805f015e032c04a86310dfa1994931861123ce03ea143c357070e3b4a0fac21300be0464043821303a6017c10b824912b6254492383430dfa183c20a86410c22179c27b816304620b1c2c88fca82c702543dc4119842e253a065c217141e108c43b4087810e3602057c2172361021e10989d480bf021c05780cb00de0834109821700be121428f84df03ea00fc532405f841a0444817923700be405428f8c8510c206340b185052336307a065c0af1395031e6b382e4815f345c10680870426085c80a80c7190a487c7ca81bd01960e2c56a84ad15ce046479d80af031a218208cc63b1e1e1b9426d86ad0e11032e1068c85243e031c66d8af1240e085c08c8b26818f06f453d808700de0cc480a902f1a2e0834109808f094e147c64283e31fe63e544308baf031a14b4889850922222664063916b019507d6816886081472cfc4cc40879856083410982170146424c3ee81bd034a157468b859f17b2395c157804515fe1e343c28005007a1ca438882870bb6021c53a8a110ad207d2143c0a319c201fc092886084c744448158028849f0b5474c8e528413085c217907483a3085c3d5827b1685073e10b8944825319a4445838b23a9046620a8ae3093645ea088c437022103864ea8d3481ab04642898015a3d2038425382f50cbe196c08c91390a1604a43b580150022158c7fa861b22be48144cb927922c6035481681870b6224da0c3cd77050e3512070c1190ac6184c2f68fed07ea43c486d876b002a004400786191fea44dc1da90b301c2443c81a914a81c31fc4070415782ae36a208cc119025304a430b415798ee078c6a041298cbe01ba08cc76b002a00442b1861923d23fd4079859716ae19dc07084a705ea138c08c91f309ad03862b190db21e20382079cda907b231da06ac703245d01d62d58033802e0352000c1e3187202b401981d900021c6c38680f307163b0c56a84d921aa3b14230885b12e201d42d083e30772110c34340f386e630e400087230fb21c6c7a08129015a0d8c0c3815701e634d20abc1d906c6155422a8585115e055c5418567063207dc0dc8977043503ce01c863f055a19140dd8ed51fea034430b81270a1203ca0c3c1d9187234d407c8e9703762a0c22a912d0eae18fc0f68ed50ac6425c0e8412980023ecc61c80ad00661554000871b0e1a061c1c58ec30252435431f84611085061e61c80ad06c600cc1b98187042606ec5418455064a17720c3c1d91d2e06f404780f916d200241e08ec4800330e405683630066000402d804100862a0c76181bb07163a5c07c837282af175c2c38ed282ab14e4466881a82130a34081cba701d703ac4214017841e005c0aa82f710ee085c2eb81cf055e098c3bd87770ec205cc10490570526061c084824f058a20dc08182b705a1040e0ab80a902050b46416864f21821b1c31186210b5e169c0f98583109e213215bc605055e06fc5aa87948213073c10481870212005c1828509203a20dc6e54109802e042434b824e8213)) (q (ReplayFast.packedGroup 6 0x176c5e18bff03c225c456a8dd319ce32dc34c8243157d02461758091011e47a434381df00010bae0488ff51b55024604781e303ca0c82047c091011e078c047809101aa01847fa8f270b8218641ea82eb1b550f567fa8bf885d702b46c682af161a0bac40c8187081e11841818584811f3fd463d8bc301aa1abc7fa8f270b82186433183d50ff2023c681824317c5198e06a868d0c323fd46378c791e0a163427f8f3918e102467fa8c610d0e3fd404880ad17d502461ec80d50d561dac00885c10c323fd4331922f01221a262ed8d428cc7350c69d86631a711a1e7fa8d448afb11d42be4683949e34d2337d0d906ee27046c04665804a416a001c003103d193e00186c0866b000c19a45b7800616da2afc003143911ae001855e8257000c095433f80060cfa15cc00308d508d60018234802b005415c444d802a1132244c003091113a600184e881f7005407d40e9802a03a2026c003009917e600a85f88c9b000c3a6419d800606720acc00302b1190e00a88988187005406145cd8006173231cc00313b518de001878a8bcb000c2f2462b802a1a22311c00315410aee00182ba8c4300544ab45c18006170224fc003093d187e0018868876700541d940a18006028230ac0031d0515f600a857c8c1b000c6ca45f5800619322f5c003144d179e00a87b88bbb000c6c545d9802a30da0d7c003035d172e00191888b77005442b45af802a2c022d3c00313f9168600a89dc8b3f000c45c459b802a3b8a2c8c00312cd162e00188268b0b000c48743c9802a0f222c1c0032509110600a84408ad300545e04567800617d22b0c003122d08b6001822c819f000c067454b800623ca2a2c0151de9150e00a8e3e8a7700549454539802a18e229bc0151c5114be00a920e8a5b005452142038006080a294c00311ad148e00192668467000c119451f802a2ba2280c003126d136e00188a48543000c15044d9802a1b7a26bc0031d45133600a86428997005490e44c3802a49e225dc0030fcd12ae001869e814b000c05244a380063bca250c00321ad1256001891c85e70054179448b800618da240c0151e910e6e001839a88d3000c5604453802a314a224c00314e10d4600a8350886f000c73b442f802a342220dc015158d02c600180b0881300542a143f9802a3f321fac0150d050f6e00a887287af005443743c7802a21aa1b9c01510c90dbe00191948677000c845431b80063f0a18cc0150d7d0c5e00a846885ff000c5a742f5802a1ad2178c0030c290b6600186d885a3000c84d42cb800642d2162c0031f3d0ade00a885e855b005442e414d802a053210dc0030435064e00181928527000c4534287800622b213ac003118500a600a802884d3000c47542638006239a124c003113908c600a854a842f000c4674213800622ca106c00311a9082600188c883eb000c46241db800624820eac00311b9074e00188b083a3000c48041cf800623ba0e6c003121106860018902833f000c47f418d8006231a0c5c00311bd060e001892882fb000c47b416d8006242a0b1c00311b504a600189128237000c47041198006234a079c00311510386001889a81bf000c45740cb800622fa063c003112d031600188b4815f000c49a40958006238a049c00311a102460018910810f000c44f405f800623c202bc0031229008600188aa802b0c6c001c015010e00840ed80870042005402b8091205a444c049809500be000c00a82170cba158c5ea4091810e162c02b402180ae063461188370966008400a8057188e183402f8fed0005021e00a8003010e197c05785630729021e02b8213002a000c8898091205a021c1f38844815f005400180572226024c8168217004a0dba043c01507ae185a02bc015010e0c0c02b82e4810f015c0434095872a0252055c53f0a1e047a04ac3770041015e80a902f002a000c1068213037602ac02b80951f7a26fc146828704d62e9c01085eb0da64a3c0ec409580ae084c8088015000602ac2ff81bb041a4054817826d042e0abc3578181051a0fac135861f0db61d4c5a187ab1a16129488a4057802a000c0558213041a405437e86110cae183c04a86af1be2060438e85610b360fac0cf80111a1e1dac02b4095802a000c0558213202a3ef44df8d8080af14ac1c88021802a085c0108056811f176c6594021802a084c136821700422674532818321fa1df43e084151232085c0478aeb00be084c532899d012a2a743a18a9a812b276400a826d0a062a6c06884bb24e1023e10b899d18523bfa02fc0150a1248ac7748e8d0005009e1cb84c280431074816821307b63604816801504260b941ed90150042000c10680ab0d5e06041f5875314c610bc43284a08043084c2a280210342074c0b68694802b017c0138015083600ca02fc41d004d006e17280e0802b29ec02f8011003e2e7c0c6808f0036022c00a401b804e084c02f8a7b0022007c5cf818d0036073c01383bb186245dc165408f841a009c04a808f1862487c658409594f6017c008801f173e063401383bb015e02543b58128812b29ec02f8011003e2e7c0c680af004e0eec6799177079d017e02f8095004e0eec10981d11a2d02be01383bb0426085c062884900fa074466a409580be083480a902f14f6009c1dd8095205a296c17880af1016031c1e781291fea158c17a920d1602) (ReplayFast.packedGroup 6 0x4a42eb803319660dda140c5d70b8200ca094cc5b0bae00cc09483851e3d04a62eb80331dbe316c2eb80330c320dec77b407f825201fc0de87f907b20f0463e8f0c825348ec03fc21500fe0d8c06b89190b8e30ac8e7800900be0a042128128842325547ca8cb480ff005c02c81bd01ae0e541c8821508ee157c72b405b84223b4a005ce2d1822325471c805906c6175c1ec80ad03ba016c6eb871b0e3e487c7a387250fbe387c2c6820500d211a42d984b500fe002c1f542b187161eec70842ab8bae0d9465a87f321b23d8c61091b8802b0054155427ba1e2072a00ac49501a2049c32987cb0ca60e6c24284db0ac600e44d18589002a009432d84a10c36378c105854b04f62eca155c2d9092a0e541c990ad01a2049c87786530172190c1b09205044a0f9a14dc0d1052304f4244425789b20c62102c3cd073d06ce03684b280bf017c0d9805f084a298a0d9cee500b214a209fc0250dfa2d1a097c61712ea175c019812f0c2e485488587031e8a473c1bb8c49207244340088c4724d2490a097c12f027e175c01981b186ae0e1c4aa412f804a1bfc2eb80331e8a1a64097816b106e4434623413f804a018410a8290825f0ddc1ca80168257009437e8e7a8223009433440fb888206cc2b440b58362095c6d4406d80da009414480b51046009409386fd10da3644340820503b101b61a18025804a01b44bb80fb02220f3a07dc02505160094036848701f619fc50c860f0c221bf4861866b0bf22e3c16183ab092903ee012806d12ee1bf407d9039001e04447ce836682230a2c01240fb804a0a2c2cd806d004a121c626897716b60ac4861918f089501b62cd86fd0cbe01b470786110caa0adc0128487189a0fd40af821f08262a92036ca190c22183c18b812f0dfa1b5c012848708ea166c03085a7124a3dcc6268ed90d1a0b6432f863f0a0e061c036823703ae353a036c3631a860cac69d402580da166c07d8a19004a04fa07dc0fb00da04ac08890c3013606f2088ca19022104ae07d806d14320e4c16c41118766086a07dca190c1e184432a80fb1be204bc10d40fb8cbe121c30886fd0d6e04ac24386fd0d6e1a0430885af08ea197c2cd857d036e2a9410f406d890e184437e83730222197c70784bd0d0203ec095857d00da07dc81d412b899206f207dc1111432197c32a80fb0b3e04aa088c373090e183c30880250dfa0f5c35b8dc712fe430c14d8395139e044214dc6e5078e371c4f1897f076e0a6c15581bc8537064c37283c71b8e027c2f3876b0e7205dc14d8b1b075610fe3ae811e876f40e48ef800f0b4610fc1db43d786e6286437e86d50d023e741eb84af040a160a257c011003e1dac29d903887af3e7434086a506e6166c01286fd05122a941eb866e827f122c09f854a87af1a9424382b107ae17dc3ea84af0b29121e24386af004a3602195c58d077e0caa243c2cd0c1e18442438341062e009424544878d4600946e380d10a0e1a8c37e802501a21b9431784bd056209041668d3f090e126c49f459b804a0342158c2b10dfa166c0538dc712fe009432088608b371844307831706820e6a161c62f24160f1a158c2b1014f085405342b18d021a9401280d105860ac469a42c381a21a0a158c2b10586270a247c6f3091d01c60b380708a7f33a413040fb8c2203ea271c4e310f91406365853e80af140402b45858cca4852209c62d08250f5629983d489f30b6c3808f70806300c43a044478cae111a1ccc39909f10fd637e8c56874f0fd41d3407182ba01c215dc07d057514fe36b89fe8a3f00b438a40578eaa015a233cc151055116610a8ad6881f18ec31543d58a8218821e9cded07d50f3e0de820b25190ef60bf822086b30cec43042eb860e04f40c9429f884e139c0d0426b974a073a130c3211bf1081610281c8844f487c2e440a181423dba05fc5ed2389028e1c880bf08ce085402c819301de083c64285f5014502fe02c81bd072a0e442428e23042a06f482b8c8516d244d41de83e910fa142c2e582611859016614f83950b8e00748e8829f00b20e4c1a680bf041e06f457882ab20ae30bc135845901ae0cbc1ac801f0c52089c8e484cb167109ae198845901ad02fe14f805923a22bc414f83950b8e1a6405f826b1f9234dc349426b8b8e1a64617829f0dd606ec8e8828d041e177c135916b197109ae2e38a1b04d6487c7eb429f85d60a7c61791d10b8e0e2c936874923b50bae8e891f4853f474414f91f5017e0e2c5ab8f60853f415c2e3869923a20bac29f84ad053e165a175c157017f3d148e880bf234a2bc41758c1a817f0f3c7a286cd23a2171c8ed80bf0a7600e473243cf824e3d1438386cd23a2171c29183cf007238141e7803907290f3e2e3801d1e8a1c1c36691d118a200a45bf80b91776476c5788cdb051a06ec2cd42eb879e171c00e8f4505d61b348e8820f037a0f4c02c8395072643846b9801f0a76035c578845887a70f3c7a286cd23a2171c8fa838b0a3e02fc8ed43cf85d63d148e883630e0e1bfc1f880390056175c17281431a960f3c30b85230ede3a946718eb9186602b43d242eb9e8a1c1c36691d10b8e0a340dd8859007238141ca409181221f941ec8c4281230f4c3f2408f9fea024463c8ff50c32023c0488c7b0ed6004479380d50b820d5c5e1868d05d6322c2ed82431e0a16344b88c8c85d7)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe02d82e506ad01be037805f00b2473c78580191ba6254a037c06f00fe304c02f839100b20d8c02d820f0016175c0488cbd12a60d5c60b916b057d01fe037805f072201641b1805b041e002c1e8807f12a600d43048bfd03760afc1ab8bd917562df42af407f87a2002c2eb803703ae32f43ce81e3065a0d5c3c282df0e220d6c302807f0c2e307203fc20f052a0afc5e9406f9886301c0f18bdc80bf017c2e3800b0bae00cc1c3838320ae16945e2405f80de016c15c82350bba246438186230dce002c2eb803306da0e1c1c1820f12a6017c90f91c107d606f426f826d05f61dec3bc87ed0fc22c5a037c5df0b86002c2eb803306da0e1c037805f9dbe10a45ef405b985e083c00585d70dfe1a643e98f450b8a016c019838706da017c03787f31db249a418280112072382c04591670afd01be2e2835d063e254a02fc00b0bae00cc1bc852b0c4a0c7c1ae405b8d32171437f8c2f0fa6415c02d8025239a18cc2ec806d1fe610dc03f405b80b61bfc7a28c2f0fa61a6482b820f00be3d7485e806101920b740378527087e49a4008876b07ba252c43081bb245a0a32064d05700be42f47ae80610d3230bc1078115068632140dd810880bf0d8c34c800b00be0454182813903b2321435781bb051a3084042c25100d1017e02d86ff1e8a30bc3e9869920ae083c04282af137e49dc0ec8eed054e26f468e8519058e017a042cd81010a016c34c85b50dfe3d1410781bd034a0d6429184bb0b261122042c00b0d5e30841b1869903760a34128806922ce040a034c5d700d1016e61786990b8a415c3e986ff00b600948e6863323fa1764036892f1fe6193403fc3c509fd016e617869920ae1bfc7a287d3041e016c1f583ef1eba42f4198829b137a05ac03786771646006442081bd04ce4492037c18105ba048c930405b80b630bc34c83630fa6083c284819300de3fac60f886103760a3412c8e5501d501be2848861001606ec146825103b2175c7cb8c2100d30d94597895280b71bfc7a280178676105c03782bd12d5002e00581bd00fe01a41078059010a17142e1805b057e026c00b846d177e0cbc1ca401780b601a40058059037a01fc10780171c72355c1c580c91bae3c1c1f440c983ba325202dc08500fe01a400b800b1be6085482b805907220cbc1a080c924ba00942f880db1ba61e5402d40db824e350a064c1591086429421c8f0e810b002c0de801700fe01a46f9821500b2473c0ac81b7036a02141c8884306620cbc8528f571e1e03bc06485fb099a00a41d3819316690216005807f00d206f4042838b18fa0fa2042c07f00d2473c0428017001637cc10a805902b21a6460881bd20ae083c1ca8e2d1aae1d2407c89d11ba232545d78649058902160348059001606f404d807f041e0afc00b8df3042a05640db8085072a38b46ab8331065e27445df840f075e0d42042c07f00d20e2c1f74069802e175c01980690b8e473c6088385096638b2034c00b037a47042eb80330b1e005e65a80691a4e005c1cb800b00fe06f41078c5b010a04bc086905701b6094c5d780591e060afc1c58c191aad04be03f86ff1e8a02140348c5b0016083c0de8d27002e30bc82b869901b6094c3e989251ba63b641978f030462006473982be821b02140348c5b0016085410781bd1a4e005c03f8c2f04a63c0c2bd90e101b60164198832f07160afc04d8d57081e2efc4ea81c705c23b4a06dc00b037a01a462d8d27002e094c78180ad042a3adc8e085c7239e0cea042c017072e0fa403f4069801601a4122823703c23b4c0f18cb5091a34a41e58cce80d3078c66f4017802e036c786401781b6078c686400b801601fc107808507d5002e086807f07760f8c1078c2f037608540998c951c3e370460880ad00d2010465a8955065604bc0058ff31e79002e099810d00fe0eec10a8c95182202b41f18e1f00d206ec6e0804112aa04bc2ab820f04a638640168017056244a4005412fa21e1abc09782e506c60494032413382f204cc10a8c2f041e32d40f1832b0ab20b0c0bc813303c6085435782e5028631e20bcc667026725547f98daa8253001c014410d80fe036c1f44105968a078c1be40db841e021690f8cb480ff04a402c8cb51e9e0adc0bc810506c6175c10a820f21261f744aa82111efa0ca43c387df00fe349c64a8d0d0b1a16cc346916b0ab208fc6948c790286348409982191f8e345203fc12906c60ca43c387df0f063d1c189821500be01fc0dd8059196a3d3c2eb83191c7230446e08e1f032e2ccc02080690b1a081488f805d0e1616cc08680db01090c6603f81bb03c639343dd8c5a856f0adc65a820f042a2554617832b0ab20c6464a43439ede1f4c0e5432b97561f4c8b5431998f23fd4161c23f1a510ade0bc807f196a06ec09480591e9e04140928363056e078c1048e1f1b8201a402080ad00cb00b403242b780fe06ec0948059196a3d3c0bc8105024a0d8c71c8f0d1c9a316c0178069008202b40324179825201640bc4105825201640828179856e349c1e08f0d1e9e32d2082c215004605e402f807f185e083c094805904da32d44aa893d037e487c17082f90efa1ddc39d817302da01e420b9233157a402426f8104856f32cc91d428180da2752104cc1103c62f920b6c209207a05b2094c5d700660a0409480091a36127420541298502) (ReplayFast.packedGroup 6 0x4c23f815f002e159c03f80630f02010c617847f02ce415c107921f09ba06fc06c81bb04da0b9c02f8393072a01bc1b182af06560be43be87770ef205cc3a8803d008e3fd489480a4807b079c0f483d90079006e0218c2f002611fc0af80d900be0e4c1a98017037609b42b3807f05ce0e54037836300b6415c10783bb0662114c031801b037e487c1f5852f0a1e04943c082af0656050c17c877d0eee1de40b98751008e079c01ec0ad00ca00f4020815b03de36e46dd84c1042d011e79381bb00de017c1b1800b0bae155402380ad03c6330c6a640478016155479381bb00be010c1c9806f06c6175c05291cf0b6a318c3cb8cc3015207ca00dc043002630bc02f83950662114c197847f02be016402d820f008e033c00d404782de057c03b833d0289004e02f804307260d4c00b81bb165a0e5402c9057185e083c23c804d00260cbc1988047099a0f6c033806907c62ce42f79129108101a682b805f00860e5400b81bb165a0134009820f00b20e4c23c8047065e13341a9833107b6019c034805f00860e540268c2f04de052a034c01700b6415c43d4067a43e17d41e992450552007c81f81ca8027013402f8043072611e41a9839500b6004c2a0853508721e3c28584e3002249a408f401380be016410784bb002e09b42b3807f00860e4c1ca806f06c6016c00585d700d20044009802b06660c6c05184450c260d042558c210bbe441c033877b0eee06fc0e482270ece05cc04484cf165e2e443284069a0ae083c005878f0ed614cc89484ab00ce487c2fa9269003e11142a18e4118361914678406782aa191465c404d80be010c1c9847900b2016c1078193009a144c2cb811f0bea307c4cc81770a822dd2026c19300be010c1c9847906a6005c0dd8b2d072a016402d820f065e0cc4033804d069e030a033c193003e2cd403384390155019e1d38444802f017c0218393072a016402d8c2f041e44fc0de8d57057e026c23c8dd1002e019c19880470f460b946b7406799b630bc89f800b01ae12ac32281210d61011e2fd8046802f30bc021913f00be016400b404798321f1c1fc404380de011c02f836300b6415c107800b0bae01a41c880670aaa00bc04280b50ad6010c5af82430fa2035c386832f06622cf41a380c9243e076427f91610f29032666c8245046e341c8af8cc6816b0214033805f00d20e4402381bd00b2083c68287f3243e080c68083bf03c2035c67383eb18de00e405a40858016019c02f80690722011c0de8059041e175c05681e3161a3634042921f0fe5021601c8efb0782035c3f981df07d6080c05a8ec280cf017c0348391008e06f402c8363041e02140338e1b07b2035c19881dd1b9e487c10183eb209a34e405ac143086e25f2033c20f00be0d8c0348391010a02b4016805b0016175c02182531ada2a3c2a78c210e3e38840478725243e0f8c6ec8e3500ce147c0ec812505c9021600585d71786325c645831516be15ac02187d118c21c3459e8349191a118490f8c8102ca17847df8c8f0bd21a14641406980be0e2c0424047816a011c0649290808f016c05a82e5239e011c00c8dd300d1011e1078085008e02d424280eb02820fac90f806980b602d402f90570f2a0874042838b00fe09b406d856705f21dec3b3800b0cbe308414481bb06c601a407282aa81d7021402f833107b6083c02c829100fe09b479a8146816b021406d80b50d0a34d206dc2c100fd032602d916b0376017c1b1800b051a094430b8c2100d102d6948805f00b6415c617820f239e1c0c253865f05120214023832f05ea162441182e50f2a487c1e2814107d5029602f8059041e0afc25c81bc808f017c02c856100b6415c617820f0146004400f81270f1e1dac29a9129239a3b1c7dc838b051202d4117850b226e011c16f89708147473c02c856120ae374c7e281d90f2a26f434291cd088644dc05a408580be0e541c88085095a2e8c8e7801921de374c27f408580be0e548498363041e002c25380a3037602941f4921f010a0a32052c0a3037609b402f8395094e1f74849856700fe01bc02c8363041e002c2eb84bb0956441c3bb8173051a09440348b2f037e0222051c05f072a129c02c805b037a005c051407f80be01641b1820f0016175c22484a300fe0e541c887dd07d2487c312920306ca06ec23b80170ab901fe02f807f00b2473c224832f0812029402d85b7041e032406d81d9030a04e206dc05f00b2112402d807f065e16dc05291cf188203248af83630bae002c31f85870fae1c9c2048331094601bc10782df05ca049408b829b1f363c9c90f8dd3040e0fac0318ded01b2036c1a28c6081b7036c63381e31ad5036e11b8c3c8193182c0aa84d3024e374a03fc05f00b21124052832f00b616dc107846b0c0601fc064861702aa487c1f582e502861aea064c1c119e101fe02d805f00b216dc052846b0c06083c03f81d904f633c203fc05b05bd01be1ab807f00de017c02c805b041e0abc16f80db0892254c14a80c901d60354171813d00721222075c19b00b2254c0df820f09760d8c0058393178a0afc0de826d01d61484850851b0eee1de40b987e1207a05b4561887f010607cc36285bf0b7a0e3c7d387fb20c103ae206841f1ffe428428d81db047e1de42d88ea881b7254c03f820f243e0fac0a18e6c8193300461381e317ad)) (q (ReplayFast.packedGroup 6 0x139c06486f702160a4c04d84bf0f7a1cdc788409b83ba032415084991006037a03ec027018e0324004807d0b5a13ec69140158136074c33f8027018e032414980d1002a037c09f8b190011026e01380c7059a05fc06485ab083a056c0ee800907420a4c068860b0d76088410382a0812b140c0ad90770239009e04a820b0186025438281dd004e08540e9828b1ca6026c0e4409583ba009c10a81d3059e025404340278186032437b8021004e074c08a802500da1bf45dc82af05b6092404386331eda2b7c070402783e60084149815b09ca19cc06181dd01921bdc30584eb10021dd401380f3054210b4419814f098d030e06f80810525026e27a8292812b032c14980c909ea3f2c0ad81dd233e0a82040c4990c0e030c11180810ace1fa43df87c50f5a1fb43bf845d043610ac04a809b03a61454043409b8c7e026c28a894d00b618ec0778f55096610645dd896a81370164113895c812b0204061863f012a080c31f80c30102025411185670fd21f143bf8515084e016a04ac1d3010e0cec92980f28103181c31f80c30c2e126404a80c903a6020425685ab1e450206061809503a6181c31f86170b02049c06884990136038417f86dd0c4e13b459082490fd6054416a8117054a1d8c12a821d02b60774154919f0101026e077863b02b607748c38bbb0b12399204ac2230932181c0c487e90f7e1eb43f6845d043610ac213809502b6077486380c3084e0164303863f0c2e1604256809b1fe62e8204dc4270312088c31f80c30c2e181c256809b091e09b40b442279eaa18ec07784b3177628aa111c0c309ea074c101c42700b1030e00a80c309c213cc00482030126109c063420382b640c411140c38c0e18fc06181dd0312159c26b80c90406107400440c383ba056c24c86f30c7e117c1918edc802b126437986070c7e04940bf84f7104a03442c0845f0f7e1ef430b83230f5a1cdc22e8c450856056c0ee801523ea368200ac125002a0fa4004850d083e107481480c2844700842138066843709cc2764219872e131210ac01d175904761d087b30f22140c5f6811d10c64402108c63123fd083e00e8406840f202c0b79006804f129c40591e1069605bc21580270809080e16d8bb10a12038c33d801d208905263ee836b0fe632d42a98624819f07fc06740fb8db607ec61240739c1a384a00ec0fb05b61c0427c807301c621b470583b11bee0074008812709dd01ce07d82db002a1a7433d807300da410c915407385b6410423a8701031e01cc0a440fb840a080c0a38509040a080c07d800b09fd03ee06582050406081c0a3832f023e055409984570c0e32e406b838b01f5081e9158146840b12c43278fa8840705cc08a8c8482af134c0ab41f38b5603220e6cb6f110501d603a803a82f726a42d5808c8077073400cc4270065005600a802520b60f9c28186af007605ec0f984d100320d7c23988371835006635486a3002a140c012905b007605ec00c86af00a6015425490ab183500661dc80191b9907ce1fd91690c0107be60885db182505ee00a83e3072a00ec012817b02ce3dd4268417b8d5e005428183e3072a00940ec8d9f2301040e0818860807700541f186af004a0e442598391183642ac23e885a802b0054012905b0d521abc7b886a303de0ed40bd84d1132e05342b1897102be00741a581d90c7a3ea467f8223007600a20bdc17b12e107be1d68146802b153435781d88017002c00a41e9801609aa0f3c00b06690776005833e82f7002c0bd41db801613a2046c00b0119072e00587588393002c2e641c1801618da0dbc00b0575015e0058056835f002c24f41a58016187a0cdc00b0c29065e00585ea8323002c0d741858016169a0c0c00b0b3d05f6005859082f3002c2c541738016160a0b6c00b0a95059e005857282cb002c238415f801608ca0adc00b09b5055e00584a0828f002c24a41398016122a099c00b073504be005836e8247002c593412180162b9a086c00b1701042600590b08207002c52540eb80160bc2072c00b05b1036e00582d081af002c16540cf80161752065c00b0435032600582868187002c13440b58016258a057c00b129102ae0058a408153002c4d940a5801605f2051c00b0195026e00589aa812b002c4ac409380162502044c00b1445021600580ae80ff002c04a40778016024a038c00b147501be0058a0280d3002c4dc4067801626c202fc00b1491016e005897280b3002c4da405180162892026c23b13e9011e1578280808727bc7aa403d8b2e4064271401b804a4a5200bc67d1911002e10a800a8027080c5a481912249002e02f804307260e54037805906c6016c617820f0016175c00b81bb0026006c572803d0656011c578804d06c23fb41468c2104a22cbc6538dbd03c6392a026c0511081011e8e78ba30032374a01ed057185e306c578870305fa01c4154401b8026017c021839500b632e40ec8af120ae0bf43ca4013802e010c61780131eaa11fc0b3815f003600f402d80470086017c1ca81d9009a01960a184fe809b051c7fa91290519011e17281d8807b017c02c801b008630bc009847f02de057c0b3839500b6415c107921f09ba00f42a4851104b6055a01ec20f243e006c0218c2f002611fc0b7815f02ce017c1c98353072a016c82b803d055a00e489b8146807b049400d8043185e) (ReplayFast.packedGroup 6 0xd9201ecc5f12a6197432b841080570a2c00fc0090379004600881db001206f414580cb008e07b400582e50d5e007c068856f22ce3154072401f83b6011c06581ed001600cc2ed82e50d5e308400f8013173a459c4a9401f801203446a64013819607b42b681aa8023076c00481bd0516032c02381ed001604ac172400b801201b4769835700ea381c72284550e9644b2004c009002213fa004c013002200241dd803d05ee0c0c00f80671972002c015803912a604d4312820b06fe427465a80450652192c870878d04a21c64141400b803e004c01e830300220024005804f00ae0f9c029804a80af004403e4053a0b63e5c8b08b650a71013e18483031f3a2494108804b866e016c0278830803f004c01e830706120c0c008800b0096007c02991610a6e0cdc2988925017e15e2029c0130012002c01c8ff307d9007e009803d0012002c1818053003e458481a404b801e012c4f44053802600f4183805300b60cdc00789e880a700f4008857507ce021a01ec0130012002c06581fd05d627a400fc03907d1004e0ec801183ee032c0dd80110026135479d803d003e087c0d6904f1e7e0c3c492403d8a7a1504498401f8c3a093c3fe808b1fca06e200bc01719c9004e00f81f703760044009821f1ade17c4004904302e9007e0fb81bb0022004c10f8d6f0be20024036921b02e9004e0fb80110376032c009917501a1004e00883570376345c0098c1b01f2009a009c1f7036a06ec0658009096612b4009818f01a1004e31d80ef166a266460f8d73167e14cc074860c802307dc0658517052a0b5c16a81c106123e54492815d131a06ec004800b07d20fac00982e9065e0e2c287897708f603441cc4009802200240fb81bb0196145c16a82d7052a007c6e9808b030e015c2d885ab0046042428981b718ed007e0498011001207dc0658517052a0afc87081bb1eae0b5c16a830902ba3e54157857b00160bbc7a5897f0c6a3fac29990f108a20e6423380ad090208b40324009801600440a381bb0126101c27f80cb061243840af834b00a6002409a801f0dae12b444580251fe600f408f401f880e3d2c0b7850107ca12b2008c1d9028e024c0fb80cb0376014c00591c9012a05840c78a5b1e96004400f81c701161b5c6559145054e173c2b18518812b07dc065814712aa06ec68b800b1f760c4436787051e96036c7f5864721e233c2049c09315aa051a049c1d90016004c0a385e51e9a1014201809d0376026436d84ff072200e46b9401383ee2b547ca815d01960704090830900260bba032c511108d002e5b4800b09fd01163128cb512a601143c687230fba1fcc0a4827f1651002e5b4806503b2002c04980d080172da40058065196a076404a830900ce0fc41dd83fd07fe1fcc4a991270e1a1e0c3e880450aa218940aa85631d1a02fc2d08392812b2da4032806704da0764065888d012602540c987a8812b019400583a516d20764033826d019622340498cb512a60e1c859819b07460e841dd8ebb005600e46a5862521260ca43c487850f9e1c443128cb503b245f428781550aca1a3435386ad0c8e09141e4926f0fe9024e0a1896f1a96034a005c0e50126002c5b4809503762e1443c819102b2019a04ac00b012a2da4043c1d906060c240338087017a08e204ac5990aea033a049c00b00ca2da4198807d80ce4584136823880cb2da403280d109fd01960dd807d00ca1b6c0cd85990aea07fc0678167031e38dc797898d07fe05dc077861723fe03541b440658bc606ec03e8093030207f40258e370612019436a91250c62185a032c0650126058403e85e303760604184899705aa043c0fe804b1c6e05bc13392050371024e03285e3037601f45b48067023e045400484ff026a185c7fa896f027a196c32a814508de189412f8df70d160b7c053844f1ae208dc66481e31d1101962f18b6900c901f65b4809312a6019c13680cb111a06440be819b02aa32d403e81d9047202f47d88087012a1fcc4ad866905d603c204ac1d9101e11846af82e50dfa256a049cb69196a01f4033826d02aa0764184820b12a608e405e825f09061664067816707e21fcc8938f430aa1021e033826d03b2097c11c407d96d213fa033c1bb190900860af83a101c90026010800880b7012c18e4059812a12b2013c015084e01f402c802701260b4c00a8079010e0084004815b03ba016c0338095021a054c828409587420d2c8ee84030872420c18b405b811a01f402c8027012600540ee805b0dda0b4c03c873d106a3f6c0e588030245016e00a807d00b2009c049815b00f2008400480cb00b640342498066804f021c03e8059004e032c02d82c91f96056c0ee810d0246174c417402780fa01640108009004e1c1404a86730cea019c05a850509e2394a04ac08d00fa016430582cf002a06240438f91021a125c4018032810f01f402c84f5011901f60ad81dd004e01f4049820f02f101f60108009004e01b4157802503ba02540338015024a01e4232813100b61cd418182d70eda034443080b520fa1602013c08d010202a2010c41f002b009c00a80210a1a01f2010c2930186026c04380df002a008401380c70192056c0ee80e103a601b415790a11f961df424282a10eea081c10c91e081c31a341d4850f2049037e00a8021004e139c063409b804e031c0bf80150042))) (q (q (ReplayFast.packedGroup 6 0xd400481bd12a6442c5fc82651739016684980cb03da01942b6912d002601647a0863f19fa1fdc30b8d2a80cb00246a6805f819600241b281fb04ca38547218daf047e185c7274059819607b401bc0ad147d00d67698357010e33ba016c009037a00d4016910b0aad00b60188035005a008c06581ed006e01646034037806200d40168023019607b41b1838b006e304464a8e1900820c9c2b8403781160734604402d801236d45fe8dc118fe0e2c2a7802d1b6e02b48824035806a00c400481bd03c6156c01b805f19422f4c654838b2216328c65688830fa21c3459e823f194a44ac64e405f8046032c01881e30ab607b41b1805f17ba022c7be405f8ab6078c01a8009004606f406581ed06c60e2c01085db0f2e01ac5b78bde806f008c06581ed00120d8c65a895301160d9201ac0310056002413081e3193e00ac1ab8ed303e2008c06581ed06c6022a018c02b0046032c0f68009006a00dc0188ed30a3a36ca018c037006a42740048023037a032c0f6836300be010428e806503f638546ea8c9504a2069c01840658046032c0f68035001206f401b805f0a3a32d202fc00918fe0d9400280cb03f607e400482df1c2a07146ea8d2d1b5e0c8c1368009090a185c7f981370aca37146df80d905e61a4422d86e702f6468c5444037806a002401181bd0056032c0f681e303ae00dc010851d193607ec70a916b1b5e327411f8617195900860658cb503f638548b58daf0ab208fc30b8020806f3b4c28e8064806b00d401b81e300122f943048bd2806b00245fe8c11006a182202cd0931c2201cc3cb402b8046032c0f682af005600246888357127a44b47a087d10e9e1c843c9836317862cc41518c9716c610845c1801707163412015c2af0046032c0f6800906c6077c0f283571b8600b40568a3f1279008e011802b0959015616b806c807b450490f91ee80530c0c7034023803a00f409c805501460024014841f0045015600e803d0272002420e802300530d2c39983d500aa0d541c8832f066208c42dd843d005100f601384a7003a0024242803d16ce016403381030dee3f4c3df87bd0e5e1cdc07f808480b31214253817f0012007401e8b6700f613dc3f487bf0f7a1cbc39b87b5010a01fc03c841f082e438c03880ab0216016402f4085884e00245b3841d02c6021420a81d4810b13dc0048b6702fe129c02c811b02163c4203dc00916ce0234213818b04f22182033c08d084e060a01ec30302590076105806703b2063c0018cfb243e251c093861701ce33c43428ad302ea1dba001c085000601ec0658e3708b20b6c0c7801d007a33cc0ec8127011e0ce2042c019003a101c0a3807b803a14241f54053969a00fa002c00500f601e401180530272032c00c80090ba6101c8cf90b3069a0e8c0de84ad07162c542174053800a01ec03c80230196006409c90b307163e02002c0cb003200141c590b30126121409c8133019642cc938816c800b032c00c87dd06c607b4004800520fe167451f8090800b032c00c87dd212600240de836303da0014029808506521e0c3c28f410e2202546098c1708aa15b419281a8812b00240f1860917f9021660381e31885001606580190fba0d8c0f68009000a3df451f8db503c63922002c0cb03da00641b187dd0126424c24280090f6e149457f8783000a3d0473080951c9a03440424095819600641b1800903c637042ed832d172e0292049c00904da06f2045c5db1661021e00480dc8033016c00c80871bea346a043c019010e0e14029408787060062042c00916122fe203ecd6b1a62078c633402199ea38ea00cc20b0066109c0e78033001210540cf8c55013e006416382c90566031401d8263040a070c47a4019801200cc00c81cf001618fc43b8ff7082a067c62a81bf0ef21f843a881eb02be403401081a10cf200ea00cc07503d200640f2815f0043002c31f88770dea1df43e0800900fa0084327812f01c90086005863f10ee1bd43be87c100fa0fac80880850066008414f81e6810b00cc00584270fd2074203ec00b09be142480887e90c7100660af80e503d201d40048c55080e4034102801903421194062406580122a0c6d9405ba1ba002a008c411038a0f1a005c009037a002c03e80cb00ca004404381fb088d002e042848500fa0194008800b0cd2021c049805b06e2022c0828a768117032c0fc80391fe602ec00d82e505be04f44b781c30251021e03e808b001502160048085010e06f2049c07d00ca00448b5819d22cd021e03e800b010e022e0b980ea810b0214032801100122f144a981bd0cc2196407e4087802201f403280cb03f6111c045916b1c2a021a045c01100fa019406581fb088e1bf40ce8e7b0d4e459c043cdaf24bd021603e80cb00ca002c00480e5070e31542e9812f053a004400481bd1b5e346a03ec06500cf0c0c00f40658362002a00bc67d002e0794709405b85c615bc1c4925e80af39f40f18cc480a7082462d404f84c233940f18ec08097082c181830b007b33ec0ec40118016108c2128084801700240ed8011033a01d4015800b1826370c71c80130aae424c7468d448017076c008819d0056007c06581ed231a002c16f8075034600f42ff823f0096254c8b58b9c80970024022916b0ab2004c721403d8196002401e804503f6111c79280131c9d01160048cb50026) (ReplayFast.packedGroup 6 0x3c012850b227248141b083fb0985006679380131112107408640118036002469f8889006a3512005c00100220c0c005839500120c848e5801880170044181828b0015006600480190019002e068800a8023034400883948017002c7e44011801206ec0088321008e005a008c0110376032c17282dd004a1a943558061051a03ec3a34011801206ec1b1802306421a4c13b80cb03da0042011c2e50c9a032c0dd800d0726005c14483df0dfa3a7421a862d1efe0694060801505c5004e0048013192100460048d43002234b46ed8580803307946a240178012002c6de8e2d1c5e303441e8c90802b00246a18d45107a34b2009c0091fba201a008c0091aa6350a006cc610013007c0dd80190022082c181830d06ae0054013800900463b4a004d093005e002400a81950026008400b8a83183607641898041037e00c411d83f706ea017457f879d0b7203dc07a80830f1a0bb408380b3248a018c0064031802a00c40ef81e119a100c600a8056804f0a2c0188ff50e8e185c068850908e9004e1b18b050025008e11d85468027005473c8381071208ec7404011804600441ab80190376009c00880311d1a0d8c01c803d183625540d18a83002618fc8218ecf21a100c600a8d35047601f2008c0190ac600540088ff5007202fc7f990ad01a2194c05c813d12de05340188dc7108100c669e82010911004600885d117f1004601b80270032158c00a8e710196068c018863f004a1974022801105bd00de00c83631d1a00dc0138bf507062fda01bc01906c63a340138387070a368a013c0190376005432f8c3e80330054013801906061144013801519e2078c3f740198032008e01080528033009c21881bb002a00640108ed306ae208411e8389004633c2013c015048e013200cc015003200fc01c8ff3006e04f40658021004e453c3ca81f913d1009e00c80151fe6162416f90c50042009c62c8ccb199a02b4058403f80723fcc01081bb00363f3c2bb40378042033417280b900363f3c420402780162a9a00cc0150b0208fc03e4015806e009c00c820b002a0c1c1818309030a397c01f81b504ba00e405e8301019a314420d8fab0132065a00cc019006f17c400a921b004a410a00cc019004f0054342866d18d5006600c80150376032c0138039017a0c040108265012e2dac36783df08c6272416f813d052e0a32013c01903760144002803705120d8c21880271ce20a540218af0806f0d8c2188027052a17ca00cc0150d0a00fa00ac037002a0062024d09700da457a01bc021006e01540278f651e66040201bc04900aa00dc123804f1e6633c201bc05500b2008401b81bb00923b4c06582851e661acc00b81d919e22a0c90f86450ada2b4c0cc405580aa012469a405980420dda027c04f006d01560ef81e118f5013e14280ca806f015402480cb0866251c0c78e370d9600dc02c81bd02e23ccc878825d0ed224ca00bc017009d016667882451a2d01560688049006f00dc283404980420e54024801e80a70e54002405180020012024c303000900fe6c18506807b05ac0128c48806f090469a4035873a16a40864031819612dc578402792a6055465c8cb50c8a0112011c64500250056000839480170e4c578834b035e056a004c0cb004e008c01b82d7001201240054009802a008c01382d705aa0a3c01b828b055e135c004881306c61bb427a8c290936182c14c870f01a2141c3df8f9108be09c43b08671006a00c463a40358786078c3c1824d0eb602da013c03f0196014401a868d128e014c27e80091006204c01e850f05a6009c000849b1d910026004803480a701a4213821280a300fc065803700160154024c427041900fe06580238046005600a8427015d002e145863f00a2009400580010cd1008e01b863f00160a2c01f8023022100fe401828b007e2884248802312ee336c1388a00807f00fc01a863f0516002c00086690bfe221c409403f84ea109c0374037806e109c04480cb0092129413f803f0606008460d403f8042336a01bc119006a08344098077093200dc0fa827d00a6084c211803f031a138410a821680a712645bb4037806e10ec16b80a1025a084a01bc49904ea0ad45ae821305b6007460d4035806a0464065803700ee16ac3468605059e014c1de821280a700747564037894a005201ac035084e00da024c081102500de057827f059e0f844094035884e0222016c4a7040e0e941a5838d07aa27e419882568057151491b40218002016a004c63f0015001600c80ca800719b46a14001804600042b38003019600242428021071606f401590b304da00145e1802d02da056c09c80d71fee1bcc8d18b110ef9008600f9093004200b60008003004600140c983630c7e129c37e806d0512196406883c5008a2f3a010c023003e032c6cf826d090a051c029816c8003008c06581ed00120d8c0168001192e38e46e1928918250006016802b006a0084769800119dd008601a838b005a002401181bd019607b41b1910b0042254c60b8c4b18be01241f98c4f225608fc61340218042002401181bd006a442c0168b63019607b41b182df00b200dc7808295015a28fc1b24037819607b401b805e80b320543428c7a804300240118021037900d60168b630012008c0de802b019607b41b1803500ca016401040658046032c0f6802b005a)) (q (ReplayFast.packedGroup 4 0x401980050606003c006806d003a002a007c0050606000400781b30019003e004800506060004006806d01a220dc69f400b906e002a006c009000a000401d8075059e00a2005c0091fb9000e41b80030d0a08f2002c0010009000e004853f04ee000c1c48692800f0344004800717d60e1c6a140078012000401986891a890006010839500020c0c005830b0f02001c2c2856300921f34125400786060c2c3c0800721de00e462883db041608a2003cb250226208c142822a800300041ca800b001e0cc419781bb002e08941c980070b12458487780d30172494400692050cba195c30d8361132e0fec2008e3d07d5003600485890662034c92890ef07b6049c112832f229e17f40068ff3002100361f586d1099648e2003c393001e002c0dd8017044a0cbc198800d242a00f432e915f0c3617b44cb801307c60054003816503f600aa00ac00922be0c847e487cd12bd001e09d8141000e4894065401387d6052c36883fb230221ea006cf2706c600340098015021a02340168156802b002400a81ee80230c8411e82a912bd003e004800b03760e4c00780390b1245847fa90ef002e453c0088ff3064201b411e80ed12bd0046004801b0a5a138c7198c0f1b7e38d441e8c92801f0d8c00b800f0696051a007c01100321dac01e8563089a) (ReplayFast.packedGroup 1 0x3e000400283030016001c001801d001200345a28e8d00950036071815e80070014145800b000a0c0c0008617004200240018b448017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27644 : (runProg 6 (evenMask 217) (s27644,get4 s27644 0) p27644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h22 h26 h40 h48 h68 h70 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s27644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1165 88),Z5442,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2022,(R (R Z6751 u68 68) u82 82),Z2022,Z2022⟩,⟨Z2968,(R Z7243 u82 82),Z2968,Z2968⟩⟩,⟨⟨Z300,(R Z4594 u106 106),Z300,Z300⟩,⟨Z1413,(R Z5732 u106 106),Z1413,Z1413⟩,⟨Z2240,(R (R Z6902 u70 70) u82 82),Z2240,Z2240⟩,⟨(R u127 Z3154 127),Z7592,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4861 u106 106),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R Z1631 u24 24),Z5860,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2367,(R Z7001 u70 70),Z2367,Z2367⟩,⟨(R u127 Z3294 127),Z7790,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z5016 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,(R Z6340 u116 116),Z1834,Z1834⟩,⟨(R Z2669 u20 20),(R (R Z7125 u10 10) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1261,Z5498,Z1261,Z1261⟩,⟨(R u40 Z2046 40),(R Z6809 u68 68),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3019 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z349,(R Z4741 u76 76),Z349,Z349⟩,⟨Z1491,Z5766,Z1491,Z1491⟩,⟨(R u48 Z2259 48),(R Z6922 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3203,(R Z7649 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),Z4882,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6032 u10 10) u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R u40 Z2471 40) 48),(R (R Z7031 u70 70) u116 116),(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3357,(R Z7847 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1899,Z6572,Z1899,Z1899⟩,⟨(R u113 Z2745 113),(R Z7163 u10 10),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4158,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1299 26),Z5629,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2131 u106 106),(R (R Z6845 u68 68) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3073,Z7321,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),Z4767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u22 Z1511 22) 26),Z5794,(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨Z2313,(R Z6945 u70 70),Z2313,Z2313⟩,⟨(R u63 Z3236 63),(R Z7695 u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z713,(R Z4918 u76 76),Z713,Z713⟩,⟨Z1782,(R Z6100 u70 70),Z1782,Z1782⟩,⟨(R u113 Z2534 113),(R (R Z7049 u10 10) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨(R u22 Z1025 22),Z5128,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u40 Z1928 40),(R Z6680 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z2826 63),(R (R Z7185 u82 82) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4432,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1387,Z5705,Z1387,Z1387⟩,⟨Z2189,(R (R (R Z6884 u10 10) u70 70) u82 82),Z2189,Z2189⟩,⟨Z3116,(R Z7451 u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z519 15),Z4833,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1550 u86 86),(R Z5820 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u48 Z2349 48),(R (R Z6980 u70 70) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3260 127),Z7747,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4993 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z6176 u82 82),Z1817,Z1817⟩,⟨(R u49 Z2551 49),(R Z7097 u10 10),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3566⟩,⟨⟨(R u22 Z1094 22),Z5156,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1944,(R (R Z6726 u68 68) u70 70),Z1944,Z1944⟩,⟨Z2912,(R Z7222 u82 82),Z2912,Z2912⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,(R Z5466 u106 106),Z1181,Z1181⟩,⟨(R Z2028 u104 104),(R (R Z6755 u68 68) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2983 26),(R Z7247 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z317 15),Z4638,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u84 Z1429 84),(R Z5737 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2244,(R (R Z6907 u70 70) u82 82),Z2244,Z2244⟩,⟨(R u127 Z3165 127),(R Z7621 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4867,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1647 88),Z5930,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2394,(R Z7011 u70 70),Z2394,Z2394⟩,⟨(R Z3316 u112 112),(R Z7810 u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5021 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1838,(R Z6440 u116 116),Z1838,Z1838⟩,⟨(R Z2673 u20 20),(R Z7132 u10 10),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1280,Z5599,Z1280,Z1280⟩,⟨(R u40 Z2053 40),(R Z6817 u68 68),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u63 Z3037 63),(R Z7282 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4745 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1496,(R Z5771 u106 106),Z1496,Z1496⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6929 u70 70) u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3215,Z7673,Z3215,Z3215⟩⟩,⟨⟨Z686,(R Z4887 u106 106),Z686,Z686⟩,⟨Z1735,(R Z6042 u70 70),Z1735,Z1735⟩,⟨(R u49 Z2515 49),(R (R Z7035 u70 70) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨(R Z939 u20 20),(R (R Z5041 u76 76) u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1906,Z6600,Z1906,Z1906⟩,⟨Z2767,(R (R Z7168 u10 10) u118 118),Z2767,Z2767⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4322,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 (R Z1309 u10 10) 26),Z5644,(R u26 (R Z1309 u10 10) 26),(R u26 (R Z1309 u10 10) 26)⟩,⟨Z2137,(R (R Z6853 u68 68) u116 116),Z2137,Z2137⟩,⟨Z3087,(R Z7360 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),Z4804,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1515 22),(R Z5799 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2319 u47 47),(R Z6965 u70 70),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7723,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4963 u76 76),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1789,(R Z6132 u10 10),Z1789,Z1789⟩,⟨(R u113 Z2538 113),(R Z7053 u10 10),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨(R Z1070 u86 86),Z5139,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1932,(R (R Z6704 u116 116) u118 118),Z1932,Z1932⟩,⟨(R u127 Z2841 127),(R Z7190 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4522,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1392,Z5712,Z1392,Z1392⟩,⟨(R Z2212 u47 47),(R (R Z6889 u10 10) u70 70),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3121 u116 116),(R Z7481 u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4842 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5835,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2353,(R Z6984 u70 70),Z2353,Z2353⟩,⟨(R u63 Z3265 63),Z7758,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5003 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,(R Z6204 u82 82),Z1821,Z1821⟩,⟨(R u49 Z2595 49),(R (R Z7104 u10 10) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3578⟩,⟨⟨(R (R u22 Z1098 22) u24 24),Z5160,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z6730 u68 68) u70 70),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z7226 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3980,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1216 88),Z5478,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2034 40),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3002,(R (R Z7254 u82 82) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z331 79),(R Z4654 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1470,(R Z5754 u106 106),Z1470,Z1470⟩,⟨(R u48 Z2249 48),(R (R Z6912 u70 70) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3194,(R (R Z7630 u116 116) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4873,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,(R Z5972 u68 68),Z1655,Z1655⟩,⟨(R Z2398 u112 112),(R Z7015 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3320,Z7833,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),(R Z5026 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6528 u118 118),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2712 49),(R Z7147 u10 10),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4086 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1286 u90 90),Z5606,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2102,(R (R Z6827 u68 68) u118 118),Z2102,Z2102⟩,⟨(R u127 Z3051 127),(R Z7286 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,(R Z4750 u76 76),Z406,Z406⟩,⟨(R u26 Z1501 26),Z5780,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6934 u70 70),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3224 u118 118),(R Z7682 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z695,Z4896,Z695,Z695⟩,⟨Z1751,(R Z6060 u70 70),Z1751,Z1751⟩,⟨(R u113 Z2525 113),(R (R Z7040 u10 10) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨(R u84 Z949 84),(R Z5048 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1918,(R Z6620 u116 116),Z1918,Z1918⟩,⟨(R u22 Z2773 22),(R Z7173 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4332,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,Z5660,Z1341,Z1341⟩,⟨Z2142,(R (R Z6871 u68 68) u116 116),Z2142,Z2142⟩,⟨Z3096,Z7412,Z3096,Z3096⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4810,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1519 26),Z5805,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2338,(R (R Z6969 u70 70) u118 118),Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z7728 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4982 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,(R Z6152 u10 10),Z1799,Z1799⟩,⟨(R u49 Z2543 49),(R Z7070 u10 10),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3528⟩,⟨⟨Z1075,Z5145,Z1075,Z1075⟩,⟨(R u40 Z1936 40),(R (R (R Z6714 u68 68) u70 70) u82 82),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2850 127),(R Z7196 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4564 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1397 26),Z5717,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2219,(R (R Z6893 u10 10) u70 70),Z2219,Z2219⟩,⟨(R u63 Z3125 63),(R Z7488 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4850,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5841 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2358,(R Z6991 u70 70),Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z7762,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5007 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1826,(R (R Z6226 u82 82) u118 118),Z1826,Z1826⟩,⟨(R u49 Z2610 49),(R Z7108 u10 10),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3593⟩,⟨⟨(R Z1151 u24 24),Z5169,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1977,(R (R Z6737 u10 10) u68 68),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z7234 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1228 88),(R Z5489 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2040 40),(R Z6781 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7262 u82 82) u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4736 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1480,Z5760,Z1480,Z1480⟩,⟨(R u48 Z2254 48),(R (R Z6916 u70 70) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3199,Z7642,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z648 79),Z4877,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6008 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7027 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R Z7842 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5030 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1886,Z6552,Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R Z7159 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4112 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1292 26),Z5617,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2121,(R (R Z6837 u68 68) u118 118),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1507 26),Z5788,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2302,(R Z6941 u70 70),Z2302,Z2302⟩,⟨(R Z3228 u118 118),(R Z7687 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z704,(R Z4908 u76 76),Z704,Z704⟩,⟨(R Z1760 u106 106),(R Z6088 u70 70),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2529 113),(R (R Z7044 u10 10) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3454⟩,⟨⟨Z969,Z5099,Z969,Z969⟩,⟨Z1923,Z6660,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z7180 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩⟩,⟨⟨⟨Z159,Z4350,Z159,Z159⟩,⟨Z1370,(R Z5673 u106 106),Z1370,Z1370⟩,⟨Z2150,(R Z6877 u68 68),Z2150,Z2150⟩,⟨Z3107,(R Z7432 u118 118),Z3107,Z3107⟩⟩,⟨⟨Z512,Z4828,Z512,Z512⟩,⟨Z1536,Z5815,Z1536,Z1536⟩,⟨Z2344,(R Z6974 u70 70),Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R Z7738 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4988 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1812,(R Z6168 u10 10),Z1812,Z1812⟩,⟨(R u49 Z2547 49),(R (R Z7080 u10 10) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3542⟩,⟨⟨(R u22 Z1084 22),Z5149,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u40 Z1940 40),(R (R Z6719 u68 68) u70 70),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u40 Z2865 40),(R (R Z7200 u82 82) u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3800⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4584,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1404,(R Z5725 u106 106),Z1404,Z1404⟩,⟨Z2230,(R (R (R Z6898 u10 10) u70 70) u116 116),Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z7577,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z585,Z4857,Z585,Z585⟩,⟨(R Z1627 u24 24),(R Z5846 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2362 48),(R Z6997 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3273 63),(R Z7768 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5012 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1830 40),Z6272,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2635 113),(R Z7117 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨(R u88 Z1158 88),(R Z5176 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2003 u47 47),(R (R (R Z6746 u10 10) u68 68) u118 118),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2956 113),(R Z7238 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1167,Z5451,Z1167,Z1167⟩,⟨(R Z2024 u104 104),(R (R Z6752 u68 68) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2977,(R Z7244 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),Z4617,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1419 u20 20),(R Z5733 u106 106),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2241,(R (R Z6904 u70 70) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z7600,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,Z4863,Z590,Z590⟩,⟨(R u88 Z1643 88),Z5866,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2382,(R Z7005 u70 70),Z2382,Z2382⟩,⟨(R u127 Z3295 127),(R (R Z7794 u116 116) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z5018 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1835 40),(R Z6342 u118 118),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2670 u20 20),(R (R Z7126 u10 10) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1273,Z5506,Z1273,Z1273⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6813 u68 68),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u63 Z3023 63),(R Z7278 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R Z4742 u76 76),Z353,Z353⟩,⟨Z1493,Z5767,Z1493,Z1493⟩,⟨(R u48 Z2260 48),(R Z6923 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3209,(R Z7650 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),(R Z4883 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R (R Z6034 u70 70) u82 82),Z1712,Z1712⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z7032 u70 70) u118 118),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3359,(R Z7848 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R (R Z5036 u76 76) u106 106),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1900,Z6580,Z1900,Z1900⟩,⟨(R Z2750 u118 118),(R (R Z7164 u10 10) u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4162 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1301 26),Z5630,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2133 u106 106),(R (R Z6846 u68 68) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3082,(R Z7330 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),Z4801,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1512 26),Z5795,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2316 u47 47),(R Z6959 u70 70),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3237 63),(R Z7703 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z716,(R Z4919 u76 76),Z716,Z716⟩,⟨Z1783,(R (R Z6104 u10 10) u82 82),Z1783,Z1783⟩,⟨(R u113 Z2535 113),(R (R (R Z7050 u10 10) u82 82) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3463⟩,⟨⟨Z1063,(R Z5131 u106 106),Z1063,Z1063⟩,⟨Z1929,Z6688,Z1929,Z1929⟩,⟨(R u127 Z2834 127),(R (R Z7186 u82 82) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨Z194,Z4460,Z194,Z194⟩,⟨Z1388,Z5708,Z1388,Z1388⟩,⟨Z2203,(R (R Z6885 u10 10) u70 70),Z2203,Z2203⟩,⟨(R Z3118 u116 116),(R Z7459 u118 118),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4835,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5821 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u48 Z2350 48),(R Z6981 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3261 127),Z7754,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4999 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,(R Z6192 u82 82),Z1818,Z1818⟩,⟨(R u113 Z2575 113),(R Z7098 u10 10),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3572⟩,⟨⟨(R u22 Z1095 22),Z5157,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1955,(R (R Z6727 u68 68) u70 70),Z1955,Z1955⟩,⟨(R u49 Z2920 49),(R Z7223 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5470,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2029,(R (R Z6758 u68 68) u82 82),Z2029,Z2029⟩,⟨(R u26 Z2984 26),(R Z7249 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4640,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u84 Z1438 84),Z5744,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2246,(R (R Z6908 u70 70) u82 82),Z2246,Z2246⟩,⟨(R u127 Z3166 127),Z7623,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4868,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1649 88),(R Z5942 u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7012 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3317,Z7811,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5022 u76 76) u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1846,(R Z6444 u118 118),Z1846,Z1846⟩,⟨Z2700,(R Z7133 u10 10),Z2700,Z2700⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,⟨(R Z1282 u90 90),Z5600,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2083,(R Z6819 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z7283 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,(R Z4746 u76 76),Z364,Z364⟩,⟨Z1497,(R Z5772 u106 106),Z1497,Z1497⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6930 u70 70) u118 118),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3216,Z7677,Z3216,Z3216⟩⟩,⟨⟨(R Z692 u10 10),(R Z4888 u106 106),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1736,(R Z6044 u70 70),Z1736,Z1736⟩,⟨(R u49 Z2518 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨(R Z940 u20 20),(R Z5044 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,Z6608,Z1911,Z1911⟩,⟨(R u22 Z2768 22),(R (R (R Z7170 u10 10) u116 116) u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),Z5650,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2138,(R (R Z6854 u68 68) u118 118),Z2138,Z2138⟩,⟨Z3091,(R Z7390 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z455,Z4805,Z455,Z455⟩,⟨Z1516,(R Z5800 u106 106),Z1516,Z1516⟩,⟨Z2326,(R Z6966 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7724 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4964 u76 76),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1796,(R Z6136 u10 10),Z1796,Z1796⟩,⟨(R u113 Z2540 113),(R Z7057 u10 10),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R Z1071 u86 86),Z5140,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1933,(R Z6708 u116 116),Z1933,Z1933⟩,⟨(R u127 Z2846 127),(R Z7191 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4524,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1393,Z5714,Z1393,Z1393⟩,⟨(R Z2214 u47 47),(R (R Z6890 u10 10) u70 70),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3122 u116 116),(R Z7484 u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4846,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5836,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2354,(R Z6987 u70 70),Z2354,Z2354⟩,⟨(R u63 Z3266 63),Z7759,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5004 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R Z6212 u82 82),Z1822,Z1822⟩,⟨(R u49 Z2597 49),(R (R Z7105 u10 10) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3587⟩,⟨⟨(R (R u22 Z1100 22) u24 24),Z5162,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z6731 u10 10) u68 68) u82 82),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z7227 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5481 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z3012 u106 106),(R (R Z7255 u82 82) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4662 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1471,Z5756,Z1471,Z1471⟩,⟨Z2251,(R (R Z6913 u70 70) u82 82),Z2251,Z2251⟩,⟨Z3195,(R Z7632 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),Z4874,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5980 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7022 u70 70),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3324,(R Z7835 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5027 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6536,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2713 49),(R (R Z7150 u10 10) u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4096 u76 76) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1287,Z5608,Z1287,Z1287⟩,⟨Z2104,(R Z6828 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4753,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u22 Z1502 22),Z5782,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6935 u70 70),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z3225 u118 118),(R Z7683 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z696 u10 10),Z4897,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1754,(R Z6072 u70 70),Z1754,Z1754⟩,⟨(R u113 Z2526 113),(R (R Z7041 u10 10) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3439⟩,⟨⟨(R u84 Z950 84),(R Z5054 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1919,(R Z6624 u118 118),Z1919,Z1919⟩,⟨Z2774,(R Z7177 u82 82),Z2774,Z2774⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4338,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1343,Z5662,Z1343,Z1343⟩,⟨Z2144,(R Z6874 u68 68),Z2144,Z2144⟩,⟨Z3097,Z7419,Z3097,Z3097⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4811,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u22 Z1520 22),Z5808,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2341,(R Z6970 u70 70),Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R (R Z7730 u116 116) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4983 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1800,(R Z6156 u10 10),Z1800,Z1800⟩,⟨(R u49 Z2544 49),(R Z7071 u10 10),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨(R u22 Z1081 22),Z5146,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u40 Z1937 40),(R (R Z6715 u68 68) u70 70),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2852 127),(R Z7197 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4568,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1398 26),(R Z5718 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2223,(R (R Z6895 u10 10) u70 70),Z2223,Z2223⟩,⟨(R u63 Z3127 63),Z7567,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z573,Z4851,Z573,Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2359 48),(R Z6993 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7764 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5009 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1827,(R (R Z6228 u82 82) u118 118),Z1827,Z1827⟩,⟨(R u113 Z2632 113),(R Z7112 u10 10),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3594⟩,⟨⟨(R Z1153 u24 24),(R Z5172 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1978 40),(R (R Z6742 u10 10) u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2952 113),(R (R Z7235 u82 82) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5491 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R (R Z6791 u68 68) u118 118),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7263 u82 82) u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4738 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1481,(R Z5761 u106 106),Z1481,Z1481⟩,⟨(R u48 Z2255 48),(R Z6917 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3200,Z7644,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),Z4878,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6012 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z7028 u70 70) u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3351,(R Z7844 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5031 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,(R Z6560 u116 116),Z1893,Z1893⟩,⟨(R u113 Z2739 113),(R (R Z7160 u10 10) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R Z4116 u76 76),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨(R u26 Z1293 26),Z5622,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2122,(R Z6838 u68 68),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4761 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u22 Z1508 22),(R Z5789 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2303,(R Z6942 u70 70),Z2303,Z2303⟩,⟨(R Z3229 u118 118),Z7689,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z707,(R Z4910 u76 76),Z707,Z707⟩,⟨(R Z1762 u106 106),(R (R Z6092 u70 70) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2530 113),(R (R Z7045 u10 10) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z5116,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1924,(R Z6664 u116 116),Z1924,Z1924⟩,⟨(R u63 Z2820 63),(R Z7182 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4358,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1371,Z5685,Z1371,Z1371⟩,⟨Z2153,(R (R (R Z6881 u68 68) u116 116) u118 118),Z2153,Z2153⟩,⟨Z3109,Z7439,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z513 15),Z4829,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1542,Z5816,Z1542,Z1542⟩,⟨Z2345,(R Z6977 u70 70),Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z7743,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4989 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1813,(R Z6170 u82 82),Z1813,Z1813⟩,⟨(R u49 Z2548 49),(R Z7081 u10 10),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3553⟩,⟨⟨(R u22 Z1085 22),(R Z5150 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1941,(R (R Z6720 u68 68) u70 70),Z1941,Z1941⟩,⟨(R u40 Z2871 40),(R Z7201 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3810⟩⟩,⟨⟨⟨(R u22 Z263 22),Z4588,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u26 Z1406 26),Z5729,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2236,(R (R (R Z6899 u10 10) u70 70) u118 118),Z2236,Z2236⟩,⟨(R u127 Z3151 127),Z7583,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z586 u10 10),Z4858,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1628 u24 24),(R Z5850 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 Z2363 48),(R (R Z6998 u70 70) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7774 u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5013 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1831 40),Z6276,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2636 113),(R Z7118 u10 10),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3616⟩,⟨⟨(R u88 Z1159 88),(R Z5177 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2015,(R (R Z6747 u10 10) u68 68),Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z7239 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1168,(R Z5457 u106 106),Z1168,Z1168⟩,⟨(R Z2025 u104 104),(R (R Z6753 u68 68) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2978 26),(R (R Z7245 u82 82) u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4621 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1425 84),(R Z5735 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2242,(R (R Z6905 u70 70) u82 82),Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R Z7602 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z591 u10 10),Z4865,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1645,(R Z5882 u10 10),Z1645,Z1645⟩,⟨Z2383,(R (R Z7007 u70 70) u118 118),Z2383,Z2383⟩,⟨(R u127 Z3297 127),(R Z7795 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5019 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1836 40),(R Z6344 u118 118),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2671 u20 20),(R Z7127 u10 10),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1274,Z5507,Z1274,Z1274⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z6815 u68 68) u116 116),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u63 Z3024 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,(R Z4743 u76 76),Z354,Z354⟩,⟨Z1494,(R Z5768 u106 106),Z1494,Z1494⟩,⟨(R u48 Z2261 48),(R Z6924 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3210,Z7651,Z3210,Z3210⟩⟩,⟨⟨Z671,(R Z4884 u106 106),Z671,Z671⟩,⟨Z1733,(R (R Z6036 u70 70) u82 82),Z1733,Z1733⟩,⟨(R u49 Z2509 49),(R Z7033 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R (R Z7852 u116 116) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z917,(R (R Z5039 u76 76) u106 106),Z917,Z917⟩,⟨Z1901,Z6584,Z1901,Z1901⟩,⟨(R u22 Z2757 22),(R (R Z7165 u10 10) u118 118),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4170,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u26 Z1303 26),Z5631,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2134 u106 106),(R Z6850 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,(R Z7351 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z449 65),Z4802,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1513 26),(R Z5796 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2317 u47 47),(R Z6960 u70 70),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3238 63),(R Z7710 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4920 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1785,(R Z6108 u10 10),Z1785,Z1785⟩,⟨(R u113 Z2536 113),(R (R (R Z7051 u10 10) u82 82) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3464⟩,⟨⟨Z1064,Z5135,Z1064,Z1064⟩,⟨Z1930,(R Z6692 u116 116),Z1930,Z1930⟩,⟨(R u127 Z2837 127),(R Z7187 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4476,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1389,Z5709,Z1389,Z1389⟩,⟨Z2204,(R (R Z6886 u10 10) u70 70),Z2204,Z2204⟩,⟨(R Z3119 u116 116),(R Z7466 u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4836,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5825,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u48 Z2351 48),(R Z6982 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3263 127),Z7755,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5001 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1819 40),(R Z6196 u82 82),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7101 u10 10),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3574⟩,⟨⟨(R u22 Z1096 22),(R Z5158 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z6728 u68 68) u70 70) u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3974 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5473,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z6759 u68 68) u82 82),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2986,(R Z7251 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z320 15),(R Z4652 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5750,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u48 Z2247 48),(R (R Z6909 u70 70) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3177,(R Z7624 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z631 15),(R Z4869 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u88 Z1650 88),(R (R Z5960 u10 10) u68 68),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7013 u70 70) u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3318,(R (R Z7815 u116 116) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z786 79),(R Z5023 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6484 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2706 49),(R (R Z7143 u10 10) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4062 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1283 u90 90),(R Z5601 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2084,(R Z6825 u68 68),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R (R Z7284 u82 82) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4748 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1499,(R Z5773 u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6931 u70 70),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3219,(R Z7680 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R Z693 u10 10),Z4892,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1737,(R Z6052 u70 70),Z1737,Z1737⟩,⟨(R u49 Z2520 49),(R (R Z7037 u10 10) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3433⟩,⟨⟨(R Z941 u20 20),(R Z5045 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1912,Z6612,Z1912,Z1912⟩,⟨(R u22 Z2769 22),(R (R Z7171 u10 10) u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4329,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 (R Z1313 u10 10) 26),Z5653,(R u26 (R Z1313 u10 10) 26),(R u26 (R Z1313 u10 10) 26)⟩,⟨Z2139,(R Z6855 u68 68),Z2139,Z2139⟩,⟨Z3094,(R (R Z7395 u116 116) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4806 u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 (R u22 Z1517 22) 26),(R Z5801 u106 106),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨Z2327,(R Z6967 u70 70),Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R Z7725 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4980 u76 76),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1797,(R Z6140 u10 10),Z1797,Z1797⟩,⟨Z2541,(R (R Z7066 u10 10) u118 118),Z2541,Z2541⟩,Z3500⟩,⟨⟨(R Z1072 u86 86),(R Z5141 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1934,(R Z6712 u118 118),Z1934,Z1934⟩,⟨(R u127 Z2847 127),(R Z7192 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4544,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z5715,Z1394,Z1394⟩,⟨Z2217,(R (R Z6891 u10 10) u70 70),Z2217,Z2217⟩,⟨(R Z3123 u116 116),Z7485,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z4847,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2355,(R (R Z6989 u70 70) u116 116),Z2355,Z2355⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7760 u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5005 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1824 40),(R Z6220 u82 82),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2598 49),(R Z7106 u10 10),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩,⟨⟨Z1129,Z5163,Z1129,Z1129⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z6733 u10 10) u68 68),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2943 113),(R Z7228 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5486,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z6763 u68 68) u82 82),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z3013 u90 90),(R Z7256 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4668 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1478,Z5758,Z1478,Z1478⟩,⟨Z2252,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2252,Z2252⟩,⟨Z3196,Z7638,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),Z4875,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5988 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7024 u70 70) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,Z7836,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5028 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6540,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2717 49),(R Z7151 u10 10),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4098 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1289 26),Z5609,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2107,(R Z6834 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4758,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 (R u22 Z1505 22) 26),Z5786,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨Z2295,(R Z6936 u70 70),Z2295,Z2295⟩,⟨Z3226,Z7684,Z3226,Z3226⟩⟩,⟨⟨(R Z697 u10 10),Z4901,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1757,(R Z6080 u70 70),Z1757,Z1757⟩,⟨(R u113 Z2527 113),(R (R Z7042 u10 10) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨(R u84 Z951 84),(R Z5055 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1920,Z6628,Z1920,Z1920⟩,⟨Z2806,(R Z7178 u82 82),Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4342 u106 106),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1364,Z5664,Z1364,Z1364⟩,⟨Z2147,(R (R Z6875 u68 68) u116 116),Z2147,Z2147⟩,⟨Z3100,(R Z7421 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4812,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1529,Z5810,Z1529,Z1529⟩,⟨Z2342,(R Z6971 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z7732 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4984 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R (R Z6160 u10 10) u116 116),Z1808,Z1808⟩,⟨(R u49 Z2545 49),(R Z7078 u10 10),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3538⟩,⟨⟨(R u22 Z1082 22),Z5147,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u40 Z1938 40),(R (R Z6716 u68 68) u70 70),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2855,(R Z7198 u82 82),Z2855,Z2855⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4572,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,Z5722,Z1400,Z1400⟩,⟨Z2224,(R (R Z6896 u10 10) u70 70),Z2224,Z2224⟩,⟨(R u63 Z3128 63),Z7574,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z574,(R Z4852 u106 106),Z574,Z574⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2360 48),(R Z6995 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3271 63),Z7765,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5010 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1828,Z6256,Z1828,Z1828⟩,⟨(R u113 Z2633 113),(R Z7113 u10 10),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R Z1154 u24 24),(R Z5173 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1983 40),(R (R Z6743 u10 10) u68 68),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2953 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R Z5492 u106 106),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6792 u68 68),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7267 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4739 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1482,Z5763,Z1482,Z1482⟩,⟨Z2257,(R Z6919 u70 70),Z2257,Z2257⟩,⟨Z3201,Z7646,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),Z4880,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6020 u68 68) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R (R Z7029 u70 70) u118 118),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3352,Z7845,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5033 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,(R Z6564 u118 118),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R Z7161 u10 10) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1295 26),Z5623,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2125,(R Z6839 u68 68),Z2125,Z2125⟩,⟨Z3068,(R (R Z7292 u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4763,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1509 22),Z5791,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2304,(R (R Z6943 u70 70) u116 116),Z2304,Z2304⟩,⟨(R u63 Z3232 63),Z7692,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z709,(R Z4912 u76 76),Z709,Z709⟩,⟨(R Z1763 u106 106),(R (R Z6094 u70 70) u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2531 113),(R (R Z7047 u10 10) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z5118,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R u40 Z1925 40),(R Z6668 u118 118),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2821 63),(R Z7183 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3759⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4362,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1381,(R Z5690 u106 106),Z1381,Z1381⟩,⟨(R Z2159 u10 10),(R (R Z6882 u68 68) u116 116),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3110,Z7440,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z517 15),Z4830,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5817 u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2347,(R Z6978 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3258 127),Z7744,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4990 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,(R Z6172 u82 82),Z1814,Z1814⟩,⟨(R u49 Z2549 49),(R Z7095 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3563⟩,⟨⟨(R u22 Z1086 22),Z5152,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1942,(R (R Z6721 u68 68) u70 70),Z1942,Z1942⟩,⟨(R Z2881 u24 24),(R Z7215 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3811⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4590,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u26 Z1407 26),Z5730,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2237,(R (R Z6900 u10 10) u70 70),Z2237,Z2237⟩,⟨(R u127 Z3152 127),(R Z7586 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z587 u10 10),Z4859,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1629,(R Z5851 u106 106),Z1629,Z1629⟩,⟨(R u48 Z2364 48),(R (R Z6999 u70 70) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3291 127),(R Z7784 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5014 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,(R Z6284 u116 116),Z1832,Z1832⟩,⟨(R Z2645 u116 116),(R Z7123 u10 10),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3618⟩,⟨⟨(R u88 Z1161 88),Z5180,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2016,(R (R Z6748 u68 68) u82 82),Z2016,Z2016⟩,⟨Z2961,(R Z7240 u82 82),Z2961,Z2961⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1171,Z5464,Z1171,Z1171⟩,⟨(R Z2027 u104 104),(R (R Z6754 u68 68) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2981 26),(R (R Z7246 u82 82) u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z315 15),Z4637,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1427,(R Z5736 u106 106),Z1427,Z1427⟩,⟨(R u48 Z2243 48),(R (R Z6906 u70 70) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3164 127),(R Z7610 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4866,Z618,Z618⟩,⟨(R u88 Z1646 88),Z5922,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2384,(R Z7008 u70 70),Z2384,Z2384⟩,⟨(R u127 Z3299 127),Z7808,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z5020 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1837 40),Z6428,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2672 u20 20),(R Z7131 u10 10),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1277,Z5598,Z1277,Z1277⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z6816 u68 68) u118 118),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u63 Z3025 63),(R (R Z7281 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4744 u76 76) u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1495,(R Z5769 u106 106),Z1495,Z1495⟩,⟨Z2276,(R Z6927 u70 70),Z2276,Z2276⟩,⟨Z3213,(R Z7665 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z680,(R Z4886 u106 106),Z680,Z680⟩,⟨Z1734,(R Z6038 u70 70),Z1734,Z1734⟩,⟨(R u49 Z2514 49),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378⟩,⟨⟨(R Z938 u20 20),(R (R Z5040 u76 76) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,(R Z6592 u116 116),Z1905,Z1905⟩,⟨(R u22 Z2762 22),(R Z7166 u10 10),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4318,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 Z1306 26),(R Z5635 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2135,(R Z6851 u68 68),Z2135,Z2135⟩,⟨Z3086,Z7352,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4803,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1514 22),(R Z5797 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2318 u47 47),(R Z6963 u70 70),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3241 63),Z7719,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4959 u76 76) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1788,(R Z6120 u10 10),Z1788,Z1788⟩,⟨(R u113 Z2537 113),(R (R Z7052 u10 10) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨Z1069,Z5138,Z1069,Z1069⟩,⟨Z1931,(R Z6696 u118 118),Z1931,Z1931⟩,⟨(R u127 Z2840 127),(R Z7189 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4482,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1390,(R Z5710 u106 106),Z1390,Z1390⟩,⟨(R Z2211 u47 47),(R (R Z6888 u10 10) u70 70),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3120,Z7479,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z550 79),Z4839,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5829,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2352 48),(R Z6983 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z7757 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),(R Z5002 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,(R Z6200 u82 82),Z1820,Z1820⟩,⟨Z2594,(R Z7102 u10 10),Z2594,Z2594⟩,Z3575⟩,⟨⟨(R (R u22 Z1097 22) u24 24),Z5159,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R (R Z6729 u68 68) u70 70) u118 118),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2929 49),(R (R Z7225 u82 82) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5474 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2033 40),(R (R Z6760 u68 68) u82 82),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2992,(R Z7252 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),(R Z4653 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,Z5753,Z1447,Z1447⟩,⟨(R u48 Z2248 48),(R (R Z6911 u70 70) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3183,Z7626,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z633 15),Z4870,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u88 Z1652 88),(R (R Z5964 u68 68) u82 82),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7014 u70 70) u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3319,(R Z7817 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z787 79),(R Z5024 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6524 u116 116),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2707 49),(R Z7144 u10 10),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1285 u90 90),Z5605,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2095,(R (R Z6826 u68 68) u116 116),Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R (R Z7285 u82 82) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4749 u76 76),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1500,Z5777,Z1500,Z1500⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6933 u70 70),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3222,Z7681,Z3222,Z3222⟩⟩,⟨⟨(R Z694 u10 10),Z4895,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1750,(R Z6056 u70 70),Z1750,Z1750⟩,⟨(R u49 Z2524 49),(R (R Z7038 u10 10) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨(R u84 Z948 84),(R Z5046 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1917,Z6616,Z1917,Z1917⟩,⟨(R u22 Z2771 22),(R (R Z7172 u10 10) u118 118),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4331,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R Z5656 u106 106),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨Z2141,(R (R Z6861 u68 68) u118 118),Z2141,Z2141⟩,⟨Z3095,(R Z7397 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4808,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 (R u22 Z1518 22) 26),Z5804,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨Z2329,(R (R Z6968 u70 70) u116 116),Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7726,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4981 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1798,(R Z6148 u10 10),Z1798,Z1798⟩,⟨(R u49 Z2542 49),(R Z7069 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3505⟩,⟨⟨(R Z1074 u86 86),Z5142,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1935 40),(R (R (R Z6713 u10 10) u68 68) u70 70),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2849 127),(R Z7193 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4560,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1395 26),Z5716,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2218,(R (R Z6892 u10 10) u70 70),Z2218,Z2218⟩,⟨Z3124,(R (R Z7486 u116 116) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),Z4849,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2357,(R (R Z6990 u70 70) u118 118),Z2357,Z2357⟩,⟨(R u63 Z3268 63),(R Z7761 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5006 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1825 40),(R (R Z6224 u82 82) u116 116),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2606 49),(R Z7107 u10 10),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3591⟩,⟨⟨(R Z1150 u24 24),Z5164,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6735 u10 10) u68 68),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z7233 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5488 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z6777 u68 68) u118 118),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7260 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4733 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1479,Z5759,Z1479,Z1479⟩,⟨(R u48 Z2253 48),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3198,(R Z7641 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R Z4876 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7026 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,Z7839,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5029 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z6548,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z7158 u10 10),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4100 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1290 26),Z5614,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2108,(R (R Z6836 u68 68) u116 116),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z7289 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4759,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1506 26),Z5787,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2300,(R Z6937 u70 70),Z2300,Z2300⟩,⟨(R Z3227 u118 118),(R (R Z7685 u116 116) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z703,Z4902,Z703,Z703⟩,⟨(R Z1759 u106 106),(R Z6084 u70 70),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2528 113),(R (R Z7043 u10 10) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R u84 Z952 84),(R Z5095 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1922,Z6656,Z1922,Z1922⟩,⟨(R u63 Z2814 63),(R Z7179 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨Z152,Z4346,Z152,Z152⟩,⟨Z1369,Z5669,Z1369,Z1369⟩,⟨Z2148,(R (R Z6876 u68 68) u118 118),Z2148,Z2148⟩,⟨Z3101,Z7423,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4827,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1530,Z5814,Z1530,Z1530⟩,⟨Z2343,(R Z6972 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3254 127),Z7736,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4985 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R (R Z6164 u10 10) u118 118),Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R (R Z7079 u10 10) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3540⟩,⟨⟨(R u22 Z1083 22),Z5148,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u40 Z1939 40),(R (R Z6718 u68 68) u70 70),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2859,(R (R Z7199 u82 82) u116 116),Z2859,Z2859⟩,Z3799⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4580,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1401,Z5723,Z1401,Z1401⟩,⟨Z2229,(R (R Z6897 u10 10) u70 70),Z2229,Z2229⟩,⟨(R u63 Z3138 63),(R Z7576 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z583,Z4856,Z583,Z583⟩,⟨Z1606,(R Z5845 u106 106),Z1606,Z1606⟩,⟨(R u48 Z2361 48),(R Z6996 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7766 u116 116) u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5011 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1829 40),Z6264,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2634 113),(R (R Z7116 u10 10) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3614⟩,⟨⟨(R u88 Z1156 88),(R Z5175 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1989,(R (R (R Z6745 u10 10) u68 68) u116 116),Z1989,Z1989⟩,⟨(R u113 Z2955 113),(R Z7237 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4024 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1236 26),(R Z5493 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6806 u68 68),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3018,(R (R Z7269 u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R Z4740 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1490,Z5765,Z1490,Z1490⟩,⟨Z2258,(R Z6921 u70 70),Z2258,Z2258⟩,⟨Z3202,Z7647,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z658 79),Z4881,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6028 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z7030 u70 70),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3353,(R (R Z7846 u116 116) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5034 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1896,Z6568,Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z7162 u10 10),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4152,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1297 26),(R Z5625 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2130 u106 106),(R Z6843 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R Z7305 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4765,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z5793,Z1510,Z1510⟩,⟨Z2312,(R (R Z6944 u70 70) u118 118),Z2312,Z2312⟩,⟨(R u63 Z3233 63),(R Z7694 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,(R Z4915 u76 76),Z710,Z710⟩,⟨Z1765,(R (R Z6096 u70 70) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R (R Z7048 u10 10) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460⟩,⟨⟨Z1023,Z5127,Z1023,Z1023⟩,⟨(R u40 Z1927 40),Z6672,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z2824 63),(R Z7184 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3760⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4366,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1382,(R Z5692 u106 106),Z1382,Z1382⟩,⟨(R Z2162 u10 10),(R (R Z6883 u68 68) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3113,(R Z7442 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z518 15),(R Z4831 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5818 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2348,(R (R Z6979 u70 70) u116 116),Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7746 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4991 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R Z6174 u82 82),Z1815,Z1815⟩,⟨(R u49 Z2550 49),(R Z7096 u10 10),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3564⟩,⟨⟨(R u22 Z1093 22),Z5154,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1943,(R (R Z6722 u68 68) u70 70),Z1943,Z1943⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7216 u82 82),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3813⟩⟩,⟨⟨⟨Z269,Z4591,Z269,Z269⟩,⟨(R u26 Z1410 26),Z5731,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2238,(R (R Z6901 u70 70) u82 82),Z2238,Z2238⟩,⟨(R u127 Z3153 127),Z7587,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4860,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1630 u24 24),(R Z5852 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2366,(R Z7000 u70 70),Z2366,Z2366⟩,⟨(R u127 Z3292 127),(R Z7788 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5015 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1833,(R Z6286 u118 118),Z1833,Z1833⟩,⟨Z2668,(R Z7124 u10 10),Z2668,Z2668⟩,Z3619⟩,⟨⟨(R u88 Z1162 88),Z5186,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2019,(R (R Z6749 u68 68) u82 82),Z2019,Z2019⟩,⟨Z2965,(R Z7242 u82 82),Z2965,Z2965⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27644 ok27644)
