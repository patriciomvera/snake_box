import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s30399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8117504234619358806058) (lf 57349)) (node (lf 1400995) (lf 900799097828081680) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 119855089664052) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 882808885621522440) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3309929) (lf 120958627840056) (lf 10403029131)) (node (lf 59926403964941) (lf 123151745400856) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434569) (lf 1008922873085821012) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986896979) (lf 7674674273965792755724) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 774711499381112872) (lf 9002947965552190685254) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 981870488995971100) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 1004410480452206634) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615731) (lf 7674692292762348781588) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 774698303697911824) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126002723126591642) (lf 7896026213243641315372) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778331) (lf 16375513183) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 936849882931986468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3375437) (lf 7674692309255023198258) (lf 1597579)) (node (lf 100616656707719) (lf 1008885488885170192) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302214667) (lf 900822187572265018) (lf 5302214667) (lf 5302214667)) (node (lf 7315742795) (lf 13288128520) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743115) (lf 3449251) (lf 8707755018878469062716) (lf 95117487743115)) (node (lf 129754989961356) (lf 7822176177757792567324) (lf 129754989961356) (lf 129754989961356)) (node (lf 123709085524113) (lf 107758515421192) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528306159669) (lf 7674755338759085572108) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 954848892909928580) (lf 1008913530458210348) (lf 115462680232016) (lf 954848892909928580)) (node (lf 135802102669479) (lf 774711503206318120) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 936852082962071612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 9002920916466635718676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572181645) (lf 7379400270195359711248) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685099180) (lf 954857684640317484) (lf 12685099180) (lf 12685099180)) (node (lf 9445746397716005126304) (lf 81366276538376) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522841) (lf 1062957271447273508) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 945853785262669874) (lf 13221601413)) (node (lf 7046766629) (lf 92366493253656) (lf 7046766629) (lf 7046766629)) (node (lf 6241738821) (lf 8043744296414825070664) (lf 6241738821) (lf 6241738821)) (node (lf 68726792478765) (lf 120953259130888) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956875) (lf 3506559) (lf 990895279094595644) (lf 9731956875)) (node (lf 7583637521) (lf 9150359765465805717532) (lf 7583637521) (lf 7583637521)) (node (lf 133605092925651) (lf 9396019212) (lf 133605092925651) (lf 133605092925651)) (node (lf 134706416615636) (lf 765693303332306964) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 18143619751945) (lf 107214598438966) (lf 15838576744) (lf 18143619751945)) (node (lf 31339638497305) (lf 900812292772921384) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 1062957271447494724) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 828753594659684388) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 6715389541134645952528) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 981879284283686956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 101158828146696) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 852004) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852209157) (lf 3375457) (lf 7748515317645549535288) (lf 40133852209157)) (node (lf 10994736881380184383522) (lf 109955995041816) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249124504285802479684) (lf 117656066375758) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584211023) (lf 765688905285795852) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155233932) (lf 963859940119330832) (lf 8707800059272789360708) (lf 936836693155233932)) (node (lf 1089973376418857106) (lf 837755300114546716) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 107758515421220) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 7231925398996240449556) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 10939760718) (lf 12550643867) (lf 12550643867)) (node (lf 11585104750433446281258) (lf 92367299149864) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8389369941) (lf 13959422032) (lf 8389369941) (lf 8389369941)) (node (lf 8657969249) (lf 1098971775351734308) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 963849490866274320) (lf 6509830173) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 102262903357492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 882798990016725000) (lf 16443613413) (lf 16443613413)) (node (lf 3277107) (lf 936839988938145830) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 11409358890) (lf 155659)) (node (lf 88255274414894044227608610) (lf 963849490866487312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259970569) (lf 136347495825460) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 12616957960) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 3244397) (lf 8707854095871248138296) (lf 11476885643)) (node (lf 7315365933) (lf 117655261069336) (lf 7315365933) (lf 7315365933)) (node (lf 62127843434513) (lf 1008923972597448790) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 7231970430594467725324) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801122323) (lf 819749693805658147) (lf 134153707094086) (lf 46732801122323)) (node (lf 64325524299797) (lf 85770229383196) (lf 64325524299797) (lf 64325524299797)) (node (lf 990909030104334484) (lf 14966669354) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255135803) (lf 8707709960891962720276) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 900799095143333904) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107771) (lf 819749698503360556) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 666609712007053320) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 1098979471933243428) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3359055) (lf 8707709977384637136946) (lf 1089541)) (node (lf 1384489) (lf 79173159616528) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 954865383906115642) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 111057654333448) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293082253) (lf 3219847) (lf 8707773033276978577468) (lf 95118293082253)) (node (lf 16040386703) (lf 9150341751067296202780) (lf 16040386703) (lf 16040386703)) (node (lf 15034097808) (lf 778248) (lf 15034097808) (lf 15034097808)) (node (lf 68727329169461) (lf 114358605185036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116558702747780) (lf 107213927350316) (lf 134154378182736) (lf 116558702747780)) (node (lf 1107986125593821334) (lf 954855485616848936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 67626206978123) (lf 990895278490615868) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 9002947938064399990804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 702640715028725776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 499769) (lf 1116987273641574444) (lf 499769) (lf 499769)) (node (lf 942181) (lf 828743699054886920) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 1062958370958917668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 134152364916786) (lf 1006706695)) (node (lf 3825541129) (lf 819749693805658136) (lf 3825541129) (lf 3825541129)) (node (lf 6241738765) (lf 1008916275210747976) (lf 6241738765) (lf 6241738765)) (node (lf 7584194605) (lf 1099008059235991560) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171591) (lf 774708755769425936) (lf 9003074060844199149628) (lf 1171591)) (node (lf 32439284441139) (lf 85767141883932) (lf 32439284441139) (lf 32439284441139)) (node (lf 133604958691475) (lf 81370236092436) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147447) (lf 882786895388770324) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428896601853558792) (lf 954873077803057187) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 92367298871336) (lf 8120639513) (lf 8120639513)) (node (lf 53332555816989) (lf 14966898758) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 936839987327189028) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 7822194185559232315408) (lf 1319063) (lf 1319063)) (node (lf 125908377182341) (lf 9150593961442522431532) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 111055640756232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 1098999263142838308) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 8707746009480191049784) (lf 40134926082057)) (node (lf 11611234443) (lf 136347495333912) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285802430476) (lf 119855089664078) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584211049) (lf 882782497342259212) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 107212048302096) (lf 129755526299716) (lf 3422724115)) (node (lf 31339638579221) (lf 8265042150715703230492) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 114355585286180) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872496543863466164280) (lf 97866467393556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 1008923970718318659) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 900814488306352172) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890978005) (lf 14966997074) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249009888) (lf 891810587452260388) (lf 17249009888) (lf 17249009888))) (node (node (lf 270353) (lf 1116971880478572560) (lf 270353) (lf 270353)) (node (lf 127008023060679) (lf 109959484866612) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 11408850952) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 9002812842170206535722) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 6936804531906789441586) (lf 1204357)) (node (lf 1368103) (lf 79173159338000) (lf 1368103) (lf 1368103)) (node (lf 114362699792580) (lf 1008906378532208694) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500509225) (lf 891820483057057800) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3482023) (lf 8117450201319434911804) (lf 1155085)) (node (lf 59926403915789) (lf 136347495825432) (lf 59926403915789) (lf 59926403915789)) (node (lf 7584096337) (lf 9150593986731289870426) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 8707709956493916209164) (lf 16577880275) (lf 16577880275))) (node (node (lf 29138736029701) (lf 900814488306475052) (lf 8707800062571324244042) (lf 29138736029701)) (node (lf 1499191) (lf 7379472340983537303592) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 14966734898) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 8117450179329202356244) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 981863889643962384) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094074909) (lf 900814488709169196) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450695200) (lf 846753699786227720) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3277077) (lf 12616957988) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 108863597101106) (lf 4630585349)) (node (lf 57727112241189) (lf 85769423388696) (lf 57727112241189) (lf 57727112241189)) (node (lf 128657491845314) (lf 954873077803106376) (lf 128657491845314) (lf 128657491845314)) (node (lf 16040943819) (lf 990906273405468680) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 3441021) (lf 936852083566051388) (lf 774698310208405636)) (node (lf 15973269646) (lf 6862963500321660567580) (lf 15973269646) (lf 15973269646)) (node (lf 50033618231379) (lf 129749620613128) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 115458116829196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838921751) (lf 109964249595956) (lf 1062963868517335120) (lf 5838921751)) (node (lf 66524279136309) (lf 92367298658344) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 1004413780731969604) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 129752305074196) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615890572) (lf 7379454313390888255504) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 954857686519414828) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 909808493555515400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 1098989367538040868) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 7231970454783723536440) (lf 4765048839)) (node (lf 12349415590) (lf 954857684640038936) (lf 12349415590) (lf 12349415590)) (node (lf 5436383245) (lf 963886874261880910) (lf 5436383245) (lf 5436383245)) (node (lf 130307833233580) (lf 6936642381429482881036) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5435957261) (lf 107212047810576) (lf 8707755023276515573828) (lf 5435957261)) (node (lf 92487031319405306755432466) (lf 85769423585308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8043744303020015894674) (lf 891794096455729172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 9932406804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 109964249923656) (lf 1946378259) (lf 1946378259)) (node (lf 16644513974) (lf 963862686750916648) (lf 16644513974) (lf 16644513974)) (node (lf 6241869853) (lf 945866978798223434) (lf 6241869853) (lf 6241869853)) (node (lf 1153058960071049438) (lf 801734195516096548) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1269903) (lf 774698308261478416) (lf 1269903) (lf 1269903)) (node (lf 8412670170696942895236) (lf 1116987273910353964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 6979616776) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 7231952430489609371686) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3195235) (lf 8707755016679445807160) (lf 1138699)) (node (lf 8633913990596238000266) (lf 100063074762776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 136347495825486) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194641) (lf 1062926485121433612) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 107213926793240) (lf 1098986069003403332) (lf 10403094675)) (node (lf 64325524299827) (lf 981870486714171420) (lf 64325524299827) (lf 64325524299827)) (node (lf 12544308438262509764628) (lf 120952655151140) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303956283577) (lf 6936804515414115024916) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944730714125) (lf 123156241973344) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1008900880973856812) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160135155924) (lf 1062964968028889170) (lf 123160135155924) (lf 123160135155924)) (node (lf 3227907) (lf 990889780730806308) (lf 3227907) (lf 3227907))) (node (node (lf 15100813469) (lf 819734305340571664) (lf 15100813469) (lf 15100813469)) (node (lf 1035937878814244998) (lf 136347495546932) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 11945787400) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 8707709972986590625834) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 8707691962986127622194) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 963849493416689680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13960290500) (lf 1008906379606097974) (lf 13960290500) (lf 13960290500)) (node (lf 108807751488355205487591464) (lf 1062957271447273480) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3020038157) (lf 3342709) (lf 7674737350748855124028) (lf 3020038157)) (node (lf 130304812884109) (lf 756690502795198492) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750363153) (lf 123153624727648) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371454885892) (lf 963877534184423468) (lf 129755928952906) (lf 83418980840616371454885892)) (node (lf 11437512781245968597014) (lf 8043555127638289121320) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 118211661586583) (lf 882808887433527356) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084797) (lf 9002902902068126203924) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103914654638221) (lf 79173158895632) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107741) (lf 8265042159511796252716) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474209) (lf 936825693675814920) (lf 141302345474209) (lf 141302345474209)) (node (lf 3408153) (lf 1098981670956531748) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 8117477217419641045042) (lf 2483200005)) (node (lf 57728185999399) (lf 819747494782369816) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436432453) (lf 109959484915784) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 14764703752) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3359103) (lf 120958896275516) (lf 1171471)) (node (lf 925741) (lf 7895981168451274506268) (lf 925741) (lf 925741)) (node (lf 102158438002440724053245970) (lf 882782499154460684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 134149814779916) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429642887) (lf 136350381572148) (lf 134154512400466) (lf 14429642887)) (node (lf 66524279136281) (lf 837761897184313384) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 13154115652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 9003001981259928535060) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 756683909751963664) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 963864885774172204) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1098959680723648520) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 1062963868517138468) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 846777891995222072) (lf 13355901063)) (node (lf 12349415590) (lf 94565516541976) (lf 12349415590) (lf 12349415590)) (node (lf 7315628101) (lf 981902372551442510) (lf 7315628101) (lf 7315628101)) (node (lf 15906668716) (lf 666609717644263436) (lf 15906668716) (lf 15906668716))) (node (node (lf 114909770817677) (lf 900827137522073616) (lf 8707773037675025088580) (lf 114909770817677)) (node (lf 133603213598867) (lf 819740901605031964) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 14966489108) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 6567806583544469602324) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 123156241842254) (lf 6107389979) (lf 6107389979)) (node (lf 67624059232307) (lf 1008898683024703528) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555767837) (lf 990902975072010314) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056893) (lf 936842186350477348) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 837748699420852240) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 900822184887795764) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 846767993437601800) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 7231970444888118886438) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2885902347) (lf 3342691) (lf 8707800052675719594040) (lf 2885902347)) (node (lf 7315234859) (lf 1008916274136809496) (lf 7315234859) (lf 7315234859)) (node (lf 6510223439) (lf 8265123246295321624660) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 8707628891700623392780) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 900827138327379996) (lf 114362497499206) (lf 14161207443)) (node (lf 33538930286629) (lf 954848890426392604) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470319301) (lf 11140849702) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905708437688) (lf 101165002326036) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51131384569877) (lf 8322416707) (lf 51131384569877) (lf 51131384569877)) (node (lf 846779546229620890) (lf 6863008545114027376684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510666338460) (lf 852063) (lf 121510666338460) (lf 121510666338460)) (node (lf 3318163) (lf 846777889042399268) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 7822320286348798918672) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 117655261069364) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 882806686598234120) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 909820590197129258) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 936842187961401386) (lf 155653)) (node (lf 1466531) (lf 9150485859658302554128) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 123152819290164) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 891816085010481160) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3342697) (lf 12348883000) (lf 11476770955)) (node (lf 4094009381) (lf 7516831768) (lf 4094009381) (lf 4094009381)) (node (lf 44535523123217) (lf 1117009263874408532) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255332435) (lf 101164465455116) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 878296496611885096) (lf 120959567364166) (lf 1220629)) (node (lf 64325255864341) (lf 1008892085954936860) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 1004413778987139114) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615723) (lf 103364025614356) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663780156267462668) (lf 79168327057424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 16376389748) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 12348489764) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3391821) (lf 103366038880306) (lf 1335443)) (node (lf 12282290311) (lf 9150593946049359642640) (lf 12282290311) (lf 12282290311)) (node (lf 7181393995) (lf 900822188377571386) (lf 7181393995) (lf 7181393995)) (node (lf 7315742763) (lf 108858631045128) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293049483) (lf 3506553) (lf 7674755365147364638780) (lf 95118293049483)) (node (lf 11476983951) (lf 8043537106642709839900) (lf 11476983951) (lf 11476983951)) (node (lf 15034097864) (lf 108858027065352) (lf 15034097864) (lf 15034097864)) (node (lf 68727597867093) (lf 111060070252556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558702747794) (lf 94565516541987) (lf 120960238452816) (lf 116558702747794)) (node (lf 1107986675685277862) (lf 819747494782468136) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798001593970114710) (lf 945859282216828988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 114359142055956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730837) (lf 702640711941718032) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685099164) (lf 963864884029276204) (lf 12685099164) (lf 12685099164)) (node (lf 1153045214564843680) (lf 747678904554258440) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244315) (lf 1098986069003108388) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 120958225186866) (lf 13221666949)) (node (lf 31338833158153) (lf 1116985074618007576) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315480645) (lf 963880278936961096) (lf 7315480645) (lf 7315480645)) (node (lf 7315742765) (lf 1062970465587003400) (lf 7315742765) (lf 7315742765))) (node (node (lf 9731956871) (lf 107212047581200) (lf 8707854098070271393852) (lf 9731956871)) (node (lf 925713) (lf 774704906136551452) (lf 925713) (lf 925713)) (node (lf 118211795902611) (lf 14966423564) (lf 118211795902611) (lf 118211795902611)) (node (lf 136355885383892) (lf 801722100888141844) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 31337759285257) (lf 900827140340645946) (lf 16375513192) (lf 31337759285257)) (node (lf 66524279119897) (lf 981877083783938088) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555817045) (lf 1004413780866187334) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 846767993437601828) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 6862963493724590800912) (lf 778263) (lf 778263)) (node (lf 125908377215173) (lf 9150566939844758159404) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 103358119837704) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 15838576676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 107764488110136) (lf 22541666230281)) (node (lf 10994736873683535806474) (lf 116553870114840) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249052440094292082700) (lf 1008926169741606990) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1958123) (lf 801717702841630732) (lf 1958123) (lf 1958123))) (node (node (lf 114359947894926) (lf 981874338628845584) (lf 115461874925636) (lf 114359947894926)) (node (lf 8929061901273685835922) (lf 837755300919853084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 122608700391460) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 7305712375291212873748) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 116555749425187) (lf 14698127515) (lf 14698127515)) (node (lf 11585104750433446281242) (lf 1116985074887098408) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241820701) (lf 14966980688) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 828760191729549348) (lf 1056881) (lf 1056881))) (node (node (lf 2214797329) (lf 981863889644191760) (lf 2214797329) (lf 2214797329)) (node (lf 98531217785703672605851654) (lf 954873077803057204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 891806189405683720) (lf 15906676933) (lf 15906676933)) (node (lf 3309875) (lf 11140923430) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 129753781469226) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 981863889644404752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 8322416692) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 990895278289027080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 3285391) (lf 7453367414664683094076) (lf 13624369291)) (node (lf 7315234829) (lf 1008926169741606936) (lf 7315234829) (lf 7315234829)) (node (lf 6510223433) (lf 1117010363386036310) (lf 6510223433) (lf 6510223433)) (node (lf 16846332147) (lf 7453331359479384997900) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496389) (lf 819749694678155308) (lf 114362765934666) (lf 15944596496389)) (node (lf 64324987297813) (lf 774711498374479912) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 882803389875388466) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315739) (lf 9002857866071852417044) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 79170071887888) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 837764096207568940) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 76968229961736) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 882808885621522468) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3408207) (lf 9002857882564526833714) (lf 872488965)) (node (lf 2751782949) (lf 756690501989793816) (lf 2751782949) (lf 2751782949)) (node (lf 58829174300683) (lf 981886980865081402) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846266603) (lf 1062960569982205960) (lf 16846266603) (lf 16846266603))) (node (node (lf 95118293049477) (lf 3375485) (lf 9002920938456868274236) (lf 95118293049477)) (node (lf 11409866894) (lf 756690507627036700) (lf 11409866894) (lf 11409866894)) (node (lf 123159329702032) (lf 1826824) (lf 123159329702032) (lf 123159329702032)) (node (lf 112434676557187077582389332) (lf 8117504218126684389388) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 990906274210873424) (lf 1237015)) (node (lf 1515577) (lf 1008898681950601256) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 891820484734795844) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852565098911132447113276) (lf 115458653700116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615939732) (lf 6346436645261274316816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1441222253529727008) (lf 94566322126892) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 876647) (lf 846758097832804360) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 1098987168514752548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 9003001997752602951730) (lf 2617319431)) (node (lf 7046897705) (lf 837764092583575576) (lf 7046897705) (lf 7046897705)) (node (lf 7315480589) (lf 1008916276016054344) (lf 7315480589) (lf 7315480589)) (node (lf 8389500973) (lf 666609713080860684) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 774698305241579536) (lf 7674737355146901635140) (lf 1187857)) (node (lf 32439150206995) (lf 954848888547082268) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605361377491) (lf 747678908379611156) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798679) (lf 891794094777729044) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330428900450345598984) (lf 954873085252239432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279021593) (lf 8265096200508301541416) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241869909) (lf 1004423676470984774) (lf 6241869909) (lf 6241869909)) (node (lf 2056431) (lf 11140382756) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 7895981161854204739600) (lf 1319055) (lf 1319055)) (node (lf 1026937276696404162) (lf 1008900882853265452) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876069) (lf 114354578292744) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 129749620686884) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 9002893914660080746552) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 8321925144) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139655) (lf 123152819290190) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186217) (lf 909804095509135372) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570207763) (lf 1116999919636250640) (lf 134153572876356) (lf 5570207763)) (node (lf 64325255864371) (lf 900805694897848348) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 115455096930340) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259417144) (lf 801722104512135188) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111115) (lf 117658683834454) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 94563234906156) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 990907373118521426) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 909824986230177828) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 79173159125008) (lf 6509830161) (lf 6509830161)) (node (lf 118210990497927) (lf 119852807864372) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 990885382684229640) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 7674674290458467172394) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 7674674294856513683506) (lf 1335429)) (node (lf 56627600613383) (lf 954842293356625936) (lf 56627600613383) (lf 56627600613383)) (node (lf 114362699792580) (lf 954863184077553718) (lf 114362699792580) (lf 114362699792580)) (node (lf 108807751488355205487820840) (lf 936856480001851400) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140957195) (lf 3178869) (lf 882808888037507132) (lf 1140957195)) (node (lf 103915460059277) (lf 8322416664) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223377) (lf 1008926171620704346) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 9002857861673805905932) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 900827139401121836) (lf 115462277578826) (lf 46732801155093)) (node (lf 11437233557518980268054) (lf 774711500119310376) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12618104422856248672278) (lf 882806688410271800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 8707745989688981749780) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 1008885487810838544) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389107765) (lf 7822320301741961707564) (lf 8389107765) (lf 8389107765)) (node (lf 106390194929471084095471648) (lf 882782497342062600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293461) (lf 990895278289027108) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 8117459203021131530290) (lf 1409392645)) (node (lf 2751782921) (lf 85770228695064) (lf 2751782921) (lf 2751782921)) (node (lf 119860392116362) (lf 981894675969982536) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040943787) (lf 114356189265928) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907479523466) (lf 3473789) (lf 8707800054874742849596) (lf 774704907479523466)) (node (lf 130853293572238) (lf 7379472334386467536924) (lf 130853293572238) (lf 130853293572238)) (node (lf 63227757764691) (lf 134155384815624) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187076642734132) (lf 120955675049996) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159251) (lf 116553870114851) (lf 120960372670546) (lf 12282159251)) (node (lf 3825655849) (lf 819747498674798632) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139091) (lf 936856481008582724) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 134150351650836) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 7822176171160722800656) (lf 270363) (lf 270363)) (node (lf 680003) (lf 9150539918246993887276) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 9932275720) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 13959299108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 7674692312553558081592) (lf 11208351879)) (node (lf 12349415590) (lf 963864884028997656) (lf 12349415590) (lf 12349415590)) (node (lf 7315628113) (lf 1008922871206674510) (lf 7315628113) (lf 7315628113)) (node (lf 130307833233580) (lf 7305577262904345001996) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5435957257) (lf 819744752043212816) (lf 7674755369545411149892) (lf 5435957257)) (node (lf 102816619585683) (lf 1116978477548339228) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929188018558074372242) (lf 909808494965243924) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 81370840072212) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378251) (lf 109964250021960) (lf 1946378251) (lf 1946378251)) (node (lf 136351858475176) (lf 963862687556223016) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605853) (lf 1004418179181199434) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 828755793682972708) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 9150359758868735950864) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 954863182198259764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 129749620129800) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 101166210285606) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885787659) (lf 3228003) (lf 7674755362948341383224) (lf 2885787659)) (node (lf 1417261) (lf 1116992771199516696) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 8322416718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657969257) (lf 1098955282677268492) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013707411) (lf 10939383832) (lf 7674755370644922777670) (lf 12013707411)) (node (lf 29140480991253) (lf 1008892084881047580) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 122610311200804) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754200477940) (lf 7231952420594004721684) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 18143888187405) (lf 136352529055856) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001260109995) (lf 94565516607532) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008927827197329564) (lf 1099000918718709842) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3252619) (lf 97863514603556) (lf 3252619) (lf 3252619))) (node (node (lf 15100813457) (lf 7379535378184181071888) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 1008922871206674484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 97863514603528) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 882798992432857130) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 9002839868166017318962) (lf 1597575)) (node (lf 12282306727) (lf 8265123208911926280208) (lf 12282306727) (lf 12282306727)) (node (lf 1663051) (lf 1116992771199991862) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 1098986069003108360) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3020136461) (lf 3252619) (lf 108864268189756) (lf 3020136461)) (node (lf 103365704237196) (lf 6862945485923151052828) (lf 103365704237196) (lf 103365704237196)) (node (lf 62127843385361) (lf 136347764326512) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 8117450174931155845132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 1008900880973791267) (lf 134153975529546) (lf 117108525670547)) (node (lf 101717107957927) (lf 8264916056523206393896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 1004410481660166204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727731888189) (lf 111060607123476) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 121506840682637) (lf 6198808649475800924176) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810909) (lf 900814490990870572) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942032) (lf 9395339272) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424537) (lf 909834881834975268) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 114361155321906) (lf 4630683653)) (node (lf 57727112241161) (lf 900812289282998296) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241787979) (lf 8265096218100487585864) (lf 6241787979) (lf 6241787979)) (node (lf 1941613) (lf 851976) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3383707) (lf 12617318460) (lf 5301739535)) (node (lf 7583670289) (lf 8043555121041219354652) (lf 7583670289) (lf 7583670289)) (node (lf 102158438020455122562727954) (lf 909804096918732812) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136355885498596) (lf 8707854071681992327180) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429905047) (lf 136352529055796) (lf 14764802140) (lf 14429905047)) (node (lf 3825639465) (lf 900812289685913640) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 14966882372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 1098959680724336660) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 9150341744470226436112) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 9150548925446248644652) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 91262015537160) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 1098992666072973348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8707709980683172020280) (lf 13356032135)) (node (lf 1507497) (lf 1116987273641295896) (lf 1507497) (lf 1507497)) (node (lf 6241689613) (lf 1008923970718318670) (lf 6241689613) (lf 6241689613)) (node (lf 1957999) (lf 8707529812508821061644) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170764) (lf 89619861979152) (lf 114362363281476) (lf 87970662170764)) (node (lf 837769598262853778) (lf 7379535384781250838556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 1062930883168428052) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 9002776801278559600660) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957988797898440714) (lf 123158389325902) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 9150593959243499175976) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402717) (lf 1004423676739420234) (lf 8389402717) (lf 8389402717)) (node (lf 8658034801) (lf 11408850980) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830105) (lf 900799095143563280) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 1008908577555300404) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 936839987327189000) (lf 7852564549) (lf 7852564549)) (node (lf 3326257) (lf 846767996390572070) (lf 3326257) (lf 3326257)))) (node (node (node (lf 5033385995) (lf 3178857) (lf 9002947957855609290808) (lf 5033385995)) (node (lf 33538124898341) (lf 109958679560216) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965263) (lf 981901274516242516) (lf 7583965263) (lf 7583965263)) (node (lf 8255348851) (lf 6936777489418304241676) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013756563) (lf 89620667285532) (lf 8117504250012521594950) (lf 12013756563)) (node (lf 33538930286613) (lf 954848891231698972) (lf 33538930286613) (lf 33538930286613)) (node (lf 117112149942421) (lf 14966636582) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754200477880) (lf 8707691946493453205524) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51131384569869) (lf 13087244400) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126003273486450858) (lf 7379517379178834346028) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123160135106716) (lf 1826920) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326211) (lf 882806686598234148) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 7896107262643771342864) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 1008926169741606964) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 936849882931986440) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 8707773023381373927466) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 8707800044979138199594) (lf 90119)) (node (lf 29140078370853) (lf 900799098633388048) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 1117015860944044084) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 909830483788398600) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3178861) (lf 129754720993336) (lf 13624254603)) (node (lf 3020201997) (lf 116555749425176) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 116556554960980) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332403) (lf 8117396131735627300876) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 900827139132686376) (lf 13288407110) (lf 15944596496403)) (node (lf 33538661720085) (lf 1008892086760243228) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 936842187357421610) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 8117414150532183326740) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 819734300642705424) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 819749697698054188) (lf 4094124085) (lf 4094124085)) (node (lf 778319) (lf 1062970465587028060) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 101162049536036) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3457357) (lf 8117414167024857743410) (lf 1597587)) (node (lf 15503646887) (lf 1008885489690476560) (lf 15503646887) (lf 15503646887)) (node (lf 6107521035) (lf 1008908577555464250) (lf 6107521035) (lf 6107521035)) (node (lf 8255266891) (lf 1062958370958917640) (lf 8255266891) (lf 8255266891))) (node (node (lf 86321394720901) (lf 3539321) (lf 111063291478076) (lf 86321394720901)) (node (lf 16040419495) (lf 8264898035527627112476) (lf 16040419495) (lf 16040419495)) (node (lf 123159329702032) (lf 115455096930312) (lf 123159329702032) (lf 123159329702032)) (node (lf 68727597867061) (lf 8117477196528920117260) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116558232961156) (lf 94568939651116) (lf 13959495760) (lf 116558232961156)) (node (lf 1107986675685277846) (lf 837761893560385576) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1794139) (lf 12617244732) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 8117504222524730900500) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730829) (lf 7822122127965194256400) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916332482716) (lf 1008900880974069804) (lf 103916332482716) (lf 103916332482716)) (node (lf 843877) (lf 765693303332175880) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 909835981346619428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 107762072780933) (lf 3293523) (lf 11946229810) (lf 107762072780933)) (node (lf 57728185999397) (lf 92367298560024) (lf 57728185999397) (lf 57728185999397)) (node (lf 5033730061) (lf 8265123239698251857992) (lf 5033730061) (lf 5033730061)) (node (lf 7584194661) (lf 129749620686856) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187983) (lf 756683904920084496) (lf 9003002003250161090620) (lf 1187983)) (node (lf 1369155862324903952) (lf 837755296490618908) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 133605361361107) (lf 990868890211549196) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 828743699055018004) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 102265521045562) (lf 134156257230956) (lf 84626873552489231146975240)) (node (lf 3825541145) (lf 1008898681950814248) (lf 3825541145) (lf 3825541145)) (node (lf 6510321755) (lf 945864779774967878) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 882796790993436708) (lf 2105583) (lf 2105583))) (node (node (lf 10551960966120767406094) (lf 7379472327789397770256) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 117111478853765) (lf 981879285088993324) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 107756703219720) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 16375513124) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 8117450199120411656248) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 123151745187864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124497688330010636) (lf 119854284357710) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1958119) (lf 828739301008506892) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 120959433146436) (lf 1204243)) (node (lf 33538930286643) (lf 900805692616146972) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 111057050353700) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 7453286327881157722132) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 116555749425219) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446215706) (lf 819749693805723692) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718556701) (lf 114356189388880) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056865) (lf 846774590507466788) (lf 1056865) (lf 1056865))) (node (node (lf 270361) (lf 1008885487811067920) (lf 270361) (lf 270361)) (node (lf 98531217821732469624815622) (lf 1008916274136809524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 909820588183601160) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 129753513033766) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1062942977796407338) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1008885487811280912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101424440460528091144) (lf 136347764326452) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 66528037642281) (lf 103361072824328) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3441009) (lf 7674728343549600366652) (lf 13624500363)) (node (lf 33538124849165) (lf 119854284357656) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965257) (lf 117656066588758) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 7674692288364302270476) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 878301994438541356) (lf 8117504252211544850506) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 6715389554328785485864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 1004413779524010034) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315707) (lf 7453367392674450538516) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186381) (lf 954842291477086224) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 9150422824656682041388) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 765688905285599240) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 909830483788398628) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 107764085456946) (lf 1409359877)) (node (lf 31338833174565) (lf 774704900767711256) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 1008908578629353530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 1098989367538040840) (lf 15906726091) (lf 15906726091))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 114361826410556) (lf 6346382602072256233604)) (node (lf 15973302438) (lf 774704901304713244) (lf 15973302438) (lf 15973302438)) (node (lf 123159329702032) (lf 120952655151112) (lf 123159329702032) (lf 123159329702032)) (node (lf 112434676557187077582258228) (lf 936825695286984716) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3691192343) (lf 1116999921515298860) (lf 8707854109065387671632) (lf 3691192343)) (node (lf 3825655861) (lf 92366493351976) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961242) (lf 1004411581708681284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 120956211920916) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939724) (lf 756683905725431824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 7896161321232462676012) (lf 565315) (lf 565315)) (node (lf 942187) (lf 882786895388639240) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 13556596772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 1098976173398753330) (lf 4764803079)) (node (lf 7046766601) (lf 900814488306286616) (lf 7046766601) (lf 7046766601)) (node (lf 6241787973) (lf 1117002666804641864) (lf 6241787973) (lf 6241787973)) (node (lf 110016824881924623630630956) (lf 6272559594774731063308) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140957193) (lf 878296495001272336) (lf 108864805060676) (lf 1140957193)) (node (lf 63225878454323) (lf 981870486713958428) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410953375891) (lf 828743701672427540) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 909808493555646484) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 963880284506996808) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136901614297257) (lf 954855487496159272) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605909) (lf 108858631249990) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 91266444738596) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 8043555114444149587984) (lf 1826977) (lf 1826977)) (node (lf 954873085387358340) (lf 1116987273641852972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315726437) (lf 294920) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 134148204068900) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 7674737348549831868472) (lf 79791760605869319544422404)) (node (lf 12550758539) (lf 954863182198259736) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465414) (lf 1117015860944044110) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 9395535884) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 89619862355984) (lf 8707854102468317904964) (lf 5570453523)) (node (lf 33538661834789) (lf 900805695703154716) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135043605) (lf 778276) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710125199416) (lf 8707664924895688933396) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698373275) (lf 117660831318102) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 954857684640104492) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 1004423677276291154) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 936846584397053988) (lf 3187075) (lf 3187075))) (node (node (lf 794657) (lf 7379517363785671557136) (lf 794657) (lf 794657)) (node (lf 1035945575462789314) (lf 123151745400884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 93465468026888) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 101166478721066) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 101167015591986) (lf 1597573)) (node (lf 10847144912192706764834) (lf 954842294161932304) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13490503876) (lf 8265105215404137693238) (lf 13490503876) (lf 13490503876)) (node (lf 108807456308923179341512744) (lf 13153894408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1946263563) (lf 3277173) (lf 8707746011679214305340) (lf 1946263563)) (node (lf 130304812884139) (lf 136347764326424) (lf 130304812884139) (lf 130304812884139)) (node (lf 7583965201) (lf 119855089844314) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 7453367388276404027404) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 94568939372588) (lf 120959835799626) (lf 46732801187861)) (node (lf 11437512781245968695334) (lf 7822194198753371848744) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12618104422856248573974) (lf 1004413779926663224) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1130536563082215610) (lf 9002893894868871446548) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 103914654638229) (lf 79172353589264) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094009373) (lf 7896107278036934131756) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450596896) (lf 891789696731021320) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326229) (lf 103361072824356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 9002902918560800620594) (lf 2483134469)) (node (lf 7046766631) (lf 774711497837576216) (lf 7046766631) (lf 7046766631)) (node (lf 128656485138570) (lf 1008916274136858696) (lf 128656485138570) (lf 128656485138570)) (node (lf 16846250187) (lf 1062963868517138440) (lf 16846250187) (lf 16846250187))) (node (node (lf 774704907278172292) (lf 3506557) (lf 9002947960054632546364) (lf 774704907278172292)) (node (lf 368681) (lf 774704903049543708) (lf 368681) (lf 368681)) (node (lf 102158438020456222141603906) (lf 666609717040283660) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 9396092940) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 7516618787) (lf 14093713490) (lf 14429642899)) (node (lf 3825655833) (lf 9150404808059149271080) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 945863680263340100) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 990873288862040084) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 8043537100045640073232) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 954857687324721196) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 81370839941128) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 990906273405468708) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 103366441533496) (lf 13355835527)) (node (lf 1384614) (lf 981879282806915096) (lf 1384614) (lf 1384614)) (node (lf 6241787917) (lf 116555749425230) (lf 6241787917) (lf 6241787917)) (node (lf 15906717868) (lf 7453151215494289850380) (lf 15906717868) (lf 15906717868))) (node (node (lf 82209907356971112272592904) (lf 878301992559493136) (lf 111063828348996) (lf 82209907356971112272592904)) (node (lf 133603213631667) (lf 85770228891676) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206032956583854226) (lf 945837291984273428) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 1062930883167944724) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 116559171977294) (lf 3959660571) (lf 3959660571)) (node (lf 16644513960) (lf 981877085260431400) (lf 16644513960) (lf 16644513960)) (node (lf 6510321749) (lf 13556768842) (lf 6510321749) (lf 6510321749)) (node (lf 8658067569) (lf 846770192460890148) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 774698309066784784) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 100063074762804) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 134148203511816) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 828753597881057318) (lf 3178801) (lf 3178801)))) (node (node (node (lf 5033271307) (lf 3260771) (lf 111063023042616) (lf 5033271307)) (node (lf 3020251173) (lf 109956397858840) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 7674611223571009454092) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 10939662360) (lf 111063962566726) (lf 14161191059)) (node (lf 64324987412517) (lf 85769423798300) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 1004410480183771174) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410315284664) (lf 7674674278363839266836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537050976269) (lf 8322416675) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 1116987273641361452) (lf 138001260109979) (lf 138001260109979)) (node (lf 1008927827197329564) (lf 14764728412) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3285391) (lf 1062947375842476068) (lf 3285391) (lf 3285391))) (node (node (lf 123156108116112) (lf 837748703850086416) (lf 123156108116112) (lf 123156108116112)) (node (lf 1035945575395639430) (lf 116555749425204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1098976173398310920) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 8707755008982864412714) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 7231970451485188653106) (lf 1204363)) (node (lf 11342766215) (lf 981863891120898064) (lf 11342766215) (lf 11342766215)) (node (lf 6107553867) (lf 100063880544310) (lf 6107553867) (lf 6107553867)) (node (lf 1925227) (lf 909835981346619400) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 8117459208518689669180) (lf 80999653353768227677749252)) (node (lf 129754989961386) (lf 7379454319987958022172) (lf 129754989961386) (lf 129754989961386)) (node (lf 62128917192721) (lf 81370235961352) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 1008900885470511148) (lf 8707854105766852788298) (lf 117108525670533)) (node (lf 101717107957911) (lf 774711502401011752) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917328870719638) (lf 909830485197799484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 8117477200926966628372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719763613) (lf 6346382602065745772560) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 9150485875051465343020) (lf 103916399599773) (lf 103916399599773)) (node (lf 1013431976714698912) (lf 990868890009567240) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473689) (lf 13153894436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 9002947954557074407474) (lf 4630814725)) (node (lf 3825541157) (lf 954855485616750616) (lf 3825541157) (lf 3825541157)) (node (lf 7315529803) (lf 954873079682203720) (lf 7315529803) (lf 7315529803)) (node (lf 7584194667) (lf 15838576648) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301723147) (lf 3441023) (lf 129754989428796) (lf 5301723147)) (node (lf 335889) (lf 8264916049926136627228) (lf 335889) (lf 335889)) (node (lf 102158438020456222074355730) (lf 1004417075508805644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136355885498580) (lf 1062926485121990668) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 963870385950048390) (lf 900827140072210486) (lf 129757136912476) (lf 963870385950048390)) (node (lf 3825639449) (lf 8265042157312772997160) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029609626) (lf 990899676537126980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 9003074038853966594068) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 756683910557270032) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 963864886579478572) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 93461307228168) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 14093533220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3490139) (lf 9002857885863061717048) (lf 13745036271623)) (node (lf 1400875) (lf 94566321848344) (lf 1400875) (lf 1400875)) (node (lf 7315431437) (lf 117655261069390) (lf 7315431437) (lf 7315431437)) (node (lf 7584211051) (lf 9002677717688710758412) (lf 7584211051) (lf 7584211051))) (node (node (lf 936836693155233932) (lf 107212048023568) (lf 8117504248913009967172) (lf 936836693155233932)) (node (lf 1089973376620322978) (lf 7822257242551085383708) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 93464864047140) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 6789203541226405904404) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 10939662414) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 1008898683830009896) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321693) (lf 111057654505546) (lf 6510321693) (lf 6510321693)) (node (lf 8658034785) (lf 93465468026916) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 79170072117264) (lf 2214830097) (lf 2214830097)) (node (lf 56630687883271) (lf 102262098051124) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564517) (lf 91266444738568) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 8707709970787567370278) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033517067) (lf 3211625) (lf 115461069619256) (lf 5033517067)) (node (lf 24741897609229) (lf 117653516173336) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465169) (lf 981901275321548884) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 97865930522636) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 107212853608476) (lf 936857581124190278) (lf 14161240211)) (node (lf 64325524332597) (lf 8265123215508996046876) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704470319253) (lf 1004423674323501094) (lf 134704470319253) (lf 134704470319253)) (node (lf 140754200461496) (lf 9002839851673342902292) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85835946946058649289785356) (lf 702640708586242064) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1126003273486450842) (lf 819749695416352812) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 15838576735) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 891813885987192868) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 8043681215233716191248) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 119854284357684) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 12348489736) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 9002920928561263624234) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 9002947950159027896362) (lf 155655)) (node (lf 88253503491431971867082756) (lf 954842291477528592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 123153624596532) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 936852081955274760) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3195245) (lf 134152767569976) (lf 13624270987)) (node (lf 7315234853) (lf 1008923970718318616) (lf 7315234853) (lf 7315234853)) (node (lf 53331750412305) (lf 1008923971792142422) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 8707691942095406694412) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 107213926858796) (lf 129755660517446) (lf 46730922074131)) (node (lf 64325524299813) (lf 1116978477548830748) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269653364932) (lf 11409285162) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615675) (lf 846758100785922068) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 837748699420622864) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124061) (lf 9150404810258172526636) (lf 4094124061) (lf 4094124061)) (node (lf 1843423) (lf 1099000919389798492) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 1062950674377408548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 846774593460338738) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1116971880479064080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181262859) (lf 954865383100809274) (lf 7181262859) (lf 7181262859)) (node (lf 7181262891) (lf 13556596744) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743109) (lf 3187075) (lf 8117477222917199183932) (lf 95117487743109)) (node (lf 16040419471) (lf 756690506821730332) (lf 16040419471) (lf 16040419471)) (node (lf 14027391120) (lf 122609640030216) (lf 14027391120) (lf 14027391120)) (node (lf 66528305913909) (lf 8707773006888699510796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954848892909928580) (lf 94565516730412) (lf 129756331606096) (lf 954848892909928580)) (node (lf 1107986675685179542) (lf 900812289283096616) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398278219) (lf 14966816828) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8707800032884510294036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 702640714223419408) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12684984476) (lf 94565516820524) (lf 12684984476) (lf 12684984476)) (node (lf 876645) (lf 801722100888010760) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 13288128548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3342675) (lf 129754318340146) (lf 1105927)) (node (lf 57727112224777) (lf 94561490010136) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628107) (lf 981894677446475848) (lf 7315628107) (lf 7315628107)) (node (lf 8389533805) (lf 134148204068872) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171595) (lf 756683906732064784) (lf 1062952873401057340) (lf 1171595)) (node (lf 1466419) (lf 900805692213329948) (lf 1466419) (lf 1466419)) (node (lf 120410819158163) (lf 1062926485121916940) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 846758097832935444) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598996) (lf 109964249645128) (lf 9003074078436385194076) (lf 10330428900450345598996)) (node (lf 8120639529) (lf 92366493564968) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 13288333382) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 909818389160312868) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 774698305979777040) (lf 1319067) (lf 1319067)) (node (lf 125907571875973) (lf 1008900882047959084) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 108856349065224) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 120953259130916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 882806689014251576) (lf 40134926016521)) (node (lf 12550774955) (lf 7516618776) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285802479628) (lf 1117012562409111630) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 62129856946281) (lf 846753699786424332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812111379) (lf 89619862257680) (lf 13154189380) (lf 1812111379)) (node (lf 31339638579237) (lf 7822320292945868685340) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045637) (lf 122609103093796) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 7674647256766074994708) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111123) (lf 116561319690324) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 837764092583641132) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 14093639762) (lf 8389369885) (lf 8389369885)) (node (lf 17249018081) (lf 882803388063301668) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830169) (lf 79172353818640) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 109958679560244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134156258156740) (lf 936842186350477320) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424565) (lf 97867943788586) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1098971775352242218) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 79172354031632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614661) (lf 900819988549009462) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 1062952873400696840) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 107764756545596) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 123152819290136) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416017) (lf 1008926170815397978) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 103363488743436) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 900814494413422636) (lf 936859780147445834) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 6862963506918730334248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653250196) (lf 11946156082) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846250203) (lf 107762072190996) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230797) (lf 963849490866044944) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074925) (lf 837764097012875308) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600452128) (lf 828739301008310280) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178773) (lf 936852081955274788) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 9002893911361545863218) (lf 2483101701)) (node (lf 22542605918217) (lf 900805692213133336) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768011) (lf 102262903799866) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 13959299080) (lf 15906726059) (lf 15906726059))) (node (node (lf 702640716170477700) (lf 3416479) (lf 8117504244514963456060) (lf 702640716170477700)) (node (lf 15973302414) (lf 6715389547731715719196) (lf 15973302414) (lf 15973302414)) (node (lf 1728595) (lf 6980100104) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 8707800028486463782924) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838675991) (lf 107213927448620) (lf 9003002014245277368400) (lf 5838675991)) (node (lf 31339772813337) (lf 1116985074618105896) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357895706) (lf 909834883244310596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 9932963860) (lf 1056891) (lf 1056891))) (node (node (lf 8117414155484147122316) (lf 6862945479326081286160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 942115) (lf 891794094777597960) (lf 942115) (lf 942115)) (node (lf 3490079) (lf 1062960569982205988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 9003074055346641010738) (lf 4764852231)) (node (lf 57728185999369) (lf 94563234840600) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315529797) (lf 109959485194312) (lf 7315529797) (lf 7315529797)) (node (lf 15906717924) (lf 6567707499954620760076) (lf 15906717924) (lf 15906717924))) (node (node (lf 44531361882121) (lf 89619861766160) (lf 891820485338775620) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 1008892084880834588) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056162730178) (lf 882786897200971796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 936830091722522644) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 981894683016511560) (lf 1269787) (lf 1269787)) (node (lf 12416630952) (lf 954855488301465640) (lf 12416630952) (lf 12416630952)) (node (lf 8389369947) (lf 936859779543466058) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 1062940778772611108) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 8264916043329066860560) (lf 1269911) (lf 1269911)) (node (lf 1026930679425286276) (lf 94566322405420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 120952453365768) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 1099008059235991588) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605869320014209028) (lf 3162467) (lf 108863999754296) (lf 79791760605869320014209028)) (node (lf 15772115115) (lf 981884780365135896) (lf 15772115115) (lf 15772115115)) (node (lf 100948774286038799349235726) (lf 123153624596558) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194665) (lf 76972793561100) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 94568939094040) (lf 1062957271447568452) (lf 10134659219)) (node (lf 33538661834773) (lf 963856087936253980) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308438262509879364) (lf 1826852) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775554745) (lf 9002812830075578630164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 119857707090010) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 963864884029063212) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 115455701016658) (lf 123709890928797) (lf 123709890928797)) (node (lf 3219847) (lf 11945787428) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 8043600150440423374864) (lf 10805813393) (lf 10805813393)) (node (lf 963880284776317062) (lf 7516831796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1062942977795899400) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 846770195413827626) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 828760194950823986) (lf 1138823)) (node (lf 10847144904496058220550) (lf 8265105194513416765456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13960290502) (lf 8265123229802647207990) (lf 13960290502) (lf 13960290502)) (node (lf 108807751456828358694338600) (lf 107759119400968) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946296333) (lf 3309941) (lf 9002893916859104002108) (lf 1946296333)) (node (lf 130303739125901) (lf 6346436651858344083484) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 1117015860944175200) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315699) (lf 7674728317161321299980) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840614172431630340) (lf 107213927071788) (lf 13556842570) (lf 83418980840614172431630340)) (node (lf 11437512781245968695318) (lf 7895981175048344272936) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804116164807) (lf 12348809272) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 7453376399873705295892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506840682645) (lf 1116971880478343184) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107757) (lf 8043681230626878980140) (lf 8389107757) (lf 8389107757)) (node (lf 123709890896033) (lf 909804095508938760) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375385) (lf 1062952873400696868) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 111062620389426) (lf 4630618117)) (node (lf 31338833174537) (lf 92362466721816) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 109958679609416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 14093533192) (lf 16846250155) (lf 16846250155))) (node (node (lf 774704907479523460) (lf 3539325) (lf 115461338054716) (lf 774704907479523460)) (node (lf 368657) (lf 7822194192156302082076) (lf 368657) (lf 368657)) (node (lf 102157552558725185994768402) (lf 122604942032908) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205973) (lf 129751768203276) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159239) (lf 13087146036) (lf 129756465823826) (lf 12282159239)) (node (lf 8120639543) (lf 837761894902612008) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675210) (lf 1004418178778546244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 8707854076080038838292) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 8264898028930557345808) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1062930883167813640) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 114356189265956) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 8117414170323392626744) (lf 11208417415)) (node (lf 12349415590) (lf 1008900880973791256) (lf 12349415590) (lf 12349415590)) (node (lf 7315529741) (lf 1117009263874179150) (lf 7315529741) (lf 7315529741)) (node (lf 130307833233580) (lf 81373255860236) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059469) (lf 837759150552727568) (lf 8117477227315245695044) (lf 114908697059469)) (node (lf 133602945163411) (lf 8043600157037493141532) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 9932890132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 1098959680723779604) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 117658683621454) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 981877086065737768) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 14966931530) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 891806189405683748) (lf 8658067553) (lf 8658067553))) (node (node (lf 999887088542466190) (lf 819734300642934800) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 47834058006599) (lf 1116992771199516724) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 828753594659684360) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 8707691956389057855526) (lf 3211569) (lf 3211569)))) (node (node (node (lf 5033287691) (lf 3309923) (lf 114361557975096) (lf 5033287691)) (node (lf 3020251149) (lf 954873077803057176) (lf 3020251149) (lf 3020251149)) (node (lf 5436465225) (lf 963886876006727764) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184976) (lf 765688909446594572) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 13087146008) (lf 8707773038774536716358) (lf 12013723795)) (node (lf 64324987412501) (lf 8265096193911231774748) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785941) (lf 1004413778718703654) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315284664) (lf 7748461254658811691028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 10939760752) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 94566321913900) (lf 138001260044443) (lf 138001260044443)) (node (lf 123160135155868) (lf 14967079004) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293443) (lf 1098976173398310948) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 900799095546380304) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 116556554731572) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 846777889042399240) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 7453331380370105925682) (lf 1335435)) (node (lf 15503532199) (lf 981863891926204432) (lf 15503532199) (lf 15503532199)) (node (lf 7181295691) (lf 8265042167208377647162) (lf 7181295691) (lf 7181295691)) (node (lf 8255283307) (lf 936857579513495560) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720907) (lf 3424633) (lf 891816087292264508) (lf 86321394720907)) (node (lf 129753983303820) (lf 756690504540028956) (lf 129753983303820) (lf 129753983303820)) (node (lf 101553901350691461298454544) (lf 6375637000) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 68727597867123) (lf 108861046964236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85771907383428) (lf 1008900880973979692) (lf 1062960569982451786) (lf 85771907383428)) (node (lf 101717107859607) (lf 9150359772062875484200) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1004413780195098684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 8707773011286746021908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386137229) (lf 702640710196887568) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916332482716) (lf 900814491796176940) (lf 103916332482716) (lf 103916332482716)) (node (lf 1153045214564941984) (lf 1062926485121237000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490073) (lf 107759119400996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3195219) (lf 115460666966066) (lf 10000375941)) (node (lf 2751766537) (lf 1008898681950502936) (lf 2751766537) (lf 2751766537)) (node (lf 5436432397) (lf 954873080487510088) (lf 5436432397) (lf 5436432397)) (node (lf 8389501035) (lf 16375513096) (lf 8389501035) (lf 8389501035))) (node (node (lf 5301723143) (lf 3473791) (lf 134153036005436) (lf 5301723143)) (node (lf 925737) (lf 774704905331245084) (lf 925737) (lf 925737)) (node (lf 120410953392339) (lf 945832893937762316) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004498644) (lf 9003074034455920082956) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13745439023113) (lf 100066497790006) (lf 134155183489116) (lf 13745439023113)) (node (lf 8120639541) (lf 900812291967615016) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956382669815962) (lf 107759119622212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889000144529899614) (lf 765703198936973348) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 778267) (lf 774698304234946576) (lf 778267) (lf 778267)) (node (lf 5704851525) (lf 8265123224305089069100) (lf 5704851525) (lf 5704851525)) (node (lf 1990887) (lf 97859890610184) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 14764703780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 7674728341350577111096) (lf 40133852209159)) (node (lf 10994520700901422022666) (lf 100059182432280) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7315628045) (lf 1117010363385823310) (lf 7315628045) (lf 7315628045)) (node (lf 7584211047) (lf 747674506507878412) (lf 7584211047) (lf 7584211047))) (node (node (lf 114358941237388) (lf 954852740864573456) (lf 936856481612562500) (lf 114358941237388)) (node (lf 1089971177395601554) (lf 8264979100320919928860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 103360468844580) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 6936777493816350752788) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 13087146062) (lf 10537361547) (lf 10537361547)) (node (lf 11584825526706189451290) (lf 1116985074618597416) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725987057693) (lf 1062960569982378058) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056889) (lf 1062942977795899428) (lf 1056889) (lf 1056889))) (node (node (lf 270365) (lf 954842291477315600) (lf 270365) (lf 270365)) (node (lf 98531217821735768226848834) (lf 1116994970222805044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 1062940778772611080) (lf 6778560549) (lf 6778560549)) (node (lf 3195187) (lf 909818391173873702) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597722763) (lf 3228009) (lf 9002956965054864048184) (lf 9597722763)) (node (lf 59926403964965) (lf 119852807864344) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 1008922872280514644) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 7231952416195958210572) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 774711505823563816) (lf 8707800060372300988486) (lf 14161436819)) (node (lf 31339638464533) (lf 981870488190664732) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 882798991828877354) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 7231970434992514236436) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 756683904919994384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126003273486385306) (lf 7822239236948668891180) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 794719) (lf 15839518828) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 909828284765110308) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 8265042144118633463824) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 1117012562409111604) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720617126) (lf 101162049536008) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506497) (lf 114360618450986) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p30399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188c0fd8073232a472a8f0d17f0f65477e0f980b68fbb229c3ee51dd8c92191c5e551db81fe135a8ecc779100d475e1db805507e9474e18d9174a3a3021421951c78b161964013815d03ad46fe43187a7915e1e9a05bc0c501c502ce059800f016d46d60428434a2eb07fc8ba4eaf9d5e43848da90d29d5f46fc22284431d5d46fe888845d1d4146de0ab852ea36b112c2218e96a363021421b44c58e16131429d4d999c2638d422e8d9881bf031406f51a98ffe21a64358868a34f00fc8c08026a3471c240ac8362a0fb161c2b7859ea02b010c1e741b18d3203fc16f41af835e071c0d84fed8ba60832444c5f300a20f9243ec22f0f9745743dfc06b0f031ed43bcc8a90f01082e10590828ee707dc147c307051e083a235c03f023d082e2e591b5210e37f48d8907d20ea0ec47c1824708d63f4c2f7820b20c6102443e876d8eda1efc37e420b8bc642143b985e3210a37f42358fd3009617bc7c1824703ee46c48d3820b0f661db43df82168ee737f42358fd3009617bc7c1824703ee46d48d8907d20ea421c2e585bb0b6e45743d9876d0f7e21bc10c91d3062219fc8e891be88d737f47c18247236241f483a85cb08d6178c8428621050e45743db877311121de4337864c8ef31de46fe8f83048e46c42e5846b0bc64214143915d0f661db43e5907d20ea18840fb91b5210e1c7c82a844b1d060a4c8e68fec901f05bc2bc47799bfa3e0c12391b10b9611ac2f19085050e45743db877311121ecc3b6886f20fa41d431081f7236a1be4843825b0cde2c7c32686a30d3e2c548e983c30c062c423b7c16f0a4a15e2235cdfd1f06091c0fb91b1236a421c2e585bb0b6e418c235820d06160c1c17a8ef920aa405407982e106ce3fb48d18e83007e067c08f446b9bfa418c20491b5236241f483a83b1210e172c3dd877910160f04222844109b213b42358e8321023be402d803f0342471c090446b9bfa418c2048f83048e07dc8d8907d20ea0ec48da90870b9641bc2f6804d10fa1db423580cb00d61e043c2876f0ef21ed44038881101d21f60fb87b3100a21ec407c20d07821a9c30b446b9bfa41bc026841520c6102483e90750762203c43e846b23511bf60fc85ef0476012c10b46f98dfa1d0c37c51b1805e3e0a8d7c84f11761e5a83ed07d0b7216d421a507d9bfa46d484385cb003a0214741802b20fa418c1d6840923620f048db91af210146c66fe80851d0600ac0468fed2362172c40587790f763e0c8d6c24722b941f66fe80851d0600ac0468fed236207ec00e8017236a421c2e585b90b66178c7c19085048e188c8ae87b30eda21bc22b907708be42048d6907d076619f42d885ed20de103c1f851ad8b7216dc27991aca36f116c22091b6a35f16e42db84d909c246ba8eac24104ea45728e9c3b10c4216c28e8c67d0cfe41f407f9014a39f1c7427586b0a39b01f413151cb83ee00d4148820ea38f03943dd877910161ecc3b6883d075a46d484385cb01e603d480a907d0cfe138425c83c10a22471a8e4c1f7060e09ec10751c78b7216cc1fb83fb07e641ba8e2c36b03ad46f644d8888841707e48da90870b9616ec2da85e31f064214118820b041a09cc13f828f05ea46f47f651c3860e470638f86b0a37f0b7c80a51b98cde18528dac5e1210a46e48da51bd84e241541b39014a373179483185e1237242128ddc24122b946e6221845d236f41d40428e82a36b179483185b90b6a110c21a90748eeb1dd444a86b0a3671b7c09d8324a36309f47c151afa0fa46b629884d4a35703346fe51a9894e41da8d3c27f05223fb40418e82a34b112c74151a3806e07ec13e85df041546862e385b707a5467e27280eb023146762ee830b041d466e36f813b0a3d466608c91978f721e464458790a32b1ecc3b687cb04c5464e02083cea32304bc363918f82961bac8c6c79f10d6228a8c5c1cb03920ac43a68326825304b436483190dd61fa445d889c824704a400881229b17362c14382851b3d362e6c5828b1ba5168e2c385a2a30f0ee48c35189a302047a8c3c639011a10d28c2c71106f5460607880ef03ad459e8c087bea2a7061c0c980a303ae03bc0ff80af004e061c0c991528f93080c8b3477d8efa1f2240bc85f102d2076453881ca3071db44075181914e21ea412c891104945ee1da917aa2ff229c3e5517d8eea210a43ec5ed07c520463b7887c8fc31dd43f047df8ede20423e0c7c111521f7a8bdc5e50a0a0f4a8bcc8a70f7d1f3e44d87ce8cb304d409c80268cab19642da8654a2ef04dc0998026a2eb016c11351738fe222ec455517181e60b7a8b7c7450d8709a415746bd8d8616dc35e516d867e0cb419e8a72a2d70a1c14282751cf145a67e1828b1cd9459e079868f05bd459622e908aa2c70fec2048e20a2bf0c6c1a8515d83ee082a80dd01b22be457273dce7b1cce0bd4749515fa2be3e64173902aa037406c17e82e505f23dda8b0c16106f9457e17583011ec945768ae901ba0360bc41838f62a0373e24176901aa2bb3de480882f520b9456e3388675218d45668aa91571892124c50051578916123c23b8a0ca2ab1234248847b18691d1e3a3805322a7015c0eb515180820f4a8a7c03f024d45368a6914f005600bc725514fa29a368401a8d88a29b00b401980391b15452e8a58eb708b644f28a5c45d08b23aca8a4c1ed0755) (ReplayFast.packedGroup 6 0x55c382841d0e524914297525b8e521eae3d588b6a4b311ec5f8525782b21c241b2525582b214ba8ced19d0b25494e2f183caa4a304bc0a5524f83e2168a926c1630a79492e2fe83f2a493074406e52478e0a14ba922c7f71169490e087817ea4830d9412e82aea47f07842c9523d98120afc597523b8ffe21a42ca52398f1a1ffa91bc0c5055d48d68df8180a43b46a42c951cd8eca4732907c66107ae11ca900c1f30b3d47c625091e783e6168a8eac79f0ffd473e0f8859ea39b0d148a451c9857e3022404d17d1011470e382852ca36f2144289519d8e52222c43151958a82167a8a9c7d30f5d43b60e2887691231c1444847f58fea21b27f6c0ff0d320b8259ac88b0e5929ce04880de9183080c90748bf807e454a2fbc1ff0bed22f6201920090870c04421487d805e21f245dc5d5239d22e62ee91c282530ce409448af8b024872456c44b21d922a601891f0914f2cd453948a183ee479a44dc2912329225631391cc912316048db486b8072467242fc5dd239121760fb8fec9007174c8ea420783ee081a130c1fb04c1098e0fd8262885b0ec421645938afe164a1efc3af07bd0f961d783e4843307e410c421583f2085210bc1f9042d08360fb820c841307dc104425f83f6097a107c1f7041d0b460fe82d089730ecc25c43e1875e0f821f1c3af07c50f9e1d783e6896b0ecc25a44bd876612f225bc3b3096d14be2c0852e88e3161423847a390061e8a400c80310011fd640187f48fdf200c3f747a190061e820e2c86b03892136435884c8f5321ac3d4482790d6209a418c86b10611fde435885c8f1b21ac3c6479f90d61e7a005c7f700151f6e3fb87da8f7b1fdc3de47878fee1e1a3f2c7f70fc91dde42f87769073217c41c478b90be1e2a422c85f1089223e448888e905f2244417481b9122206a425c8a110951f9e45087e690a32284428488b915e22b242dc8af10b521264578848904722bc41147f3915e1fca439c8bb10e5216645d8858909f22ec4274829917620a23f8c8bb0fe11fa645d87e890f3222c44a415b9136056a41bc89b106d207e44d881e8fb3226c3ec478991361e2241ac8a910691f5e45487d68f63229c3d8476b914e1daa41ec8a710791cfe45f873e90ef230439f4875917a1cfa439c8b90e7d16c643a85b090e321cc2d8486f90e216c23d8c86f0b611ebe43c85b08f5b21dc2d841c58f5e07123d1c7b103891dee3d681c482b71e8c0ad400b8ef6002a3bbc77700151dc63b8800a8ed71dac005428f83ee17541475233808614041e9452d8b0214b2289c5830a2514562c1851488df1614237446d8b0a11b2239c58508e512ee1d984ba8b2315fc2c8458f8afe163a915c3b52455488e0f69222a2a30ed48a852138776484a8e9c5fd23a547a631391e8a3a30ee48e851db8d32476a8d8c3b92361472e2ec91caa0fb07c483e51b5877246d2444c3af1111468602091a0a02b0ed480a5193876a464a262c589098948c61dc915087a30ed41e843cf876a0f3a29bc5890a6d0f361da83cc87a70ed41e943cb876a0f2a219c3b9086510c61dc8430a2e3080c8b844cf8776133a113c1ff044d09c6100827085b7080c16d42df84060b7a26bc3bb09ad13461dd84d087e70edc1f945238b16148a290c58b0a41147e2c5851ea2df031c8b742e384060b8a16ec20305b90b8610182e087eb0edc1fa43f1876e0fc21f6c3b707d90fbe1db83ee886b0ee421a4437877210da26ac3bb09a9146e2c5851a8a3b162c28e459f8b0e167a29fc5890a7d14ee2c4853a8a73162429c453d8b1214f22cec5870b39166e2c3859a8b43161c2d05227876e489a906c3bb241947ee10091faa337162c8cd41b1840606c28bdc04322f548be0a3922d90ca1e6e450879a8bef089c2fb82ae90ab21ac42a47eb91421faa915c5e307a548a602d841485531d4415481d6a44f016c2fe83f4a44b0324063802687830eb41e052238afe1d942c852218eca15640879219237e487a795cf2b09ca13847874f2b9e5613b487144d38776134a90fc1df070e05540bf47ab90061eaa90ec1590e1212c429645958afe165290dc865113f228444f52198afe07842ac8590966b0d1c1a483371471134e34c84d294e72cd4539521782be028c0d352158b161b6c1f4852089a703fc26947d38fee1f4a59ac345066a2cd2539ca730666290a909c0f509a948467de84db1f39483e171802704da05a41bf520d8b12162c267520b8bf617dc3a8520984ce0dea167c1fd059d481e2718e14a40b0eec07a84d2a4070eec26952018bda013430b806d23ff22043c2c85f0f0947f62d882190efa21e28fdc639011a09c28fcc7530d4a1c9a8fbc1fb00e6097a8fac2ad23e7199433185c884cb07ec0398264a3df47bc8738403219947be20483fd220945b68b691ef1d36110c75d51efa2da47bc2208e9ca3e310242e883c0a3df111c8b6cea71d4a116474a4d8f88aa114421f90d697af03440698d8e94d345b4534833506922f5a534d16d14d20cdc52f51ed8e921d0437d51eb8d161a3c1c050ed8892111487651e983f601f4132480b90be202a8f3c0eb00720c2c272919d232e045a3c9c85f0f25210e2ee81f7108620f444588a70f72224c106834b0d5d47962f086ba8f2b1fdc3ca51758bfa45d28f1c7590755454e05480a322a6014c01347738baa00bc3b951958bb2)) (q (ReplayFast.packedGroup 6 0x178435c4b23a6a22c8a9d1c04d00d94e863728938a73f1784327539d8b821aea9cdc00d003204929ccc63f0f614e5e569820ca72b01340a1806ca727069414e53918bda100c3da881123714e3e9be84b8a71b00bc17a885ca717188c3d8538980220f4a9c3c5bd08694e168be88148f031e048ae538386c647a29c0c0cb094d4dfe3d987bb0ed61e4c04a8118a6fb21143dd537b8eee1eea9bcc62d23614dde00b80aea6eb2b4c10743df8bda0f7a9b9c53123614dc62f284ff22a14dbe07f869905c54db6316864ea6d746f43265369866a2e1a9b3c68f05b92f861c38be0a6cb06840915363803a04923c4c7890f6d4d860d0914ea6bf1a343604ac5958a0e2456a535d8bca1bca9adc4030bda01341f251978072045c8cb820ca6b313f49abc0f502494d5610786af26a721e43dc535186660cd451b534f8726478a9a6c70710e54d2e1c9838917b14d261c481310d9a0b24196831723c61fa43fc5281a50245729a3c20103fe0ab294dc69725354d163838728a6873bd483d830b1f011b0e01392250d854d0604b81dd03014cfe2f29192a67b0abc158826b043e172299dc7430a414ce63a285a2a66f18bc3275335839e14fa999c4a908314cc60b687130a754cbe3b386f6a65b03040618026a65715bc994c767239d4c9e04a815303014c963838362a6471d9c25385a28e8f1d143a382b0a64307ac24c8594a63f1b340988318a63b157c0c0531b825e1b1c28953199f2e08fc70753178f7a1eba98ac485149d4c4e722823f1f95496e1c6925aa6234c44126823f1f094c466ff82411b814c3e2ca930b0fde21b2986c6590a41469e0418201234d4c1e04180b4a3bb4c1c8ee8bc6a46b07840ab8549246a164297cc33925f14c2e19c812d0d920c62737c28b050e39ba984cfcb050a3af2983d1dd0c963262982c7eb06252aee55d8bc50a922b0a55dc5470abe2aea981c60b16c545a68b49301850e0a1475b45238276148a97fc70523394bf636386e6a5f704b40978b80a5f304b4974511d82ba069a86bd16d115a435c22e911ca5ef03f407c81d6a5eb446475b844521d14bce324864717a12c062ad855d0a8a2c02978ca5d0c8e2962977c64b0c922a4a976c4bf0a35452e8a590e4a5d7156c2ae855515f54ba63ae922d83ce48b2615c7070e0a30aa972c1e525c94b9e0f8856f0b394b961c98759067a0eaa971c16103ad4b860b0837ea543019495052b382624aca96fc19523011fce3f987faa5bb1c2492a52db892211e46384a23a5b6288c2488a26a5b7124c24a8c96a5b304c436681c50fda0c5a96bc0c904460ac296ac4bf0a3d4b1e963816705b508660258218a5a70aac0e98328a5a301940a552c783624b1c16e52cf8c6e09c2966c10d03b605fa965c7050e514b260a5879f0fd94b1e34b853aa58b0aac136917685a70b4c91252c3905e219a960c2c923454afe07982daa57b04ec290519d8eae467295dd22505614ae63a4853aa56f0eec1dc8538a56b1a3c8f252b38d9a0c5a958c019023d1e8e3d18832a55f1eac0c0525b82aa1c1c92d8180a55b1eac39352ab807e02b293dc21b055a0aac3a6927aa54f086c158927b83a60c9a92cc4bf2335302610882589273302492c8938a39301049154ddba17e3c0c276908e981b07440714c0581e604925ffc5c10d7d2f7e428886496eb38cc6e582311bb52cbe3d487fe95a74a041e049e98e96498249dc84f10c2165249ccc0518122ffc15c8b7512762b4c0ef8938927703140f9927a92732ffc60480c505722dd460291c9165e07cc4f4893b12724a245ef8ad318120ae45ba8763255630341c387070ace1ca43d592a6a55730243238c0c980b30245ff82b916ea03146028ad3255307bc93dc0a901b5301660482bf165e30140f687610aba164c436880124f645241cc8c0ca54f03144f4893b127202449498bdf97be498c133874b05560dfc10e816524dd4a9605291c6a54709741b2c15506c9057e0ae815f004d0d961c68364a54304b40a5529f82ba046c0d5529d8dae1d4294dc6930ea14a6640887b4a52f04b418c528d82c24a3294ac21b05594a4e0aa838703014a462af87570b254a3e13387410e8a0dfc0e89260a51b099c930928b8e960dfa1b2c70706c94a1e0f687650b2948f63948bf191161fea4f4cbf1247a07c4604928713d20ae45ba80a92513031406d4877906221da943c2c3181148f66048c05092230346028c090ab607b43b0923d0706164c436880124f6478a916c595245a052a942c04107994a0e15582b10cc609c2940c7bd101949fe384841d0a5d49f605380dea4f70cac53492798436094293bc3ab23aa052a93ad177064d2ffe5ff8c0897e32fc41d352738e2614fa5f8cbf1181149c614c80dea4df029c0508026a4db12fc2bd526b87ae1b34098851497e32b4c6068bf1180a157c3ab81e1247a0e0c24886470b26218c436888b10021ca43838bdf23c60b0c4f48267018a0aac10d8a68a4d316dc16f5267807e02ba16cc70d05b1499606180e285b3059416c838097e330245f88745074e0e8c5ff9263818a498613382ae97e330245f883a6a4bf06c41c04bf197e2479c5ff4bf1981a2b4c1d18bf117ff0b0c4f44bf18b0e48f41c181f309422fc492e8bff02da1c4c0628267055e075c15583810e9a199402b821b036203dc1f8851b0279497632387550ace) (ReplayFast.packedGroup 6 0xb7c1ab8d891b42374c6de80eb060607ec03993ef1b821f4418d88450eee36ec25c80510a2236561f98dc69b1318e4316861d03ee0c2c2ee83011b6e36946d493ef06361f3c6d188710bde36d2407c26506ae0b82146c28d101d24ce8cc91ca91770fcc6d748b986ce0c6c16d43c987921dba3c8d38509691dbe0218db287930f243b78e3e8f1f0c240ba919e8edf3734272867d01d609fc01481f706161dbc45c919f0f1e1e4441e87b9097621ac139827d0cae18bc3168deb0a4e379245cc76f02ee38e244bc62f052a195a3b7c1f700521dbc3f1485d8c5e194a3b7c30b09ca19f4075876e901f0c140ba9199041d18fe3168434879300a40078e3f1b9a0c2c272867d01d60f2431f8e43101e1dbe3d987bb107a1e4c25d876f233d203e0fb87e3850a21aa31fc30b03ee139433e80eb02ee467c3c78791107a1ee425d886b0a4a149c13e8e2b1bde181631c843687930c2c272863e84ff010402185e50bc60f1c1e4800b001e09fc2728eb9001e09fc30284e522891816007827f09ca16d421a844b223509fe72b827f0b6a10d478d45b18ae2058c2bd428f82c614fa13fc44b1e61002e2db85b50b9616cc0148011001e00341d984af27ce002c2d886051cb6392c72e81f70cfa09fc3d987b922fe21e445c8e51050e10d472a86210f6217b472983f30a221f8c727828f1c9a47a48cd835705c50a3e2db801106ce466c171427f848e16dc2e5828f271a45747288e4f04fe190472646058c0a3cc23f1c2470cfa03b49c7938c8c830d9c17046058b6e16d42e585b30c0a3b44320844b086a3c82320c247052245743da88110f6607dc1d9867d086a112c32084af1e2e0fcc343d19b05bd18162da85cb0c0a1ecc343824727811a1e22584351d9918162da86048c8317b420187b10c7a1852302cee9107a1a1c2258525086e3c6a2d8c5b70b6a0ecc6db8da11b72362433e85b123961ecc3dc917f107a21e445c8dab0c0a369c3438525086e112c6d8460585c20d5c1b393ef1b4916c60fb85b70b960bd418383011b4e36ac6d482df05c20c6c1ab83671b4636942f7862322a64fba005c5b50b9616cc0148011001e0034716800b1b9a19f407583b303ee0c2c3f18d9f0c0a12e425d85110a4a0fcc21b8d951b2e17b431085270b6236743c8880f233d181618581f7108e45f441e87bd1126217443586b10d5e181432085b08fc738f4185863f8cfa03ac8e587b30f761ee441e879310f212ec8cf88bb0a4a05bc2bc8e38801719f407585b70b6a172c72f800b0c7e0c2c123820d0f661eec41e87930976467c292816f02ee10dc2bc913d0896445231fc67d01d616d42e585b307663f0c3f181fd05ee18fc3c98845233e24cc02680950eed1f8e2da844b086a3daa371c5ed080601341f1463f8c7e1e3c41e93e48c7f225c33e86af0dc61b947e186b1129203ac1d9919f022e05cc09f937f22fa3dbc3f181fd059e3cfc302863f0b613cfe3a987c71e7e17bc02582169e7f0c643e9c7e90ff20eaa005c5cb0b6647f40058229049e08ec3e98f871cca3d3a3e9c5b524d208ec12787d292930c248e08175112e1e4c8cf47d3889610d47bf831b1e8d002e2d985cb23fa19f407585b70b6a0ecc005830906060b7c17087d31032211c44184b90976144429283f3086e3cfc2f68403009a0f8c30a8949083a1ebc31e8fae9e7f3ea42258fa48fa70d5c18887d30efa086479f831b1f0e3de49f783671ea53cfe1ab8f4f27de3d0c1b38f3ea7df188c1408264926712e428883f31f4d002e2e591fd01d616d41d993e5108e1e548cf811717c6017c499809500154f9633e80eb26ff12ec29284371f86112c7d651fd81d60ecc0fb830b048e4dfa73ec403220d397e33e80eb076639f472f8e6d048e08343d987bb0f7220f43c988790976467c358852502de154c9f74e658636089a10cc5ef0431397e185830906060b7c1708e711cce3994188831b06ce397c73081f90bde08ec025862323f939f673e82f70616398a73ec24d0cfa3adc7368e7d27ca083434387bb0f7214943c98879233e22ec0b793ef8af23aca716ce2d1d714fae2f684030c2d38b67169144a6ff4dfc1064e2d8b6a003c9f5844b086a38b29f5cfc50522112c01482470b9645743dd87850f6616cc9f5840322364f7c88453eb81d6091c0fb8029001a0ecc9f5804d07e244229f5d3eb0ed54fb618d82dea7d7024c03553e98c8e30f29bfc7bb0f26045c5f1805f26fd4f9e797914301d6172c014867d22823f0475a81f705220c2c9f2886b09761eec3dc85250f2621e48cf88bb02de15e489d53e586164f8e0fb8847107a1ef4449886b0c961ac29f0c08b011a0dfa291c6df0a454f7e2da85b307e2005c21a53dd807a083a6c9c035005e364a3e1c217058a1f643e153db803a02d29ecc22b22b9484e2989212a7af1d7c1d593d5a79a1b9a9e9c01d01611a1e076868709754f462f086c0a79f17849af53cd900222923f2c2d10fca1eba9e5c5b517fd4f2629384baa78f1df440653c58022007405751c189ca19f48e053c38dca1aba9e0c29122b94ef62f693bca77f01ac8ff8614a77b0ffc9ddc6750c294ee62f68614a76f1a3490151d980620f048ec806aa76b205c3d653b38c4e454c8f453b1812a1daa9d7c5bd0c9d4eb62f086b92757170432753a9825e4bf49d3d18d028d4e9631691b4a6a3))) (q (q (ReplayFast.packedGroup 6 0x360a67acd7709be35a2679c5e522a1339e5ac847f168d338e123820c996f00e408b480d842e1abe8bc877e8a5717042db8656884700f49cb421599b233dc2c48215196e4de48bd8da519ce338c2208cf2842b336410a8da51aed08562118d7b0ba6336467b85892492330c9bc86af0a5633d4698803d09b60f04402880d100e45e43de881119fa340468a8d1f04620bb468687c906220852680c58926f2178440188971a0533f667a85d3048a0b9c30b8d0d0dc24ad2357c58926f215043578d531a6d14ae92484411a75108e66c8d7b084633f437085d30bc245ec29582410c2e220c3de8209050609d468d88971a0133f621186e119b233dc6bd858919864de4120803d0ba608343da88110c2e33d46d2844119f9354e6b684411aa5108e9158d7b0ba6336435785e119ee16249248cc326f234ec1d6803d041a1ecc3dd880b078213646d286bf0cf2108c22084db1aa5108e2e981f719fa356c21187b08d5f13f43575249a2f63362915c2411af547f618d82dca3d3178c8c944238b12108c20f8beaa3b7174c12093baa3970fec69d51bb99ee330a8dcc1fb0b9a4e2a8d6c33d233f051c8a9d1d50755446e27a876e8d571c7435550ed8bde17b467d4f178d4e32126c4c01d023d21f6025887c99ef33dc6c4874f03aa0aba67bcf1719b236542808cf69f4b1ef47a94f7f81e6047a7a9c0350ba60a148dd4d438ba646b22bac1a30b0e162428185749a5b1a3c28193d099ef34ec2228d568ae3161c2c484ff0ae133d62c585ef0bda33dc9138d428f471e8c238452b8b1617bc2f68cf5244e34b2294c52b0a5243b2252c4a51ac53d3e1428cee99f7162c67d92271a91352e021922a99fb162c2f785ed19fa489c6a54f3f8ede35a2790c035041d3c5e6bb84491aad397e3478e5d81e60b8268acd1f05da33dc68a8d0d06361f2272ac5e1112d394e2ef93dc8c831a3c3204e518b124742726c89f10e938b602885f307c537ae90d86ea9b8f48bc2c84dbf89a248346d7c5b7271136ae27c876e9b4b161c2c485030ae1368e2f192329b2b161c2c485709b131624302c08d0c0902fe2c484330862003c2da83d2817b02f405f876a94132fc4392494986ce0e82342c58b0b121a1245dd19301b522862c3858b1142285c23c8a089143124c2c3858b08fa316a407cbf10e4d1f8e1fb858b1af632ac20484031a7635241f783ed001a16cc1e7479786360d3a357c58b0b121aba3b7c68d24191abe07a84d08d0b0eec8ed45f18b120f263168430859f145420186ea851b1c4c0b6837e84271a1438382d082e7016c9254171849a46e204ac1c72491013e6e680951c7e19f41e484d9005207dc2ee82130ede0c2c14682cf058e05cc027827d10d61ecc3dd87b922fe20f43c988790976467c35886af02e205dc3a987050e5222d445587f70fe24e0c2974173861619f426c800f23961ecc41e84bb0a4a10dc2258e26809f00a41098e3f0bba0f2426c876f051a0c2c0fb867d076617c443588a10f661eec3dc883d0f2621e425d84b9233e1ac43578581025e05cc0b881770ea61c143638729116222d442887f70a2a14bc03a8777009e07122f8c2cf0052084c71f85dd079213643b7828d012a003c1398de904e20d9c70442cf842638fc1e4876f012a09fc16782730522195c71e42cf8052177426c830b03ee19f443588a10f661eec3dc91790fba20f43c98879097612e48cf86b10d5e160409781730e0a1d4c3638df1059e0ce48c8814b0f2e1fa44278873263e14542f882310c73014410b42138086084a04ac043012a084e0758db2812b0f2471f86390b82187433e83c509b2010c0148011001a0ecc04a8da11b6207dc2ee8075101e1ecc3f18d97060e0c0417082df1b5636a41ab8367063636946d1827d04ca45749d987d104261dda407c5bd0c3a0ecc41e87b10ed612e428883dd11751f8e8e5820f1b6e09f43178da4812b373471f85dd0792025417b81fd0c3a19f426c802907660a1443588a10f661eec3dc87dd107a1ec43c98879059e12e48cf86b10d5e0ce44a481730ea617b48c840958fc637342ee8095101e18e430e867d09b200a41d988470f5e12e44a485ed07ba3624435827d1c8a18bc6f64d898f661dac03a8e2892930f1400685bd0a220fcc71047e39b9a025440787bd0fc5203e0fb81fb1ba618bc6de4095812a07dc6e640958baa187433e83b3101e02543d8480f901e00a42ea89490b8200443d9889b1b7a36fc3208dc291370a444354095805218e42de867d078a136400683b3107a12e428883f3012a226c3b5409580ea372418580951265226e1ee844b1c39203e30e828111360a0403981fb005217542e0861d0cfa0f1426c8011001a1ecc435880f1b7d226e039917f04c518e62e0861d0cfa0f1426c804300520044006862d0c72371c44d8da11ba636f407585d5050207ec039880f9b2a203a44dc00d002200a402184d9078a362431c862d1b5e03ac6db889b1b49371e0218dcd1b5e03b40758da69b5f13642ee800d002200a402183c51b1219f431686391b5e07dc30e83b30f661ec441e85bd097214441f98dc7113637a26e3cdef1c4a01cc1ee876a9b5f472c107827d1bdd36562de861d07661f443e788450eee21c425c851107ba36526c4cd891b2f365c17a82f71b41365e6d3830b1b7d362631c862d0b8216f433e83b305c2) (ReplayFast.packedGroup 6 0x367a9fcd1b522214fde15f8b1ea7eb1b948a249d38586274a9f9c2a50e961d3c3a2874d07420e9c0b0819927e60aa2056c19f023e007405653f3a5420e029f8c1a501654f9e16189d4a7cb1d143a686f29e8b3d147e053e19bd616529eec13b04360c9a9e4c113156d4f0e36486eaa7830afc59053bb890e2e9a9c4c2c3057e26aa90dd21b0b293d563238b20911b1d6c36486778cee1bac44f888c911f0314155486790ce223c33b4f459e8a3f0c3379389051209e47bc8f5504960a9412992fea72f0d245335395869229029c4c66f272a3de49cb938904a54ece1c98bcea72f4e547bc8b1d046a3d049c4c2a524924e245b9539596e60cf452c539185722d7a7a3c6a522892e3e7a38393070a2e3a7cdc939067a296a587cb2107122c3a7a2cf451f863e6c14482791eaa4e3e15282549d173a2c2218e88a71b02c405a938b818a4e0e0f780e29f3719bc9c1929104a939ae7358f9b089639a2735c45d088639aa9c4c74b25c20e4455f5383a4923e4298ec4451d214b0e04180b0a51b071c0e880da854f16dc3a5874f251a020c05a80b1054e058406c837d25c60c74950c0f705bd4a361bf92e102d202d27a3cb7707122d9a7a2d28d0cde4bfc11a824d1e8a0a2413c8f43054a3d527a2cf91254217942da8b73070a2e2c9488f4508864c747a352a1979e1c7c6ea528da5424a34961537f80964cf637e86af8d5e01aa946d28d1f2d4c763a593e108694b0e9618f96a61307bc0d352ff963a4b663258b60a51b0ae494652c396420e4c58552bd8d522dca3eec7dd05a14a861268dd2a5270e5c5b052918b6e1d2c152924106fe0c6c07d82dea51b0e5c1c78c0aa497492c5e7469f8d3e1ec293fc1ef01b549a65908399152d492e1c98b72a4932f3c1c48b8aa4831d2c152837aa47316dc2d9831b1cca006417148bf83fe22fa499c03512651b0e9a386c2a45747cc99e520f8b064b62906c5cf27851aae2ea86aaa3830c248e041718b9a05c28e5c5d7272146662a392fe9cdf39bc984514983c24c72340c1e3254115262a4868099c7174c67150fd806a4f0244dc1f711351e3e019878e8e8f03243a350df873a4a320acc15924fd433e240920e9e771d74094428185023cea865c4f5279d350e0178d42843308ec10c4d93807a364a454c1e1252122561d688a883f707ec44a486b83ee21aa853c7652291413623e80bb03d2478c91c80d4a06b0e9c0b083809e7f4c4411e824b1ba13cee039862304c53c6629884369c9b150c9114e238dbe4af26d2c56d1b49387e36483169c270e74708c267051936fe041807f055d36ae2c992c308e5369625f8d729b0f007400880d9033602ba6b9c1630a7535b60f8859c9ab7073c0e481a89aa717d41f84d378e9a162c09c85211a6301540eb424984924c42686cd0d01a603446cd4d0d9c5e03347544d039a063ba41768ed09a070c141778f6e818707bc06181d687f334c41fc8d0d0806340a1fccd3107f2384c1ff8e169a6334dc6868d311a0534de1fc8e109a63343420590ca9a07340c86f4d0d880e343210bc5ef042d347e68f82f3061640f268fcf2905ea3b9a68dcd1b05ea0bcc78c4d1b9dc60c2c81a4d159a2a41341858eea9a2b0bd41798f3a9a1b10241fe90fc9a07102c20090ce87f30fe471983fb1c3d0fe620283f91c4533f60f281469967077c0f481e512f924ee49d84590886429a49dd091088e422a422c385070e2b3a3d6cf251f6a0c2c89747878176122433084728eef020c1384683829e0744920468182ae07840c045af83be4a4a293c2b90586273a268c75d25f90f962c585891aee13cc6df40bf8eba079c49d931a80e302fc0388cc30ae235dc2248d570be2117c6bf4071817e01042f283d300e2174c6774071817e33ec7288d571b5635a403883af21da0f9434186250f5a07dc67743e5817e141466c8cfb26e235dc7288d571b5635a42938cab005a013499f83f700e222043dd80eb09b21a74876857d09a212ec423883f049a1e1c3ef86170c2a4e541f286c70eb61b9c3348e4c89a336ac6b486830d0216a42828cd90d3a43b42be933f07ee32ac016824d0c2e18543ad866910ea227c37384d119dd01c605f8dab1ad2141466c80eb09b24dc46bb8e511aae33ec4228cb30b5e33f46bf933f07ee1e147288d5700820ebc655804d005a09343bb806b00e201f40658d091a030a5c0584cfd9ca2111c6ab4cb381d64f22403d1d11aad02fe05f8cfb2396085467b8d3b198635fc72884431aad02fe69d80bf19f6472c2e8803b0782201c4088cb321da18541208cee99671d3c0ea866f1afe17843278ca78c5e0aba45ec5870951213634793ec8edf1a3c35d44ef8072466410644d185fe0832259c5b700220f42215c1f710d6478444a410988f62d1205fc0bf021234ec2768d828213042426c8f3e821302fc2718d3a817f02fc26c85b7241a17946ca8cfc817f136467d858b0b121dbc8a880bf2712134205fc0bf194e13942b88cb2817f040c8a684d9017e0ef4677804d080615041d790ed03ee174c1238d01274622f43bf87870ef2460c44187b50dc60f9430a8ce30d8e1d6c18582ff02121b9c3b588a3109a13bc25987b10856355a680c2470ba607dc0898107041a1ecc3b58d5700ea330a67eccfd1b0e13946b64cfd89d6137c6b94cf58dc6205c3dd476f89b233d43b78d7709d6)) (q (ReplayFast.packedGroup 6 0x4b8c250865907da508c83840f996262c6c24281ed0ec6240404881f70b961d2c32d8b2101f22a5c934855f115246fc4308863007220a43d3915d0a9245243d98b19037a053c0a881531b5611c43b5841b07b614fc29e926d162d03e6589848503da03143b180910b7216dc2da874b0e9e07bc04f80a5236a191c2ad859310c6208c2348467077a107458c85e702c614fc0eb853d01f213d432c92028307060c0d98184a8bf00e48ae545d874e50fe06285b928b94f06a1f8b1d0ec60cac0489389011216e4a2f8a9703be0e441d587ff0ff61ea444593c10c8e159c396830b0309517e062945d83de027c0529283069d50fe43f8b1ca5071d3c8bb92e303ae4a0c0ae8223004d05361798df2829305340da8148a86306ec0bf542d8e961d3c3a2874d1eba0aa28dfc55f115246fc0c25389a8aa4e2458e82bd13a1509691391d7055547161f880c905553d165f789e7090e300a673c2b91cc10c3e3af92768113339c1878f4501125094a2a928903e650b423a8277054a462c8e2542d81be5154a12c251054a09da7afcf5f12722f5419c8a669ebf3d7c1a1833114e13d7e60d832f15210226673830f01123d7c128427980b6354a044c089061e339c7a2827928aa11d4a109433287e09249caca41067a2cb28e2c2b9287e09247304279861e0224a2a80c504f13f565a3847916b13df615a93949eaf015c1134233849a08cc7ea4e6194820cd459940899e8a0c3c6738f7d28aa3cfc7d485b90b6a398402088a7285a03647ab80889efb3ea4a2a85b3284a37047c294310816100c7c08f7d01b20daa730cfa928aa16dc3a68e61114e3d5c1938323238a223aa16d455018a50b4071943123154e467e58dd308123e82730cf7b1b8210247c24de9a3de37a2169c2b5272109de73082768113022444782d30eed2a2654483d7150549de0f292769f57014410b4f6985ee3b02765cfab1d960bdc7b45459a39e12a27d7c2b928b139c615b8a269cd33e8473884451f5d0a2e1458e68a5b32c9c51d810d153946665208b6125b22d645aa81e72331515615c9454a8af37347d984071f393ea615c8fa899cf0c3c6738f5f04a93d660b6838099cf50cc7ac832b061e3d140628ce7284209e423a943f87060ad41e3cb59214e1d940f687ff10d2164c2ad8b6084f3037c20c80e3078e07bc05a808304f13d6e3258c4e99cf0c3c15a8f451eb2031418794332862223c044832b070616e43a787450e9a2cfc7ad85e50de6339c94481d7010601048bb835299cf07640f98ce728ad50c67ab8fa9856a2cfa673cce7167d3d7602b943e9eb716cca15836b03de0e9a7accf45061e3d747ad82552866086c7ac83510e8a1d3437986b713ce265451483a71426044c32594309eb30c3c7ad8255286612a48b18f589ebf0a9413c4f5d856e0c3a7add43328a909e67e182791eb53d5e2d982a5287236f66de8fa904f23d742018f5684ef3d7c13b8e70a827031ca0951678bde1bf48b386149b7b374c13c8dbc9cc30a2c13c8e60a58b365c6ea4f59854a3d623e9c75f03ca1f4a8b1c2b71f73283c23c8a209eb33ee413c8f589e2f0adc23b8a0e8ee30eac9e686ea838b1c04601415b8d4a3c5a088ce3b22c63852044c1d101120aaa073c6a50ea602ec2c281e30dce228c44e879f106207149a68873028e052c23880e700f61c14086811100ba056c3b842d385a6074c96242d38e9e1d340eb82d30651516e15b89e6a8b30adc500545383ce1b24096875d28a5515e91d8b58a8ab0adc15a89b8a8a7165443294518f361fac44f9450a6ff00b49bf48178e9e0fd48eb8017102d514670f814705ee1b9aa27c77f00d52036406806aa89b44943379126a8970314a24c1ef0946038aa23c12f022611d4a08540b83e6128a187d433061e3cfc5e6940b1f053cfe3a2874d0df509261248f3e9e971d4c35286e6846b3f0411a8f4aa88b0d9c19453ff8eba079c2ca430f9e8a50cc9ff8255061e510e10d8350861f0e0c5b9832b0e8a1d3452c86f30d3a1adc5e78bb125ca044c3fe87e7061d4ffe1aa94331e8a0e0c58e82bd13a20cac3a28a5903ca510c9f285e5083247c423a93fea8872e6c0348dcca88311e4a0e51c586ce04cc170488981a611ec4e347d18f0a1f42056c03f0159205e02c9283238a0aaa1b5cd5307da005c0648d3725060dac15547c78f8e205c444543f863e089aa1ec647173d50b6a1e8671285950f67e586751f7150ee3a2874d0de60d42a1cc05b07e150de040818d016950d615f8b10a8673f0c3378fc0a8633b540d191ce9f533f2c7d48dd2a85f0b0c4e2542d8cde3edaa15cdcd1f3a0ff47d35429809a47623e9c7d32615509e19b8a48a84b3e1c3378f84a8470afca0fcb13283e2c42a10c4a123bd02261b580892505507e1eb8b169f53100c7d4541d83ca48eaa0dc2bf1469506615f8b0ca82f191c5bb54158346048aa09c083055550469178594a81f0f5c28a540d858626028dec595022648ba43fc2bf1615187e3af866f1246249c32d81e90756086c3ff87f9174e2e1441885850d92187c439470183da48ea30fc61f017619bc06984730bda100c0b8887b10fe1ec48de87010c99502e5b9834314b1502649c8349148d501e8bf81faa80b0b0c4df540385862722a00c1d301b546a691191a9214d4ffe5e3923b8eca48ec85353fda3fe01aa9fdc0d101a6) (q (ReplayFast.packedGroup 6 0x16140fd8471105a20ac41787eb10461cfc18a846506ba47da037c7a304520d6c12a82a508f6086c0d9821104b60cac1fb85850b6a172c32d8d9322ba1ecc3dd917f0f0a1e2c161900b03f600146cf8d991c3238ac03991f70952116c218809d06ae390c2b58387074a383a002c00500dd0d6e1ad942f0452172c12a82a5106619bc2538ead200643f48f082809067095410e8d53094e38d4898840321fd1e8e16189c68c47095415290050cea40321adc9c1172212244e2425f86b6097c0448275050e0a0c070874504aa0a947f880b327e20664a2c90050b42458a1adc2b904bf038407c8091045202242da85cb0e8a096c12a832b0422097c4e882a504362e9c1ad80790f4602cc25491b50c461ed440888850bca20cc6f084431bc922160f885e707862ec42cf856b179e2f0495e841d1ff920ce1fb825504360a9412d832b045216dc2e5924b27e63fbc30f861a8c47188c5e747a3974e16d42e584190bca0f0c5d891b508fa400c6f38ff7200e350c31092bd0c734dac3db4623841218e48ae40798c462e9c05d825504362e140f4825b065608a42e5865b08fa2964096807922fe1ecc442820922ba193431cc02f0726413203cc58503f6098c03c87a286b727445d385b50e8a0d6c6f780d3200a02cc25491b51ff610748e7856b17810d6e4e88ba701762e140f4832b07ee16d42e5865b06b611d48da863922ba00bc6d546398b0a1ecc3da917f102207ec88f84710c2a186c4168833105e16ac2f5875f0fd6200439f8261062a0d641d5435b974e11f431c425f84aa16d4152835b0cde097c8da8ff908863fcc2f283c327ca403ca0189d30d464f9a12fc35b0cde08a412a82a51112086c108825b0b6a46d423a81b306560fdc2e5865b281a097c71481fb22fe1ecc8ae803d06a2365c70b425f805e45743d987bb22fe1e140fd8d5d04bd0d6e1148255054a22243a5874506b602cc25491cf27e2063c7f8837f171d0d6e1148255054a222410d821104b616d48da847503660cac1fb85cb0cb650346d5802f06b6457488f94070f6536ae2e58e2b03f645fc3d9915d007a0d4470c8d978bca4f921adc02f1a861ecc3dd917f0f0a07ec6af825f858600160fd812d138e01ac0f280050092097c3d1847106b64c1441648899b2e222431c9004911319d44448e449b2f16d42e58671100719bc7199003005e45743d9917f03f646d488746398b6a38d4898802f10061ecc8bf81fb27f103e604480e101f2365c13a8287094e3ebc78b86389b2f0ae407c4639a71e4012241c5f30c7103e607c89d11736129c5d38a590906019471740f9894e03e40704b0f87060df207cd42f01f2274c30591251383126c24089c683670b0c4e040f9a85e1d143a68255043a354c9ae83f881c303e48b480f9271206cc58e80c5174e21fc0708a5909422f1c23a8b0f157e2c660f79288961f1d940f6855d161d038607081d903de07cc52c8abf178e15743b28479161f164c4368801239a0e645e7490183be0e648f141b3857e06ca43fc0db2816037a0d9d38901f206cc58d885b83e64a2240bc3bf21d106cea0d928903da2c4c23d876303de2a5c2ae859310da20040d9436b90b61fea0d9ca9703da1d841b581b307550dae19e887e863b121458d41b3872221fa07cc0f9056a4e2418e81f301f2022413a8287050616d42d990bd102e46d448081b309420dac59f4901818a16e43a5809f014a4a0ca1f818d034a2d8429e8b551cc2153c84448c182ae4abc9654817857203e21b5c817111e0dac04180b5008238f487483fd220d205e2d98211054a50e41e3880d9fea100c806431d81f20ad418e43c79bde0a946ef431d811203e418e82b9050602445a38b59154e07b43b2855d08f2164c1e388630f4e060c17f8b2c863b4e2407c80c5011209d414382830b7216d42d9874b0e9e07bc04f80a5250646d418e943f031a06940eb853d1eae0ae4406823d04563f5a406cb4716b211e48cc431d814a07bc06280cb0b7216dc2da874b0e9e3fc415287771fba4b8c0b0822b06fa03dc460804700b24284a258e0f0be60fdc017880c828b04340a241539b2e36e41798df4829b05346da40f9811203e411e9311271251740a942a78e8a167a0a9d389102e03e4062815303e60224115823d01221d2c3a78bcf054e2afc0ef839923c61ff43ff87eb0f52159c2d78181171606ec0a7837d03ae0b1c18e831317090a9e40b80f9174e4e240a981f3011208fc11582410b6a16cc8da82a70ad6063c5e0942d083a3f7a153c0a503e61d142d08901054e4922480d3191c0a111c7054817857e03e20d9c1f32671054e04480f9045608f49c482bf178e2e9c3b281ed179e16e40a98abf0732157c1d587ff10d211e42c94153974e03143b281ed179e1d3c0f7809f014a4a0c5c284790ab6164c432886d0fd6200498f90a71772492432c92e281f34e240448b1d278203e40f98b13018a16e42db85b50b661d2c3a78b2102a62a5c93481b3074a46d4323925d163205b429f853d03ae4bdc2b48b15240604e409d941b044e5064087888f066a469c77d41b3963a191c85e4153964207cc3a28b13018a16e42d9874f013e029494194190c8e11ec0a981b3031a06940eb85a11eae1964250941b102e508c19a907083670314052809f2506506482d832d10fd054e0f980c50b7216cc1d48b0f20f2) (ReplayFast.packedGroup 6 0x1bca11ac20103fe223a115c22b046923360f38df510ca21443cd86c7025e1454974814707b600b403547319bc2291c5288115145908ae120822a8d37144c95984af058e1a6a115c22b1fc51bb634686be8dd31bb439886e89193233446485c891ff23fc48191f29fbf1b1c3754fd78982146a78bc5c91d9713048cd41b787121c1c3518726836b1d7436486e71146227443488310fd216540db81b508e6120c18c4ebf8e6a47e275ec33d12713ab622f8e989cfb2c4c58f8871162d39e60898aa09cef1c9c3d5c7ab02fd39d620e90a29cc31aa449c4e49872e0d248f14e45913e222c6e54e43872e38d61a4941c9b971a946e547998ac20efc08986a90f32051a6decdbd04ea0a1c805488397262da4089888325c938ce1c991a89c571d4c97283930d4a187a714c6e5224938961a4833f148d38763a2874d0de62c7a425c23f1f8113c63fe884b09e120ae3a986a3105509de8b58276909315841df84688f3313c442487989c331d940f2855b243a4b9270bc10f030538169d386e69beb1d742ca4df3a45e163a6f7c13b065137b611f8ed29bcf2034401840302a5379609885129bc737946f18ad09bcb04340878bf49bc7044c57c4de19bc24f245564de1821a043c5b64ddf825a1e6c44f814b049a4f0a6dcd37f2821347e9dd89d09a2b079c0f189b6901b34544068db91f9919de68f8fbb1d9e0bdc7b6415382a64b1207cc0f90cee1b1c5db4dcb8e4a1cd4373488d8c1622326dcc2f706163dca3e3c7c7090536ae6e882f51be5367e0e3853a9b330adc4ca4d9786920cd460d4d8d825e21c48d7814a9abb157c1cc91a881f3079c07c4d1b8c164492438c12f10e12cd658e8bcd068e2cd25bccf9f047e385a59ac35526212b6656c824d0482372a002c65500092b667db823f1c65271e30581ed01f127065ea8c1912230e3c38048898eca487485348858eba20ca441d1d519f921c61eb86c70a29219e5388c1915b20e54a0e483383ce4c3a416c7610b29203668a8ed29007346c76546778eb619da3edc35104b51f3e5b2838516f1185e5b28391155d17ae1c8870082232e0c5be84850e0103868f7811080df182c0374089857229ea002c5bb0112001413a828701c20954152900a81f31d844338594800b1f3c52c80f90b76001407094210f9e2f1c044825b0656095410881e70c2e0d345b985eb170a1d941d5812d0ffa1e6c3f588028f9f16ec00280e101f2096c19582552842203452b87cf0fb520362dd8089000a038407c825b0656095410894210c2e0d343e7880c9057158439648238ab62ed2406c1e50ec60eac3fe87eb0f361f6c5b88b83025a200e18982f319f91f6e24887008f9f0e0c9488b8e8f9b0954a21825a8787165443288610fd620a423983c317511cfe71d866f1c791c5e0f2810d0722454c0a446a181f6075a311c64725e9187e59a87fa8c270f5c88344818d9204b48c74465867a0cd45b243e7890a4be2130c647177903e62dd80050196038411480890b6a172c2d9874501f2119419584810c2e1b841a6825514b217ac5c2812d0c3e2f1c0f991df251246d4a1c82a5058a09843ea87db22fe220c30983e68c3f1d9493b461788ca16ec07085f3a88609522f5c38325224922240c0f90b76001406580e1045202242e5802f22ba1edc3ec82c484c71c5c43940f981f211d42dd8005018a098c43f44658b76096c07043e79bc607ec70e40f98b760014070808901be477c07c83c786ba120424b8ba486bb2e642428b90850317cc1f342638112038407c800484bf38f473e914081f30954065822901f203642da91b50b6650e410885cb0e8a0a9412f866f04c200bc8ae87b322fe40240fd911684c337b471481fb22fe1ecc8ae8029007a00e470b8db5079a128c280859e84bf16d48da81f70b960984488825f078e38947228e2b0c4e17b40fd87cd22fe1f3c40887b310e2457401e8e190bca185c10486a11c9109862da91b50b9638f4017915d0f6645fc13081fb1019098688f840321ed097e017915d0f661eec8bf878500d601347fa81fb21ed03e60658255045216d42e5821d054a354c40191311c6a43fc03cc02f1a86100c02687be800b022412f9301000901ce8c686e6800b0224070825f000a27445d3807308fa0982039c5cb01120384114825f000a03e41fb89d104aa084412d832b174e0a9410d8b8500e601e487e80cd0f661ed48bf8811050237b49dc8de3081e11746f040798112038412f80050b9603e412d82550422086c11483f713a20cac5d382a5170a01cc03c8d8d1cee350c3da88110c36492c30f42618b960224070825f000a03e412d82550422086c11483f713a20cac5d382a5170a01cc31180791ce901ce05d865b08ca45743d987b522fe20449fd8261019a39141e3861500e616ac13142618b0a39e475e81fb0c2a186c23885ab0bd61d7c416882f04c21fac39f835d06291e2e09d83268c4743f406687b31bce45fc14046138bda184a1e1d30b16f90d6e24b89ce80df1d6c0944005a2d2001432393e6800b1e8c114835b04aa0a9423d821b0366084412d832b07ee16142e5865b00de0f0c232915d0f661eec8bf87851c7a01ac002804d0c46103c7fa4465805e00d46cf43c38786500c2f283bd0f4611ec2e5865b01764f944e9875b0d921e2c3d9917f08ca402a3c5c20922ba1a9c01a8ebe88cb))))) (q (q (q (ReplayFast.packedGroup 6 0x7b410987ff0de621a435a859314a2155c52e42139e7e0cac523934f14b903b60248213262a0014332866311de19ec0f6882d10ca21843b0857f038208a432d88ff17761b3443980ed065a24e2076c6cd10a204c428a85130fd619e43a587010a864c7c95983830d1e120c07683590f8a2e343f0837d05a205841c88ac091ff227c2bf865b0d920cdc43987010dce1a7438c8543177919ee0f6882d10ca227c43087610afe070432d8921170e2e0436388730cf60cfca04467b8e021b9c38c8b888427012498a804903821d343b08a5b03da20b44328861113e084c195833727ba2922109ca5b0afe196c380892114921b2443986e70e322972024c049042619ec0e0800511fe241c23a83c704aa489c20b490783ce1d8441687dd90ca1fac3cd8235120e47cc23292fb03ce1d2ca08870107061f749f24907a5f6246448683350e0233f495982ef120d23fe10992fb036623fc197940491ff079c3d18485105a21943f5876128220b0c38089cb25660bbca024787898204e628f851b02720fc2312c6630cca00143a2874d28061894379467b8092084c47f80050f0e124433d47878f4612143c348ff86563cfa33dc23503ce1d8433186650cf604b4464d4110e961d143a686f30e020e0c3e785c90fbb1a3c35a8b8f22c237823e7c3bb076e146a33dc67b0e011e1e10981e70ec2198c33280050e8a1d340d98f3f025a0cac3799411280a044ca0186258d6a132e16188c8842707040fcc21b069a094a024c1e70ec224ac496862525f6012423a8675090a1e8c5d48b7d018a4f0c07188a3114a07bc434879f10022ad4911814702f2429a024c62512564bec49681e70ec215fc0e082290cc61994002865b105a504443288610fd607e45dd8b87119a0b0c38086cd256619e402487cf10e603a41ac87dd0efd07e631281e7105a219444f892b25f61d84496922d038208a43318665000a196c0fc80cb046a01243bf870122f2084c41986fd2785084e0f3890d16fa2e0426585c883f3079c4168865113e1fac42888610ec224b4a08857f036607e441986c928a64f0c70f80bf25fa3fe428a88730c0e3eac074867d0f8a21e43f082130d6118960e0892b0c4a24b43c38675090a2ea460488fe925b0d249b447878f0e1c04465c9390f9f0e4c5e847878cb60704114892b0a2207e431287611c6a23c433dc383046a03143a5874f121a185c3e781ef25c64b8413680db014a19620fcc9d303660ce40fc462592560d421f3cdb9278507e60f387610afe274c3d181b30d920f9c242812d105a20cca08886510c207e43e3804b005a227c41488730f0e11b403593c30dce19ec31288cb0efe181c30087b092570704490c21b04a9247655c85eb16dd132e33c8ff90995245e09d832923360f0e10183bb0d321722024c1e725f648b4a08802d00d60124026804b0785245610d918a91ff1d6c2428a4f02522df2478cc09106523be47788f10b912336495892d0b91206e48a89170b911e7648e89210b9112060c780b4881b1a3c37a4279866e4f0a0e0c00503824e2411a87450e9a23344948a59174e2c748f9806903ca0d1413c8b17177204bc0a5879d103610344818bb0881b0f5c23b83bf081909e652c8b1d068a07940348ba7179a3fc43af8d8d177209e42408b8484f30fdc11a892904f247ca466c2bf000a19940e083f711fe233458b83ed283e198c00291050cde194c8834b178e8a1d3437986fb0d1a466c1a748cd8ec6001447f941b03824fdc7f88349119a39f4260908323360d4a466d41b27ee0d240e08ff1000a19941fb8b15162e0d4c46683ed1fe92c5e1fb83cb077e419a466c1c1000a23fc9c483f704f31d3409d85210cc619943a6827907e2223c194801705aa09c234dd4351735150e36681310e961d3442887eb0d3507069c487450382150c8f88b9a8a874e240e0874523e250d20e0c1c10a8629645e388cd170a1d349c48005046a24a48f98b1d174e161458b8bcd0e8a240a58bc765068a079c32d86c91bbe1ff44328875239a488c38d8bce919b296458e8005271208d449491f3174e3b2c5dc812f166a1ad45b984790eca0d140f3922d2476504411f878386123f122a1c1c1000a150c15f87450e9a2c6c58988ff090a1e0c35a86f7869e1bda3c1cff7163d150e15f85428e130bdc7b74543a836070426c93890196001432d8b1b162623fc3b184850cf23b2c58b8543163e1ad470e454383ca0d2471a84cb9bea219444f88610afe04bc36388cd25fa504437588730f06173c38c83090ee907069c48235000a07042a1892914b22e9c5d88bc723e60d142658b8508f21c22587c1e7021e48bc90c4709825a1d940f38ffb16e5132e5e387651762079c062874b161e132c5b98bb9288e038a2a1c2bf0381132e3a7874d0276075c0a7919b095e1a642658329178239342a18861235221641c1852d24821c245c54b0f838e07bc55f92210ab22e2c8d482d5161d070632d8b1d146a2c6c5898b150ec60794242882d10c220a4802941920060f5423981c11ff9401658e8b13090a07943b1812d1ff9400e0f28e23162e04bc7fecb0b1ff70cf48de4ff9825e02fc97e84e528213fde51a8349161a514c5854ff587ee2c7ca0f8ff122093fce28d89189cfb2c5c73e884f8d8e213c44e86ea9fe3182c3088b1c972f2e7c92e8b969fdf0fd420a49038d6a) (ReplayFast.packedGroup 6 0x7040398a59124a24a48f987450e9a039c4818bcc81cf06cc5e389d1174e02ec492892923e603e45dc812f0d8e11f40738bce81f32e9c2c287450cb61d3407c84c10a3e2e1428d81c90d920f542cf85a30ad211d45e78bc108e61d4c38288768367249449491f30e8a1d3448181b28c471ad49f241b39a3e27440f18bcd03662ee4130c12f1bea219444f879b16e6389471a8147061213420d9cba71a3e274405d865b03c62f346fa8861105211cc1ea8925125247cc3a68fd680e701244e88bb114b201240f48b7302260cf40398bb9025e06cc0a3407380920704039874d16e60cf408981e906b22e14096814716e606ce3cd87fd269e2f3a039c04914b201245e681e3069201cc5dc812f0d8e06ca039c04906922e9c05d8005124a24a48f981c10452196c3a6851101f22e14039847d04c101ce0398bce84c304b43648261179e132e3a986a30dcd0986451889d10621fa423987c7063106ce5b9875f0221039e5d389271246196c5b98e2501cd01ce3a986a303662e1419c86c900e61a020d9c21b02761e2c194832b16e64b941c982c702261ff43f3830c8093001402481b304c2132c995874503e6167c2b4874d0cc608d421886550c46240c8f94623802a0ed4010892f016a188a265c1b304c2136431243dba1524c7484a4261836601243318665000a0f6ca1084cb0ca60f2c09c83ed0c7a0984527864514b918f602483db0996508452644cb80920f6c0d9800528420f2c33186530cca04e41f684cb04c204bc33d871907ae2eac31e8b6a8e330efc866467b97422ed4322c3d70c8e441a130cbad04c2205a265c4cb172904e63a29421046a19943a687cf23e604e434686f28c7b0cf40f287988a870cf41e344cb825e2e7c5b4833d11050f6e1ed940c89073cc43378f2e87b706cca0180050cca198c26587450e9a1bcca02868f022619449f385610c8e44f47989047282a50cc17690bc8367001402481b3284207cc11a86630e8a120c329854307b6182c31e43db8cc6194c3a2891307b647ca2a1c6630ca619943a28ba9119a4bcc83e8bd115820e6492e85670a862f0a31ec59f228215a43238431178a2eac20e911687b741f45cf864715660e642b383db0a8715a426290c302da0e92241c049036650842418b9d17660014331865307960efc23285278cde43a2241c005009206cca10848307962934305846514a1120e00281c1009206cca10865b0796120c3058465091a0d244908b7f111a191c5da4483a8422e4c5cf85610c8e38ac5b44465877e439a1edcb91172e2aca1ecc131281d0d7e427887083675034024874505861d8c4e983490366272c097835f280641f44ce9405078f07941ec435f8d8e04bc1a481e50ec60444a0241b3800a199433184cb009207043a680f913a606cc364812d069207943b182c30e8a0d44a028111280641f44ce8391074e4152088c1130d4e381207cc21b0276466c34c832880930704002804901f2149c52b835f0ec61994331879d07ee0f1c5db812f03ca2e940fc8b83066a1b34a0788570fde20043d092b30756044467e43c78ec619943a683590f0e2e0c0968335175e07940629449157a043c0a3879b0ffa0eac1c88b7086bf295c5e48921069207943b18b83025a0d7c451889d114a1e7c3f4880119fa387c1d5811185de2dc207cc0f900920fdc1e381c1000a04441ed8465018a0fdca248a2d148e0cb42f544658cc619943a2874d11de103452443db822203e411a80c500920fdc1e381c10cc61994002874d03ce20b4432879b10a20f6c0968465066a33f4a2484831bc2247435a854289070314a2486650e9a1e1c6f044659036172493583bb076e3fca1edc235018a0fdc1ed91f30906512423286170e01120e3a2874d081b086c1a6840d06450f6e0fc890c82231d8402483f7078e07040f6882d10ca227c08883db06be296a1edc9211491044602483f7078e07b44168865113e1d84495892d02221c04465835f8c1609e2088c1ed105a219444f865b125a2e1c088860b138e1ba438f8b8881f35034161804907ee0f1c0f6882d0e9a19940e084ab000a198c26588610fe220a407c835f036621b44008335280a4d3c9f3435f8f460fdc10d834d06b20c8c93d83ed13960b1c34782d504ba0f5c86791011386501483681bd05fa0d7a1acc21b069a1e2a07cc04907ee12ac1e38d1b13a501260e0800500921d8c29380f903f2295c232835917050f660868391233d0d6609681e516e203145d285850cca198c3ce865306b22edc36683d9028e044c5d786b509050f663cd87fd25ca2f2a1accb710e8a1d3437986b50d1a2ebc28f8bcb23ba044c0e481350ac23cc406d9361227903e60248a5700922e9423d8005038201243b1835917922edc1a481e50cca198c3ce867905862e9448d891f0452196c32980f90cde24841a8908481f31b1c09780f923221bac31e8645114621543cf8515028e0f641ed802d10de1de4035451384360ca444782d50eed120e32d85430ffa21d41d58bcb23ba1c641cc87050e362af45df856d228d0d66024874d000a199433181c101da2f241a4865306a20b46842866f2105084e364812d06920794432886110da1e6c3f5889f10e620040a3814b06320c5c13c83ab0226041c0258359042e1f0416840ed8436245a024c0ed00921d843318665000a1d143a6931511de)) (q (ReplayFast.packedGroup 6 0x31433287450e9a1d7c1a491f101da09e43e08c73189e47cc3c383ed191a21c41eb8d8d06be215c204880110fe0eac8c9828921a109e61a481e50cca1d341cb91e30ffa214413c91f30f0e0d241cb81e523c61fec44587fd113e21443af8465098a1b1c09785150dd6100c93b44c586920e5c0f291e30ff6222c3fe889f0ebe192c6e58bf888cb227c3258dcb17cd09e64a8895f10e21f3c4b640ed800a1d1402487e108da026c03982b523e21d7c0f282350cc619943a684c5079609e43e08c85189e47cc1df84650c1219e430184cb183a03b460581111919132e4ba897906921d7c09690e90512190c3e992770f5e1df437e427986921d7c0f2839723c61ff43fd889f111609e435184cb0e6a1584393427986920e5c0f291e30ff6222c3fe889f0fd621443cd87f90ebe08d433186650cb61d3461e896712ca31544b1887123e616143258c770cf2372c0768c130d9204b413c831710e64d3467e86030c121c0a262c34903ca2d845a6929323c61fec44592ff105511fe1e5864b102d026e236800500e61f8402487451ce211fc15b8a2903ca39243fd888b0ffe1ea43fe889f072e1314509907d0166269c2b3809b0302192c0ab8ebb0ad22872262c75f0d461c6c26589a70e6a07c48ca872688ff0d0ca2d4111825e1b1c1a1811088db1f841098049192e32643a98397069207941d587fd0ff6222c8ee889f0ea6372c60143c78d8e04bc9d386ea85a7192c88342bb8d461c6210bc10f1651084e0248213042e0ae4548421784260aec02487e114f62a0c23f846c8427012410992db0fc20b4c1e38d97042d0f1e93c832b042f244449c42138576012400283c70fc21f9411482170426122c1f3c479186d084e1a48235018a196c26282130cf247ca109c0cb07ce163410943e7981e0ce41f3421792421f92109c2132892219a109c1e71bea219444f875d0afe1b24a2992f910664f0c373805f042e18243e28e4304261dd21f3c3e7181d13162c68e35072a512447e43c785761634024915909563ebc68d945b0686244215dc66300921d3415d87ab018a1f841e38a910eba0ad452087db0a26038c06f8a71038e07bc048833714620e5491a91a9151a15042ac84c515091f6e23a846d94ce0cfc48843c78fc21eac06282bb0cc601243a6846d05a61f6c60d8d97025a24e43b2838f214e1ffc43487ef01c607bc1e38b068fdf079c23a85948fb7079c289893908ea0cf41c7923a87cf079c6fa8865113e1d74096930f07ce4be2236c7e10f560aec33180490e9a1f9423684750a261f6a236c58d12423d7c1a8846d13811f963f080491efa0d541248b47165a0e3ca20470381d21c0c3f24513818a038c06f81c90a251eae02487e11ce21f840248d990092516c1a187aa8fc30ae402447dd825a1b24a2847ab8092516c2c69163122103e62ac80f885771eac15d87e10fba2484002823523e6012415c894111ee257c23c846c8fc3001415d823523e61f5c02447dd8be61eaa3ebc2b912e510366fa86c71bd50aee02480050fae1f848f987dd081a1fbc15d8941067223da3f7c8d50672230a206c40d00911f764b982bb11d510363ee894111d223dc4af840d126d1f7615d88d511ba230c3ee88d08fc30ae415b88e68fbb1214a2947d78e9a1f548f982b9056e23a23eac20103fe080c96947c1857225ea3d5c005271208d48f987a3876e0ed420a42618eae09823d0c03f01691e7e07993608f3b077c1c883aa8f17155c719462583ca1d7c9a78561072618943fd8735111647e2167c12f0d8e07943af839923c649dc3fe8851113e0b3a073c1db01ce0eaa38dc10f03ca0e642b291e301cf1ff43ff879b0f52039a38cc12d0d92381233dc1c90a3d19163228aad070e2d9a322c391070a2ac20d9c757021a06ca31ec1d301c518961a492e50d4a4f52260c391137d11b63ae88f0883f130428f440d890e514a1ecc5651ced0c8e0918ef884c3079c08985571b8d0706257931a836b055c3d592ca8367157c07c414b83fe080c19141399fda466a07cc1db0b222194431879b0f4e039ea18814680e718a432940618d4e3bf2024c005038208a40248925125247cc03980cb058a1f543eb917900c2188c492892923e619e45d386650cb61d345e680e7178e50845cd8bcf0ea61e1c5dc8a5907ae11dc4938923069221c41af88530c12180c417886f083e11b2073ca59179a039c5dc812f03ce1d7406282611c4a2dcc23a83c727062afa073c1e7179a1d740628925125247cc5d38ecb170a04b419c86c901ce2e6c23f922d01f220ca073c339025a13040f3875d0452196c3a68fd70a3e07240718475081e50440da81030d3a1432030c1c10452012403980cb058a1f540028925125247cc5d3865b0e9a039c09c8bb9036629645d8942117360f5c0f980c5124e248c09781e5081a2e1419a86cd07b2214c42b882f0f42052c67e8061020e038c05e847508e5103610d834d06461a3c99741b394b22f1c3b28bb102722ee40f680c5124a24a48f987450e9a04bc2068b85066a2c3c55f81ef01c611d43ee859482732ec406286630cca1d341ac8a59170a04b419a813914b207944928bc70eca2c3c55f81ef119211d407140e7809229640248bcd038224845c281b303ca039a0d9c75f1799039e364812d00920d240738bb081f31bf49f040e782222dca039c049000a) (ReplayFast.packedGroup 6 0x20b45ef85149c3f1d842c94e1d893a12245f6488983da2222702c5e1275647926ffc6c50e9a0c6410882b09beb016c6fa46f58da61bd26fdc01127a5007e009801f016137ae6f5830b05ea3b826fac5fd07e137ce1b692ce9bd73b2417b8f669bc34a6c16e4ddf8bba4d526eecf371e26110478f40c98192089a6ecc6a31cc1375e14980b28d231a5434887509b970a649f84dc78bc60f3a6ddc63f230e36e606382ae9b331a2c34487509b2f046c08e922486c31fcc1b046cf8da21b3c2e44d8d8da61bca68fc1e325a1346e72582f71cc533f67b48f5099c71b4c2904717867a1c5a64bc3ed0f5617e43a84c23a696308a646c1730f560ac2645c7670b3d31c64dd82c316bd015602a83ee98470e146114c1da80a2dca4e4c9c918370b0c15b8bb0982b3ebc4e282c31735303651382b71799272650982b913911bae30586ea98130e3c1cb8be8921f243c48980268c1316fc3044bd180860f32407c3930eb2203c9724bc98c6a10c25e1c62b0ca124be3fe87f90fd61fc44978316977b04e48d94bbb8e821d24379407180e235ea5d6c7670b452eae2ef84e301d6465a5d4cbf50586277a117c1f7045e012c103d37b040d2e86026866f0b9a09342f68403277d2e5e0de84708b6316c4984857a972b178c3274b9189da1f425c7cc4b07322ba25c6c5d523812a3e2ef8a8e883f1b5c20f43598daa0d625c5c6d71fad2dd60178ce296df176487e4b698ece47c2294c5810a512cee7578b3b089e115c21e8e9496cf4394759844522292cee59d843f08a2436259dce9d08723a9a59acb3f09222cf258bc48d091611dc6354b13839e14ea583c4411d410c7618e8b1c95132a247334aff807a4dd2084cfd509220422571c4a101bd2b86096812f18292b4e2e98403009a0832558ca3506922c7a076c1e1021e03b218ec31d16252a4683b8dfd0816420a544cf8b088a3e32357c04b0d5d1f4672985df007a2b4a11cc7d100d508de2ed8fcc84673bcc77e84e11ded08b6119822d1ba236ec11c8dc0845b08dc122822d1bb908de5448dfe846708cc127823704863d32547c5d70ba23f2a546c5d30bb2177c8774a898462375a53cca7909da138c83f4a79a0d6139483049a7845e269a527c01127b51ac633e86b0943b28747068dc30462376250eca1d1f2a08ec7a14a1d845e091c7ed49c7810202d24e1cb3f08f62cea4e0cb75138208ec1238f4893833edc1178fe0934f012c106497b8bb217347e047bf9da2050c7c1420d805e1efc10648ef840623ba474c69911d125e613b804892eb24b4a138a5a92e707b40f28a7892db45546244967a17e1b9485d40dd8392074c06e496581fe14324b1c26702c20e741bf41598a9e0562296c70502ae154c29646a18e96059435083809153031495447f591521fd41b2495fa5aa15da427c167109d1d762bb850e8c3f0e4c30f879c89a31d7490d84d0928318c421849379c3e24be0dd8362915b45b486b88ad08be116c86c492b8ad6473a0acc759071205649229344924f1a9449392e492530e44781461f8ace187a493d3cd0dd124969e68f4a92473a040668dfa829301940a4491f8aca490a48ec7f12545246e32393448427084c1b249198ad649320c2c10d0309245e12d831f04a9243623e8c6a920f3afc7a54903860a3ca247fd0771c5244a247ec6290c9d23de778901105e63de2478c1ed072648ea477c6a1004d10363ae840c91d74f1423548e981fe1352140c281067a0cfc4cb428192720d244c1405180a20a023c0c78107260e644cf478193520e444f5406d8f0201b246ed0db224e110c88548d581ea141a468c013003e02ba3e0ce2f0f8241da466c6751e75232e00693768e9f41bc84183fb20c51a863a780f70d4123263b183aa9187466c1a848a58ebe0eaa451d03d05da3eea446cf8f20420bd485a4313825a0c4a441c647228d17d62fa83f490ef42cc33790b090eb45e410c484f909e14fa438c6472339219e76a82f71ee9215e34782de90a70bd477647718ebe1dc2427c53d098e15ea419c5ed02e120bea1987d389060bcc3e9482b809a206e01787ca902f00bc3df82068fdf1fbc40b840b07fe388240bce3b080244123f7ce2f21f2100c89247e5a89a19d433891408fc315742a28afe8fb750ac401815307fa43ac17a902c8faf42ec84784091c111f4e822866f208d1f1671790db081244923e0c1431e451ebe90084a28f5717d41f64787839250023becfa71b9a100c7e047758f9e4c3238dc38507220e4c571463d839218f21e1c68f07851c66100829e8e071d7c3b18c4c830b0e443ce8b2f03091b9e605839915a105f60ef83910f3a2cbc0be46798cf22b441c38bdc8cf30e441c28ae08c870e041d146138c6210d203fc08100fe075a304c05507e1120604084808c070b249594513830e02d2265c1c71819131631891b488ff4c6c257933088db03d408f43c387861432232c4091b350d7e0e8838085a70d242ae91a8859f0d24167427986921c6a109d173268903b62ac8df281370124002821301361f8454782b7132a508453d88f511ee47cc332874d00e62a4c076878715120fb416940eda84229ec23f8a8481371f843328049000a1d34039846d013608d407687d718e2326c8f99421189a09e43c38c8b07da192c3094279a842313423f8c8281db001402487e100e611b404d81e5046a))) (q (q (ReplayFast.packedGroup 6 0x2fb40e78a81021a14fc29d8d8d0a0620da090c57f0b0a127c57980290d3a1ce40df81b90e66314c6378bed123e2a0206ec5830afe161462d8ecb0052037409081cf0d7e1a34344851e82433b2c2c285810afe318c4ad89590b06316c2b6809507d21c2c1f5853f0242003c06e802917fe10d21f5c02901ba3b2c37641218b0a15fc06e8c531d961604631895b12b2160c62d856d012a0fa438583eb093e2bcc0148b8b0d1a13342e48027085e14f4540812126a2333a5c5c5850b0215fc631858318b625644ad8ecb0ada02541f4870b01ba127c2bd853a916f32e46638d4081bb3b2c2c285810afe318c4ad89590b06316c2b6809507d21c2c1f58029097e037427f83c50a7605ae0b58d1c81bb025423a8418812b15fc2c28c351cee02547798028812b15fc2c28c351d96160c62d858118c600a423a84bf09fe455c8c980dd012a4ae496a456d8b0a15fc2b68c65186915b623a8416893f127c2df8eae893f15b45c585850afe1604631849f18de15040b18ecb12b625642c18c5b00521a7439c87330e161724346828f233646d48c38c11150232e48f58723184a22dc40081b90e660cd41c483aa8adb15fc2c2858118c6127c2b68ecb00523d4e2e086c09d5f16142bf80290b02318c24f8ecb0ada1b0265cc45719712e2e76585850b0215fc631849f0ada0f4c00780291de64dc44ad895908ea2e2c3858cb50c7e432c1474cb59d5e35f25c5c5850afe160c62d83e9082d127e7af8ecb0b0a15fc4ad89590b06316c2c08c63093e464c02083d31b4a2e2c1f4870a893f00a47af917b0b0a15fc2c08c6302c63b2c4ad89590b06316c39c81bf03721ccc0d48d5b03de456465a92150e16369424f4cb5996a058c4ad89591ea216f436d8f529ebf00a42c285810afe318c65a81631d96256c4ac8ef71ea216f49cf4f53835e3d4c612839d0cad3d4e31d869d035e356c1c18a8118de1c9445588b70fe220041b183ab058e0cac19a832518213d463858d8d0a7932e62278cb89e9b4abc39346718ce228244524f4987323cea537c1f30b390cde1a4833714dd3cee3938bf11149361629d81c70b390d2e308834a999f043c41b4cb58d161a346b948378052336c22b844f196a4dc4667449f893e20dc6c24f1f82da1c4c1be491f8736247a0c2c33d03093bf61cc891e998f11446634ef79dee3bf2789c9b7092a2d6277ecd3d089e361248fc565255a247a77bc44d08a635021e8c5e507a2004c2e44ef38bca0f2a6c6c3b90bc23632765c0290bca39c669c80290bc239c26afcecb1abe10e46a04ecb887a113c6974ec98ad24b540e4859c9b134fa461f4d1d82ce009a662ce811ae932ee0078d88971712fc5c592ed0a3a1d2436d81cf0cb21724217853e98cb351c2008ca8971b4cd428f467b975a1b4c33d4893a47a0eaa443ca0b05863192014c0291af120d60b692728e171c2c38785c8869701a41a5473d80860f421a5c34b0e7920262ed88088e7b1cf40dc81c30e66463a326c6a318dd127e229845707a6010466240298052113c69c88871a3a32ec014866d0c9a36042c2857f087a359c6aa923319ae139473e883f107a20d4449849f171a115c0658d2519820694759c041010a02ba68ec029089e193469c845308ae35d466084f322a12bfe1ef8ca2805300a46be8aff1a3a47246604d1d9b021934759923309e6136466b8d671cfa211c68e8ca898bf16142c1857f18be316c75fc7670b353ace6ba8cc108764e946aa4aff8052193457f923308aa35d257fc0291b02115475984d9195235d46768cd709e632fc57f8d669d6700a46be864d07a610fc007863f1aa93a062758cd69b1b18b42e44d299cfa211c68ecced0f7a32fa57fd37d1cf920de22a8cc6805332ec69c8d7d1b02173c75984391aaa11442268cc1010a00a457f84ed0b9e10e46aa8085005218b46ba93731a3a3a04675803f03420c1c05780cb106d2bfe14c82731b1a33c457f8d289b1b18b413993731a3a33ac57fc30715fd00a62e785850afe13844048e7d005200f401d883f19e2332441a81a10cea36340574eb38c9a10e4329862d1aa9390e2c2858100fa189c2164d8d8196127a326c64d1af232ee2058ca8910f114c6ba464d997636043268d7890771d9c6c6464d8b9616d4721864d1d6520e61ef8d468c9b19b40208ced04820a1c75f883b106a20e43de88871102082430d91db0d4a16ac3264ebf8b0a15fc24f8453087a032c6ba8d55010a46c49b980af0ada359c2b581a118fe139466b4eb38bc635f2757c4571981390e6768e4319813a862b58d6c9c8716142bf86751ea6034472148378b0a15fc33a82410506127c41b82089a4709cc0594cbb9a7232ec2268d74997f0c2c5ba4cbb99da360473b85b70b6a172c01e85e71012114421c8655197e0c1c1858cbb1a3b0a6468e93731a4532fe32a82730872172c01e88090b6e16d457f84ed19823a847404cbb997e32ec65a4e8199a64dcc66a4cbb9d0232ea753c4e71ae93a8626c84e71aea359c9098d549d0313dc909480989c20f044048e7d8b02160c33e84b49cef34e42028d789ce3113c6be4e63a70a39321efc5850b060f7a730c8091c9b16042c180eb096d392e8c1935a9c9301341f04e43893e20de41b87b69c67006411082da9c53177c9ec47cb805e02d4057827301961f2a5efc7b310f6350c32493b88a2b) (ReplayFast.packedGroup 6 0x303615e8b2c944f31c415f82bd144d274e60682b913a5347650982bd16992cee8c38b3a999f0e645404877a2b621da5eac74b055929c65ea833d14e1331e79884ed228932e675884e11d7132d67688fbf01ea4842634c5f90da60fd2633c57b0aee14c4286484f909e15da62fc5032829317676982ef1ee5221e2e0888687d30edc1f48f168183030421a4c519b7e02d2612c2a101060a72211c5df0845092e125823d1f8130463b386d30df52ffe06282b084ff0f3413f83ca93571b4c28f406380c62ffc4d5806913012ffe03380651469018e58889c500c6293236fc6df1bdd22de45b8fa297bf1c441c0488784d647d23c8c887244d1ac63c8935a8cf713d45ff408d805619ea043c0870865002e22e902d08be002c0468ee917a21404821408d889640dc0058ee908be410c8bd92330a02172c2da85b7242641141fb86b1075e112c2f6903f20923dbc6f88c110cfa091c0468bdf23723f9a358c00b0896117c3588c2500663b8c4999032984b40e477289338a022f42019d3df079e0034007938707e1002e00580330d6331746284033889624cc007800b079e40dc9ef903080173dbc612800b18ce13cc1d784d903ee0c2c44d87b30f7220f443c8c5f208203ac33e80330d620f7425c4c5f875e17b481f86b18baa19f49cc86b0984b002c63384ff209124ce005845f1266314481f8df1184a013400584d908be410c7b784ff00664122612d031184a16d42de840f079e00341f84c5d881e40c2499c4f3208500ce07583b3006607dc185889b12664ec43d9400b801600441e985b5003a3092628c4572075002e22b903b18be31440058df1081e31748224c658bca1b0262ec0331ede40fc63290308017040c31d809107963bcc1e6800b207d3146628844b08be3172633c45f2085317e628844b08be31746f8803308ae3dbc81d903f03ee0a441d980eb09ca41247799045081e350c62f903098cb07dc1488d43076603ac62fc04d00f21ecc049876a98bb40dc5d2904298a317042db83d3001e30962258c11886a40da5ffc68d174b14c426a4b8d85ea0c1c1858ede97172e2c179830520552e2e78582ed1ddd2bd610d82b095e7431427690908dd71b1c375491d8ace496c0aa863b0f4a247414e415582aa0e340c048c18aa62302578c5b51ea501e6123807895df0afc16189bc958b44ec337913c95031c6c5624a7d8c5a4e7a53cc273074129d60388d988b17162c94e42e3a5360b8a505c5b70c9d04ee09d86df23660ca44d1c21b06a9258627f895b8bca0f4a4abc1ef035525561aa8326926f1cd41b1491b8eaa246a48fc04b0ba210248ec449f8b6616fc360438b8716127a47dc6d50df508ce53c823291e7174c10447198b761c6245bcdeb205e0bcc78a47898bbe174c83342379f3a174411b409d806a083c3c4809c8bb717442ed91428b7717142dd864e915f170c2dc864e910f466c8ba48378daa0c92376cb85066a296235fcf3121d2138c89b468983ca07a44c9467b819a2e82338c4911749168e3ac833f23c61ff472287fa8b3b03ac272867d0975166e2f1936c8b330104057457d8ba6091c6a1929927d515b65208aa7021a2cb224fc33105921b24383849f113a3d2a24fc7e90fe224da1f5c16303e215ac0d543378a9a22ba0a3c6d30a35048608981e7028d037635b86b50b9102563328750805302540148475066e0fac06e85e50b3a166c0e38767024210be34684f90d71037623a809507d63a8401487390b0a06fc0dc87330b0615a406e849f15dd037601483370bca02541f5856907a6003c23a842f0b4603743a187410b821a3421a8b8c885f0cdc01485e5012a0fac2b483d30026003c7799371076a15f40e381c90b32485465a870b0c7e14fc34693510b921b4c314875087d70cdc014842f09fe11d439981b9037e16042c28739012a4dc434e8c690ada2eb49d68cb4866f11d404a80290d3a1ce42c28581037e06e4399858307d631642178c690ada2eb4633833700524eb433843378a821a7497384f523362bc419b8f488ce3357c8e888b68adb07c457881f3141615041cc80971e9910be2c2858108ea02542ce81f3110d0fae7388475012a3a8473b80290e7216140df81b90e66160c21785bf01ba0fac0e4856d15de4854572456d80521a7439c8585037e06e4399856d097e48546188c391dfa29d22b6c475012a00a434e87390b0a06fc0dc87330b06318453e83991dfa31442b48c5f069219c462e442f88ea025475080290e7216140df81b90e66160c217868b0d1a15b4577849f0ad236122b6c0290d12025423a8ec90ad9127e6308c510d3a127a2b6c0290d121a3434585c108ea025433d851f039e14fc8da93ad116d10be23a809500521a7439c8585037e06e4399858301ba07c41f5842f12ae258447d88f3097e3bf44aa442f88ea160c39981b9037e161439c8029012a0fac1dd80dd038e1c2c2e4842f0ad23d4477b442f88ea160c39981b9037e161439c8029012a0fac06e869d0afa1ae43b3859b0a6210bc6af86290ea21b4c6288c61093f3bf453e442f812a07c40f985851346125457a43eb81ba07c40e3869d024215a435c867b18a2318453e8efd15dd048629d87410b3503762ce8bad0ad21ae204acecb0b0a16042bf8c6312b625642c18c5b0ada02541f4870b093e2bcc01480dd0da6048425f86b525aa)) (q (ReplayFast.packedGroup 6 0x548f9493b802a49ba49bc01523e922fe00a88be921f00548e348f5802a45da32cc0150cb1009e00a80268b9300542e447238a9e198432387550e0a170c45a8722862f1ff43fc87eb0fe20c5a476d187086625046dc48e79a3639ca472c2a5053e25e2142c285050e3a72471c67f121d0f0e2db83c28a13153c28448e187063dda375c75b0dd500f601e8e2891bf00f47f3468983da1a2241ac083106900ce207803291af00a469948d380523592468c0291a09233e0148ce88fbb00a46a747d580523582312c015003e489230fc7590c3d0f0e2df83c286630cc43ee4529962e25b20c2c1e503090d7e1a1862483670e6c0d941b78eb206da187c349061d08d61238ad2845f154c96641eb805e08ba098c0291a41007e00f8131046a2342098c01f0262080c0ff8201046a4d1c155874d0e9607440e987d5070207b446981eb11da233c470832d1112151c2ab88df25aa238a0f5c8d7071223b2098c01f06be0b0c4ae8131071225da098c0bb03d607fc100934705561d3432d874b03a2074c3ea893f02620cd447a41318eca429c44487ff0a8220c4239847107aa106c290853d12d625bc36681310a510d7e161820303fe08049a382ab0e960d7c4a2401f803e25c411a82c311c9234646888e7090e2572468c01f126e23444724937803e1274244895891b73db47c082e91d9d234624288da84ef1c1c2a7841d24a9007e11a8201268e007c46885bb04ed007e3a291cf040216ec00f827784ee1c64024401f84024e4c00f493189222222482d0c51f260bd48124317926e0c5a397c16d12091cb60f8856f03511cae396872f0e55244e0d0808524cd17fe36885fe921f0bd46ef490584060804389838091c3234c46788ed11ae4d2447048f98af614e246ec8dd07260e4457d48dd97ee0e6456548d99a3a0b0c15f89b291833b2476548af892a11ec4c54891802a1ad435b922a906b0a4c6f944b18d9a12c2193c6d5064d16463ab85908f9f24ec85490950882430a258c4b11bc91e960f394108f473b0476c82f51db51c6e0628af48b8f072c93045c390621fdc23d841d172e491a2dcc349120116be22290aa8a4b0e649668b2f25c9142620e8890897b1c143ac872687770bcc78143b98b06160425e43b783ee17643109317041d0ed618383051e650096667871a80374bd400d90d508963a62010cb670f9e43542248e988037110c7fa4015876e0ed40708015076a1e8c4a88953115e191c87440159fe61e8c012801b004200541dc890f057225421dcc2730a1224141148ff30f46254c29283bb106a253c1c48e6b0a820ee21ddcff30f46254c29282730a122414114854f07720e4c49843b9876a0ee41dd8f91214a42dc85c85df1d1e068472284e31e051496284890504523fcc3d18021076a00541db83b911f20e647c8909b1c1242942ef804d0f963a3a284cff30f460e0c2d788350a4a024428488f903be055c2a8818112a61e943ac88c110b2110c44845258f463fcc2d788350a4a250c4828229076a0ee43e78b670b72244c1ce857909b222bc7b38be08b7316e42e182730cae45a22d7cff30f4616bc47c83b5077214243e78b670b8e37aa3e7c44108b63a8a2e3c5df1fe61e8c2d788f906ae241411485c714f239122e3c1a30b8e16e426c86c11e5514261da83bb033e0694284894b1fc23dba2d7c021002a0ee40b787cf1b3616bc05747cf82de24141148ff30f46171c2dc8021002a0eec2d788d9015e0adc0668e6d0bbe391426c86c1197116be0b78357073e1e8c7f989470b0a031448283b507723fdc91b888f12a221fc3a6865b0e8a086c3b1847b01220a643e7893d11ba253425186cd240215042d787a5269a254a7fbc0c50f460a4c43f49059fe61e8c48282bf12a1366e71384451b353fd622e8ea29fe70edc1da80e09fcf177c8ae4fe187720eec22084db22253cae1da83bb171b3cac8758f3309c644e25c5cb8d17153f6e19082269faf1d34156483587720eec4a18835129d3f567e482f320953ede221910c82ab025c0aa4faf84ce0a6a7d6d13321ca138489f4f6f876a0eec89990e509c63cb2735c163256d39a61838f6e8d070e24383868297c339ac734471b95021c6c5f04faba0f63eec17c90b48fe71fcc48043618e0e0d827d1cf091f2e0c2c8644f779eee0c1c5c54f779eee3b5c1788ec29eef0bbc1848f769d1f423c2228e8e9cef099c73b47178eb21c5a7d0cbdd18160e24444495f92be15ea109c38d04253e7e34884d49f1b1d9c37d4f7d8a661c526f5cfad088a39b245bcdeb116d3dd60f98bac9ee72bbc5b046298c5218ac3a84f698b664eba7b3c5df1c893d7e9c4809b17fd30367af8c0c9d930afc7644c0d981a279a774cf331da20bd47744f5f857e0b0c4d64f5386020be485f4f51857a28a2653d1f3194e1722518cde3146204545334ecb9d9629027a5d1291e46442c7d9842b1ffd2ac61258ab09e9318a431792369e2f42ec1208f909dfb125423d8a0c9adb06846b64ef793a24eec5e34ee38c263b8a777c5b527393b9607f919a9dc7461c1564edf8ece493a6afc26b053929c653883351abd3b2e15e89949d9325fc1618a409d63130c757c135135539de1d182a09ce31a3426a4a8fa30e0aba546ca8d151e3e842e68f9e9c8b00f494083c09be33f043728fc49bdf4fd48a04d858e86147a6afc32d14cd) (q (ReplayFast.packedGroup 6 0x3a624b3c96720a935de26589569acb359474649c7938e4a326b4d1870035359606880cd1c0d358e2fd8fda91f3489c20a457391f215ca699c22702be23d40ea454984223ea46248d3314f62bac10d825b0eca303c19583ab025a1ff43ff8b0f0fd61ea461e931f1bfe152462192d5188d35860e881cb0355355e1cb839515d9353e6df938c8337066c0c781d49a930e5c1ca8afa851300b45d0408181b20202141cd0105060a247c84623927a188c1e94d3b997a3b3a699c39515d5020601f83b3010221624d1c9a306a10a0e14382831a0242f232bc5e10cad34c68eb84149a4f41741858ef09a4303cc2094d1d9c12102485d4d1b85722cb2653cca72169344602092c29a1312942e44d0586063e62058c07f01613406139865485130a247e14cfb81e6009a67bc1570e0a3d32677c5e509f24d7a4d2c9a519de260c08a897c99df043c089899e934b26344ef810d134933a60e9810099b305ac29d4ccf8e1614da661c0f7027932f617f83031f7532e602482b0995703dc0ea4ca786163c0264bc30b217d104e20982de97c31c2c29e4b979dd22e461858a3b85e641224d9c9b305fe0b9c77349b39dea0bcc80949a79e463ecc179903a92df13e4779495da3d2037a49fc1330201249e81a837a917f0d3493d48bd83de0f22136cb8b12de3b1a07cc113067a1d941c880f882d309b40b4928b055d22862f1801490bf08fc1208e4690bb145c299853503ae01646a9485980ae014c0ea40ff81fe1a649f644238812091c211480786e20752338c47b0ce11f8e28193608f7f147c09a81248f3f0cb4853414583be0cf40a246918d2250f45cd475186162e42348c6491eb519fe21a84330c6a14ea1d9c0d9076518a627e93ce8bf317e41f840718f7e373202cc07100b1189e0388de08b1301c4314458780e23e7a171c07105c50256038809480ff01c403f457180e21a42252c0711b3110fe0388c96818701c4061441380e24a6a1f2c07125bd0f2603892e2876701c449f42a980e24bda13dc071055108c6038920a841b01c445f41fd80e246220f5c0712301075e038875083ab01c40eb41cd80e2061c8c4407183aa073410680e3046208342098d3b1ac632ac677802f03ee01c40fe8d77114215c41f28d831ad217741d9867d0792330c0208e511b2a355c280843d19b235fc0758dcb12ba349c684862700fa217c13d87b303d61ec43b583dd19f50f262c48457087e35fc1e48d568827358c3f18cab19de01c41de85df08260f5467d89a7019e1294661420d841a22f22bac7b510224ee2106c231195633bc03880cb041a216411a8d7a841b032c3f18cab19de01c42ef89a719f6013410642318fc632ac67782311af5083611f820c894b162421c8806846301c42c38927048e174c10680cb09490856280941480e30854688807119b203cc3cf81fd1aee068c23591ba80e301c46c1830b19dd01c66778d7b046201c469d8409195501c60388d3a846307f46bb821509fe1794360868f1a2101c60388d7b046221742ba81fd1aee446c6b484e30cfe3d9a42ec85d0f3d15d63cf81fd1aee15d466c479f936607f46bb879f0a06349c51d8cee8f3f08540fe8d7719de2e5c67b8cd91a221e7c6614b97860a349a51dc30519b126ce6c18d27060e33ba437c03707811e9600e8270842b08541768cee842b08543d2485d83fa35dc2c38589034a15da3d2cd270f4a3362410c00d25611e960fe8d770aea33bc17a8d828eff0cb44c2477986760cf451d47378a8e2a8a342c0351bbd12968ac84a48cff3d3c66145f183ca26ca213c12f0f4908561798cee83fb17c46ab84411a7617c46ab843b03fa358c2c384a3081e35220feccab07aa1cdc2f88d57089210ec6bd840303fa01c410a8427197a105c8f44427805a08ec201804d0b0e12a4065933c83fb0f5439b85e31af607f466c9015082e161c25480cb19de01e4139885d104107f66bd8403009a1cdc2f88d57089210ec2a0802d02060ec487685871ac6330c6c184a92392173c065850b0d0a0934688806b03fa19fc074877f0ef221bc213876a8e6f17c46ab84471afd17c62f88736924f012c0268cfa90b335242078d3a9043342413a8cee8e6f16248e88d7f08be330a297c157083a118c410882910b211c439b852e90cf0d0c493485390ce0c2c4294b67867e1a94323861e95eb1d642b3809703092b4e2ad8888822f045c09a851c9597156c2a78bfa94f30c2c76e49b3825e46b2117c157045d25e627f841892d7154c4b5415583ba159c0aa4977860224e202cc0591a6125c63b0923e92df3e6417b8f648bd712442f5496d8156028c32c496b82ae470c1b5c36b120125760418d008daf09042e9802f009a034c9fe93bc822f146c71186d705bd001e2ee8301048a48349a9820880030004003811692a74ed41f144bb81d612ea289ce3d21d2101c893436f86de0e8a040c0810a25170e2a786610b8525463aa86472595081e0fb82068c3715a42cf81c925a9186602180f509f604922d2c61b0b4a1862264c4c90d1e0402492c33f124a4d3a4a7c33b0bd5005600a8ca6929b005495d4887802a221a06ec01501b90f4600a83d08e170054385416b802a05aa4a5c0151b2d251e00a92a482bf00540af46cf802a1b3a4a2c01524e923be00a88ee8d8700543614943802a4cb24a0c015245524fe00a91a6927b) (ReplayFast.packedGroup 6 0x38a614f8367054138968c3829e964f1de45934e0d8af615dc29a850c98970c1c176904897c31d4c79d4945829625125edc53f09e62f8259ec8a907452b7e0c28b2a92ab25544448b3c953b2a741cc8b40908b2b7c422839117b52b7e4228ade983f158c2b38c80971f059449d4b2f83ca0e4c4494ae98712224a4b9cc4b1876307c4b98be50e0e1aa450448938eb2224a46ed0a5217a110c847418398962ba45c789010ace2cbc0c147f398962ba43f988dc9a07340c7818f9105e6408a703d0bb1f22382411a909a94131d6450491e291bb2ba41b28c1e899f23742674d8f9b1e382a701c025235137fe32c851e9bef44ec7df910300f238e26f9cac707322fa26c7d0c11f2615f484e4d7b847e3f1a010c29b230e008221ccd7b1b1e10e26f5ce251f35365e1a48ebc8b17162c0eb4b77849e365a556caad16ed357652b8a5d1aba28b22d1c3930b45365e6cb8b709bd31a34080436986d20b72045c08b0865379e04f80a5004d37964118bae9bc309341208dcc917b0e9c45e83a09bbf0e643804dcb868a0ccc5244aad87322ab26deca5d073228b25cfcb9f07322aca127c39307222b0a122cdb9048a3e541218e0c848b09141278dc29b7341647bc82471bed120602084809b2f2ddc6ae8aac961b28d419a8b0c9b174cc426982d4876f0ec41db48238aaa208a5f8c7590e4a2fc49724d7ba1ba363c74d495596822cf42af8a9c8a27144c4aa4d4f9f26382c12390c09a67073c04788f488ab0e3c1cb8ad4889b156c699437b86fe0594209837a8877115421d844d1d2934ee287850d032214d42bb4d338ace2a92691c33b068e24e268dc1eb05521432688ce8b08964592680c6df1bea388a673ca37067e290a65ece3d22823f0c11a910695030e545404bab958e15745f24b97928649fa518cd3b197a0c0479449c791ea0d3a3edc803116e054c3ed9428928f12942b8850c8287050c5d549278882446237bcee5236517de36786f2887310e4752439f813e251a16ac7131eb10a0e2f08eef0ca1089e6f18a311509026e8cd83f48113036406b81d48107128453740058136020c044801f050609cc9c492370e96001449e83a105aa249a061c2ad055e014c113409b811251540418089003e0a0c13980c5246e223c2fb874d0e8a001404d800d00ae24f437b839f0186063493f46f78dee05844e346f7a3d61bda477cf891ec60bdc76242b5a0fa12a213ac0a51a65020e044827327120314477927f010609cc044938911de029400f81ef018a0a0c0c681d511ea2e5c13a827301124e2406282b1069e3cfa13ac08304e602249c488ef014a007c0f780c5050606340ea865911ea067c680885919860ad41a7824919ce09d4663c64925fd09d67c382751df52e5e1398089271223bc9c58083014a007c0f780c5050606340ea865911ea067c41a8f5f22ea21641138f57198616cc2df87690d760ad42508de71f51275e71e90e908124502488c4191be923be1418273074d0ad615a8d1a85a70a8c1944231955629145b182d316b9089e1188226822f06c408b470d8c561c342e4458b8b161b6c2e447099dd22e5c3848fc4919b260c19a89d6910313b475c46dd86da0e82267cbf715a62fca16cc2d907021c4c26746d982261aa479946658552480a311ca85066a304a2a4c4ed09d64392289c6dd0db21722143c491050d0ece00f86650cc603749f2428b8c6a075a143c4931f710226680916904aa022468082730f9a348c1d98c15051634441398c150506069499484ad050d0ece14180890f9a348c0d29329095202243e683b30082007c139938d1b7e001431143b38506348c0d2932926650a1ea2b82870a250ae699f86f8850b1d9c2d0427585e64062044c2551a02022414583f7043a096c141827304ea1f348b482a5018a007c0208083106a009c2e5828503de067c0d283cd0552142a145c3f71bea36f2142c041260d09d604483f704aa08740628d01003e0a0c139827501c205cc1428dbf074e07bc4a342859cde362c204828505164e42071ccc721d1022612a821d018a3404141827301121d2c15288e501c601041d083a7124e07bc15c40e384aa340404488e5012209cc152874b043a031414180e301b20e841d38927014a0ae604f88ee81c70314071863d23be4e2c20c81d9119902266809169011201041419237106a36fc12d832b04aa087410d822904e60d442e582b928424a1499580b48573007c6df8041004e0a0c91b80c504e6152423a80d9076602d4a1b82a9034a075428580f7250a103c15c454984e615222e5c6ef0de2075a15cc28304e6010405a81a50dc2032c28583d30b960ae40a98803101a01349f588810f0a01ac0168ee885730a0c1c182b9038915260208d4e81130a0c91b82550436096c680827301120d4441a801f0ece075c90086ef034a179c1cf826f0d9d022612a821d04b634041418dbf01220cac1398db91af6022423a8910811302246cb81e7018a18f49c587e50a9136e6062801f0832105406c9227128e0e9a6cdcdcd1f8210247ce427587ee0a946a9942b04ea37a26ccc62f0b91365e15c8c489b2b12444f24d8382ae483a6bfc76718d21bca488c2b9122231226bdc2b917cd233615c85488803233444243ff880238341ff8e06880335ec84f8401216135ee6bd83ff87fe102c7014d7b88064262232ceb508ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec7dc475f8ebe1d5c3b08c9a91470e1456d4679892219e243ad15d1ece1ecc8498fd910ea3802446ce671ece3a223d7c7af094d11462288e848b5f16bc7494637914622320cbd1590c6d062e0cb818b03a93b4e5f3849513b53b3e18283071e293a1e00793628d2b1a547be48e191c232124fccc3d058627e261dcc3b21713a167c5901d05ea425a73fd2bf22e21a5c9704c6fa11a3d9c7c7437583aa0dd46374e6991ea0ca22edc5db0bba174c8784e158892116c31f908a9be700647324d4f9a9e35967c98f672121355e9818b6095f7158c2b08aaa92073eb457d84e712052bee57d90ea987742fc273908e8b171d0c2c54af395e63c12595cacb180d2b9e0b1853885832ca45fa82c113bd24165738904964f3b4c1848fcc90df176c4374b258a1a06c413648a3964e228a573cb2b1f920bb482542f195ce2c941788e68964b41241768fc495cf42fc81182f51f21162e3a4874d0b15282607d82de8bd730f461d85eb15cd240e26e90e28c6f18dc5044413a7ca104c13647a584da06c45c6463792063eec1848ece8c6b18d48da4373964a0e1c54c42e38c6e0dcc3d282e29a671c2c29f4955953a2552693cd6501a2034c6c84cb9804a42ba519c39514651dfe3bf88cc994f46ac7414bd784b2018a5cfcd57173d2f260028cb8880f1b442034b23945a0cd45574a33872e28ca440c8811cad2c460d0926695db2bb46f94b0d83a634ca403c1cb129606a231cc639100e116c22e9088900f3a1c22c8e848e6f4b841468bc88abf330c40345198abe1cda28bc50d0a32145a558c0ab0146251231cd06920ca117c73f433b85aa15da199c3330675183631c915c863b178c80a406395620c743b386f911f62c8c3068005161a018c74b9200956309240028b2315622c42306cbd7063a0014306876711f647b437d8b0d0da610fc3a7869a8c1b0014558860c97af0c745eb8418963b3d5458e4b23863a2c8c5ebc4a127112c8e18e91df27112c7e2f18b1e86770cec59149b193620b0c59f49239ece41423e2cd27194d18366fe908320c61024306440b97ae248a203c6d307e510163e284071c76101470a44078816101c8734ecb8886445228bc50d0a1e145c4af4ebd90b2379a614c791082d1ace0f5914e8d5b1acc2d486ac94bf0c1c829431d9d7a0014614831c94730be4781433b867a28e2173c2e70602412218ecb1b16162c841c9831d0e010cce19d83450666297a75ec00518524c4274bc5e5163f13fc1e545fba33645d428d851d0bf63d5a588cb1f16223fc48414d279ea63e4417e8fc499fb349c7bc4ca79f064154183908698df03ec1704c299d960cec75e4b9d8df22e72031c0631bf9308e07480eb207d2c1e179901c8f471e8c67e82f306163fa238ac6f1094a1c52576c39307222bb256ed34b18462fa2508cfc31e620bcc8234903860e240a504cca71f1d06de2b081b6940f1a8c504490d892a243221dcadd07320e1c6144439887210ec5838e96891311ec24a8a06890f121c5088a25091231ba508c485093a2842780c47b18a53bf67de8ed109ca3f126a4c49108f62fb238ac7150b9525ae5678bfb12d6301a470c389184d09b6470826c956f35245da8399156d3bee5408f949def4e7c3b48588960f116c58348a1839e22820c8c19d03220752762c50f1d8a1432778c04917fd28a60cc818d03a9121e5148c99090e31ca5d3c479174d1c863908fc89dd70ecc5ff4ee985ea405a47dc76711f53b9e1aa834f0ece1b543794ee59ad20a7a51cc32d147133f667e8f608feb2fa45ec87f5158d3b3631980dc973b339c105460d96222e743068b9a8bff08942ff4e779cee0a7a17bcecd1f620bdc7b54edd800a09047b34edb8b124e7a76cc1eb02492e9678c85c117493b2e523834516153b260ab85249957215c07dc0fb19553b1629a84d685170a2c21b4ec18ad64ca233dc68f0d8118c633d853109ea00745788436851718c414542d785ae0ca274bce970892434a70ece1d092a11ec4ee4e1d93ce11f45f744939e26124c24889b89b2b3d1470e8d949d7b0cf451a4b2785e20c1c7b64779980611e45f74325964e1de41924d2395e24e7a13dc0951eba09ea673cd231b2e339a4b2c0f312c918ce31b86330b953a9636a858892a31bc44a84ea39dee124477e4231889a08c274ec48d08ee2d1a74dc7670de5184e309843508661c3c2e54e998ece12a274ac049246d3a361358e8c9b9707541518326961b372c5864e8f85523aba57dc4db22712b7656e838915f53a3611285c8941717045054e8b8bfa5092540ca81060a0bb47754a81a04e0bcc78349518dde162406e48a18392069a448c01f11411d4e00f889085771d4c15d4015803e0052324c649282d10e623a84388c8b2a04322424f871e093a4a6c54f12a11b5e20586d692834d1c4a648878b6a221a1e1c5c1078524de00f894086d3007c49b42c5800a0b120b4c69706d1031e0638168807b001401e4e738a6213cc2da8437003a16dc26a42bb86720aea737c1e523591f0e00287c29cd708ec8b34049800a012260fcc1f0ac22c1257bd2eb183e2bda728d0e521d613ac7874a3194624d0a6f4c68f1bd12cae18382f11ee12996532833d067628fa532ca65068a2caa192c34514c1052e192814b11e9212e4258e3a9c8b1dac40283c0887710e48868eab088a437221cc43b0871) (ReplayFast.packedGroup 6 0x193c317862b14163da42cd85ff03ea0a6c8e4804109e626d4970818f18de00842f1864f0c5e282c0fa801f181a032454d836898df0d3416e893719d2326a4dac01f119626d42bb4c3b804217fc61491c9052e0104254856f278a326a614c0210bc6193c317829a8193193c7b48a0b110e032400a4be5803a0404263843695df2bbc7a88b60951344347da9001225e10ac79241f5804230ec5f281f506aa046c02185e30c9e18bc64d41f598de2f940108c3b09f6010c773834f023e3dfc0fa86d501de0ca402185e3079e23ac5448c2898df2f941aa4c3b9a9600823fac21d0fe92fa610e86c297cb2f9414a80210086178c1e9801f0c9e282c4439443069a30ec8b88be89877046c64d4be9823e0e8c0788bde97cb00842f1864f003e010c1e9862f110e0a6c4758bab82360832507d1232252137489045db84ce0092275c4eb1b7508de2ed823688ef123423b848f141d2e5e77f830b212d2b768478f671f2126d60b58d32936309a44374021804226c21f6c3f70ead00862ff802107ee3da44da8add07da038256ec7670da63b6c37949b580420fdc25149b1880a00824b9c01f143a3b9a4b5c05519191d5e3048df50b664712244c489142611f462a45198aa2324a0dac97f137a26dc4d6899b136a345408685190eae0e6c0da48d591aa143a498c3871261217e42f8fcd049a3752391caa715522aac54f8aa30d4a1c8a446c17702f63c1a437c62505551fd615286c28b8f09341208dce827b3aac0668e30804316ec50e813d0532008442d80210b8e095477345c78042171c77347d1849a09046e245c78fa2086c25380210b8e3b7c1a845c7827a129c010835107464f942e38bac8fa3008410e821b06a235fc20a413d8fe61f4409e82548bef1d9c2fb413d827a1fce2dd8a1c827b04f43e8cee7004104f62dd8a1d0042086c1a8813d0ece1b8413986f327ca473c2cf86d311f22bb40e5817324c2363c31382f117d2159c563413d8042086c1a887670dc21bcc9f286d311f204f4302d2370b5f0abc25381cb175904f610d821d04e60a5c13382a30c4e2b7409e84d90ad218143e8413d8b5e048c0c580ef027916be6ed826d17c511467688f671e1d065e4d882bd057e2802010c1970656080414a829708a200843fa87f301be11d42d78267004a3c5c4aa45af832e11443f9802104ce0a5414b82730c5e4e7c10087f509b21e1c2d7822b1dd6009443783528b5f10548c3862f0c9e4e7c26c832b247248a43c892271ac6009425784bf12be353c58085af12d51fce0cb8451004222343f947f5a51a2e5c98447f3852e037c23a825d065622a406282670fe60a541338255043609741a887f50ea62c9495f82f0911b11440cb829701be008426c825504521e1c14a82731152099c134821d04360d4401284151a622234634895f1c2a353a294c4a301bd00860cb8295052e1144454857b004111469998d93032e099c999862f052e0a54139822904aa0a8c56e832b095a282c9cf91fd0a521364637888d08a23b4a294cadd0c7625cc4fc8765095a30ec6ed81030a52349c09589db1cde262259ac2c318051f462d787d0941b09b46064529831615ea1f3c52909220f9a2f5c0a3044b02ac0134197844a17ac054819704aa08ac59a89b0832f08942f580a90532007c50e9333141a12b40cb4a0d815208340d080f50236240c4fc4197832e21d22f5c32b044a0a642f582550456283459ace010831283659a8a0c8bd7089414c801f143a282c7428aed1d1217aa50eca0b1ed2287469145eb865624c46ed826d0bd625949f6493197ce2f945d589309d1311ac09188eb01ea3d2491b93a5273e1d2c42785069d0b007c20c8415245212a406c80d71276489c1548eaf1185399e2358bd991d603bc0788088870f2f641c38ac69c03223c2544a9b863609b2486c385153518266fa83690c120aaa143c287121936ee2738efe9a773c2c27490968f2f1bbc3788eda8ebb23f491b443983a2069e0e581a685af3f5c16b4225887208943cb85ff1a464f9415781cb115209cc3ae4d319ed23fbc2514439844a0a6c3cb8e87032a50549448438934726641618a92887312a431f84388f2f17fc14d82250746348c9f2926303ea15ec5448dbb087117fe4d1832184aa0d52112c2250bfe0c842f9829b0b7609cc7b489510a1e4f940ce92890ebb2a246dd841922b23d2a190c5ff044a0a6c2dd8321069a0e8c7b489511a763802190c5ff044a095414d835106360c841d182d51dee1d722ffc5ff1cce08942ff829b0b760e8c1a682550766087c157895103a22eec1c08a0b22e117fe2f98225844a39ec1aa42258f2e01141a783550bfe22a41d9822519360abc6c98eb11a6117fe1aa834f06360a6c2dd85fe8f2f0a6c2dd83550f2e39ee1d982ac972f046c08e8b968f2f1e5c733c11b023a326a3cbc7970bff0e8c1d982af0bfe07446e14e018a1a2eec92f4dc397760e026c9c9b10956456456c4c9b876618941574adb9d0e049447a80f306510b5e1b482ab03a60b5c3124a89a51212a250ec95123c921d64ed82c317cd21be188888d10ea3e547a18f8b1b8608649e3886e90eb364c2ed88748bff25441a785fd0bfd28364aa8aed14391f465448d930fa10fa68ba83e9244d1f4654487d1212e238c80e45af951239ec74284450b5e0bd480f46998d32141a486c90d141a)) (q (ReplayFast.packedGroup 6 0x11e463f492781961a445cf89271f2d228e2f286f10c6634221c3c3870722228a3d1c5d90f45259630586e8924f383c86382352141214e429904f1f9e0bcc79e48db83fe016c01344d7a13a430426b8f92918f179439e442b803e10aa29cc5391bc9149e29390e686e30dc40fd4395849e0e52462c0050d35224e5838f8a8ccf224c333484b88b2249a1cac3951559208e4d988da8fe72a0462e8efa8fa32c2c15f8b728f57008414f45c782e61eac15943db9a220f6a1b4c5c706d11f2e6f0884a8f471de47e585d51f991de62e985cf0b9a3f3a387c7cb1f81199e56a855d180d14de6a48778817302e43334271a66247ec138870f0a6d1d466d58e468e6f450c17a90448d3f24ec3c346718ce22e9c5e345db9576176a333cacf0aa22fea32ec551191d098e33382628c0326e432389bc8a571f445bc44cf88b2110c78e44c38a564f4222ac01d098637fa08bce23022d0e561ca8454819337ec064418f831e133a29cc8230ac22f2a103c2071902153c63c444d8cfe14e2205c65500c3018412d801f143a005219dc33b074506d62268b2a81a315fc2c1858518b5018634f860100c203441ce81b504920a6414a863b003e282c7b486f91a4636349738417083233bc3a883c515ce1e4432e87370666102a34fc69f0c0119764de89af12fe26b43d187070cb9180603082990c7606d412480d1073a1fcc6738ca681a3018430088c5036a092414c863b003e282c7b486f9083217846c68cef0ea2333c75f80d0918b180434fc1b50df217844b246019c0a06d4030824919ce0a6465386011372266c4de8b67137518061058dfd210e420c6538f830c9e173c5ba89b9118e26f446289bb0c3a1ecc300869e8fe726f44d7897f137626b4352870705b11c2e2bd8be5109d0da66bd8e40836b00842f188fd0c9e18ac1aa85cb002903460fa80d10369032601f812480c301843f9825a80c3018469180610bc2032427f83c50a0a282c7b488fd0e160da414d40c99352007c03085e10c9e03247528767266526a670280609347472414d40d583c603524b2c01f019223ec25447f38fe601824a9c6f104220a9453a45199b721462491c5fd0829151601290b8889b2b2c2a28c00827b113409e8aaa83eb07d45808b050a9e2bf23d1c7a31436153c51248b395ee4bac60f446988d21ca4412c8251165224e2ad8567159d224647f85af127104f62ae8b5c81a3034409e47a38ab6151450f40618f460182443c241049a36823d1c0150df115562aa8bf30ac2301a2aac5550ab62fda3c1c7e116051d4627f8d228e6f2c34193454ba1f638c47da857d2255081e2a2855b18f9024e2aa854b0ac2324a02ec09300ba081a1f3cb1707cd07d62ae81f48e47461c39b40fd89a603f234ac62b0d291c3600f88868407080c67d470b8402366213ac1ef04e90ebe1d789528d8b1c2c5ed465f8aa633da0e6c1c70399197619e8b2e85b30e4c5f840fd81fa0b62313c65d0cbe1ec22edcbcb177e154c55e452fa7ce2f3a26bc2351c150fae5bb83eb08a910e608e811b004d05760d5815d02c6135a1f5c39516ed0dee1c8838f1579034606980d11b390c5655f82c313390b8e17181d685c3012415642a7939e0b0c5e3406180c24e24153806104710a9e12d825522be0bc211cc005183908ce10d8bc8841b4b5c111874d1289018600a806104b63032030c2331416018480d8e5d01e645c4133829b25c208343a48ab08467282c7b4806105c20bdc11c81f104660a5c055852f062a0a9c1b443158ade2ea46ec908684670fac0f882e1035e10e488e856f112213541198ba884730b8413983f71b2a0dec3178b95095208e2170c31505c2176c6828ec68bb70bf417d8ed68b5f16bc7d582fd06023e3a2d7cfab14be3e0228cc9231ef110ae386837e86f709cc14d93a5095241cc77a8f811fd610ac83d42e185fe0be41808f0a80c314641bd80150492283400a8ce7141616bc14d862f04ce193c17085e312ca01822d7c01514164f141708e11181a1c8c1c88cfc8a33005412d437b91d6282c1bd829b04ce39721bdc01520360a6c49c85db12cd0c56843905506123be217bca6924f2339a030c123181a230446c8a270226018211ccef520f63e043a8905e83f703ec16d415982b20ed43c18ed083eb159c28c418f9e0a3e4c18590c482b33c0c64b8f90817315142ae8acc802b0dec2ff8021031e0a5400a85e311fa16ba00ac5ff0042178c1bd87670172167c0e58f691416005205cc5ff06f61d9c0108b951d4a18ac2f188fd0b360fdc0c7829505321b840fa801f077a18ec1958887055e030c2c48211043a02e40e881cb04521b143698c69175a11d42a0838304e60c541ce856b0c4e268c0ac914d0f4620340a988030afa013447382f7019a08e40fd415982b20b0c0f48c2b112505664f189d902b227724d1c7090a5f2a6c4f5431587060e8c5ef82c7036214fc2978cb323c6224c3fe87ff0e0a1fac413831508d22b5c04b89ee8a5f268c0f289a905862c246398c95012e14ba4d4c9a913e2287c6c18a1895370b0c60549b59faa3ce21bdc287004207d40c784a90b360a541398f4a831f00842f1864f0c5e23f40c781f5053601041b4cdbf055e3584057418f987600842ff81f50bc623f43278a0b0c5618bc0c787671d4a0d3c61491c9008213cc5d6837b038e31ba0c7c0210bc6) (ReplayFast.packedGroup 6 0x10248a1469587320e4c54c46279d9644f2294c0a90a511836151829c8bb3018415044cf9d9e0fc225dc5d90c1910a66ee84cf1e22111c786408ba3a2022c0d440bd81d600b42f69183107a189c3d886e3097610a405e84708ccf4c8c25545878a4214743a187490a7a161a324c0b5069d15c62db85b31be64fb2299c25b00c5127637c93a087d706c499892c6827304e436f418383421aca09aca2d009215c41f58ac1026a0d343244135826a2af455f8183133a127433341838a661a542b8813500922ffc108821b03051a562b881f90ccf2c8c5618135157a0e5456946498daa4a9a30dc86d10024b921f5c1350c360d2409a8abd07d638d22b8ca97057e2afa090c12d065e0482299c1350c350c560978d1e826b0c5455f8135057e2a5a09ac135157204bc024942117fe086c5598211155e2c8c366931f0fda2154a078ab4826b1a543338ac10c9226743b3920107ee1b4c02481d71de237d4671851b026a15c429984d509ea2eea333c6670d2b2acc55f82c328422672333cabf0c162afc3ad804905860afc4ce8a9717fe084410d8129155d19261618abe8c372af42488abe8be70684733455f8026008c092437d86fa452a2a2d0e121a6111c86e448d88b23eda245c44f088643ca1bec37d1d5a43a21bec45b08b23ada1b8c569097e186c2cf87491b3d07d601a915c80db00bc03641cd9736271424e8b98831f143c34a850c830728b455e8aaf110a2b0205cccc7163902d60c780df017217cc0c1818f271600fc65d80b5052e22f20c7c0b90306063c00f81cd185219520e6c0d701b2399c0c381eb1d7a09520c7c183031e19520c1c183039a4e2a0c1c1cd0be602e40fa80df06e200fc7bf809108323dd4081832b06fa15042458405004a060c49888770eca29ec0c28aea86fb048c46a846a86e30d3465d803f016a11ac0788f7f06e107d60e680df0be6073405c81231eea14045dd86190086047c078853b03ea3dfc65d834d016a0dc41be854486e30a4c1b841cd891a073458c406b80d647fc9f541cd891a07bc05c803f01ae073404f81eb003e145e01384d790b20952246c0b90be6145c246855f1cce19240918bbb072a135c33384f70f0e0954338c9ab11f1199e05c85f30a2e12342af864902462eec1ca84d70a0e0fdc26c8229000a09546b288f9097e07d226bc01f1042048c0658619008614042078f7f19b207d426b464997760e5432487d70d2242f2324c01f1042048c0658619008614041e7811f1efe33642d98eb103ea0fcc26bc90509ad157e1d385178172399c15080b91cce2832246ce6710b50d765d8860b176508de11b835c89173c7c2bb43ff800a19c2080c44721a902e605c80df020202e49c543f1972e3e2a080c3ff07e2040405c825501fe457c9f283950caa104c43b8405083214345c68c3c87ff0954080915f01723dd49f283f10656498c91b8025052e21dc0ac86671c06300a1f8c3a7020209548af83a327ca498a080c10107e202e4136832b099624841a88f7517764f941be83ff08270104628410187e202e493e80a104aa132c31e892104da0cac1a88f751776199c1be8025217204041ffc405083224c2080c57b07fe13cc080841687ff0df40128667079e24c42da83ff21721c2c46d43f1874e02e4265829307460b541c0874123ce0cec0fa87090a6e448a1b8c9ef0745040608088da86bb0d745cd43678bc6008211bc48b091a2f1a0fdc4f307a5057e1a685f28173057c32a80b882bf07ec05c825500422e54505862f0536035c06c80a923d2103c0af9185004a2872110c0cb1bed07ee05c86550172063e14a8921287648da0afc31b1411045e3b18e6e81f712841f840b99112036406b825503fe08a406580b9094237d408b85f3069a057c052932b079a08dc10e8de7055203ec5c687db01c22f8a0afc767094237d452783a727ca104c62889270082038208bc255017212846fa8889019602a42f993e5246e498c14982208173222419580b903f617cc1a68bbb27ca128c06c80d704aa07fc23a811700b6103c913839f072a145c6ed857b1166063a08bc25503fe032c20a804106ce087491b815f022e255c1be826d0a8226ec3248cbc86cf0e5450e41fb8172222406c80d704aa02a405380a10be60d340fd805b0bfa236c1548eaf07e907ee14e8255022e07ea110c025143507ee139826d0cce032c50e80251e3e1e0a08bc37103f6045c42c855e82d71d2c41a92368173128c44480d901ae09540ff80b902d6016c2fe83f5073e0e9a0b5c0b90706222406c80d704aa07fc23a832b082a0104a1b808910b2245c1a893e5246e36fc6288367004e0694154850b01961c2465e85550c921f8205cc88901b2035c12a81ff014e028405c805b0bfa0fd446d8659055226ac46140b991120e0c05c8293117902e644480a7015209cc1fb825503fe11d4114832b06a2457c48b8221011205ac06587090172205c3f0488991120954150928d2612287c1ca8df51439287e15085f3251a4c249f28395246e461c50e840f07b528760658a1b82b2381a40bccbd0e7e50cc33788171433013488248bda7ca48da444c7871432031445e47e19112300a3c1c5771bed19763c187e10cb928664548a0d853e27c613383a282bb057428549ef9b860d424ddcfa1180526ce708802493532fd43238bf686cf0d9c0fd447998aa))) (q (q (ReplayFast.packedGroup 6 0x406425810121d1181e31390e48a9700143e8452d85b636bc16e427b9ac609ea28ac9231fdd12e657884b8899b1a4435f4479802a195221dc561110507760ee865e880301bc46c438f895e14b21a2c021054103f68a8841480df03f40378345284211e407e806f068a508406292a9071e100457c894f17e9100615f806e871f0afc63f4345818a21fc15f9285018a4aa40918a85187a2be45fa8de3068a01a41c88da91b5a3c0c01082931b6e0abc22184c51b6101be07e806f169a28f4062876325522a841c78b4b10b602445a78567030a2ca21c7c0c525520e3c5508a3d03ca2d343b184910aba387c436880107560cf4594438f95420e4459441d7804e133466c40fd80de00145d882bf162901be00f80fd10aa012491b80051de2086c5bf821f042229445d8806f03ae50845d784011766228c12d41d78bca031445d81ef03e62adc21d406f800a3bc410d8b7f009248dc1088a51176214545c9806f17660e3c2e581d70dba1f5a1c7c049246e3bc40028bb10436193c1c782d08a2b00140248ef104362dfc1088a51176250845d784011766096c5da8a510d3a172c5b686ff1bca203a24bc39f24fd10ee0028ef117622ebc5c9821b092e0e3c380440d809236fa0b2c16514da0cb4531438f96fe0cd452841d783ae0e3c1cb8bf683af2ed41c98b6c81fb03f41c1837f115210ea07ec8a901f9059619e833517a503f612a87cd003e215407e928d11f20e8c13391eb27a20a7a07ec85504b62bc437886ef0d3a087410f86e1018a029c49d939f12b603f420c80d91d1e3fba07ec0fd054a0a4c0eb87d70dfe2f8c53b8d8905b230fa07ec0a7014209cc06282af0eae0a748da877507461a840b280fd03e603642b98af707ce152a0f3ced9007e036a0adcbf502b6320a05ec1e7025e1b1c3ad882d0a2a48b44328861009a227c414812f0d8e079c28a80bf0eb64bf42068427245a19f4303802d017a513a3f1c049055d1ec647787b114763cca3d8c2f514f105a618d8168897f4b5425f8b128f0b01848f4442189d210823bdc3011e6518be49e923689ab18bc32784d48e2b003c00e85fa8cf3003c33c46e7873a0eda365c39d06f11a5e1a488a486ff031400f837e8d2b0f14022422583e215bc90b929f044a06ba33cc01d136117ee5f489408a8728c49b3882282fb04341c885430e0206ec23a8a7302f917a66f68db48b2337d40704073804201ca2a4c9f1074d14461768f20891b12348888441225912e638a86bc884b05cc75888da8843139c799435b87fa20aa123c4750cea091a17dc64f1d290be60e6835b13a10b9617c82e505f63b0a1f1c6e7072a00941c1801f057e1a54062837f84ce0abc155821d0e963ebc5c7837e86f3099c1bc81d10f610f866f88f8287bb087443743b784ce0a721d6ce9d138505ee5158115146d03ae075813482eb19e442241418d1e2212075c0eb1e12396c0bd8f36827f17ec7454127875a01341fe8e4481d703ac0bc81751d7503ae7488177218503a66ab8b4080fb39442a484e9227d01ae201804d00d501ee72c8f35000a223409a40779ce613cc1e9800f00222e92004d1170896002475a404783422f643f14009a22e110c8739117087a0024892403997b2453a004c697008200240938f2e80133f0434b800526e2450c0fb9117076200e443587b30f76460c3c98785008e44d4279928523420fdc2078e3b220a013400480770ed601f421090091c5a0f847f185112406361c15182a880ef38ec8828039020e1f2c9d140099f824414026913523060c2c01c8d7903ee445c1d880090ed603940749203208a388c16f4009809a002403b842100f632dc1f083e3028204fc36591b70ef5011e7e091170b221394212867d01d60c2c01c81f7076221ac1db87b30bd220f43b584b9008e14441ee9105081e0fca34bd117088e44ea343c3571fd9049e28081a117b2049a2ceceaf0d0d164618585d50cfa13949f1859c8aaf4bbc978448d889e123222ac01108a909d62ab859083ff07fc13a43e983fe0fa22afc55f15b50e7e0f7839e8103035c04043758d2e0dd2498ca331b79249e1008e8c892b125423e8c36923f07cc48bc569191523e615088d58c9e0a6a463c1f3004202d43b38b1f0b3d22ce19689ec8b23079c2c8447988f21244780464f916618bc32a864f06ce21545ce46958d2a2cc41c88aaa91870d9c32748bd864a2552459c62f273d206e062893682431e6c09045f98a3e17e428e46599192429c62446519976080a2bad1e9004113560308650810f4dcc29885c1010e13546c382a8848f037c500406d848e0134017806d22ba206c2be857503c61ecc3ad93a91c9516de31685311e32007426a85b726d9066e2258f1a80a7232c02980570335171e0e881cb0351015602a85c68b0f009c02c86591a6e161a444c505118d221627f8c6490fb150425e8b5490ef058473f83788f131e246e08f851ef6247c7a047898f123d9c6fc887d1fa1215605a825a906b02d41aa4217842e39e454c4217821a085a40bc56112351f8625f856926611f6e15f8a208f6327a4904476d8b16146a121c005047e206a0a1c24305fe050a141c0cb04e624ec023881a80e717845e180730b960a0a01ec03d0eda1eca2bac5d3048e350c20185748f07174c2ba945e8e17174c1238403009a01b236fc0050cea2e6a359ce3f21d6) (ReplayFast.packedGroup 6 0x130c0034077881e32bc64f8ca307be3e9440c4051800e3a5c0288cd702ee35d2028c58515c900e600380770206001c02880390a06001c34e87390b0a16040df81b90e6615fc6198c35186215ac5728c3907320f6201cccc1000e00e4056813102523302098c0070bc200e40568d3d08924db46974051998200e40288007015a34f4660845f1a8205c42248d2e80a3330400380ad00a2001c69785030262112c6a041319a46001a028ccc100a2001c0568ca10522461c67f8ce104fa350a028c007015a1ecc40e80511a5e04c441e917f230e33fc0c181f527de29f46a041f5800e0d5c72f8d0b059a0b2c1dc86311a69060e00380ad0f6620740288d2f1a7a05c422f8d4082e329f400341318b0a16042bf8bed17d612844ee8099012e2dac56480610ad604a66a0845f1a7902b620788888073001c01c917b1a5501de8bd88d6807300e469f85ed07be460c43d80771a8205c46504077807234fc1ef88190f7a001c2f080771a5e18b4650865304e6350c6704077800e1784409881f10321ef42c2858100ea390c216844919fe169c30e8d3d112e34b432b8ce11a32342c139851080a3001c721844b19fe35042f084d4807345ec003403587be070c6574007806a330409487d51b02010401c800709b20142003c0390faa04a40208d81000e01461e6840f0b0a335c6bc8ca919da01dc6a340078252001c02884f31af235f46ba84471aaa32a43ea81290066351c2f680071afa16143718403230621ec0b84051995235e401c8d8119ae34a46b34039807213640568ca880731f5402880d901ae07ac0948041079a007c1e98039030612842da809f030e034421a8586815b35e409480071b0216142c085831afa19bc0988d670cfa02b43588d46826313ec62a40519af201446548d810cfa001c2c285810b06173c0568d7d19da351c0fb804d0bda100c35883af09ba18846ba89131aa902b609487d5000e103c01989331aaa35d42238d7c80a31f5409480ad230604c402883f7081e07d457f8cae83eb04a43ea80ad230604c4028840f07ee07260e188391a99070e2c285831c9104c63ea8129000e160c6528d711ade4d6c6a2840f006624cc6a884471ad502b63d980071b0232a46be8d7919da1dcc6a18d2504e602b2094cd39026204a46ba4131800e11646be41299a7204a46c08ca9006204c40e188091ace14c48e841c3881235e201dc03100763272098c0071afa110c6aa4129806a330203bccf5197d00d63ea82fd08ba0bf401a80771aea117c17e405189f62f4201acd3906c60a5417e81311b0200d46a88e7d108e1ef422f8d591266334c44d8ce4806b34e41b1829505fa04c46c08033038600d40e480510252160c2bf845a8253359c28e851b03ea073c3a4853b1266335a028c033025201420e4c58304fe35bc2188ca482534bb43a1837080a3001c17e80910b0a160c8c38c610c960a7c5d140358b0a16042c18c59006616142c0812914fe359c33e8e7d108e1ef428e851b03921d0c36d859f126607d46648cd1006a210c5b78051199a08a47ae8cca83eb39f442387bd113633b20e1c819102a1ef48be8e7d08be07d46b5889b12663352094c5230b0215fc6228c17028e3244545834b1a8e04a440c88150f7a45f45b78e7d19d504a619c81b903861ccc2c1805102524c2c9ad92c888b73224222c647190d0d8e22582fc852b04c46c084d906c60a547538cc517a234f214ac2fd02620a5422e80779a7201dc2258d54852b0a5426c827f1acd01462c2858300a110c69ad8d4486c7360409884e709b23a045e88d388263001c0988d7c85fb001c6be4131852a103c6a381311af10a5622e8d388523103c69f41f599ca33c403b8cea82630234654404f8522350a003c6550262001c3ea804f0c5a00cc0fa8dc7001e18fa132c64f246d07d62f185850afe0184250878712b203442c58520809f04c466080071b0204c43ea82651aaa001c6c092531b8e11240fa804f194a13cc65642658bc616142c0857f00c2103c2508787251a256463180d1242a1b146718c530c9a31b20fac449063a494c26c81f51ace13cc6ba41f580ea09cc2c285811cfa211c42087950f7a207c721842d0b4e0994664823f03e90996139878f10d6337c14a8cdc806f037c0304007800e008468b83a91a49001e0108d171af20bf42ee844508b60a541c1802109c209cc31d8d810b0a15fc372800719ca33c431684310df2315c2b48c6c800f1b9422d80370e7206fc39983010b6e001c47187b30f7216b48bf88790d5a1ca445587f106c6099468342fd8bba008427082731b0234fc68986e505fa0a546708cff006a16dc00388e30f6616b433e8d0b22fe09943438d3485fb36040108d131a320bf424e8d3e8d9f007c3674691888a35522eec131198113860988d8109c234e22dbc5dd047a07d2270cea71982138426c84451aaa16dc6b341318caa0a641398691005204c43c280210d42234446788d70b5e394c3d9881d1c864e943ee46a180c2129a146c7670de904c62c2857f10aa04c463582bf168904c632a813110aa02a414c8691012216142c081b90e6612848f4802104922d0c54f828d166e24745a4413191a619544678d81053204c4183869111a202a4139824111e61ecc40e8e430fba4de4146802487f70fec1ef4691852e195232fd17d1c99189e002823f22b9)) (q (ReplayFast.packedGroup 6 0x74420a864f04b61e441594057803e07ec3278a0b00ae023e2f1862e80af07ac0ff85770af6063c0fd864f011e007c32a8e0d18ce213c46a8089014e24ec02b886e811f19540ff81eb05321c645058f69011e36342cd8c66811f07ac0ff85770af6063c0fd865505321a5438c826f0596193c427853f1286023c01382cd070208340d842cd83fe0e8a0c7c62b0e264e7c5ca818e859719540fd82a78c9e0d9c3ae426f85324a320ffc1fb115219520fdc4a903d7102c0ecd1f1094207cc3a18417083229bc2f18b950b7a171432a80df24ca010405083f503f637fa057c041016602bc3c28c2482bb22bc541847d132902e60e888068103388c8cd885d11d2340203bc66f0011017633c8ee2809f018c1aa938900ba4a240ec80051de23a54151927f026a07cc027855d01be11d43b2859310da200403b8081081e018c19582fb01961f2c6ae80b916424b9465e408180ba4e247788e95054621fa03bd38900ba4a240f980631de23a54151927f0f0e0bec1be8077082a48a42fe83f51ac6257a03bd3891de21644462405da712018c7788e9505460bec0248dbf00ee1ddc8fd85bd0b6a17043198f5d03d60364040805d118a50849148fef1ac607fc4af83a50c8a1f3a040c08901b2010401d84810102104c8a8943719c605720f5d389009207aa03bd389009201dc0f5d38b08260a9a03bd38900c6012416585cb1de23a5415180d900ee104c1e4831f0c9101de9c480d900c6012416585cb1d2a09bc7788dbf05460bec00f85e70bee01744628415245217f40f583e903fe01bc2bd807680bb4e240318ef1009236fc74a82a301c245d48e981eb0e120172165d38900c63bc474a8bbb0e260ddc1658089063e0d3a165d38900c63bc474a80cb003e0124002938b23be176c1539371114617f46fb42a7800a101420c869a84ff221c2f4411584fe045451741eb807e07ac46d4295868e0d24522429181e622e208ac10f022a2982147cdb3240e38da13fc10f02262b1a13ec6dd0b95075e913805b03ad079e09181ef03cd03f620a85e501f9098e020895b0df107d6734834e839b3b442768fc48393132435d41c3874638a41d340eb800a0a840d780ea837f46c400341b98e3a12ea0c1c2ff0ef505fe246854482e3099c11c416386e60e44486414ba2be0c820a1c10d125104c64ad8011276d016602c8c688253007c49e40038006098a083c00326990406001887281f3001415340ed8406052a068c2f9039a126424d8bc6815b4a541a84099800a3a8a043c4a9167501f600f88f480ef0e9c1ca807709d634ea03bc3a7072a2bca023ce5100fa108479640298656001401481db021e011c4e780ed0ab2163c0dd88630f4e13040bf4047808e012438d804700ba00a407c804f800a013c58d405d80921c6c2a54051800a296402482bf0e3628d2027c2bf178d011e19580050052011c076812d01f22d92023c005021e13640b7812316e20dec1d38f028053001452b85590656001452c876112e221b4400879d148d001e080860680071f540278ca90052001c00180511af2345c6768d670286335c0238d670812136c76e4051800e000c0288d7509ea0172028c0030052110422c8d55274a35f2027c0030faa32a401480071af233b40288d67009e335c03b84db008d01de2048edc80a300a40038051010e335a028c00700a213642748d7500bb01dc22190cb1af9014644a8423100a0bcc8bc8d0f036203fc188821919f1000e0038d390bca000a027c4e31cc22252001c0030052351c3ea8d390077103c8c94035803e03d401f939b004d000e0018d670faa001c346805d013202b401a854127a201dc2218d7c806b017401d805107aa038401a9183100a35e42e883c1009e335a056c05d007601441ea80e1006a460c40284d9078217446bc4099800e00a4043c03f26b101de0148d75010e355202ecd3900a3001c2f280030052454427c8d66800700a400384af00064dc42f28d7522f6464c66b83f709be01dc65440039a7200a4003800309c6136c3ea8cd7008f011c6ba4003800620148c18050800716042c1805d096e12d400185a907820ff4654405d907e1f7c028c3fb1af1013e2748d748053013c0148691198100e61b887430071013e00380291982117453e8d7c805334e40148cc10faa001c2f283f7079613fc6548d751af211242018d550066351a01cc741097d00a669c87d5007216142bf804f0052150402e8c350a82356c003840f00a101760278d5b0b0a16042c181f10352058c02e840f239e4cec62c405d800e17942c0858318820f2c4b78d8520f901462f280d10a3a338c217402980721f5402780070bca160c2bf8d7509fe3a5c4b0840f229a003c0098ced00a202b420d859b013201746448029088a336a02ec56b086500a601c80070d3a1ce439985830afe017464483830e4e209401440998eda051c9e540298052160c2bf844508c1017666085830afe22842d8851d150e285c63a89691912044c0838099057a01746438647196102b600385850b02160c05686b927961a2c3b6828f18b102b62c285810b06051c62c800702c6127c699405199de001a027c00719820144207804f09b213e40568c9d194632947318034815b335c6a380778386205432f8d66809f33040288cc100ee33b4207804f10320722027cd790f7a013c6a182731afa) (q (ReplayFast.packedGroup 6 0x4d205ec029000a3a8c0148239017a0e4c04c40bd805203e4052c32b0e01023e002940d14b100ee8a28eb908ba43aa014c029009e012438d83510092013c38d8029000a00ec4968000807700a40028a5d0076024405e8a5b0d922964024923704ba013c5ff821d0422031438d801f12ea02941cf938b14a611d498f87ed0fd221a444e86eb149a508452b81ed011d029652e81351262077c48087fd0ffe1fe43f587a90fe24c7c18c836514a606ec5258181229215942a98a5714a21f8452a403b818a0124027871b000a036c93f80df12ea07cc09a84751bbe295a014c029014a001452b8a59092200ea052c005009e00a4a108a4d00922ffc10f821d04ca155c7ba80fb04bd00a6014804f00922ffc10f9237003e14cc76680b4805303140f3806f017a04b40278049246e1c6c13280050052029409a810f017e50845cf85491e0502fe0028539026a043c2bd8f3723ba1d9479a8b0f0cde1bb2052c04f0092031493f80a5017e256c05a8262817f07bc0628bff043a007c93f8de70552125c037821f04ca3fbc266402980de02fc1fb80bd018a512400283f7046e032c09a810f00520cd477c40bf83e60fdc05f9285251102fe027804917fe087c10e91df01f6038205ec0050092013c38d801f17fe031491b821f017a2e1c12d8005009e2e145248049016a3b345b2869d0de21bbc2e5827d03ce0b8c37f87f3171219bc16c40bd8092013c38d8005149207941a48b85017a039445287fd113e033c4b240bd800a0124027871b14920d245c28bff043a031400f8b7b28422e0c05e8b81092e2df409a848501a61c0205ec0050092013c38d8b7b28422e0c52481e506922e14484890b019608a436380bd08ea19d49c586170ee102f63ad8427017a134427280be81cb013c024871b000a2e241c98b6481a70e445b240cf8d3a02d4000409d94d2000204cc0050a5d01d62c488c280a301840f5809880973c0c47b82ff05d23d92023ca030586313201ec731064500ee523928710da200452e83930f3e014452440338d7a376479940019bfa0004841402b808e00da000c03305a200f401d802b00664214126825b1372329c03a825b007600cc84280011fa6418c20a844308b241d48408085230e10cc298813e807b00cc84290770076105c20c802b0a6609cc0008fd304163e0c01784571a863a0c3dd80410f2610f483a80851d6648c446d816f1756136422980e51df2420408c9371034a1f1201dc033210a082c01d907708ae3a0c227919320c500ee2998273006642140008fd31f0609246a1803b20c6472c01e403b8066421410591931d06112c01d9074807b37d48374033807a00cc5489077000a1b7c01581eb1d4500f601990770416027401e8e83052e3e0c36b860920dd00f60199077019e024404e8a91048d00ce2998f8300023f4c139809d1bea41bc9c08078800300cc082908504220964000803c806700cc2f7804b0476034c33a87c2806741d483b8033007a421416885cd1cd500f67c1821117ae012c2e98243007a032c653878520c500ce201840920de00cc8314105842210f4221907720c6095c03ad0830002018c1398dfd1f06350c3da881100ea103c419906e80eb082c8c98074813b00ac03040759d0601d4225907480eb37f48418e83007700cc046906e800300ec0ec820d1d060fdc03182731bfa420c548840320de00cc83a83b100ea083c84385cf044e421418e92530f96329c7c18ef909b225fc0998001020a0272113d083152200ec6fe840320de00cc83a820d2349083e01d820d1d062a446fe9083080641bc019907507ee3a5c2249080807700ec6fe420d9bfa083401dc03b20c508361fb820b232507661fb820b03b2464c74141d98122037c6fe9083080641bc0199075089642141fb820b079e00346fe9083080641bc6a9826480771024841402b84b600ac841803b20ee1064106908503b20924084420da0ee19b403180a91bfa082c1268453210248cc2b68ef88077018c05490831bfa082c06580570942035c842866f049a2a9c5ac855d2102083401d923320de0a2477c420da0c6110c83a84c5151d00ae741802b0832418c02b845d210900ae741908301be37f401580cb00ae103c8428ba120dd07fe4d282c3044d07ee09482ae83ef0a84a0a8638831f2a140c7832b0c460d2447d8c82831f31542508a130176106c23a83f703d207dc0fd8c77031e1ff43ff87eb10622a14238846f0e760f5415e8e230f8e4a5c60941f7870607dc57c872311c107ee62a84a1142602ec8c3841b08ea07ec3fe87ff0fd620c4238865b11b20ab4108821b263e304a0fdc4a1142607a40c741f7873232120c7d1e3190900e62b4803882670c2c0c1908681630c6c49f405f816218340ea400183ee00b410787b30f761dac3c9805f000103061848ed4811f1d7c2ca40578caa011e023813300c23cfc132404780c2015c0608e050b76282c327808f053602a4733850f008d030650591e500c207ac099818f05320e0c124885519ce3a0c22490750c5a03049548230831f04cc030805710aa339c8404133854e018204dc1330d3d011e023806e80af19540fd82cb00ae07ac0ff857b09ee368c7b484d90a0609cc06583f70df2105412d8791045a1e24410809b114d015e16581ff03f607ac00f80570bc24db447e85771ed215ec27f84f51a66) (ReplayFast.packedGroup 6 0x29642a08b730d52203a066cbcf019a27445b9814594b2061c0bc8bc7019e0d445b48b9a819b04d45c2818714b204b42a08bcf06561d6448087fd0f362dcc0c280cd0289061e5c28a59066a00020bcca5916e60cf40bc855b179d05e65b993b3235104f63d881eb0602082a07ec0e901fa158457740fd880203a407e855b030e032407ac13d265603d209ed32b19cd03f67b980e9819222a402740c9827a064c07e80c90a9e159c5518aa71456247c32381e503ce168c54c40c98a8204f40c980fd01062aac5b08a450aa21d8c0ed8b570192247c0f386c7052a03a43b88179078d064e57d8aa10ace2d3a07ec0fd0ace3dca0c3c9b705862d6207ecaa70586266a07ac3550001036e030804e81932d5c01c8b52818b09341208dd280ff096c20c841701be0104050807f01b604ca03fc05b0bfa236c37b83f480db23ac01fc06d00fe086c0d0803f26520d4201fc03f0952017a04fc393048d01fe12a806c807f01b402f801f030e064c01f809f011203bc28b406d80be007c0c3803f00da01fc05bc9c7011101fe1aa805f03424ca4254405f833e007c0d08187032600fc02f929f00fe0d3c31281d511ea028c206407f80be01fc5d5825480ff103402f801f030e064c26b843880e7105c1f3406d8146013a02fc06d00be098c01f8c05003e064c03986d1016e031403f80c90bfa07d2064c5bf240a16cc0cf81a1082e4544202890305e22f8a062c1d31db102de00f80b712da013a05bc03f018901ce036826327ca017c0c38193007e01cc05b80c5a6ae26aa05bc1d3016d01ce02f80730152013a039c06d04c64f940c9818700be00fc6028d6d033e068405b91d7082e456431b8072816f07547ae82b080e7189407a8a0f058101b60c9818700be098c01f8af1093e1bbc37893571db24e6c1a787bf0abe02dc13d82a31d161a2c07e83d127a2101412b8c1480bf098c0c9803f1db2067c02f849f018a1a749ab81251d5e35b4081832b23ae03f4444915900e6101454690f91f6642b47179125181201b202fc0b5007e064c0cf8ed903a6061c064801500be0952131c03f26ae00fc6028d6d033e06841aa82630d7a0bc45d48d95141d098e35e80b484b304ec1a84257853a067c14f424787122f7211dcdef0001009e013821d1281023e014808e845f0e6c117423791861952118c00d07b908b62478494826313e40984227805e189a107c1e50d2d008e0118454800719ac00142018402228a106c2011d99082e17583031d8507ae799904905d21ec20f3c04f03d6079a0fbc55b10e107ae4548a2683cf2d8c554875903ce31c4521885b0122159c0c2893883cf2d7c5548b6316b6290c1cc84911b2e2b4a0efc821007619420ecc3d721f506ce7028854832b365c54a833f14d5062627a8e7082930bfc51c412b9166276a07dc1df03d2267a043c9af05862ce201dc03b0086021c010803b008600fc150829f01f6068c095412183a60b4a08cc2b1063e0752043c03f010e037c08c825b008610140cb40878232021c0c440fb807600fc73b408784b604cc04388fb023203ec32784ac81f7046407d84ab0492021c23a811904b6010c01f8787064e1be445e8629027e038208cc03b007e00ac08c825b024204ce6738000824300fc01d8011053e0a8432086f8823300fc12d8087023220dc3c38121181a0cf4460411984b6339c09040878232096c1a88087023200ec021803f001a04cc0a4819500c2176414f82550a2a461c41d8c5f11590656099803b008600840c4c03b007e03ec73b41818586321a043c1330076010c01f87ab007604cc0a48043007e00840434149823200ec021803f11f202d43d58351271e172c1b68b3c8267096c08c4121807600fc14f82670542010c009800f001a0e8c21c81f681f700ec09088a901f50486490803b1152004c007800d087200ec021803f02420d143d58021282a04ae8c388ac8243065c02180e100761d5c4b58267177903ee07d8119869e0416199800081f7004c007800d087200ec021803f04b6095419583450f5650541a883830312065407d82a303aa04ac4fc93290d1204144c489ff140a09844ed41058cb20b0c3fe8c0f17ce29ec0908c4881f7010c2c8403b809e001401d811d09b208a40218395074e1f5c56e403b8052272407d89d30472010c01f86bd0caa1a9c01d40fb8a66048c0148043007e003c05e823901324ca432a94150ad610cc1c983da81f30e0c1bf838681cb1be48f68ef3094603846088767087d036e36a894481a708ac12a8108819f034c1fb8005019e036c5e382370c364ffa06dc0d30c16219a067c0cf01b6034c35280051bd607941c993d710ce1cd4363860b17c22ee401c854f1781036e06780d3000a37ac06786bd0002013c00292e510ce1ff4305835d0f36044c0a480b513a1034e06780d18052274a067c0d1019e034c2a0932881a700a406780d1265627243548113077e13c497240d181a60fdc0148005067a0e4c068870081a7013c002833d25ca1ff43cd8029139e0c543408bb706b22e0a067c005026a033c0328716819f00a40678005026a273c19e81b2819f001409a810d07361d9c1d38f031976048c06780d323ce247c90086550be610cc28083da81a704341cd833d12021d643ff87a9045e27341b885f11395033e65d83a7000a04d406580652556025c6c840bf821a))))) (q (q (q (ReplayFast.packedGroup 6 0x183c0f3406f90b6128404a81db00de4cfc773409580de013c05380a1003e076c05b806f009e02a473380d703e6045404a80dd025e1d9c41d89471a363b1206ec115012a01bc0ed804f0152035c0f98355039e004c37786b50d6e172c1b78375069e0a744938328812b01bc00f81db03d61d2c3a2874d012a198c06e835483d71d143a686f3025f076c0378354822b01bc02780a103b604bc2e081eb022a184c35e41eb80de10040ed80d703e62e34332883b06a904be8da81eb022b01bc20081db0026035c0f98115055239c429a812e822b1afc1478115001107ae0378ee703b701bc25081db057207ac0fa80e1064907d60f5806f009e02a425081db05721d3c7338ef904924b620f5c4a103b630444b541e3801245020edc06f0265045612681ba80df00a412a84a104b6035c3e680a903e6056c05a933f0ece0d342cf8cab00de0a4c1d182d50ea615e2037cdf5016a03845768f03022a1d4c037406d8372436c56c806d03b6004c3f2806280db076c009800500da0a843f280cc80db2f4403692e703b6222405a80ae80db076c0098889016a02f403682a083b7222437c8889112106e686d8ad9036622240dc800122522f4426c850109f6448c890867d11fe076c8f491270d5622643de9129224e17547d98301000a08220edd129224219f40008ea9000a3ecc1808684837322248948013224e17547178fb3224a06e43f2822700fe1fbc3db87570fb20a4c68682c48367436c56c83f70366004c7d98e2f22f606e6894802f224e44942e680050fca089c3da88110c2a16942d586e1037212ec89186a51bb214044d441b3a1b645ec000912911fe1be40d941d58df2096c0f341c1a2f61be20ddc66f00c506ce4bb8fb2834339dc1d341938f8223020c7c03b0405061e0148238830b2f7496e8bfc82fb4dbc75782da82f72bac16189a082f3004c12d417784ce0b520b5c03f08d5056e01d81fc80eb0a1c8da817e80cb05ac06f4061990a2a140308af900de284c57a8bf480c32a145fa806f00c230f45098065190a1d640f4839325ca0cf43fe87ff0ff21e6c43487f1062a4c8463b8c7f00ea320c19885a3061e304c60d863b037604ec16386e7264a309a03ac1f100c201bc9914061950a01d463f806102b632145fa92e50ff6222c1c9818518f615ac4958ea10e82063c926406180de0444030807518fe32145fa92e50ffe1fdc3b3892b18f6315413b86e7184d044603789c880eb2fd403a806f091101d670c8c84802b07046b94013802605e400a80610179008672a8642802b00540108ef300ea1e5c00a4075802a00840888179002601d427c84d9163e22248f485e10452456479191251d52448c7d9876f184605dc2e989a709dd00860098021017900560098179002a02f2088c179095a004e00985b5046d004e03a865501ca00841e7801302221a8446381b282230394010925312ba00547028f6912a101d64b9807481b7144c1a940758222036c088817b009e00841b3801f24a60f3c0068d63002a3da403a89510ed105ee088817b010612b20bdc17d02f62704088804f00c2008407e8b1f224505f6088847882f70a1c088c02b009e04442ba80df0056128a088c1f3022204be6458354822300ac0278021163e3b9a07ac123134a3be2072c02b00c1020614f82e080c72d84596839316c229040408b4d01ea2ccc0968b2d065e09845ac80631372078c08982bb03ce2bd41a78aa71df24ca42a081a301c903d65b08081169a2cb43548a410226018c4dc81e301ea1d64972833d0ffa1f9c18682c7025e079c1aa811123662d42097c063137229045b08b2d15ea2a9c097876714822d8459692e50ff6222c07a8081169a1aa4994892b10f903d65b08393165903965b08a4101022d3403189b903c6478c3ff886904ea2d643fd888b0ffa214482b856b16aa12f434e828d09622d42040c0630102124c5ac8b6102f62902040c08101ea2a9a040cb61165a018c4dc8af51481018e040806303cd02065b08a4106922cb41c992e50ffa1fec44f888b01fa241a031c12f16d20204072817d00c504be5ac87651482079409780fd0b2621b44008b6125ca2cb2072cb4d01ca2d649ca8b2d0f162d82072cb6901023dd40728b3e82fb2cb40be8767030d05f65968a4116b21d9419e817d0a522a9a0c3ca412656247c9008aa716c22d542a08ec882f73864596412f8b1a0422040c32b148207945b48081168e2d44097817b169904be59f8a41025e29045b08799165902065a3876703e60cac7ba87af02f602041a7417ba65605ec553836b16c105ee995891f154e2d842848b54802f003400b8223128903a603f800881a700ec60240838056102a03fc66f006f0014066402b80ae106432a8057005617840bc864f24e2268c01b84cb082e13fc054808300fe096c1248f6922ea03a421580d3197100ae02b84cb02f219540bd805724e2096c2f18f690c9e10ac01580a9004a061a015c02b0ca9061e37c824512ce079a0bdc057083105e61538654828b085c0bd40cd82f22ee40668a5916e605145e68bcf25ca0e4c35287fb11160d7c5d89259178206162a784bc82f329640f28b73028a2f343638925179d051602780cd14b20d345b9833d000103365b980cd179e061c0bc8bc706a229640a289d126522bd409a40cd979e05e45e380cd0ad62f04382856f1762) (ReplayFast.packedGroup 6 0xb600389e280532644003c089000e2da40174007805e00b4032802901f2001c02f810d1aed0196014800715c60694537402f800e037c01480a9025900a608a80070c7a03e4032802d013600bc01483e7016a04ac9138419008217948bd841f00de04a4628412b84aa019208ac0f900ca02d40168cf302290196095822b01f20d3c18d804f00ca04ac04d802906f205d478b406581f20d3c003804f005a0a4c2658065111e0c6c321412d87fe00a2095c0fd0052018c248809b005a018c0488a3f154a1d8c56f4115800e10642028046821b03e4003883512f21af207cc001013600a412d8a650922092403140938126081a013c01f1d620ecc38a8027078a4cca074c28b115903762e985cd1f2d036600384ac81af159470b407382c21cb2017c029000e01ca014c02f0051032e3578218818b29c40e240bb8bca1dba02bc415008d0146205801304b609241d64025804a0002025c089094d00ae044802102f23032010c013005602ec02580210caa001c9384021802600ac09e80bb0096020c58f8e0523da014425693291916071c010405190463afc8ac402b863a00ac1de805700a206ca05dc2e51df20c141778f62814f0fe4208804681431bc427f85e5094a2bc424f85c8811300a400380888137001c8ef4089a3be0222023c047000e477c023802901130f9c017408584ce0e740b090df10ee069a03cc1cb0ea501ae1338bd512c5011e0358875008e02140cb8c15013601e413388bf025628149a787ff0f521ff43f589ed01120b1c365817702f608bc4fe40898eae4acc18989fb04220aac0e98ce280f3011c0428a01013621d40cb822913e60e1403c88bf13ee27b40958661059223243fe87ff0fd620c4301806b025a0c4c18b87c7037a0222042c1e500d501e6023887504ba01e403589ed13e607940538a04808f026c43a819703d20b0c0238085014209740fc8c0f189e029e164832d070a0d849a740a190ea011c0428385058607a404d8197045222fc61b8c0f01760cb41648c4f0e0e4d3c9a487fd0ffe24bc3f588310e7601ac18987c708fa11ca023c2c310ea011c1c98c4e81371f340cb4079832e026c93c4047982a065c16181e904ce1d5c03c817b008e22fc60780a1188e05dc43a81b1058e313c196875907561ff43f592b3028e310a050c07902f6055c1618875189e154c292806a80f30b0c60a8c37073a258c70980c70e2210dc62384a7045a39d2023c2c317ce011c19f80010e06011c19f879d0ffa1f9c0b78c150586004c6278e770d4a02440ee8c4702ee0b1c03c830c8137057c0cb408988f611ca042c2c3184101e6086806a80ef0d44000406b94f60b0c4c4404d839a3e72017c00701be001c7d9804d047e01340178007019609cc0359271052601e403b90db0bbe0d6c01780070eae48dc87f84c5091501e6031800700d649c43f2406b800e42b4035802f00ee02a407c8007080901de99f885480d701ac14e80a904ce058a035c007005e02a454e91e9080901360038e2e805f00bc0038418805f00b4026806b005e1794037c007099618f405080a7082e095446d8de9103500be026806b005e001c05a87c11462299a035c007077a00b4054917b037202d485685af07c501360038ad900c600be003802b224e001c3379124805b001c06f402586561be4673400f874600947814007801e00b4003801b0052001c0168e24800f00a406b804d0526001c2da85c103f5001e014804d052602a41d180d701b2056c007806f000e15dc2bd833b02da1cbc044802f07862822003c029009a0a4c05483a3000e00a40b6872f05aa022401783ea800f46c4016800f000d013601480a9005a003c037804d00ee01ac2bb81be80ef0134007802d236a2372035c029015226ca026c029005a357a017c137013500b601580c4801f1f2c062802b001e00b4017804d1f8201dc1f0404d818a00ac007840f005a00bc3d183f7019601ac0268e3a80d70314015800f005a01ac71f86e5000202d439f806280d70314015840f001e00b401780cb00d608d488486e5000201de05a81ba80d70314015840f001e00b401786e1106a0004372834322124bbc385402f8dc220d411d402d801e0314207802b019600b48a08e3d220e3f0c65e87790afa00bc102806a805b0314007802b081e00b400080b507ee032c3d187cb00c61cfca19866f009b2864121402d8656092c0ea400f805a01dc02680cb018a00ac20781cf22f61794037895b22a2003c946878722d2184c671812f026237dc2b988a901d1013635e802d81960314015840f039e0f1427f84f90352032c062802b081e45ec06e81cf07ee117c0168e3b1d6a44148e880850c6a01346b987cb12f61c3a016c0cb018a00ac20781cf22f600141fb866f005a38846d987cb0f063732016d17b01960314015840f039e01fc08a80dd00de19bc32e85cd08be0fdc126802d1d3e021400f867f02ce0a0c7d3402d800a032c03c8ba1005a3b420e7d1411c7a441c7e1800500f106a606580c50056103c8bd84ff01ba04be00484471e36389c14490f4822b07bc95480a903a206a203bc0770a65037671c8f2d227644f4144910280ef45ec2f280c5081e00ac065825b0492018c08a9151053e19ec8c3807701b90456062825b049203f420784ff04e6088206eca111979031603784a2816f031498940958c16)) (q (ReplayFast.packedGroup 6 0x96c12481e700c60f8402381f30d6602541738ee88057004401540259c0a17840288083266e23f4302401180a2009400882df00261a4c42b932f00260272008c0f7010600940d880111b8e006402585f907de029a012c01300a223ec95a801304b60092028c0510ca9014e01d812480a301440bc801680a3004c04e8079002649e4072801300a610141de805100da064a03cc0e5008d01c6101833d0495014e07280d8803b0074017c017026500761aa8017802e08d4009804f00a600bc00b801d009e001c3d580131ad1014e1c981f2804300ec236401d8f96008400b801d03e607d436a806300a64cac200811300263a6c8bd848280a7005c009804f1cee001c05740218f96018c0108078805f014c14e402180c6005c0f9823500260cac3f2847511e100761a78017809e1be48f68021010e005c35b8505003a45d403e8e7b0ece00bc10482670a8607ca00ec0170492021c37c850509f2008447d919b12d6103c0848192802f1be404386b50d6e04a426c804f000a07d40f9800106820ccc36a8017003a01c417f8db31e1e3cbc2048450810f008437c81f503e6100408980871df200ec9ac939b024a03bc24f89ab07e9021e0f9833d03e900868f686f9009e009c2f28021082e021c017407d9e7e01f437d40879e7e1d9c47d8f8d00fb030c13586ce8043011c37c80270bca3cfc03e804f00421ad404389270209021e15781cb04861fba010c24900c622242f281f30cf60084417407d9e7e01f2029cf1700a501f615682b103a2072c0e98dcb020901e616180f880a7099c043826b04d207cc02980e5008e1f5c2f1939f202a0562029c063217619d433786731c1207cc15080dd1f2e024411387b30f7645e440586fd1fba014c1de80fd046a1c1c23440539f2e382485d9095112a03f426c90c3042e014c7818fa302920bcc24f905b1cca40a203ac09f18150166079816a80af0b0c054401d80761b0c00e80ec80830bb4770402781c2015a003c009031a069401f81990026001c02782930156028c0f9802700f20a1402c82090dde1bc403a80410bca33bc1a780b105ad01e611d80b280b308d414282090f5a156c07e82bd045d009e1aa8007800e002401387450e8606340cc805906a2046410d83a103a651141704059852602b2003c009007e06940138767017a0a4c11d86f10e8a1d04002818d03321d1c1568007008e1d5c3f74007843e082405180ab082e0fd40eb80070116024a013c009034a02cc0048199004e0694142807d014602ac149803f0026082403a80591cf60ab467993e480b3004c0048199007e069405580a300ea063442c821f0472016420b87ef008d01661fa80591d5e33bc379407582fe029c045863503ae3b8a013c009004e1af411b80090d7a01f405180ab031a069401f81990026168403c8a291dde189403a85e50391009e0a580268127024c5444027814200240d2803f0332004c42980270167473c01740278cee168410c81c508a6009a050c00900fa028c149818d034a066410380a10b42448c0da8555089a131c11882388143167c017407d801206948e780bc80f302ac03e83508013028400481cf00f202cc064c0470096101205bc04b048a436a059c51504a901e60508009042207741d1807904aa00bc48880a680f3095405981cd00261f343b3883b109a0b548e880b70852167c03c81fe816f1b4c2bc84f50ea6074c28f40a1839a02cc004824722de1c540ee874d0082510c33c40418082326c67986f2804f1a944da4009802600243e5802701c207bc0f181bb04bd009e0ee83ed00131f2c0f980470012018c01382110166077400982350c8e214c8e9941305560ab4386824703a64f942f380da8013011c01380090a8207740e6838306561a749b8841900c60e8c11a86470e5600bc45883550b2e1f9c050891705aa10041638145061902860c48579027e39ea013c009004e4dc420a4027882e3b9c01740098012004c1b48ac500c5002600980c9016e1164223852b03de002412682411b91001e003802680a3001c028401f803e0282125c0070efd064e0038192848f001c2cc4245800e11da06dc01f01b501d6003807481eb001c07a40fb800e03ea043c007010d090e00386668477001c74c4099800e0262057c007015d07fe00381fe8173007c05c4171800e05c211cc01f0bd5075e00f81d682bb001c0ae4225803e089211bc0070569014e0038052846b001c577422f800e1f6a116c0070d11088e00386008443007c21c4219800e121a10bc0071621084600388ea8417001c3c04209800e0a1a103c0071c39081600f8dfe8407001c46641fd800e26920fdc007144d07d600388c083e7001c60641ef800e3aca0f5c01f129507760038dd683b7001c6fd41d5800e0a020e7c0071195073600393c4838b001c51141bf803e243a059c007016506e6003898c8367001c4ca41a9800e277a0d3c00713b1065e00389ea82f7001c4ed4175800e27820b6c00713c9059e003898282c7001c4d64161800e27520afc007137d056e0038980828f001c4fa413d800e261a09bc007131504c60038998825f001c4c4412d800e285a095c0071429045600389dc821b001c4f340f9800e26da06fc007139902d6003899e8153001c4c9409b800e263a044c007130901be003899680cb001c4de405f800e25f2017c0070951) (ReplayFast.packedGroup 6 0x1aa4994802a805b2464709813d0262000c995806f07160174044402b8366136435e856b002210ea004c1b30c8e002435480028013026c0158767001e04f4383800903661d5439288b50fee0cdc49580288057003c09e8707001206cc3aa806f0d461b1c39288ab0202198409b400f801e0056002815a801f0e741338011053900261c9800380060b0c004800f000607a4028893518162b441cc80150ffa1ffc42887a90f1a20c441380970ace4d04993815501ae06f40a7815702a22f740308bfd0e2615a401c853b0a7a2fe4257841b263624e475f847517de0354237846308ce175c01840159816003c56883990eb2002400181e9041e0eac0f9893903f229c2004c00914cd003e028800d005a000c161802b0eb2000c0f48051006a24e49cb83ab0ff6222c3ff87f70ffa214415b80cd001e2f7413b8bfd036e15ac030805114ce41f401c8741002a2fe201ac7590056014400181e90ece24ac9948541005a00245fe82bd056e107403180cd011629c41d587ff0fee0614007c39d001d00b600182c317dd00ae028800d030e0e240018383001e0b0c5ee400f801e00ac8f68962801f000c1618051001e4a3c83e400f92724e5c35e80611bb200ac84340098586000e0868003057e058a001c00900a2000c08681970022191c03680b50416159c01a800f005a245c2b4891500e24222036c051032e000c00881871d8200b403c8035821a065c4a688b50b860452007c003001207fc09180f5001e01c40b888be80130cac0cb8035016a24043fd888b0416061c009810d0ace253448d802d034e384400481a0806b0144001932b03520cac0b381e5021a065c2b08647030e00ac0d3870715d1000e0b3806d1272043402881970eaa00440ea8075006a02d410585650b72154c0d487fd0ff200b444f803902ea1b1c7ef92fd000642f201ac07500a201b42a08197239e00d41cb838902be4a3c0d3403580a201b42a091cf0e8a1d040f8807503aa004449c8197041e1fe43f88187053a258c8b7825d034e495c0498683005a05d429d81ad0356369401a407580a201b42a08075239e1d0449c8383041e1ff444f81e503aa065c086800502be0e740d38707012605d404a802d1b4a06a46ec8a070cde1ba204ac06d0a9e065a049c20f0ffa227c3fc810d032e1d543638fdf0cd2041a03ac93900a201b42a08383041e1ff44288197016a0e8c2b28553035200b401c807480f30e0c1c4829d04ce069a03ac47f02e901b60c3806d1272059c0ea800106a20c4405a820b0002004c0cb85b90ffe1fdc3fe889f0f3609e40d480fb021a1d540f982bf043601d41fb807902ea3f7c92880e70cde042c0658fe480f301440cb803923360e3c016407583e6086c0cb817b059e05d409c8e2302e21d5a036c051032e04340ea81f300da15bc03a83510022191c844407580a215bc02bc21b00ad01b60b381e51272065c0d486bd1bb2421c01581a70e0e0e245f0405180f2065c02880b5012a01e40cb8075012602d40f081a70e0e0e34036409580f2081c0498ddf03e605c4195927b00e1014603c80510142069a028c09500a21b9a050c079012607b40cb807507120276383806c812b01d400282c302bd01e616180758a6e024c0868005019a014415e806300f201d43804079865649e45384075870601d40b8829c80ef20ec7f740258c220092035c1cd023d017610d805c801b07c4008807900d6028c006807726561d9c645809512560694476809c801b08d404c81f1014202542b7907d044a4a7c3a2800d0bf5028604c8f0307520e1477c802b0141028e0358011014a068c05140a5a65201de0ca8076814702642b79365054101ae03c8011046a026410d867900d6028402b856f1dc60e1404a80a3042e068c15040a39e06069404e4095812a0b0c098811302550256549811300c101e60518c0a80af19e48e787430e8a4b5c15682b10242063c6b082930b8d009604a80628037020c00d81230a0a13f4281801b002622b401d8cbb023e03c433f401b804a02f400d85ff002e07ac3a940258036047408d85032656473c1a8874506aa17ec01f80b90049006e35e86ef020600ec9ac87bf00360e0c0d19329017a0e74104822d0d7a005c1a6832b00ae03143808079193230b49a48c1880af0294049805715c2045a00dc03f0026006c15086bd009202f476084b880371af437780d30de23a1c01f801322f63c7c145801a809f0e4c150809880430014066804f0022023c04c86471e8e034499580210269027e04f8046809f013c05e825a81470b0c0cb40a1828e0b0c617409f8132023c0678186813b395c0cd8f3080e70e9c03983a0807b0cac6084021867a05bc010809d007900863b3833d02de093c26c8011074e027c0a18cbb0042141405180a10dde1f5c28c4021813e0082051cc8b038e072c27e853b04e21d2c15740a182de32ec3d080e8813f15042b4809f02ae14940b082c30199027e5e28af501bd00860b783a702861d9c64581cb02de32ec1d3804900421f8c0128d21019a026413889050586154c06f409d82de093c08880cd026a043c2b1832b0ec6039a049cb3502d900ce26c803281170d3447d408780260a82041c03f042101f600b81fa80f706bc03d40318062049a03cc181025901b624881f68057004c37340258466013a008c0830056009400986f90022))) (q (q (ReplayFast.packedGroup 6 0x2e026800b0382013400580e50106005c01d804f0541002e01e80e50016009c026829d0006005c12a8015004a17944a986c0804b007c012826d0cde03fc01c4015809a005c12a80e500160a740288040801700c40058007009a1bc42f286c1094a005c07280148017001c001804d002e00c41a680e5001638a4296403181ca001c14f804d002e09540188051843e0832018c04d0006005c12a80e5000e0a7c1a68031073a002c07f8e3302fa142c1518cc3032100c6003800301ca070c005c80d10a6054c018800b011a19dc2078802809b013419582f6806b094c01a404d8bfe0002024c02d00c1011645b803108ba214a01cc03900c10016002877c808700140264039800a3bf2019c0051b3500c600288e6805f001465a402d800a50ca014c0051ba1009e0028f9080433a1c9cd873d0086186420385b3040a0fca00fc00501823f3a009c0050e3e1c82005c00b08ae00147e1400b9cda0016002803300aa00140198003004208fc120800b00361d42005c23f048200c2004c0090065001612d8003000a002c01087f32176006c014400b805a006c002800300421cda002c013000608a4005801f004e020c002800300422e2c01c802f0092237c20480450f6a3d9c337881109b2169437086bc804f004c0108345004e006c1784027809201fc022401f803e020c001800b004d012617683ba808b008481483051dd9009e0108d02803f002c00980030042021c00f801b0052014200fc00b010e004c0018021171601fc02480eb003e1f32005c007008a095400580270bfa016c016801b002601fc05e89d70f9a01dc0234045805a00ec027402d800e00140018013004200b441780cc805b09540058013053e09a41518013004e016c022837d0a9206740df92268017001c0058057017a1f3410a802c80af002c021804f84aa012e009829f05461fd41f281a08017002c0018013000a033401087d28017001c001800b04aa004c14f8921043e0a9410083508017004c00380211722214c79982f50016393a018c021029900be0108e09060a0bb46d340299896008600e802f04b60954001802100b2056442681db06364d9c00983b68043000c017802904b6004c00282a1004217948bd867b09fe012c0d780bf011d0086002802904b6004c01782a1019a000c02790bb0062010c0108c04806319bc7d1402f8052096c12a803100ae001c017405782d21a3c2f280bb0d820ecc2e540318052096c12a804301e60a446028c9b029500be12d8003005e02f4047807301321b64088402f8052096c12a80ff0636004c14f8e2905460b6c07b83a30322142c296402b85b612cc16e40298052000c01e802b003600bc78b830504fd00be019803d00561a3c0098029124209540d8936725420edc04f867122bd00ae001802900563c5c183885e805700cc00280290452248412a821d00564afc063818e8057000c015800300623d9c267402b876a34741f84029805600a495f81b10f92015c0cf81a3010a141c4818110805300a4017831b006900be01780298056004402b819f0346086c128802912920202014c01b01e600a434c805280af077c015c02b007a015c02e876f0ae200d202ec01700af00ac01e825502d2052c12a884d003203fc34785cb0b3a17d4013403d84b600ba015c03d000e00aa01ec00500ae00ac009805d007a009c11491d3045501764eb845d08c900f601e8f6680af00ac009800300ae03fc2868b8d0a4e018202bc057047e0954019400f801e01f202bcdad0616386a02ac23d0001014603f914505ea40a2025c2a101d601fc03d404182b2000a01ec88108ba038a01cc039060a224a01cc0411e0500d61158033802e00cc03281f503ce088c07e8e2b000500ce161806280631e94001402da6520e9a015c0010306000a014c0131cba01647144025876a2c9a004c06700d2002200ac8e504a9003e3708024801304c40d9800f0052002402f839924ba04da007c0150262002402f81b3001e02a40ae8647005600b409e817704ce000c0088b6700de07d40ef88bf00963c9c1f5856903f900b6015812f0012017c2b381b30c8e057400780a90eaa084c12e802d007215a404d8055026e012c0ec402d8012017c1c685670366246c45a88270eaa191c109825d025e06e41df8849012202dc929829e8057003c054802b007206e40d986470012017c00181fd02461aa4019803d0c3d00ae07281b30c8e003c0548009005615a40dc802d027a05dc00181fd0246134c3548f3302821afa016c00900be0e340dc81b3102e22d43d4856703fa487a015c09b0012017c2b381b30c8e1d5409b8661005606e4016813d0e0e0e3440b82131156097408086c70d9a01bc04488bf002d00b61338d8a805706cc00780a90c8e002402f856701ca0e64861802b00de322c1d981cb24c20e8a015c00900be06cc5b38002801f06cc248800900be07d46ef800f03a900260d98003001202a40158131002a08b41c98e13013a04f2015c1310366191c00480a90366124400480a90052151c38280090152000c11683932339003e0fc8070801304c40018393011e07d40158029005a06e400780090a9a1aa409e84bd11561fc496091a301120b1c1ac813a805b04c4001856f265601bc83e874112c604f41c58057011100ae0fa808f005606e4016874120f900ae2b581310006) (ReplayFast.packedGroup 3 0x17f413382a502fa0804384400b84ce0b6a000c04d002a006400d8035001600ec602805301de20dc091810301ca000412b81650546062c017401b802a00ec00c803500362eac035401b809a005400c86f90a06002c072837c803300540058019024600fc0728345282a0df200cc0150106013400e801501ca006c9f2803b0e2a17ec73b80190441005600a804d002e03940008035043600b453840158062000c026801501ca005c1a68007076e4d9c6814015802a002c02180e50091005602680170016000c07280150062001c14e8025041900c600580e51ad21eaa012c92304a9005600b834d0a1a2c9400381b10089)) (q (ReplayFast.packedGroup 2 0x4412d800b002a4cfc06c9285000e02bc013800d0ade004c00f401580020322005c25b0002011c00a801704aa00140b982590002004414f831b1c52002c16e802b0d26008a00bc0111dc9005600b8001008e001400080150066008401d82550eae09a42124015800a00cc12d8003069a000412a875702e6) (q (ReplayFast.packedGroup 1 0x3c001c00500220a84001808304b500160038001000a011a003c255000600ec000825b0eae0a4c02540038002000c02382551bea1fba001c0010006) (ReplayFast.packedGroup 0 0x11000200b401b4001800a000c0008047001200a2002c001008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30399 : (runProg 6 (evenMask 217) (s30399,get4 s30399 0) p30399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h76 h82 h87 h88 h90 h96 h102 h103 h108 h116 h120 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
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
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s30399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7470,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4865 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1825,(R (R Z5580 u90 90) u126 126),Z1825,Z1825⟩,⟨Z2652,(R Z6829 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R (R Z7678 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1086,(R (R Z5032 u76 76) u103 103),Z1086,Z1086⟩,⟨Z2036,(R Z5849 u126 126),Z2036,Z2036⟩,⟨(R u49 Z2926 49),Z6975,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z455,Z4191,Z7781,Z455⟩,⟨Z1303,(R Z5186 u126 126),Z1303,Z1303⟩,⟨Z2180,Z6312,Z2180,Z2180⟩,⟨(R u63 Z3125 63),Z7121,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,(R Z4735 u76 76),Z695,Z695⟩,⟨(R Z1499 u95 95),Z5346,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6687 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z7231 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z7581,(R u65 Z30 65)⟩,⟨Z951,(R Z4898 u120 120),Z951,Z951⟩,⟨(R u38 Z1875 38),(R Z5669 u120 120),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2706 49),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z276,Z3861,Z7703,Z276⟩,⟨(R (R Z1128 u82 82) u88 88),Z5066,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2074,(R Z5991 u68 68),Z2074,Z2074⟩,⟨Z2969,Z7009,Z2969,Z2969⟩⟩,⟨⟨(R Z507 u76 76),Z4300,(R (R Z7818 u44 44) u108 108),(R Z507 u76 76)⟩,⟨Z1376,(R Z5207 u126 126),Z1376,Z1376⟩,⟨(R Z2240 u108 108),Z6507,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,Z7151,Z3197,Z3197⟩⟩,⟨⟨Z715,Z4758,Z715,Z715⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z5390 u103 103),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2504,(R (R Z6731 u68 68) u82 82),Z2504,Z2504⟩,⟨Z3439,(R Z7255 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R Z7620 u116 116),(R u65 Z68 65)⟩,⟨(R u24 Z983 24),(R (R Z4934 u76 76) u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1929 38),Z5774,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2762,(R (R Z6878 u68 68) u116 116),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z328 79),Z3885,(R Z7727 u116 116),(R u79 Z328 79)⟩,⟨(R u24 Z1201 24),Z5086,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2112,(R (R Z6083 u44 44) u108 108),Z2112,Z2112⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z7038 u82 82),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z576,(R Z4460 u120 120),(R (R (R Z7846 u44 44) u108 108) u116 116),Z576⟩,⟨Z1408,(R Z5276 u126 126),Z1408,Z1408⟩,⟨Z2348,Z6563,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7176 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4786,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1736,(R Z5409 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z156,Z3758,Z7646,Z156⟩,⟨(R Z1045 u23 23),(R (R Z4969 u76 76) u90 90),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R u38 Z1945 38),(R (R Z5827 u103 103) u126 126),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2814 63),(R Z6902 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4026,Z7752,(R Z403 u88 88)⟩,⟨(R Z1286 u90 90),(R Z5135 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,(R Z6195 u82 82),Z2144,Z2144⟩,⟨Z3071,Z7097,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4646 u103 103) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1469 u31 31),(R (R Z5311 u120 120) u126 126),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u38 Z2365 38),(R (R Z6635 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3272 63),(R Z7201 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4820 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1787,(R (R Z5531 u90 90) u126 126),Z1787,Z1787⟩,⟨(R u113 Z2572 113),(R Z6783 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3559,(R Z7380 u116 116),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R (R Z7480 u44 44) u108 108) u116 116),(R u1 Z12 1)⟩,⟨Z886,(R Z4877 u103 103),Z886,Z886⟩,⟨Z1834,(R (R Z5584 u90 90) u120 120),Z1834,Z1834⟩,⟨Z2661,(R (R (R Z6834 u44 44) u68 68) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z237 65),Z3813,Z7683,(R u65 Z237 65)⟩,⟨(R u24 Z1091 24),(R (R Z5044 u76 76) u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2040,(R Z5859 u126 126),Z2040,Z2040⟩,⟨(R u113 Z2940 113),Z6982,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z469,Z4261,(R (R Z7790 u44 44) u108 108),Z469⟩,⟨Z1307,(R (R Z5191 u120 120) u126 126),Z1307,Z1307⟩,⟨(R Z2184 u108 108),(R (R Z6332 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3140 63),Z7126,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,(R Z4741 u76 76),Z703,Z703⟩,⟨(R u32 Z1504 32),(R Z5351 u126 126),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6713 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R Z7237 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7586,Z35⟩,⟨Z970,(R (R Z4902 u120 120) u126 126),Z970,Z970⟩,⟨Z1885,(R Z5692 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2727 113),(R (R Z6860 u68 68) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z287,Z3868,Z7710,Z287⟩,⟨(R u87 Z1174 87),Z5071,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z6011 u44 44) u68 68) u108 108),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2984,(R (R Z7017 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4304 u120 120),(R (R Z7826 u44 44) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1393 u95 95),(R Z5228 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2303,Z6519,Z2303,Z2303⟩,⟨Z3201,Z7157,Z3201,Z3201⟩⟩,⟨⟨Z719,(R Z4767 u126 126),Z719,Z719⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5395 u103 103),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2511 49),(R Z6736 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7263 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R (R Z7626 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u24 Z987 24),(R Z4939 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1933 38),(R Z5783 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2769 38),(R Z6883 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3986,Z7732,(R u87 (R u79 Z343 79) 87)⟩,⟨Z1236,(R (R Z5107 u90 90) u103 103),Z1236,Z1236⟩,⟨Z2119,(R Z6103 u82 82),Z2119,Z2119⟩,⟨(R u63 Z3025 63),(R Z7043 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4561,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1413 32),(R (R Z5291 u103 103) u126 126),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2352,(R (R Z6584 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z7181 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4792,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1758,Z5413,Z1758,Z1758⟩,⟨(R u113 Z2540 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R Z7289 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3762,Z7650,Z161⟩,⟨(R u87 Z1052 87),(R (R Z4977 u76 76) u90 90),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u38 Z1950 38),(R (R Z5831 u103 103) u126 126),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u24 Z2866 24),(R Z6907 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4040 u120 120),(R (R Z7761 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1291,Z5153,Z1291,Z1291⟩,⟨Z2154,(R Z6207 u82 82),Z2154,Z2154⟩,⟨(R Z3095 u44 44),(R (R Z7102 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4679,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,(R Z5330 u90 90),Z1480,Z1480⟩,⟨Z2375,(R (R Z6656 u44 44) u108 108),Z2375,Z2375⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R Z7218 u82 82),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4824 u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1799,(R (R Z5550 u90 90) u126 126),Z1799,Z1799⟩,⟨Z2594,(R (R (R Z6788 u44 44) u68 68) u108 108),Z2594,Z2594⟩,⟨Z3572,Z7422,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7567,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4882 u103 103) u126 126),Z917,Z917⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5628 u103 103),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2667,(R Z6839 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z247,Z3830,Z7693,Z247⟩,⟨Z1095,(R (R Z5054 u76 76) u120 120),Z1095,Z1095⟩,⟨(R u38 Z2044 38),Z5864,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2952 113),Z6990,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z473,Z4275,Z7801,Z473⟩,⟨Z1341,Z5198,Z1341,Z1341⟩,⟨Z2189,(R (R Z6432 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z7133,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z707,(R Z4746 u76 76),Z707,Z707⟩,⟨(R u32 Z1512 32),(R Z5374 u103 103),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2477 u44 44),(R Z6720 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3417,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R (R Z7600 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z974,(R (R Z4918 u76 76) u120 120),Z974,Z974⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5761 u103 103),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u113 Z2738 113),(R Z6865 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3876,(R Z7715 u116 116),(R Z296 u102 102)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5076,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2084,(R Z6023 u68 68),Z2084,Z2084⟩,⟨Z2990,(R (R Z7022 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z531 15),(R Z4384 u90 90),(R Z7830 u116 116),(R u15 Z531 15)⟩,⟨Z1398,(R (R Z5234 u90 90) u126 126),Z1398,Z1398⟩,⟨Z2326,Z6540,Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z723,Z4774,Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5400 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6740 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7271 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7633,(R u1 Z104 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4945 u76 76),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1937 38),(R Z5817 u103 103),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2801 u120 120) u126 126),Z6890,(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩⟩,⟨⟨(R u24 Z369 24),(R Z3996 u90 90),Z7739,(R u24 Z369 24)⟩,⟨Z1260,(R (R Z5112 u90 90) u120 120),Z1260,Z1260⟩,⟨Z2131,Z6135,Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4580 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5300 u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2357 38),Z6607,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7189 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4796 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1762,(R Z5417 u126 126),Z1762,Z1762⟩,⟨(R u49 Z2544 49),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,Z7333,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3767,Z7658,Z194⟩,⟨Z1074,(R (R Z4988 u76 76) u120 120),Z1074,Z1074⟩,⟨Z2001,(R (R Z5835 u103 103) u120 120),Z2001,Z2001⟩,⟨(R u24 Z2875 24),(R Z6915 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4060 u76 76),(R Z7767 u116 116),(R u65 Z437 65)⟩,⟨Z1295,(R Z5167 u103 103),Z1295,Z1295⟩,⟨(R Z2162 u44 44),(R Z6219 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3110,Z7107,Z3110,Z3110⟩⟩,⟨⟨Z676,(R Z4710 u120 120),Z676,Z676⟩,⟨Z1490,(R Z5336 u90 90),Z1490,Z1490⟩,⟨(R (R Z2395 u102 102) u126 126),Z6667,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3321,(R Z7223 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z788 79),(R Z4837 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u103 103),(R (R Z5564 u90 90) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2607 49),(R (R (R Z6813 u44 44) u68 68) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3589,Z7442,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z7576,(R u65 Z25 65)⟩,⟨Z941,(R Z4893 u126 126),Z941,Z941⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R Z5647 u120 120),(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨Z2672,(R Z6846 u68 68),Z2672,Z2672⟩⟩,⟨⟨(R u38 Z263 38),Z3849,Z7698,(R u38 Z263 38)⟩,⟨Z1122,(R Z5059 u90 90),Z1122,Z1122⟩,⟨Z2048,(R (R Z5870 u120 120) u126 126),Z2048,Z2048⟩,⟨(R u113 Z2958 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z484,Z4292,(R (R Z7810 u44 44) u108 108),Z484⟩,⟨(R Z1366 u31 31),Z5203,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2230,Z6495,Z2230,Z2230⟩,⟨Z3184,Z7144,Z3184,Z3184⟩⟩,⟨⟨Z711,(R (R Z4750 u76 76) u126 126),Z711,Z711⟩,⟨(R u32 Z1516 32),Z5378,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2496,(R Z6724 u68 68),Z2496,Z2496⟩,⟨Z3433,(R Z7247 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,Z7608,(R u1 Z43 1)⟩,⟨Z979,(R Z4924 u76 76),Z979,Z979⟩,⟨(R u38 Z1925 38),(R (R Z5767 u103 103) u126 126),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),(R (R (R Z6874 u44 44) u68 68) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3880,(R (R Z7723 u44 44) u108 108),Z300⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5082,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2107,Z6063,Z2107,Z2107⟩,⟨(R Z3012 u126 126),(R (R Z7030 u44 44) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4414 u90 90),(R (R Z7836 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1404,(R Z5255 u120 120),Z1404,Z1404⟩,⟨Z2343,(R (R Z6551 u44 44) u108 108),Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z7169,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4781 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5405 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6747 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,(R Z7276 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7640 u116 116),(R u65 Z129 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4949 u76 76) u120 120),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z1941 38),(R Z5823 u103 103),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z6898 u116 116),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z394,Z4012,Z7746,Z394⟩,⟨Z1280,(R Z5124 u120 120),Z1280,Z1280⟩,⟨Z2136,(R (R Z6152 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u127 Z3057 127),Z7069,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4634 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1454,(R Z5307 u120 120),Z1454,Z1454⟩,⟨Z2361,Z6615,Z2361,Z2361⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7195 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z758,(R Z4814 u90 90),Z758,Z758⟩,⟨Z1782,(R Z5522 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2548 49),(R Z6768 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,Z7343,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3774,Z7671,(R u1 Z211 1)⟩,⟨(R u24 Z1080 24),(R Z5017 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u38 Z2032 38),Z5843,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2912,Z6944,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z4152,(R (R Z7777 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1299,(R Z5175 u120 120),Z1299,Z1299⟩,⟨Z2170,(R (R Z6275 u44 44) u108 108),Z2170,Z2170⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7113 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z690,(R (R Z4727 u120 120) u126 126),Z690,Z690⟩,⟨(R Z1494 u95 95),Z5340,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2399 u102 102) u126 126),(R (R (R Z6679 u44 44) u108 108) u116 116),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3326,(R Z7227 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4861,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1819,(R (R Z5574 u90 90) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2634 113),(R Z6819 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7465 u116 116),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7471 u116 116),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4866,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,(R (R Z5581 u90 90) u120 120),Z1828,Z1828⟩,⟨Z2655,(R Z6830 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R (R (R Z7679 u44 44) u108 108) u116 116),(R u65 Z226 65)⟩,⟨(R u24 Z1087 24),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2037,(R Z5850 u120 120),Z2037,Z2037⟩,⟨(R u49 Z2929 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z4192,(R (R Z7787 u44 44) u108 108),Z459⟩,⟨Z1304,(R Z5187 u120 120),Z1304,Z1304⟩,⟨Z2181,Z6320,Z2181,Z2181⟩,⟨(R u63 Z3126 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z696,(R (R Z4737 u76 76) u90 90),Z696,Z696⟩,⟨Z1500,Z5348,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6688 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R (R Z7583 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u87 Z960 87),Z4899,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1879 38),(R Z5671 u126 126),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2707 49),(R (R Z6853 u68 68) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z281,Z3863,Z7705,Z281⟩,⟨(R u87 Z1167 87),Z5068,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z5995 u68 68),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2977,(R (R Z7011 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4301 u120 120),(R (R Z7823 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1389 u95 95),(R Z5222 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2241,Z6511,Z2241,Z2241⟩,⟨Z3198,(R (R Z7153 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z716,(R Z4760 u103 103),Z716,Z716⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5391 u103 103),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R Z2505 u108 108),(R Z6732 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3445,(R Z7256 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R (R Z7623 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z984,(R Z4935 u76 76),Z984,Z984⟩,⟨(R u38 Z1930 38),(R Z5776 u120 120),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2763 38),(R Z6879 u68 68),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3976 u76 76),Z7728,(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5087 u126 126),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2113,(R (R Z6084 u44 44) u108 108),Z2113,Z2113⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z7040 u82 82),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z579,Z4476,(R (R (R Z7847 u44 44) u108 108) u116 116),Z579⟩,⟨Z1410,(R Z5287 u103 103),Z1410,Z1410⟩,⟨Z2349,Z6572,Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z7177 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4787,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1752,Z5410,Z1752,Z1752⟩,⟨(R u113 Z2535 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R (R Z7647 u44 44) u108 108),Z158⟩,⟨(R Z1046 u23 23),(R (R Z4972 u76 76) u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u38 Z1946 38),(R Z5828 u103 103),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6904 u82 82),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4030,(R (R Z7754 u44 44) u108 108),(R (R Z404 u68 68) u88 88)⟩,⟨Z1287,(R Z5137 u126 126),Z1287,Z1287⟩,⟨Z2145,(R Z6196 u82 82),Z2145,Z2145⟩,⟨Z3073,Z7098,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),(R Z4661 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1470 u31 31),(R Z5312 u126 126),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u38 Z2366 38),(R (R Z6636 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7215 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4821 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1788,(R Z5544 u90 90),Z1788,Z1788⟩,⟨(R u113 Z2573 113),(R Z6784 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3560,(R (R (R Z7389 u44 44) u108 108) u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R (R Z7481 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z887,(R Z4878 u103 103),Z887,Z887⟩,⟨Z1837,(R (R (R Z5585 u90 90) u120 120) u126 126),Z1837,Z1837⟩,⟨Z2664,(R Z6835 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z238 65),Z3823,Z7689,(R u65 Z238 65)⟩,⟨(R u24 Z1092 24),(R Z5047 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2041 38),(R Z5860 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2943 113),Z6984,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z470,Z4263,(R (R Z7798 u44 44) u108 108),Z470⟩,⟨Z1308,(R Z5194 u90 90),Z1308,Z1308⟩,⟨(R Z2185 u108 108),Z6411,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3162 127),Z7127,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,(R (R Z4743 u76 76) u103 103),Z704,Z704⟩,⟨Z1507,(R Z5360 u120 120),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6714 u68 68) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R Z7238 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z7587,(R u1 Z36 1)⟩,⟨(R u24 Z971 24),(R Z4904 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1887,(R Z5699 u120 120),Z1887,Z1887⟩,⟨(R u113 Z2731 113),(R Z6861 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z290,Z3873,Z7711,Z290⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5072 u126 126),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z6012 u44 44) u68 68) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2986,Z7018,Z2986,Z2986⟩⟩,⟨⟨Z512,Z4306,(R Z7827 u116 116),Z512⟩,⟨Z1394,(R Z5231 u90 90),Z1394,Z1394⟩,⟨Z2304,Z6535,Z2304,Z2304⟩,⟨Z3202,(R (R Z7158 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z720,Z4768,Z720,Z720⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5396 u103 103) u126 126),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2514 49),(R Z6737 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R Z7264 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7629,(R u1 Z91 1)⟩,⟨(R u24 Z988 24),(R Z4940 u76 76),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1934 38),(R Z5785 u126 126),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2773 38),(R Z6884 u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z353,Z3987,Z7734,Z353⟩,⟨Z1241,(R Z5108 u90 90),Z1241,Z1241⟩,⟨Z2121,Z6107,Z2121,Z2121⟩,⟨(R u63 Z3035 63),(R Z7044 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4564,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1414,Z5294,Z1414,Z1414⟩,⟨(R u38 Z2353 38),Z6588,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3254 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4793,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1759 u102 102),(R Z5414 u126 126),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2541,(R (R Z6757 u68 68) u82 82),Z2541,Z2541⟩,⟨Z3517,(R (R Z7290 u82 82) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z164,Z3763,Z7651,Z164⟩,⟨(R u87 Z1053 87),(R (R (R Z4978 u76 76) u90 90) u126 126),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1978,(R (R Z5832 u103 103) u120 120),Z1978,Z1978⟩,⟨Z2870,(R Z6909 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z415 1),Z4044,(R (R Z7762 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1292,(R Z5154 u120 120),Z1292,Z1292⟩,⟨Z2155,(R Z6211 u82 82),Z2155,Z2155⟩,⟨(R Z3096 u44 44),(R Z7104 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4682 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,(R (R Z5332 u90 90) u103 103),Z1481,Z1481⟩,⟨Z2378,Z6659,Z2378,Z2378⟩,⟨Z3317,(R Z7219 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4825 u90 90) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1800,(R (R Z5561 u90 90) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2596 49),(R Z6789 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3575,Z7427,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7571,(R u65 Z22 65)⟩,⟨Z927,(R Z4886 u120 120),Z927,Z927⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5635 u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2669,(R Z6841 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u38 Z251 38),Z3842,(R Z7694 u116 116),(R u38 Z251 38)⟩,⟨Z1110,(R (R (R Z5055 u76 76) u120 120) u126 126),Z1110,Z1110⟩,⟨(R u38 Z2045 38),(R Z5865 u126 126),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2953 113),Z6991,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z475,Z4276,(R (R Z7803 u44 44) u108 108),Z475⟩,⟨(R Z1362 u31 31),(R Z5200 u103 103),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2212 u44 44),Z6455,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),Z7135,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,(R Z4747 u76 76),Z708,Z708⟩,⟨(R u32 Z1513 32),Z5375,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2478,(R Z6721 u68 68),Z2478,Z2478⟩,⟨Z3418,(R Z7244 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,Z7601,(R u1 Z40 1)⟩,⟨(R u24 Z976 24),(R (R Z4920 u76 76) u126 126),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5763 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u113 Z2739 113),(R (R Z6866 u68 68) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3877,Z7716,(R Z297 u102 102)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5078,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2086,(R Z6028 u68 68),Z2086,Z2086⟩,⟨Z2991,(R (R Z7027 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z550 79),(R Z4393 u90 90),(R (R Z7833 u44 44) u108 108),(R u79 Z550 79)⟩,⟨(R u32 Z1399 32),(R Z5244 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2327,Z6543,Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4777,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5401,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R (R (R Z6743 u44 44) u68 68) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R (R (R Z7273 u44 44) u82 82) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,Z7636,(R u65 Z126 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4946 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1938 38),(R Z5819 u103 103),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6892,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u24 Z372 24),Z3998,Z7741,(R u24 Z372 24)⟩,⟨Z1273,(R Z5113 u90 90),Z1273,Z1273⟩,⟨Z2133,Z6139,Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4588 u126 126),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5302 u126 126),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2358,Z6608,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z7190 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4797,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u102 102),(R Z5514 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2545 49),(R (R Z6762 u68 68) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,(R (R Z7338 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3769,Z7660,(R u1 Z200 1)⟩,⟨Z1076,(R Z4989 u76 76),Z1076,Z1076⟩,⟨Z2002,(R (R (R Z5836 u103 103) u120 120) u126 126),Z2002,Z2002⟩,⟨(R u24 Z2877 24),(R Z6916 u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4090 u76 76) u103 103),Z7769,(R u65 Z440 65)⟩,⟨Z1296,(R Z5168 u103 103),Z1296,Z1296⟩,⟨Z2167,(R Z6220 u82 82),Z2167,Z2167⟩,⟨(R (R Z3118 u108 108) u116 116),Z7108,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z682,(R Z4724 u120 120),Z682,Z682⟩,⟨Z1491,(R (R Z5337 u90 90) u120 120),Z1491,Z1491⟩,⟨(R Z2396 u102 102),Z6672,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3322,(R (R Z7224 u82 82) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z793 79),Z4839,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1815,(R Z5568 u90 90),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R Z7450 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,Z7577,(R u65 Z27 65)⟩,⟨(R u87 Z948 87),Z4894,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1871,(R Z5650 u120 120),Z1871,Z1871⟩,⟨Z2673,(R Z6847 u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u38 Z267 38),Z3854,(R (R Z7700 u44 44) u108 108),(R u38 Z267 38)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5061,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2049,(R (R Z5872 u120 120) u126 126),Z2049,Z2049⟩,⟨Z2961,Z6997,Z2961,Z2961⟩⟩,⟨⟨Z492,Z4297,(R (R Z7811 u44 44) u108 108),Z492⟩,⟨Z1369,Z5204,Z1369,Z1369⟩,⟨(R Z2236 u108 108),Z6496,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3187,(R (R Z7147 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z712,Z4751,Z712,Z712⟩,⟨Z1519,(R Z5379 u120 120),Z1519,Z1519⟩,⟨(R Z2501 u108 108),(R (R (R Z6726 u44 44) u68 68) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3434,(R Z7249 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R (R Z7613 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z980,(R Z4927 u76 76),Z980,Z980⟩,⟨(R u38 Z1926 38),Z5770,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2753,(R (R (R (R Z6875 u44 44) u68 68) u108 108) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R (R (R Z7724 u44 44) u108 108) u116 116),(R u15 Z309 15)⟩,⟨(R u24 Z1198 24),Z5083,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2108,Z6071,Z2108,Z2108⟩,⟨(R (R Z3013 u90 90) u126 126),Z7032,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4416 u90 90),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u79 Z557 79)⟩,⟨(R u32 Z1405 32),(R Z5269 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2344,(R (R Z6552 u44 44) u108 108),Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z7171 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4782,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5406,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,(R Z7277 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7641,(R u65 Z130 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z4950 u76 76),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1942 38),(R Z5824 u103 103),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2806,Z6899,Z2806,Z2806⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4018 u103 103),(R (R Z7749 u44 44) u108 108),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1282 u90 90),Z5128,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,Z6163,Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z7081,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z643,(R Z4636 u103 103),Z643,Z643⟩,⟨Z1464,Z5308,Z1464,Z1464⟩,⟨(R u38 Z2362 38),Z6616,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3269 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4816 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,(R Z5528 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2549 49),(R Z6772 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3551,(R Z7350 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3793,Z7672,(R u1 Z212 1)⟩,⟨Z1081,(R (R Z5018 u76 76) u120 120),Z1081,Z1081⟩,⟨(R u38 Z2033 38),(R Z5844 u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2917 49),Z6960,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4158 u103 103),Z7778,(R u65 Z449 65)⟩,⟨Z1300,(R Z5177 u126 126),Z1300,Z1300⟩,⟨Z2171,(R (R Z6276 u44 44) u108 108),Z2171,Z2171⟩,⟨(R (R Z3122 u108 108) u116 116),Z7116,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z691,(R (R Z4728 u120 120) u126 126),Z691,Z691⟩,⟨(R Z1495 u95 95),Z5342,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R (R Z6680 u44 44) u108 108) u116 116),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3327,(R Z7228 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4862,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,(R Z5577 u90 90),Z1821,Z1821⟩,⟨(R u113 Z2635 113),(R Z6822 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z7466,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7472,(R u1 Z8 1)⟩,⟨Z875,(R Z4867 u126 126),Z875,Z875⟩,⟨Z1830,(R Z5582 u90 90),Z1830,Z1830⟩,⟨Z2656,(R Z6831 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R (R Z7680 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u24 Z1088 24),(R (R Z5039 u76 76) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2038,(R (R Z5851 u120 120) u126 126),Z2038,Z2038⟩,⟨(R u49 Z2930 49),Z6978,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,Z4216,(R (R (R Z7788 u44 44) u108 108) u116 116),Z460⟩,⟨Z1305,(R Z5189 u126 126),Z1305,Z1305⟩,⟨Z2182,Z6323,Z2182,Z2182⟩,⟨(R u63 Z3127 63),Z7124,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,(R Z4738 u76 76),Z697,Z697⟩,⟨(R u32 Z1501 32),(R Z5349 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6695,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R (R Z7235 u82 82) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7584,(R u65 Z32 65)⟩,⟨(R u87 Z961 87),(R Z4900 u126 126),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z1880 38),(R Z5683 u103 103),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2717 49),(R Z6854 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z284,Z3864,(R (R Z7707 u44 44) u108 108),Z284⟩,⟨(R u87 Z1168 87),Z5069,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6007 u68 68),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2978,Z7012,Z2978,Z2978⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4302 u120 120),(R (R (R Z7824 u44 44) u108 108) u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1390 u95 95),(R Z5223 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2295,(R (R Z6515 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3199,Z7154,Z3199,Z3199⟩⟩,⟨⟨Z717,Z4761,Z717,Z717⟩,⟨(R (R Z1550 u96 96) u126 126),(R Z5393 u103 103),(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩,⟨(R u49 Z2509 49),(R Z6733 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R Z7257 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3704,(R (R (R Z7624 u44 44) u108 108) u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z985,(R (R Z4936 u76 76) u126 126),Z985,Z985⟩,⟨(R u38 Z1931 38),Z5779,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2765 38),(R (R Z6881 u68 68) u116 116),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3981,Z7729,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5103 u90 90),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2115,Z6087,Z2115,Z2115⟩,⟨Z3018,(R Z7041 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z586,(R Z4502 u120 120),(R (R Z7848 u44 44) u108 108),Z586⟩,⟨(R u32 Z1411 32),(R Z5288 u103 103),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u38 Z2350 38),Z6579,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3250 127),(R Z7178 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4789,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1753,(R Z5411 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2536 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3503,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,Z3760,Z7648,Z159⟩,⟨Z1048,(R (R Z4975 u76 76) u90 90),Z1048,Z1048⟩,⟨(R u38 Z1947 38),(R (R Z5829 u103 103) u120 120),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6905 u82 82),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z406,Z4034,(R (R Z7759 u44 44) u108 108),Z406⟩,⟨Z1289,(R Z5149 u103 103),Z1289,Z1289⟩,⟨Z2146,(R Z6203 u82 82),Z2146,Z2146⟩,⟨Z3086,Z7099,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R Z4663 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1471 u31 31),(R Z5327 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2367,(R Z6643 u116 116),Z2367,Z2367⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7216 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4822 u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1789,(R Z5547 u90 90),Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R Z6785 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,(R (R Z7390 u44 44) u108 108),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7486 u116 116),(R u65 Z19 65)⟩,⟨Z888,(R Z4879 u103 103),Z888,Z888⟩,⟨(R Z1840 u44 44),(R (R Z5586 u90 90) u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2665,(R (R Z6836 u68 68) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3828,Z7690,(R u65 Z239 65)⟩,⟨Z1093,(R (R Z5048 u76 76) u120 120),Z1093,Z1093⟩,⟨(R u38 Z2042 38),(R (R Z5861 u120 120) u126 126),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2946 113),Z6985,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,Z4264,Z7799,Z471⟩,⟨Z1311,Z5195,Z1311,Z1311⟩,⟨(R Z2186 u108 108),Z6420,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3163 127),Z7129,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z705,(R Z4744 u76 76),Z705,Z705⟩,⟨Z1510,Z5361,Z1510,Z1510⟩,⟨Z2454,(R Z6716 u68 68),Z2454,Z2454⟩,⟨Z3397,(R Z7240 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R (R Z7592 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z972,(R Z4905 u76 76),Z972,Z972⟩,⟨Z1897,(R Z5702 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R Z6862 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z294,Z3874,(R (R Z7713 u44 44) u108 108),Z294⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5074 u90 90),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6015 u68 68),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2988,(R Z7019 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z518 15),Z4308,Z7828,(R u15 Z518 15)⟩,⟨(R u32 Z1395 32),(R (R Z5232 u90 90) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2318,Z6536,Z2318,Z2318⟩,⟨Z3203,(R (R Z7163 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z721,(R Z4770 u90 90),Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5397,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6738 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R Z7631 u116 116),(R u1 Z92 1)⟩,⟨(R u24 Z989 24),(R Z4942 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1935 38),(R Z5786 u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2775,Z6886,Z2775,Z2775⟩⟩,⟨⟨(R u24 Z365 24),Z3988,(R (R Z7736 u44 44) u108 108),(R u24 Z365 24)⟩,⟨Z1242,(R Z5110 u90 90),Z1242,Z1242⟩,⟨Z2122,Z6123,Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z7045 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4568,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1429,(R Z5295 u120 120),Z1429,Z1429⟩,⟨Z2354,(R Z6591 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3257 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4794,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1760 u102 102),(R Z5415 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2542 49),(R (R (R (R Z6759 u44 44) u68 68) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R (R Z7291 u82 82) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z165,Z3764,Z7653,Z165⟩,⟨(R u87 Z1063 87),(R Z4984 u76 76),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1998,(R Z5833 u103 103),Z1998,Z1998⟩,⟨Z2871,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),(R Z4046 u126 126),Z7764,(R u1 Z426 1)⟩,⟨Z1293,(R Z5156 u126 126),Z1293,Z1293⟩,⟨Z2156,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2156,Z2156⟩,⟨(R Z3097 u44 44),Z7105,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4684 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,(R Z5333 u90 90),Z1482,Z1482⟩,⟨Z2381,Z6660,Z2381,Z2381⟩,⟨Z3318,(R Z7220 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4828,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1812 u103 103),(R (R Z5562 u90 90) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2597 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R (R Z7429 u44 44) u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R (R Z7573 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z939 u23 23),(R Z4888 u126 126),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5639,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨Z2670,(R (R (R Z6843 u44 44) u68 68) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u38 Z256 38),Z3847,Z7695,(R u38 Z256 38)⟩,⟨Z1111,(R (R Z5056 u76 76) u126 126),Z1111,Z1111⟩,⟨(R u38 Z2046 38),(R (R Z5867 u120 120) u126 126),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2955 113),Z6993,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,(R Z4282 u103 103),(R (R Z7808 u44 44) u108 108),Z478⟩,⟨(R Z1363 u31 31),Z5201,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2214 u44 44),Z6464,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3175 u126 126),Z7136,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z709,(R (R Z4748 u76 76) u120 120),Z709,Z709⟩,⟨(R u32 Z1514 32),Z5376,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2479 u44 44),(R Z6722 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3420,(R (R Z7245 u82 82) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7604,(R u1 Z41 1)⟩,⟨(R u24 Z977 24),(R Z4921 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5764 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2743 113),(R Z6867 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3878,Z7717,(R Z298 u102 102)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5080 u103 103),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2104,Z6031,Z2104,Z2104⟩,⟨Z2994,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4409 u90 90) u120 120),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u79 Z551 79)⟩,⟨(R u32 Z1400 32),Z5245,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2328,Z6547,Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R Z7167 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4779,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5402 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7274 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R (R Z7638 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4947 u76 76),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1939 38),(R (R Z5820 u103 103) u120 120),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),Z6893,(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z375,Z4000,(R (R Z7743 u44 44) u108 108),Z375⟩,⟨Z1274,(R (R Z5114 u90 90) u126 126),Z1274,Z1274⟩,⟨Z2134,Z6147,Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R Z7051 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4622 u103 103),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5304 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2359 38),(R (R Z6611 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3266 63),(R Z7191 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4798 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R (R Z5518 u90 90) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3545,(R Z7340 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3771,(R (R Z7662 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),(R (R Z5013 u76 76) u103 103),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2030,Z5839,Z2030,Z2030⟩,⟨(R u24 Z2878 24),Z6939,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4110 u76 76) u120 120),(R (R Z7771 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1297,(R (R Z5169 u103 103) u120 120),Z1297,Z1297⟩,⟨Z2168,Z6256,Z2168,Z2168⟩,⟨(R Z3119 u116 116),Z7111,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z688,(R (R Z4725 u120 120) u126 126),Z688,Z688⟩,⟨Z1492,(R Z5338 u90 90),Z1492,Z1492⟩,⟨(R Z2397 u126 126),(R (R Z6675 u44 44) u108 108),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3324,(R Z7225 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4848 u126 126),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1817 u103 103),(R (R Z5569 u90 90) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2632 113),(R Z6817 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,Z7459,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,Z7578,(R u65 Z28 65)⟩,⟨(R u87 Z949 87),(R Z4895 u120 120),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u38 Z1873 38),(R (R Z5651 u120 120) u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2700,(R Z6848 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z268,Z3858,Z7701,Z268⟩,⟨(R (R Z1124 u82 82) u88 88),Z5063,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2050,(R Z5959 u68 68),Z2050,Z2050⟩,⟨Z2965,Z6999,Z2965,Z2965⟩⟩,⟨⟨Z503,Z4298,Z7813,Z503⟩,⟨Z1370,(R Z5205 u120 120),Z1370,Z1370⟩,⟨(R Z2237 u108 108),Z6503,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3194,Z7148,Z3194,Z3194⟩⟩,⟨⟨Z713,Z4752,Z713,Z713⟩,⟨Z1534,Z5380,Z1534,Z1534⟩,⟨(R Z2502 u108 108),(R Z6727 u68 68),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3436,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,Z7617,(R u1 Z45 1)⟩,⟨(R u24 Z981 24),(R Z4930 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1927 38),(R Z5771 u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2756 38),(R (R (R Z6876 u44 44) u68 68) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3883,(R (R Z7725 u44 44) u108 108),(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5084,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2109,Z6076,Z2109,Z2109⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z7034 u116 116),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4432,(R (R Z7844 u44 44) u108 108),(R Z562 u76 76)⟩,⟨(R u32 Z1406 32),Z5273,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2345,Z6555,Z2345,Z2345⟩,⟨(R u63 Z3242 63),Z7172,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4783 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z5407 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2530 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3739,Z7642,Z146⟩,⟨Z1023,(R (R Z4951 u76 76) u126 126),Z1023,Z1023⟩,⟨(R u38 Z1943 38),(R (R Z5825 u103 103) u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2808 63),Z6900,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z401 u68 68),(R Z4020 u103 103),Z7750,(R Z401 u68 68)⟩,⟨(R Z1283 u90 90),Z5131,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,(R Z6175 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z7095,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4638 u103 103) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,(R Z5309 u126 126),Z1465,Z1465⟩,⟨(R u38 Z2363 38),(R Z6619 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3270 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4818 u90 90) u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1785,(R (R Z5529 u90 90) u120 120),Z1785,Z1785⟩,⟨(R u49 Z2550 49),(R (R Z6776 u68 68) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,Z7351,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3794,(R (R Z7673 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1082,(R (R Z5030 u76 76) u103 103),Z1082,Z1082⟩,⟨(R u38 Z2034 38),(R Z5846 u126 126),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2920 49),(R (R Z6966 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4180 u120 120),(R Z7779 u116 116),(R u65 Z450 65)⟩,⟨Z1301,Z5183,Z1301,Z1301⟩,⟨Z2172,Z6280,Z2172,Z2172⟩,⟨(R (R Z3123 u108 108) u116 116),Z7117,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z692,(R Z4733 u76 76),Z692,Z692⟩,⟨(R Z1496 u95 95),(R Z5344 u103 103),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2401,(R (R Z6683 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3328,(R Z7229 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4863,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,(R (R Z5578 u90 90) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2636 113),(R (R (R Z6824 u44 44) u68 68) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7467,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7473,(R u1 Z9 1)⟩,⟨Z885,(R Z4876 u103 103),Z885,Z885⟩,⟨Z1831,(R (R Z5583 u90 90) u126 126),Z1831,Z1831⟩,⟨Z2658,(R Z6832 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R (R Z7681 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u24 Z1089 24),(R Z5043 u76 76),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2039,(R Z5857 u120 120),Z2039,Z2039⟩,⟨(R u49 Z2932 49),Z6980,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,(R Z4260 u90 90),(R (R Z7789 u44 44) u108 108),Z463⟩,⟨Z1306,(R Z5190 u120 120),Z1306,Z1306⟩,⟨(R Z2183 u108 108),(R (R Z6331 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7125 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,(R Z4739 u76 76),Z702,Z702⟩,⟨(R u32 Z1503 32),Z5350,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6700,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,(R Z7236 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R Z7585 u116 116),(R u65 Z34 65)⟩,⟨Z967,(R Z4901 u120 120),Z967,Z967⟩,⟨(R u38 Z1881 38),(R Z5690 u120 120),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u49 Z2719 49),(R (R (R Z6858 u44 44) u68 68) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z285,Z3866,Z7708,Z285⟩,⟨(R u87 Z1171 87),(R Z5070 u120 120),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z6008 u68 68),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨Z2981,Z7014,Z2981,Z2981⟩⟩,⟨⟨(R Z510 u90 90),(R Z4303 u120 120),(R (R Z7825 u44 44) u108 108),(R Z510 u90 90)⟩,⟨(R Z1392 u95 95),(R Z5225 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2300,(R (R Z6516 u44 44) u108 108),Z2300,Z2300⟩,⟨Z3200,Z7156,Z3200,Z3200⟩⟩,⟨⟨Z718,(R Z4765 u120 120),Z718,Z718⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z5394 u103 103) u120 120),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2510 49),(R Z6735 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R (R Z7625 u44 44) u108 108),Z88⟩,⟨Z986,(R (R Z4938 u76 76) u90 90),Z986,Z986⟩,⟨(R u38 Z1932 38),(R Z5780 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2767 38),(R (R Z6882 u68 68) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3983,(R Z7730 u116 116),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1235,(R Z5105 u90 90),Z1235,Z1235⟩,⟨Z2116,Z6095,Z2116,Z2116⟩,⟨(R u63 Z3024 63),(R Z7042 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4560 u103 103),Z7851,(R Z588 u44 44)⟩,⟨(R u32 Z1412 32),(R (R Z5289 u103 103) u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2351,(R (R Z6583 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z7180 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4791 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1754,(R Z5412 u120 120),Z1754,Z1754⟩,⟨(R u113 Z2537 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R (R Z7287 u82 82) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R Z7649 u116 116),Z160⟩,⟨(R u87 Z1051 87),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u38 Z1948 38),(R Z5830 u103 103),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2860,(R Z6906 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z411 1),(R Z4038 u120 120),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u1 Z411 1)⟩,⟨Z1290,Z5150,Z1290,Z1290⟩,⟨Z2153,(R Z6204 u82 82),Z2153,Z2153⟩,⟨(R Z3094 u44 44),Z7100,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4664 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R Z5328 u90 90),Z1478,Z1478⟩,⟨(R u38 Z2368 38),(R (R Z6655 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3296 127),(R Z7217 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4823 u90 90) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1791,(R (R Z5548 u90 90) u120 120),Z1791,Z1791⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6786 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3566,(R (R Z7418 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7487 u116 116),(R u65 Z20 65)⟩,⟨Z889,(R (R Z4880 u103 103) u120 120),Z889,Z889⟩,⟨Z1845,(R Z5614 u120 120),Z1845,Z1845⟩,⟨Z2666,(R Z6837 u68 68),Z2666,Z2666⟩⟩,⟨⟨Z244,Z3829,(R (R Z7692 u44 44) u108 108),Z244⟩,⟨Z1094,(R (R Z5051 u76 76) u120 120),Z1094,Z1094⟩,⟨(R u38 Z2043 38),(R Z5863 u120 120),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2947 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,Z4274,(R Z7800 u116 116),Z472⟩,⟨Z1314,Z5196,Z1314,Z1314⟩,⟨(R Z2188 u108 108),(R (R Z6431 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z706,(R Z4745 u76 76),Z706,Z706⟩,⟨(R u32 Z1511 32),(R Z5362 u126 126),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2476 u44 44),(R Z6719 u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3412,(R Z7241 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7596,(R u1 Z38 1)⟩,⟨Z973,(R Z4911 u76 76),Z973,Z973⟩,⟨Z1917,(R (R Z5706 u120 120) u126 126),Z1917,Z1917⟩,⟨(R u113 Z2733 113),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,Z7714,(R Z295 u102 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5075,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2083,(R (R Z6019 u68 68) u116 116),Z2083,Z2083⟩,⟨Z2989,Z7020,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z519 15),(R Z4312 u126 126),Z7829,(R u15 Z519 15)⟩,⟨Z1397,(R Z5233 u90 90),Z1397,Z1397⟩,⟨Z2319,Z6539,Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z722,Z4772,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5399,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2522 49),(R Z6739 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3465,(R Z7270 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7632,(R u1 Z101 1)⟩,⟨Z990,(R (R Z4944 u76 76) u103 103),Z990,Z990⟩,⟨(R u38 Z1936 38),(R (R Z5787 u120 120) u126 126),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z6888,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z366,(R Z3994 u90 90),(R Z7738 u116 116),Z366⟩,⟨Z1259,(R Z5111 u90 90),Z1259,Z1259⟩,⟨Z2130,Z6131,Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R Z7046 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5297 u126 126),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2356 38),Z6603,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3260 127),(R Z7186 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4795,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1761 u102 102),(R (R Z5416 u120 120) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2543 49),(R (R Z6760 u68 68) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R Z7292 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z167,Z3765,(R (R Z7655 u44 44) u108 108),Z167⟩,⟨(R u87 Z1064 87),(R Z4986 u76 76),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1999,(R (R Z5834 u103 103) u126 126),Z1999,Z1999⟩,⟨(R u24 Z2872 24),(R (R Z6914 u82 82) u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4058 u76 76),(R Z7766 u116 116),(R u65 Z434 65)⟩,⟨Z1294,(R Z5166 u103 103),Z1294,Z1294⟩,⟨(R Z2157 u44 44),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3101,Z7106,Z3101,Z3101⟩⟩,⟨⟨Z671,(R Z4698 u120 120),Z671,Z671⟩,⟨Z1483,(R Z5334 u90 90),Z1483,Z1483⟩,⟨Z2387,(R Z6663 u116 116),Z2387,Z2387⟩,⟨Z3320,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),Z4833,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1813 u103 103),(R (R (R Z5563 u90 90) u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2598 49),(R Z6791 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R Z7441 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7575 u116 116),(R u65 Z24 65)⟩,⟨(R Z940 u23 23),Z4890,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),Z5643,(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨Z2671,(R (R Z6845 u68 68) u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u38 Z262 38),Z3848,Z7696,(R u38 Z262 38)⟩,⟨Z1112,Z5057,Z1112,Z1112⟩,⟨Z2047,(R Z5869 u120 120),Z2047,Z2047⟩,⟨(R u113 Z2956 113),Z6994,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z483,(R Z4284 u103 103),(R (R (R Z7809 u44 44) u108 108) u116 116),Z483⟩,⟨(R Z1364 u31 31),Z5202,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2229,(R (R Z6475 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3182,Z7137,Z3182,Z3182⟩⟩,⟨⟨Z710,(R Z4749 u76 76),Z710,Z710⟩,⟨(R u32 Z1515 32),Z5377,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2495,(R Z6723 u68 68),Z2495,Z2495⟩,⟨Z3432,(R Z7246 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R (R Z7607 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z978,(R (R Z4923 u76 76) u90 90),Z978,Z978⟩,⟨(R Z1922 u102 102),(R (R Z5765 u103 103) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),(R (R (R Z6869 u44 44) u68 68) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3879,(R (R Z7718 u44 44) u108 108),(R Z299 u102 102)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5081,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2105,(R Z6036 u82 82),Z2105,Z2105⟩,⟨Z3005,(R (R Z7029 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4412 u90 90) u120 120),(R (R Z7835 u44 44) u108 108),(R u79 Z555 79)⟩,⟨(R u32 Z1401 32),(R Z5250 u103 103),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z7168,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4780,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5404,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6746 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R (R Z7275 u82 82) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7639,(R u65 Z128 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z4948 u76 76),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R u38 Z1940 38),(R Z5821 u103 103),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z6896 u44 44) u108 108),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨Z383,Z4002,Z7744,Z383⟩,⟨Z1277,Z5122,Z1277,Z1277⟩,⟨Z2135,(R (R Z6151 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z7052 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4626 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R Z5306 u126 126),Z1447,Z1447⟩,⟨Z2360,(R (R Z6612 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R Z7193 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4813 u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1770,(R Z5519 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2547 49),(R Z6767 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,Z7341,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3773,(R (R Z7668 u44 44) u108 108),(R u1 Z207 1)⟩,⟨(R u24 Z1079 24),(R Z5014 u76 76),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z2031 38),(R Z5840 u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2880,(R Z6943 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4112 u76 76) u120 120),Z7774,(R u65 Z446 65)⟩,⟨Z1298,Z5174,Z1298,Z1298⟩,⟨Z2169,Z6264,Z2169,Z2169⟩,⟨(R Z3120 u108 108),Z7112,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z689,(R (R Z4726 u120 120) u126 126),Z689,Z689⟩,⟨Z1493,(R (R Z5339 u90 90) u126 126),Z1493,Z1493⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z6676 u44 44) u108 108),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3325,(R Z7226 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4860 u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1818,(R (R Z5571 u90 90) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2633 113),(R Z6818 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z7461,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,Z7580,(R u65 Z29 65)⟩,⟨(R u87 Z950 87),(R Z4897 u126 126),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u38 Z1874 38),Z5668,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2705 49),(R Z6849 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z275,Z3860,(R Z7702 u116 116),Z275⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5065 u103 103),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2055,(R (R Z5963 u68 68) u82 82),Z2055,Z2055⟩,⟨Z2966,(R (R Z7004 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4299,(R Z7815 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1375,Z5206,Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z6504,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,Z7150,Z3195,Z3195⟩⟩,⟨⟨Z714,(R Z4754 u90 90),Z714,Z714⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5381 u126 126),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2503 u108 108),(R Z6729 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3437,(R (R Z7254 u82 82) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R (R Z7618 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u24 Z982 24),(R Z4933 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1928 38),(R Z5773 u126 126),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2761 38),(R (R (R Z6877 u44 44) u68 68) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3884,(R (R Z7726 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5085 u120 120),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2110,Z6079,Z2110,Z2110⟩,⟨(R Z3015 u90 90),Z7036,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z567,(R Z4458 u120 120),(R (R Z7845 u44 44) u108 108),Z567⟩,⟨(R u32 Z1407 32),(R Z5274 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2347,(R Z6559 u116 116),Z2347,Z2347⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7173 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4785 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1723 38),Z5408,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2531 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z150,Z3756,Z7645,Z150⟩,⟨(R Z1044 u23 23),(R (R Z4966 u76 76) u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u38 Z1944 38),(R Z5826 u103 103),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2811 63),(R Z6901 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4022,(R Z7751 u116 116),(R (R Z402 u68 68) u88 88)⟩,⟨(R Z1285 u90 90),Z5134,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,(R Z6191 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z7096,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4640 u103 103) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1468 u31 31),(R Z5310 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2364,Z6623,Z2364,Z2364⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7200 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4819 u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1786,(R Z5530 u90 90),Z1786,Z1786⟩,⟨(R u49 Z2551 49),(R Z6777 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3555,(R Z7374 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3795,Z7677,(R u65 Z221 65)⟩,⟨Z1083,(R (R Z5031 u76 76) u103 103),Z1083,Z1083⟩,⟨Z2035,(R Z5847 u120 120),Z2035,Z2035⟩,⟨(R u49 Z2921 49),Z6972,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4190,Z7780,(R u65 Z452 65)⟩,⟨Z1302,(R Z5184 u120 120),Z1302,Z1302⟩,⟨Z2179,Z6311,Z2179,Z2179⟩,⟨Z3124,Z7118,Z3124,Z3124⟩⟩,⟨⟨Z694,(R Z4734 u76 76),Z694,Z694⟩,⟨(R Z1497 u95 95),Z5345,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6684 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,(R Z7230 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4864,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1824,(R Z5579 u90 90),Z1824,Z1824⟩,⟨(R Z2645 u116 116),(R (R Z6826 u68 68) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3618,(R (R Z7469 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30399 ok30399)
