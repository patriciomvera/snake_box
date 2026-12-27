import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 828743699055018004) (lf 57349)) (node (lf 10805813393) (lf 9298167898639304491024) (lf 1098987168514834502) (lf 10805813393)) (node (lf 5436416009) (lf 9298059835337991585850) (lf 5436416009) (lf 5436416009)) (node (lf 16980517101) (lf 122606955495466) (lf 16980517101) (lf 16980517101))) (node (node (lf 110510650499205) (lf 3359103) (lf 828760191729549348) (lf 110510650499205)) (node (lf 11745452175) (lf 1135020364117164056) (lf 11745452175) (lf 11745452175)) (node (lf 12396716473473078722576) (lf 8855401035659521736776) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 138554908639412) (lf 1004418179181199434) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10035389081661512712200) (lf 102265520816186) (lf 8707664934791293583398) (lf 10035389081661512712200)) (node (lf 1499191) (lf 7896134290838605381660) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 122605479125012) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 74770817515528) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 7379400270195359711248) (lf 7305793459875714990136) (lf 10537361547)) (node (lf 35738221977629) (lf 1135006070465888308) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852630117) (lf 1004393986301149204) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 972886380290555912) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335431) (lf 3244381) (lf 7231952420594004721684) (lf 1335431)) (node (lf 30239724199943) (lf 810743593928343576) (lf 129756868477020) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 1135009369001230394) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 909832140437930040) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 1134996725959720976) (lf 1098979471933243428) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 1135039055815114776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995625029) (lf 1135020364117213262) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 118761350226002) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 8053612608) (lf 882796791798988838) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861204) (lf 1004393985495842824) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17248952545) (lf 972868788104249352) (lf 17248952545) (lf 17248952545))) (node (node (lf 85835946946058649289785356) (lf 810727105817378832) (lf 1062950674377605176) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 1135006070466052148) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 118757188689940) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 118756383358984) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 9002893894868871446548) (lf 4630814725)) (node (lf 319497) (lf 900819985864507416) (lf 319497) (lf 319497)) (node (lf 129755929673868) (lf 119852807913536) (lf 129755929673868) (lf 129755929673868)) (node (lf 7852679219) (lf 14496292924) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155211) (lf 981874339434151964) (lf 1098986069003108388) (lf 1155211)) (node (lf 1482805) (lf 8855247889082935050268) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 981902372551442516) (lf 65426780905495) (lf 65426780905495)) (node (lf 68726792364093) (lf 134155385634932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83418980840616371454885892) (lf 1008923975214694486) (lf 93464662868010) (lf 83418980840616371454885892)) (node (lf 8120639541) (lf 900815587818078254) (lf 8120639541) (lf 8120639541)) (node (lf 12987084341976450695200) (lf 122604673957896) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260685) (lf 7748434226463977652232) (lf 3260685) (lf 3260685))) (node (node (lf 221207) (lf 1080943082922835984) (lf 107758314094652) (lf 221207)) (node (lf 13490495621) (lf 837769594302578742) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605658701896) (lf 107758515421220) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3178821) (lf 945832893064970252) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 91263491948580) (lf 13355786375)) (node (lf 15772115115) (lf 131948912050200) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 1135039055815114816) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329415253) (lf 1098986069003329604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956875) (lf 837768497676632116) (lf 1062964968028782628) (lf 9731956875)) (node (lf 64325255864341) (lf 85767544635420) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687688) (lf 981902374564741206) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007735) (lf 6124985639985762959368) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 702640708586242064) (lf 972885283597484082) (lf 12282159251)) (node (lf 67623924949035) (lf 7896026217641687826484) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 76972189777932) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 891787497708158984) (lf 3522841) (lf 3522841))) (node (node (lf 1237135) (lf 9298086833846011674640) (lf 891820483728162884) (lf 1237135)) (node (lf 127008023109831) (lf 1080963973643927606) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 6376095780) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 828739303424589836) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548869) (lf 3424597) (lf 945837291111481364) (lf 548869)) (node (lf 1335331) (lf 783712100156669976) (lf 118760812544074) (lf 1335331)) (node (lf 119310502109321) (lf 1008908577555513402) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484325) (lf 118760074985514) (lf 16980484325) (lf 16980484325))) (node (node (lf 109960357789828) (lf 89619861889040) (lf 97862709297188) (lf 109960357789828)) (node (lf 16040452239) (lf 8053751832) (lf 16040452239) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 9298140907827865796680) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798647) (lf 111057050501194) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 102265521111098) (lf 7453313359374526644262) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 927827293198991388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331803290) (lf 105015709261880) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067577) (lf 74772159692808) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 8264843985735028801552) (lf 882806688208945208) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 8265042163909842763828) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7852564517) (lf 122605479100436) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 909801896888844296) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3318163) (lf 972878684514353172) (lf 1335443)) (node (lf 127005338427527) (lf 95665565057048) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772377291) (lf 1008916274136809536) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 122610043519032) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 10939269144) (lf 5369200676) (lf 13624369291)) (node (lf 133602945179827) (lf 7379481341585722294300) (lf 133602945179827) (lf 133602945179827)) (node (lf 46734814781461) (lf 963883578008715342) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 122609640112210) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 1135017068199903304) (lf 1062940778773053478) (lf 1220629)) (node (lf 31339772813337) (lf 9298167905236374257692) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 105012487749640) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 6789167505832317108232) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 819734305072136208) (lf 9002956965054864048184) (lf 85837127663781805736230924)) (node (lf 680003) (lf 9298122882434240004148) (lf 680003) (lf 680003)) (node (lf 8121098343) (lf 1062930883168428052) (lf 8121098343) (lf 8121098343)) (node (lf 3391803) (lf 1098953083654471688) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 1098959680724140052) (lf 10000375941)) (node (lf 466953) (lf 1080963973643681816) (lf 466953) (lf 466953)) (node (lf 61028331806791) (lf 138546787287104) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846332147) (lf 129749620613180) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 1134996726765027356) (lf 1062958370958917668) (lf 10537246853)) (node (lf 64325255864371) (lf 819740898383806492) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248573974) (lf 1008926169741606996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672121417788) (lf 1099008059235991647) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 810733704834072708) (lf 1080983764853276707) (lf 93464663031850) (lf 810733704834072708)) (node (lf 66524816023577) (lf 900815588623450158) (lf 66524816023577) (lf 66524816023577)) (node (lf 140752589668568) (lf 122610043125768) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408145) (lf 9002812823478508863496) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 900799095949033488) (lf 111056043720764) (lf 188431)) (node (lf 1630279) (lf 100061195796534) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 111057050353700) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 6272640659568023879692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 118758396182564) (lf 13355901063)) (node (lf 1941675) (lf 109956800512024) (lf 1941675) (lf 1941675)) (node (lf 44535523123217) (lf 8043708267617806041160) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329169461) (lf 122608834707526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706443) (lf 98966986227764) (lf 134154915053604) (lf 13892706443)) (node (lf 64324987297813) (lf 1080949679992602652) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034163400) (lf 9298167937122211463254) (lf 15034163400) (lf 15034163400)) (node (lf 115457138689183988937637950) (lf 666607515668217864) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 900799095143333904) (lf 1098976173398556722) (lf 14429905047)) (node (lf 138001260109979) (lf 9297978767246163886132) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 76972189941772) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 118756383096840) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 1080943082922999824) (lf 118760409792580) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 981884782378696758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930661) (lf 129757338239012) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457359) (lf 76971988451340) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 6789149498030877360148) (lf 286739)) (node (lf 417827) (lf 85766202163224) (lf 1098993765584617552) (lf 417827)) (node (lf 118760746303624) (lf 8043744288718243676218) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211023) (lf 882803389875388466) (lf 7584211023) (lf 7584211023))) (node (node (lf 1006739467) (lf 783715955024183312) (lf 882806686598234148) (lf 1006739467)) (node (lf 1974447) (lf 1008926169741606936) (lf 1974447) (lf 1974447)) (node (lf 133605361377491) (lf 1080973869785677896) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 115455096930384) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 10939433024) (lf 8707691956389057855526) (lf 5570207763)) (node (lf 135802102669491) (lf 1008892084881096732) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 12818571356) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 1062924286098178056) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 783705505637187600) (lf 972886383511781432) (lf 8043618171440365453450)) (node (lf 516143) (lf 927840484922605620) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1004411578487455764) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 945830694042075144) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 882786895388966932) (lf 1409359877)) (node (lf 1035923583015338118) (lf 927840484519739416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906463941) (lf 113255335444544) (lf 15906463941) (lf 15906463941)) (node (lf 7584194641) (lf 108858027065404) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887580933094851559428) (lf 783715955829489692) (lf 129749620326436) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 6862999529118679597084) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 981897976518230094) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 14497079388) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 113260637388878) (lf 7231952432688632627242) (lf 29139004497941)) (node (lf 66524816023607) (lf 810743598491795502) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 891817738707189768) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 765686709618032648) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 837748703581650960) (lf 1062950674377703480) (lf 720662262378037388)) (node (lf 1728707) (lf 8855446060660679245876) (lf 1728707) (lf 1728707)) (node (lf 843849) (lf 105014500835364) (lf 843849) (lf 843849)) (node (lf 3350935) (lf 6789068428839538032652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3285391) (lf 118757188665364) (lf 1105927)) (node (lf 58827831894059) (lf 1008908577555300376) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644899552838074382) (lf 1008926169741606976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 107758515519556) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 95668450885678) (lf 1062960569982205988) (lf 1171471)) (node (lf 29140480991253) (lf 7379535384781250838556) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 1080987063388209236) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606975724) (lf 6567671468958578475016) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 810733704834072708) (lf 119857707155546) (lf 828760193340211250) (lf 810733704834072708)) (node (lf 12416630964) (lf 963865983540953134) (lf 12416630964) (lf 12416630964)) (node (lf 876645) (lf 1062924286098661384) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 7453313342881852227592) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 900799098364952592) (lf 14496170044) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 1135007169977516086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 14965932068) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 7231871351402665394188) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1140924423) (lf 3539321) (lf 828755793682972708) (lf 1140924423)) (node (lf 1433647) (lf 109959216431128) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9298086864632337252424) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676543674628493180980) (lf 122610043633734) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600842263877932630150) (lf 100066497396790) (lf 7453250308979743342630) (lf 7600842263877932630150)) (node (lf 134702591025331) (lf 900805693018800156) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278171) (lf 1008926171352268890) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105567) (lf 7748299118475156291592) (lf 2105567) (lf 2105567))) (node (node (lf 10330428896601853558792) (lf 981863889643962384) (lf 891813885987225656) (lf 10330428896601853558792)) (node (lf 1126004372998013082) (lf 837768494790950964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 122610043158540) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 7305793433487435923464) (lf 3490079) (lf 3490079))) (node (node (lf 4362346525) (lf 8855401004873196158992) (lf 945863680062013508) (lf 4362346525)) (node (lf 44535120453701) (lf 927843783054721082) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441600868458) (lf 860288695038050342) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211601) (lf 882782498953134092) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 801722101559345172) (lf 1204357)) (node (lf 10773348927598900822020) (lf 1008892084880637976) (lf 134148203970640) (lf 10773348927598900822020)) (node (lf 12175328519692063694914) (lf 8855446063959214129210) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 118759201955890) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 89619862028304) (lf 945857082320945188) (lf 2885804043)) (node (lf 32439284441139) (lf 1080987063388209176) (lf 32439284441139) (lf 32439284441139)) (node (lf 981902380672499858) (lf 981897974504915022) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8658034805) (lf 6376095824) (lf 8658034805) (lf 8658034805))) (node (node (lf 12013707411) (lf 123156241842240) (lf 118758396362790) (lf 12013707411)) (node (lf 135801968418983) (lf 8043744272225569259548) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 666607518017028104) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969217) (lf 747672308961034248) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 7600869285471334072336) (lf 8707773031077955321912) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 9298086853637220974644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843815) (lf 122605479264276) (lf 843815) (lf 843815)) (node (lf 3277107) (lf 1098953083654373384) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 1098959680723976212) (lf 2483134469)) (node (lf 2617548809) (lf 98964099989528) (lf 2617548809) (lf 2617548809)) (node (lf 15839346884) (lf 1080977167783411776) (lf 15839346884) (lf 15839346884)) (node (lf 17248952557) (lf 14965932092) (lf 17248952557) (lf 17248952557))) (node (node (lf 1206980094170578948) (lf 89620667170844) (lf 945863679390810148) (lf 1206980094170578948)) (node (lf 8929061901273753084066) (lf 810733700471226396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12544308438262509764628) (lf 9298167932724164952142) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2072701) (lf 129756868477023) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 131952334995540) (lf 828755796099006506) (lf 46732801187861)) (node (lf 4362543157) (lf 7600896323561772761134) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 909801897895477256) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 801715504489578504) (lf 3326217) (lf 3326217))) (node (node (lf 87971467526284) (lf 79170474868752) (lf 909834881834975292) (lf 87971467526284)) (node (lf 11953940559313576148996) (lf 9298239976024551850036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098313) (lf 122607492284452) (lf 8121098313) (lf 8121098313)) (node (lf 3473729) (lf 828739301008506892) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 1098959680724238356) (lf 4765048839)) (node (lf 12550791339) (lf 113254932676632) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 1080987063388209216) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 122610043617348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 1008901984982138926) (lf 129749620490276) (lf 5301739535)) (node (lf 33538930286613) (lf 837755300651417628) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 1135039055815114836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754468897004) (lf 630578719991365640) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1677910023) (lf 123156242038880) (lf 97861904072754) (lf 1677910023)) (node (lf 1531963) (lf 8265123225404600696878) (lf 1531963) (lf 1531963)) (node (lf 942147) (lf 105012755988492) (lf 942147) (lf 942147)) (node (lf 3375385) (lf 828737104401334280) (lf 3375385) (lf 3375385))) (node (node (lf 1269911) (lf 8043708236831480463376) (lf 115454895603772) (lf 1269911)) (node (lf 113812943986823) (lf 8855337975369133785142) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 14497079332) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 7231925394598193938444) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899086345) (lf 3391869) (lf 945849385739436068) (lf 4899086345)) (node (lf 11142328850567594852390) (lf 981897974504865816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716473473078771784) (lf 1080973869248577608) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1135041812513980596) (lf 1098987168514957382) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10035172900632860393480) (lf 100066497855542) (lf 7231925408891845099558) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 8855337961075482624028) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357895706) (lf 1135026961187274842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 747672307484622856) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 1134986279256260624) (lf 118759604322360) (lf 3959660571)) (node (lf 68723839311931) (lf 98961684168756) (lf 68723839311931) (lf 68723839311931)) (node (lf 893029) (lf 1098955282677751820) (lf 893029) (lf 893029)) (node (lf 3260709) (lf 882780299929878536) (lf 3260709) (lf 3260709))) (node (node (lf 6509830169) (lf 981863891657768976) (lf 1098997069488488516) (lf 6509830169)) (node (lf 4899528713) (lf 102262634971194) (lf 4899528713) (lf 4899528713)) (node (lf 16980484331) (lf 122606687322150) (lf 16980484331) (lf 16980484331)) (node (lf 3342673) (lf 1062968268711362572) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3293523) (lf 81367887282196) (lf 90117)) (node (lf 15100813469) (lf 1080943083460100112) (lf 118760544108614) (lf 15100813469)) (node (lf 119310502125765) (lf 8265069188806141919290) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980517101) (lf 882798991828877354) (lf 16980517101) (lf 16980517101))) (node (node (lf 79174032212100) (lf 3383707) (lf 97860561813540) (lf 79174032212100)) (node (lf 16040452267) (lf 119852807913496) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 8265123239698251857992) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 118760813355082) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 981886984287633466) (lf 828753594928267302) (lf 9731956873)) (node (lf 31339772796967) (lf 8043708243428550230044) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331868874) (lf 105013293342740) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1958079) (lf 882780298319003656) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 7600761199080276983824) (lf 882806687403638840) (lf 12550643867)) (node (lf 68723839311925) (lf 7600959377255090946100) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693637) (lf 1004396185324437524) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 891787499184635912) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3277149) (lf 7453313349478921994260) (lf 1204363)) (node (lf 56628540203047) (lf 837765192095219736) (lf 134154915053660) (lf 56628540203047)) (node (lf 14698537163) (lf 927851479636181056) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 1004413779926663224) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 89620666875928) (lf 107756703416356) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 138546787581976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045651) (lf 8043744299713359953998) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 118761349439570) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 138549404860480) (lf 118758396526630) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 981870488727535644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406669852) (lf 860285394489851912) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304157569248) (lf 747672311108517896) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 85837127537679366701088780) (lf 9297969740255699828752) (lf 1098979471933440056) (lf 85837127537679366701088780)) (node (lf 565315) (lf 8043744285419708792884) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 122610043224084) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1062968268442927112) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 945837291111841812) (lf 9463472261)) (node (lf 3825508361) (lf 927841584031383576) (lf 3825508361) (lf 3825508361)) (node (lf 15839297676) (lf 123151745450048) (lf 15839297676) (lf 15839297676)) (node (lf 8255332435) (lf 14967046204) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 1008895937198424092) (lf 108857020432420) (lf 10537279629)) (node (lf 33538930286643) (lf 810733702887145500) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672326) (lf 1008923970718318676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672658419804) (lf 129749620613212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840616371656237060) (lf 1080981569252753494) (lf 972885283060613162) (lf 83418980840616371656237060)) (node (lf 66524279119897) (lf 95663149285422) (lf 66524279119897) (lf 66524279119897)) (node (lf 106390194929471084095471648) (lf 945830694914506760) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 972875385174114312) (lf 3293453) (lf 3293453))) (node (node (lf 221199) (lf 79172890787856) (lf 1098986069003108412) (lf 221199)) (node (lf 125907571875973) (lf 9297996782744185028662) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 122608700391460) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 118756651335692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 882796790993436708) (lf 11208351879)) (node (lf 15771984011) (lf 8053587992) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 138546787582016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 909835982755938374) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 98966985769012) (lf 1098993765584617508) (lf 9731956871)) (node (lf 33538661720085) (lf 963856087936139292) (lf 33538661720085) (lf 33538661720085)) (node (lf 15034163414) (lf 9298140915524447191126) (lf 15034163414) (lf 15034163414)) (node (lf 1007711) (lf 6272559592575707807752) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 810727101253746704) (lf 882803389674061874) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 8264961099116549947444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 882782499154460684) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 909801896486076424) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 963849490866536464) (lf 972886384317087812) (lf 1564823)) (node (lf 118211393151111) (lf 100063611879478) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 14966030372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342667) (lf 76971183144972) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 118757188206612) (lf 90119)) (node (lf 303139) (lf 810733698323546136) (lf 1062968272872112202) (lf 303139)) (node (lf 118760746303684) (lf 1080966172667183162) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941733) (lf 118758665084970) (lf 1941733) (lf 1941733))) (node (node (lf 109960827576454) (lf 89620667195420) (lf 1062947375842476068) (lf 109960827576454)) (node (lf 131403384971431) (lf 138546787287064) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 8855446071655795523656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 122609103241290) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 1135009371618508858) (lf 828753596270444582) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 9298086840443081441308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 107764958093380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 945830694041714696) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 8855139796094808195088) (lf 8707746009480191049784) (lf 12550627467)) (node (lf 532543) (lf 8855337974269622157364) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 882786897200971796) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 909801897694150664) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 828743701471100948) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 819754091852234776) (lf 127005875298439) (lf 127005875298439)) (node (lf 14698504331) (lf 1080973869248479296) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 1062950674377728056) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 123156241842200) (lf 115454224334884) (lf 13624500363)) (node (lf 102816485367955) (lf 7600842270470639566876) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158293) (lf 9298122896727891165262) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 1062964968028889170) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 1008919577168183374) (lf 1098969576328888358) (lf 15944596496403)) (node (lf 66524279136309) (lf 1080949680529866780) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 74773166522376) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 765686707470549000) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 837748699823554576) (lf 118759604584504) (lf 86322065875085)) (node (lf 1614019) (lf 8855419039062914973748) (lf 1614019) (lf 1614019)) (node (lf 925799) (lf 1062972117538930708) (lf 925799) (lf 925799)) (node (lf 3506491) (lf 9003074032256896827400) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3260781) (lf 972892978165727252) (lf 13221601413)) (node (lf 1333096278577676296) (lf 100063611633688) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 44535523106831) (lf 981902372551442496) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 134148203995196) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 810743601377476654) (lf 111056043720740) (lf 10537246853)) (node (lf 33538661834789) (lf 819740902141902876) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 1080983764853276756) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 5460866824533992112136) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85771907383428) (lf 1080983768276009050) (lf 118758665060394) (lf 85771907383428)) (node (lf 8120639513) (lf 8265042160611307880494) (lf 8120639513) (lf 8120639513)) (node (lf 123709958062240) (lf 74773166784520) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440913) (lf 828737102253850632) (lf 3440913) (lf 3440913))) (node (node (lf 778263) (lf 8043681215233716191248) (lf 118760812396604) (lf 778263)) (node (lf 47834058006599) (lf 981884780365217846) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 122609103093796) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 6567788564747913576460) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 91265639432228) (lf 13356032135)) (node (lf 15906201741) (lf 981894675969933336) (lf 15906201741) (lf 15906201741)) (node (lf 62128917192783) (lf 8265069196502723313736) (lf 62128917192783) (lf 62128917192783)) (node (lf 112434676557187077582389332) (lf 945864779774967878) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 107214464286772) (lf 134148203970596) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 85769960554524) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 1080981566367072342) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 7231790284410349322248) (lf 2105595) (lf 2105595))) (node (node (lf 84626873552489231146975240) (lf 927820693310210064) (lf 945853784457363506) (lf 84626873552489231146975240)) (node (lf 855786745484361882) (lf 837768491032854580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 945832893937762316) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 74772965195784) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 79172890951696) (lf 107758314192964) (lf 1318945)) (node (lf 8486466154191170060422) (lf 8855446061760190873654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 134153237332004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 1098955282677465100) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 7231871355800711905300) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 900805692213133336) (lf 14496268368) (lf 1368227)) (node (lf 118760746287240) (lf 8265105217603160948794) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584210991) (lf 1004413779524010034) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 837759150552727568) (lf 891813885987192868) (lf 1812045835)) (node (lf 1974417) (lf 1080983764853276696) (lf 1974417) (lf 1974417)) (node (lf 120410953375891) (lf 9298239987019668127816) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 122609640030288) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 117658683621440) (lf 882796790993616934) (lf 5570453523)) (node (lf 101717107859607) (lf 1080949679992766492) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 134153237332063) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034785) (lf 1098953083654012936) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 6715425569931664982032) (lf 8707755016679445807160) (lf 1286173)) (node (lf 1564859) (lf 8265069185507607035956) (lf 1564859) (lf 1564859)) (node (lf 134156258156740) (lf 909808494965243924) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522863) (lf 118756383260680) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 81369229656084) (lf 2483101701)) (node (lf 1035927981061849222) (lf 98961684070424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624713357) (lf 963883575726948416) (lf 13624713357) (lf 13624713357)) (node (lf 8657969233) (lf 111057050353724) (lf 8657969233) (lf 8657969233))) (node (node (lf 9887580933094851559428) (lf 810737553593761820) (lf 134148203708452) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 810733699129049116) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 9298140911126400680014) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 14496292956) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 1135020366734786638) (lf 7453313361573549899818) (lf 46731190542357)) (node (lf 3825655833) (lf 9297969756748374245422) (lf 3825655833) (lf 3825655833)) (node (lf 1827035) (lf 891787499385962504) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 8707628889501600137224) (lf 3285391) (lf 3285391))) (node (node (lf 87971467575444) (lf 9297996761853464100880) (lf 1098979471933538360) (lf 87971467575444)) (node (lf 1613893) (lf 1008905280631341108) (lf 1613893) (lf 1613893)) (node (lf 925797) (lf 105014769303588) (lf 925797) (lf 925797)) (node (lf 3375425) (lf 7231790286609372577804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 1062968269248233492) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 102262634922008) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717255) (lf 1080983764853276736) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 122608700489796) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 927837191689322542) (lf 115454224498724) (lf 1140973579)) (node (lf 64324987412517) (lf 837755298235498524) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 123153356161108) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754468946164) (lf 6789032397843495747592) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 98966516703364) (lf 119854821228611) (lf 972878686527619122) (lf 98966516703364)) (node (lf 12416630964) (lf 1008901980485746734) (lf 12416630964) (lf 12416630964)) (node (lf 942181) (lf 1098953083654496264) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 828737103596027912) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 9298059812248247402512) (lf 6174670908) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 7600959378354602573878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 115461539381284) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 7453232280287582666764) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1140924421) (lf 3187075) (lf 93462515236900) (lf 1140924421)) (node (lf 25841409253391) (lf 1135017065582231576) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 963880277192114248) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 108858027245638) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187857) (lf 981884785264377910) (lf 765703202292449318) (lf 1187857)) (node (lf 134702322573461) (lf 7896107269240841109532) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626206978123) (lf 9298167939321234718810) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105535) (lf 666607517815701512) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598984) (lf 1008885487810838544) (lf 909828284765143096) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 9297996781644673400884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 76972190040076) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 882780299124572168) (lf 3522847) (lf 3522847))) (node (node (lf 6509830173) (lf 963849493148254224) (lf 9002956971651933814852) (lf 6509830173)) (node (lf 4899528773) (lf 102260219052090) (lf 4899528773) (lf 4899528773)) (node (lf 1639378441399517284) (lf 1004403883113906214) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244369) (lf 118756651696140) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 801722102901522452) (lf 1335429)) (node (lf 1368103) (lf 1080949679992307736) (lf 118761349414994) (lf 1368103)) (node (lf 12175256455500754599946) (lf 9298167921729048674362) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 122610043469874) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 1008895936393117712) (lf 118759604289572) (lf 5033517067)) (node (lf 63225878470707) (lf 123153356161048) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089988771729391762) (lf 1008919572671791182) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131065) (lf 14966030416) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161191059) (lf 131952334995520) (lf 91265639612454) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8265105201110486532124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 1004384089891045384) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657838145) (lf 7231871349203642138632) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 810727103401459728) (lf 945857082321141816) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 1008905279020630068) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 945837291984273428) (lf 6912794663) (lf 6912794663)) (node (lf 3309875) (lf 945830694713180168) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 319525) (lf 1135006070465789976) (lf 319525) (lf 319525)) (node (lf 13557596300) (lf 113257751363648) (lf 13557596300) (lf 13557596300)) (node (lf 140753663541484) (lf 115455096930364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1206980094371930116) (lf 900805692213452828) (lf 118760409694244) (lf 1206980094371930116)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1080977168320561230) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 129757339123820) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83417800140907063963435012) (lf 131948912214083) (lf 8707691958588081111082) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 8855274920576303972398) (lf 35737953542169) (lf 35737953542169)) (node (lf 70925010313297) (lf 1004413776705437704) (lf 70925010313297) (lf 70925010313297)) (node (lf 3178765) (lf 7231925392399170682888) (lf 3178765) (lf 3178765))) (node (node (lf 270359) (lf 963849490866372624) (lf 107757508788284) (lf 270359)) (node (lf 97926681115941660810297348) (lf 1135006070466347060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 991345) (lf 105015708942372) (lf 991345) (lf 991345)) (node (lf 3506497) (lf 76969840771084) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 765703198936973348) (lf 9597689991)) (node (lf 11745452171) (lf 5637668888) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 123153356161088) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 107758515617860) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 1080959579020197934) (lf 134148203872292) (lf 3154239499)) (node (lf 64325524332597) (lf 9297996768450533867548) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061472918) (lf 138546787582036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056887) (lf 630578720796672008) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 1135030262339436640) (lf 118759201669170) (lf 3691192343)) (node (lf 33539064487979) (lf 981880384332185646) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 76972189581324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 8707691939896383438856) (lf 3408153) (lf 3408153))) (node (node (lf 1269903) (lf 8265069165716397735952) (lf 14496268348) (lf 1269903)) (node (lf 127008023060679) (lf 8265069186607118663734) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 14496292900) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 828739301277106188) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899151881) (lf 3416479) (lf 118758664650788) (lf 4899151881)) (node (lf 11142328850567594852366) (lf 1008919572671741976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396644407632502259728) (lf 109959216529480) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 138554908754100) (lf 111057050402890) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10035389073414974177288) (lf 1135007172595253302) (lf 7453286337776762372134) (lf 10035389073414974177288)) (node (lf 1098979476296319124) (lf 900805695434719260) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825607806998102042) (lf 1080987063925211232) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056383) (lf 765686706262540296) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 6641530507245635469328) (lf 101161244262456) (lf 6107144219)) (node (lf 33539064504349) (lf 1008905279020466228) (lf 33539064504349) (lf 33539064504349)) (node (lf 958565) (lf 105013292859412) (lf 958565) (lf 958565)) (node (lf 3309861) (lf 9002893888271801679880) (lf 3309861) (lf 3309861))) (node (node (lf 4362346513) (lf 9298140877041540218896) (lf 1098986069003305028) (lf 4362346513)) (node (lf 5436416069) (lf 1135009369000771642) (lf 5436416069) (lf 5436416069)) (node (lf 16980484331) (lf 1062940778773078054) (lf 16980484331) (lf 16980484331)) (node (lf 3162451) (lf 1098997065730392076) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 882786895388770324) (lf 155653)) (node (lf 15100813457) (lf 9298239956233342550032) (lf 118760812445770) (lf 15100813457)) (node (lf 110514274869385) (lf 8855364999165921312826) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974509) (lf 1004410480452206634) (lf 1974509) (lf 1974509))) (node (node (lf 900799099506311300) (lf 3441023) (lf 97861903990820) (lf 900799099506311300)) (node (lf 11745419407) (lf 123151745450008) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 8855419050058031251528) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 118760812568650) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 1008908582051905594) (lf 7231952430489609371686) (lf 9731940489)) (node (lf 65424633258023) (lf 8265069172313467502620) (lf 65424633258023) (lf 65424633258023)) (node (lf 999919527894007962) (lf 105014769737770) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445859000902036996286) (lf 891787497707962376) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 702640712344371216) (lf 7748515317645549535288) (lf 14698127515)) (node (lf 68723839311901) (lf 900818887158333492) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 1004400583371014164) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 8707754990291166740488) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3293533) (lf 828743700665794580) (lf 1335435)) (node (lf 100617059360903) (lf 900815587817930776) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772278987) (lf 109956800512064) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 101161445752888) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 95668450738200) (lf 108856349261860) (lf 13624270987)) (node (lf 102816619602099) (lf 6641611578635998052380) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 8265105228598277226574) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 122610043732050) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 981894680869027912) (lf 1062940778772955174) (lf 14161436819)) (node (lf 1515577) (lf 9298140883638609985564) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 801715506838388744) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162371) (lf 8707610875103090622472) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 819734301314039824) (lf 972892980581646392) (lf 85837127663781805736280084)) (node (lf 581699) (lf 8855401024664405458996) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 81370236551188) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 1098997065461956616) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 118757188567060) (lf 10000343173)) (node (lf 466981) (lf 100061195714584) (lf 466981) (lf 466981)) (node (lf 1695823) (lf 131948912214080) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 6376095804) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 1080953531236483100) (lf 118760543928356) (lf 10537279629)) (node (lf 31339638579237) (lf 9297969746852769595420) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996332616565440534) (lf 1080981565829988436) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658419772) (lf 134148203995228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99516339626131) (lf 1135024764781297750) (lf 909820588586516522) (lf 99516339626131)) (node (lf 4362543129) (lf 95665565204526) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450596896) (lf 1004418174752014344) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326221) (lf 801715506637062152) (lf 3326221) (lf 3326221))) (node (node (lf 516123) (lf 1134986279256588304) (lf 108857020432444) (lf 516123)) (node (lf 15369543813) (lf 900819985864589366) (lf 15369543813) (lf 15369543813)) (node (lf 7449976939) (lf 108864469516324) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 76971988254732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 909818389160312868) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 138546787123224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 927851480038883400) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867061) (lf 1004413780866187334) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 1080962874132037667) (lf 14496268324) (lf 13892722831)) (node (lf 64325524299813) (lf 981870486714056732) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564376776) (lf 8855446079352376918102) (lf 14564376776) (lf 14564376776)) (node (lf 974959) (lf 6567707497755597504520) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 819734300642705424) (lf 118759201833010) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 8855256909476329340980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 891789698409218060) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 74772159889416) (lf 3391773) (lf 3391773))) (node (node (lf 1564815) (lf 981863889644453904) (lf 9002902928456405270596) (lf 1564815)) (node (lf 8486466157489772093634) (lf 8855401025763917086774) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 129755190755364) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 945832893065166860) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 81370034765844) (lf 155655)) (node (lf 319523) (lf 819740897712504856) (lf 118761349333072) (lf 319523)) (node (lf 972888033719779464) (lf 102262635135034) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2072813) (lf 122606955757610) (lf 2072813) (lf 2072813))) (node (node (lf 109960827576452) (lf 10939293760) (lf 1098976173398310948) (lf 109960827576452)) (node (lf 8781505959233624260750) (lf 981902372551442456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 1008916275747618888) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 1062960569982378058) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 109962102112320) (lf 972878685722312742) (lf 1204243)) (node (lf 101717107957927) (lf 963856087936303132) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 122609103093823) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 118756382900232) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 702640714760290320) (lf 9002893914660080746552) (lf 14698111115)) (node (lf 516155) (lf 900818889574252596) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 1004410478975811604) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 8707773004689676255240) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3408225) (lf 8707691946493453205524) (lf 1089541)) (node (lf 819750800901554310) (lf 98960341893144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 109959216431168) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 107758515421244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 131952334995480) (lf 14496006180) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 783712102706954268) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045637) (lf 8265123242996786741326) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 1098993770618060882) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074131) (lf 1008919579315667022) (lf 801734197529428010) (lf 46730922074131)) (node (lf 4362543159) (lf 9298239962830412316700) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 882810539452432392) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 7453250292487068925960) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 837748701165731856) (lf 1062968271664152632) (lf 88521223348365)) (node (lf 1630403) (lf 981883682867068980) (lf 1630403) (lf 1630403)) (node (lf 8121016393) (lf 1098959680724262932) (lf 8121016393) (lf 8121016393)) (node (lf 3277117) (lf 666609713080860684) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 945837291782946836) (lf 13221666949)) (node (lf 1400875) (lf 102258876825624) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1080981565829988416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 891820484734795844) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155205) (lf 819750800632234030) (lf 118760812396580) (lf 1155205)) (node (lf 33538661834773) (lf 9297978754052024352796) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415315) (lf 119854821228628) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 630578717038575624) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98966516703378) (lf 1080983764853276739) (lf 828760191998033970) (lf 98966516703378)) (node (lf 12416630964) (lf 8855337970971087274030) (lf 12416630964) (lf 12416630964)) (node (lf 140752589668512) (lf 122604674056200) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457297) (lf 7231952413996934955016) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 8265042144118633463824) (lf 111056849027132) (lf 86441664369572614215221262)) (node (lf 98531217821735768226848834) (lf 1080963973643763766) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960523) (lf 12818448420) (lf 7449960523) (lf 7449960523)) (node (lf 3162439) (lf 6789149493632830849036) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 1062940778772611108) (lf 7305658333200028598407)) (node (lf 1941645) (lf 1008916274136809496) (lf 1941645) (lf 1941645)) (node (lf 53331750412305) (lf 8855365006862502707272) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389300) (lf 1004418178912763974) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706439) (lf 1135006073083625524) (lf 6789167522324991524902) (lf 13892706439)) (node (lf 93091568025198314593222676) (lf 1134992876326354972) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398278219) (lf 9298239994716249522262) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 7453151213295266594824) (lf 2105591) (lf 2105591))) (node (node (lf 10330320810210796666888) (lf 79170474541072) (lf 1098976173398655026) (lf 10330320810210796666888)) (node (lf 1126004372998078634) (lf 7379535397975390371892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892515) (lf 118760074739724) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 1062924286098374664) (lf 3408159) (lf 3408159))) (node (node (lf 2214830105) (lf 1134986279256752144) (lf 1098986069003206724) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1080963974181027894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 134148203995172) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539279) (lf 7748515293456293724172) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 6789167512429386874900) (lf 1106053)) (node (lf 1400995) (lf 927827290380009496) (lf 134154915053648) (lf 1400995)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 1004418177570586674) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885787659) (lf 89619861864464) (lf 909828284765110308) (lf 2885787659)) (node (lf 16107552912) (lf 119854821228568) (lf 16107552912) (lf 16107552912)) (node (lf 133605092909203) (lf 1135017065582624840) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 14496292944) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 117660831105088) (lf 909818389160493094) (lf 10134659219)) (node (lf 135802102669479) (lf 85769960718364) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 860264503768612872) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 6272640657369000624136) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 810727102059282448) (lf 909828285167910968) (lf 15944730714125)) (node (lf 1564855) (lf 8855364995867386429492) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1004413777510744084) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 74772965359624) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 118757188403220) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1008905279020367896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 981897974504865856) (lf 15906463885) (lf 15906463885)) (node (lf 13577380161132323242064) (lf 122609103093820) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1206973497100812292) (lf 819744752848519196) (lf 891820483057057828) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 7379508363183486566428) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262509879364) (lf 8855446074954330406990) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846119099) (lf 14967046236) (lf 16846119099) (lf 16846119099))) (node (node (lf 46730922074117) (lf 119857706909780) (lf 828755795293700138) (lf 46730922074117)) (node (lf 8120639543) (lf 6863008546213539004462) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 1004411577682149384) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 9002776794681489833992) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575436) (lf 900799095143661584) (lf 9003074058645175894072) (lf 87971467575436)) (node (lf 11953940565910847266882) (lf 9298167918430513791028) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121000009) (lf 122606955348004) (lf 8121000009) (lf 8121000009)) (node (lf 3408193) (lf 666609716033650700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 1098997066267262996) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 1135009369000722456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 119854821228608) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 945863680263340100) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 95668451049518) (lf 14496170020) (lf 1140973575)) (node (lf 64324987412501) (lf 8264979100320919928860) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 1135030259721961556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754468946156) (lf 630578718649188360) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1237015) (lf 1135026963804553306) (lf 9002839868166017318962) (lf 1237015)) (node (lf 1515702) (lf 1080959575597416494) (lf 1515702) (lf 1515702)) (node (lf 876647) (lf 666609717040283660) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 7748461248061741924360) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 927820693713305616) (lf 134148203872316) (lf 1564833)) (node (lf 118211393167559) (lf 8043681236124437119030) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 115455096930340) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 747674510131773452) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1677860873) (lf 3219847) (lf 909820588183601188) (lf 1677860873)) (node (lf 61026049810471) (lf 113255335444504) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 981894675970031688) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664461493) (lf 122608834805830) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361898509) (lf 1008906383028650038) (lf 6789203551122010554406) (lf 44531361898509)) (node (lf 134702591025301) (lf 8043681221830785957916) (lf 134702591025301) (lf 134702591025301)) (node (lf 104575551798932480008470554) (lf 1080983765390327898) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056439) (lf 8707529810309797806088) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345582600) (lf 1080943082922508304) (lf 101160438956088) (lf 10330428900450345582600)) (node (lf 35738222026805) (lf 900818886352961588) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 122604942491660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 7748515291257270468616) (lf 3178789) (lf 3178789))) (node (node (lf 2214797329) (lf 9298122862643030704144) (lf 118760409890884) (lf 2214797329)) (node (lf 40136939708425) (lf 1008908577555349562) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868452) (lf 1004413778718703654) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260753) (lf 76971988615180) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 9002812830075578630164) (lf 1138823)) (node (lf 3691372583) (lf 85769960259608) (lf 1098997070428012626) (lf 3691372583)) (node (lf 12175328513094792527882) (lf 1080966173204283450) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 122607492628530) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 1080953530431176720) (lf 101161244229668) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 1135030259721961496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970752647314) (lf 1080977167783460942) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515448) (lf 129749620613200) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013723795) (lf 8053588003) (lf 1062940778772791334) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9298122869240100470812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 74773166325768) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 747672310303211528) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 8264952072126085890064) (lf 118759604486200) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 1080962874132299828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 1004418175557320724) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 8707809033486695284744) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 972885281584218132) (lf 2483200005)) (node (lf 3825524745) (lf 837769590141796376) (lf 3825524745) (lf 3825524745)) (node (lf 129755929673868) (lf 1135020364117164096) (lf 129755929673868) (lf 129755929673868)) (node (lf 1990771) (lf 122609640030268) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 927831143905607708) (lf 107758314094628) (lf 9731940491)) (node (lf 8929061900174174208146) (lf 8043591149838238384156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426781003847) (lf 9298239990318203011150) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366077) (lf 134154915668084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980732527781374738436) (lf 10939727956) (lf 882798990016872490) (lf 83418980732527781374738436)) (node (lf 66524816023605) (lf 837765196256067630) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555735073) (lf 105012487913480) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 7453286321284087955464) (lf 3195149) (lf 3195149))) (node (node (lf 270351) (lf 981863889644290064) (lf 945863679390810172) (lf 270351)) (node (lf 11953940565910645915652) (lf 837769590544482358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 925769) (lf 12818284580) (lf 925769) (lf 925769)) (node (lf 3522881) (lf 882782497342259212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 801731996492808228) (lf 10134560903)) (node (lf 15772016811) (lf 119852807749656) (lf 15772016811) (lf 15772016811)) (node (lf 999912930287337614) (lf 1135030259721961536) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 122608700588100) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239495) (lf 95668451344430) (lf 118761349333028) (lf 3154239495)) (node (lf 31339638464533) (lf 900805692213428252) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 8265123247394833252438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 8707493781512778776584) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 1135039058432458864) (lf 97862709379122) (lf 5838675991)) (node (lf 67624059232299) (lf 6863008549512073887796) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 122604942032908) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 9002839845076273135624) (lf 3424537) (lf 3424537))) (node (node (lf 1564827) (lf 8855364976076177129488) (lf 134154915053628) (lf 1564827)) (node (lf 118210990497927) (lf 8855364996966898057270) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 14967046180) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 828739302619283468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 93464662720548) (lf 79791760533807327459983364)) (node (lf 11142328850567594819598) (lf 1080977167783411736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716465226540187664) (lf 1135017065582329928) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 134706416615604) (lf 122609103142986) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10035389081661512728588) (lf 102265520652346) (lf 801731998506172454) (lf 10035389081661512728588)) (node (lf 134152566751380) (lf 9298059818845317169180) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003407855819) (lf 9298240000213807661152) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 801715503818375176) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 6862891436130552741904) (lf 1062950674377441336) (lf 6107389979)) (node (lf 68723570860085) (lf 1080962874132135988) (lf 68723570860085) (lf 68723570860085)) (node (lf 827461) (lf 81370236092436) (lf 827461) (lf 827461)) (node (lf 3326245) (lf 891787498379329544) (lf 3326245) (lf 3326245))) (node (node (lf 6509830161) (lf 8855446040869469945872) (lf 945864778902536262) (lf 6509830161)) (node (lf 44535120437257) (lf 8265042167208377647162) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941739) (lf 828755794152849450) (lf 1941739) (lf 1941739)) (node (lf 3195219) (lf 747678904554389524) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 81369229459476) (lf 286725)) (node (lf 123156108116112) (lf 1134986279257047056) (lf 111056849076298) (lf 123156108116112)) (node (lf 119310502125705) (lf 981886979388637242) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980484325) (lf 93464864358442) (lf 16980484325) (lf 16980484325))) (node (node (lf 900799099506311300) (lf 3506559) (lf 118759201587236) (lf 900799099506311300)) (node (lf 16040452263) (lf 131948912214040) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222141603906) (lf 981894677983346760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 122610043666506) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 1080966176089964602) (lf 7305739406784581795878) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 8855364982673246896156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868826) (lf 105015306608690) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105473) (lf 909801896485879816) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 8043483056850111528976) (lf 972885284000137272) (lf 12550627475)) (node (lf 68723570810909) (lf 8043681235024925491252) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 81370236289044) (lf 7852564549) (lf 7852564549)) (node (lf 3260715) (lf 9002902895471056437256) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3342685) (lf 7748461254658811691028) (lf 1597579)) (node (lf 127005875364007) (lf 95663149137944) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197963) (lf 981894675969933376) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 118760075100216) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 102265520603160) (lf 111055640952868) (lf 11476885643)) (node (lf 100617462112403) (lf 6862972507520915324956) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 8855401038958056620110) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 115455097012306) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 1008916278633300040) (lf 118758396624934) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 8855446047466539712540) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1004403881100640264) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 9002758780282980319240) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 819734302656217104) (lf 945857082992246840) (lf 85837127663781805736280076)) (node (lf 614467) (lf 963869284357554228) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 122605479362580) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359035) (lf 1062924286098636808) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 81370035126292) (lf 13221568645)) (node (lf 303113) (lf 981884780365135896) (lf 303113) (lf 303113)) (node (lf 44535523139655) (lf 8053751872) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 14966030396) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187981) (lf 89620667629596) (lf 108857825738788) (lf 1187981)) (node (lf 31339638579221) (lf 6863008536317934354460) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672278) (lf 1135024762163740756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658288700) (lf 134155384815708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516339626117) (lf 1008926174237950042) (lf 118758664962090) (lf 99516339626117)) (node (lf 8120705081) (lf 7600959373956556062766) (lf 8120705081) (lf 8120705081)) (node (lf 141302345441441) (lf 118756383383560) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375377) (lf 8707664918298619166728) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 7600959357463881646096) (lf 108857825738812) (lf 778267)) (node (lf 1026930679425286276) (lf 927841584031465526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255283307) (lf 108858027065380) (lf 8255283307) (lf 8255283307)) (node (lf 3260741) (lf 1062926485121433612) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 91264834125860) (lf 11208417415)) (node (lf 1400973) (lf 927851479636181016) (lf 1400973) (lf 1400973)) (node (lf 62127843434569) (lf 7896134315027861192776) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528305913909) (lf 108858027147334) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 1080962874132160564) (lf 129756868476964) (lf 11745222795)) (node (lf 64325524299797) (lf 1008892084880932892) (lf 64325524299797) (lf 64325524299797)) (node (lf 123159866687688) (lf 1008923972329013334) (lf 123159866687688) (lf 123159866687688)) (node (lf 974943) (lf 6789068426640514777096) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 79169132363792) (lf 97862709542962) (lf 14429642887)) (node (lf 138001260109995) (lf 819754096281436212) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 909804096918732812) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 945830694041911304) (lf 3490077) (lf 3490077))) (node (node (lf 1826959) (lf 1008885487811330064) (lf 972888583340376132) (lf 1826959)) (node (lf 7896134315035445444742) (lf 8265123229802647207990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930667) (lf 129749620613156) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408207) (lf 118756651532300) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 1098959680723779604) (lf 155659)) (node (lf 352291) (lf 837755296490422296) (lf 115454895603792) (lf 352291)) (node (lf 110514207752328) (lf 1135009369000935482) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 1062942977796333610) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 734172510832263184) (lf 101159096746020) (lf 1138699)) (node (lf 1433745) (lf 117655797940248) (lf 1433745) (lf 1433745)) (node (lf 102158438020456222074355730) (lf 9298167929425630068808) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 1098989367538212938) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 113260637044800) (lf 828753597075750950) (lf 3422724115)) (node (lf 101717107957911) (lf 981870486714220572) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 115461539487826) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 74772964999176) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 9297861653864642740240) (lf 891813886658396216) (lf 14698373275)) (node (lf 516151) (lf 9298059832039456702516) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 891794096455729172) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 9002920909869565952008) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3440993) (lf 9002839851673342902292) (lf 872488965)) (node (lf 1035927981531652258) (lf 900818886352863256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 1135017065582231616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 122608700391484) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 138549404860440) (lf 6174507044) (lf 1155085)) (node (lf 102816619585683) (lf 6715425576528734748700) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 8855419053356566134862) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 1098993765584724050) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496389) (lf 1080977171206242382) (lf 828755793951522858) (lf 15944596496389)) (node (lf 35737953558553) (lf 1134992876326813724) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 882780300131205128) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 765686708812726280) (lf 3252619) (lf 3252619))) (node (node (lf 720662262378037388) (lf 8264979093723850162192) (lf 1098997068683182136) (lf 720662262378037388)) (node (lf 1663171) (lf 9298140896832749518900) (lf 1663171) (lf 1663171)) (node (lf 991335) (lf 1099000914557960212) (lf 991335) (lf 991335)) (node (lf 3309885) (lf 6124985642184786214924) (lf 3309885) (lf 3309885)))) (node (node (node (lf 882786900221427845) (lf 3342701) (lf 9002956945263654748180) (lf 882786900221427845)) (node (lf 32438747488267) (lf 102260219002904) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929432590) (lf 117655797940288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 909834883244310596) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286285) (lf 837765199141748782) (lf 111056849027108) (lf 1286285)) (node (lf 64325524299827) (lf 837755296893321244) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748119) (lf 1135026961187029076) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719085) (lf 6124949611188743929864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 98966046916740) (lf 119854821228579) (lf 7231952437086679138354) (lf 98966046916740)) (node (lf 12416630964) (lf 927837186387722286) (lf 12416630964) (lf 12416630964)) (node (lf 1153045214564909216) (lf 1062954524547579912) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490065) (lf 7305739390291907379208) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 8855337954478412857360) (lf 115454224498748) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 100063611715638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960491) (lf 6375997476) (lf 7449960491) (lf 7449960491)) (node (lf 3211591) (lf 747674507984289804) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1098969576328445988) (lf 1122313)) (node (lf 15839084684) (lf 1080973869248479256) (lf 15839084684) (lf 15839084684)) (node (lf 62127843434513) (lf 927851482454802504) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 118760544133190) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 837769597188259894) (lf 765703200144965670) (lf 13892968591)) (node (lf 101716973740181) (lf 7600959364060951412764) (lf 101716973740181) (lf 101716973740181)) (node (lf 67626206978131) (lf 8855446081551400173658) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105583) (lf 666607517010395144) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598996) (lf 963849490866044944) (lf 882806686598266936) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 8855274923874838855732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 118756651819020) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 1098953083654209544) (lf 3440927) (lf 3440927))) (node (node (lf 2214830097) (lf 8265105194513416765456) (lf 972892981386952772) (lf 2214830097)) (node (lf 1646665) (lf 900822184887844922) (lf 1646665) (lf 1646665)) (node (lf 1639371844329750628) (lf 134155384815652) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178833) (lf 972885281047347212) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 6789203541226405904404) (lf 1138821)) (node (lf 1466531) (lf 981870486713761816) (lf 129749620588624) (lf 1466531)) (node (lf 58829979639883) (lf 981886981401952314) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 118760075051058) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 927831143100301328) (lf 101160438923300) (lf 5033271307)) (node (lf 1466419) (lf 1135026961187029016) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113218) (lf 963883575726997582) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147509) (lf 14967046224) (lf 8121147509) (lf 8121147509))) (node (node (lf 10403094675) (lf 119857706909760) (lf 91264834306086) (lf 10403094675)) (node (lf 100617327796375) (lf 1134992876326518812) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 630578720997998600) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 6789149491433807593480) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537319477269) (lf 7379508356586416799760) (lf 972888582535069752) (lf 33537319477269)) (node (lf 1564847) (lf 927840487338524724) (lf 1564847) (lf 1564847)) (node (lf 843847) (lf 81370236452884) (lf 843847) (lf 843847)) (node (lf 3227955) (lf 1062924286098538504) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 81370034962452) (lf 1409392645)) (node (lf 3825524773) (lf 1080962874132037656) (lf 3825524773) (lf 3825524773)) (node (lf 15906414733) (lf 1008919572671742016) (lf 15906414733) (lf 15906414733)) (node (lf 16175194349) (lf 6375997500) (lf 16175194349) (lf 16175194349))) (node (node (lf 1206980094371930122) (lf 837759151358033948) (lf 107757508788260) (lf 1206980094371930122)) (node (lf 6863008549520194945170) (lf 7600869292068403839004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544200348022960848916) (lf 1008919574282502222) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298289549712696230074) (lf 129756869156972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46732801155093) (lf 123156241842260) (lf 972878685990748202) (lf 46732801155093)) (node (lf 66524279136281) (lf 837765192497971246) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 909832137216704520) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 6789203534629336137736) (lf 3326211) (lf 3326211))) (node (node (lf 86321998758028) (lf 927820693310537744) (lf 891820483057057852) (lf 86321998758028)) (node (lf 11953868501719538221060) (lf 1080962874669400116) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 991333) (lf 105015306240036) (lf 991333) (lf 991333)) (node (lf 3440961) (lf 747674506507878412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 1062930883168403476) (lf 4764917767)) (node (lf 10994736881380117200906) (lf 109955995140120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 1135026961187029056) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 118760409915460) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 981880387217866798) (lf 6174670884) (lf 3154255887)) (node (lf 33538930286629) (lf 8855274910680699322396) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 131949449314388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105000128748) (lf 7231754255613330292744) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1677910035) (lf 1080987066810892384) (lf 882803388063383602) (lf 1677910035)) (node (lf 1515700) (lf 95665565368366) (lf 1515700) (lf 1515700)) (node (lf 942187) (lf 1004384090159480844) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 972878683709046792) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 7896134284241535614992) (lf 118761349333052) (lf 1826977)) (node (lf 127007486189767) (lf 8265042165009354391606) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 122609640030244) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 9002758782482003574796) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 93463857414180) (lf 40133852274697)) (node (lf 61026049810447) (lf 963883575726948376) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192721) (lf 1008916274136907848) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554908754148) (lf 1062958370959122502) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 44531361882121) (lf 1080963977066709046) (lf 801731997163995174) (lf 44531361882121)) (node (lf 101167217918100) (lf 8265042150715703230492) (lf 101167217918100) (lf 101167217918100)) (node (lf 104576584825608357357961242) (lf 9298239996915272777818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 9002677715489687502856) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 79172890460176) (lf 945857082320977976) (lf 1269787)) (node (lf 35738222026781) (lf 927840484519837748) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 1062926485121916940) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 972885280778911752) (lf 3227941) (lf 3227941))) (node (node (lf 4362346521) (lf 8265123208911926280208) (lf 1062968272469459012) (lf 4362346521)) (node (lf 5436416071) (lf 1080966172667019322) (lf 5436416071) (lf 5436416071)) (node (lf 16175177963) (lf 122610043371558) (lf 16175177963) (lf 16175177963)) (node (lf 3293521) (lf 118756651794444) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 828743699323617300) (lf 1204359)) (node (lf 3154436103) (lf 1134992876326060056) (lf 1098993765584699474) (lf 3154436103)) (node (lf 12175328519691862294538) (lf 9298239979323086733370) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 1062947375842844722) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 89619862323216) (lf 1062950674377408548) (lf 11476770955)) (node (lf 92487031319406406334308386) (lf 131949449314328) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8929206034056095482002) (lf 113257751412814) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 134148203995216) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 10939727936) (lf 1098969576328626214) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8265123215508996046876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 122604673597448) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050849) (lf 7748380183268449107976) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 8855247882485865283600) (lf 101161244426296) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 98964100251700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 118760074805268) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 9002956938666584981512) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 882786896999645204) (lf 4630683653)) (node (lf 466983) (lf 100059853537304) (lf 466983) (lf 466983)) (node (lf 15839346828) (lf 117653516222528) (lf 15839346828) (lf 15839346828)) (node (lf 7852679251) (lf 14497079356) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 89620667334684) (lf 1062957271447273508) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 8264952078723155656732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 1135020364117508174) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329235005) (lf 134154915053663) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83418980840616371656237074) (lf 138549404860500) (lf 93463857561642) (lf 83418980840616371656237074)) (node (lf 3825639449) (lf 9297996778346138517550) (lf 3825639449) (lf 3825639449)) (node (lf 12986944728738600452128) (lf 74773166686216) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244301) (lf 801715505831755784) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 1008885487811166224) (lf 118760409694268) (lf 778273)) (node (lf 15369576645) (lf 8855274924974350483510) (lf 15369576645) (lf 15369576645)) (node (lf 991305) (lf 107764957872164) (lf 991305) (lf 991305)) (node (lf 3547567) (lf 76971182948364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3228021) (lf 828753594659684388) (lf 11208302727)) (node (lf 12550758539) (lf 123151745286168) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 131949449314368) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159669) (lf 1062957271447494724) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5301985295) (lf 1135002774548742190) (lf 115454895603748) (lf 5301985295)) (node (lf 64325255864357) (lf 927827290380304412) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509769) (lf 8855419057754612645974) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056863) (lf 666607514057605128) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 138549404860536) (lf 1098976173398392882) (lf 5838921751)) (node (lf 32439015923739) (lf 819754092523339828) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 765688908842614796) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 882780298319200264) (lf 3490073) (lf 3490073))) (node (node (lf 1826971) (lf 927820696129224720) (lf 134148203970620) (lf 1826971)) (node (lf 127007083520135) (lf 927841586850152502) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846250187) (lf 12818546724) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 972878683977482252) (lf 3260747) (lf 3260747)))) (node (node (node (lf 110510650499207) (lf 3539325) (lf 1062942977795899428) (lf 110510650499207)) (node (lf 11745452199) (lf 113257751363608) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 8265105225299742343240) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1135041812513980596) (lf 945866978798223434) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10035389081661512728584) (lf 927843788759089210) (lf 801731999311478822) (lf 10035389081661512728584)) (node (lf 134152768102548) (lf 927827290783072284) (lf 134152768102548) (lf 134152768102548)) (node (lf 120410684874907) (lf 1135039055815180400) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 828737101985251336) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 702640711002193936) (lf 1098979471933276216) (lf 10537361555)) (node (lf 68723570860061) (lf 98964100087860) (lf 68723570860061) (lf 68723570860061)) (node (lf 827429) (lf 122605478903828) (lf 827429) (lf 827429)) (node (lf 3424553) (lf 7748524298456525225992) (lf 3424553) (lf 3424553))) (node (node (lf 6510092321) (lf 1008885489422041104) (lf 118760544010310) (lf 6510092321)) (node (lf 4899512329) (lf 8855337977568157040698) (lf 4899512329) (lf 4899512329)) (node (lf 16175177957) (lf 860288695306485802) (lf 16175177957) (lf 16175177957)) (node (lf 3227987) (lf 801722100888141844) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p33453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160435e85f2a59349843ba52c7875a14dc29a83eca58b026c12a479590e61e52961c0e502154b06092849e86130e3c18448498716212295fc03507714af61d6806501de0fb2896c20f042244b2118c21300d60a1c11852bb861a48fa159c02b248a0acc18f52ad8f661e36441878ca55707540f2810aa54b14a42a181a3254720b4948c87b0ec9214e42987e48d531aa43538574a513084c118523f842648fa943c6ab0da94a060bd84f8a4f7184c10e827c88bf14dc077845ea32f14a40ff88490a8646463dd8833906a20ca814c38f065a21260ff83a090830e3c10e861304fa072418547d98d4a05f41b141b98c8e19f20dbc1b7039e06e22b6c55b252217ca2b5c0a70ada15ac2b38265030e00aa3c1d09b250e46ba39ad29d0eed1cce40588830eb1009e013872f9eae1c9e123909a8ab31aec2f94219805e03dc05a4027908246bc3998219230e163c84d91ad0f061ccc10c91870b1e46b442091af004e18fc8d285590aae023c01185770ac6158424e919d09d618c420f924d0bdd086642091af004e18fc8d285590aae1ccc04780230aee158c2b091ab095a4a041da87c10e4e1f6410c8fdf014240a48cb4219804e156442091af235612b42bb9281076a1f14397884904321cd2886c7c50c621cbc42485eea053107c275849c8e6b21048d780270aae46b42bb92a30be5009e01391ad0b1e461c1d1909b04161ccc0478023003a21048d785770ac61574714928124f61f0439387d9107208647ef80a1013e465c89b85d10ab6107c20e859909d61114886859723220fb42b285630ac21574119849d24e508662bb8841235e1ccc2c79187250249ec3e487350ef61f14397873f21364a94105808f0046005c05c92750432064c0a89028804f426c2f28733108215dc105859325120e9c2e48027080a46748c886310b2e17bc94cc55b252321144398838804f1724013528990821ccc8d78783a32e02847ef80390476443494887830e4e1dd494452918e66465c05591370b96082c047801d0aca157412a827104611cce42091af253215942b1909b255a4aac8c3804700564aec9489029007a163c8d6820b0aee08643bc873310c24ae48d552bb8c7e19048d2812522a54ae635d84b10ce14a4684d92990aca15747138e2904764434118828525214ade105803904314ad631892b38b9217ba956c5650ac60ba4169902922a6011408c802aa557426c02083a3041621048d792ab008a40a493c87c90e6a1dec93a52aba136010494c8841235e15dc2b2856300564aac3e487350ef60104105821924ea0b4c9569028a563082c957c2e504314ab608c9152a5570e8c93c83bd2052129c08d91a4a553172c2f752a78d7a17c2952c58f213601048c3529ba5364432951c6bd22f14a861dc85f3253f1f1494ec86710914a6e11d909aa533426c94bc05f252b08ec886529385ca4a3e35e867090834a3c420909b0b22461c020820b0aee15942ae8e271c52086411d8247221a3d5c02f8231050a4a4481482e322f149f693e8782a52315942b1804500561b6408480829083426c2c8918700820e8c2bb884125020ee2420d09b0b1a46b4047801d041615942ae87c10e4e1e0c11d910d046209fc1388841226d4a3e3bd87350f92426c2c8918700820e8c2bb83b90b224a369409186a5171ccc4308670a513082c2bb8219250f0b948bc52858d2a05a418f528384160862940c3fb233949fe3ec927d90e61f02013c58f235a15dc2ae808f074e467431880270bde493420e4027804e0074222844707d2464293dc3a3076a12b48d552798b0e00fc25983bca4ef12ac0888140a4eb16241748218a4e71a540b484d8a4e307cc0e685410ed6220c415526f82821de43a9c8510ea549b60cd80ba82a71d7c41a886e829b1aac283408d82a600640a6408b811a005404545f58a62153a2f8c5f50aa217c2935c6d9029149a62e485f2800f001c00292688db3045c08a81e888bf18ac22f44638a6e18ac23146d78dae1bac36c5239842e0bcc91c52598012000c92c52698c820a82933c53708bd1f5641487d4a497492c3c148539106214a932c8730fb11f3639387cca4c704640a7525b800e0014167925aa4c321cc3c141518582054292fc7cf0fb5497600380031083172c12a48018e662002000c0090002165c1e8472b8e56210292dc35b0c820a8a3ccc7330f311f3e39587cea4b3172420e52578fba219c3ff525587560f1a929c41d24a31e5c3c4524f8be649363ec924b90e621123f0c11902a11e5e39a87e08f0b1e5c4338784a49320c43a6c8570e99491e0b18167005549160b281610055490e35581850a0d490606b80fea47f01ac119523d8a66108c22f439f87160e7a340c2ef02320aea33dc6810ac219ea193c327247a0d0c1958a3ea47b0c9c5e7832914c50c9e19e83270676292a91dd1870942469291cc1190c9a0aea91bc1d103b206d291ac1d303b606d2919d1b305ca4272917c4ad094246a2916c3f307fe3e021a8c30d06a148ae1098569056208d2162d22d245648bc85982c522bd48b691682db05860b5c84652318de61bac0c1836ea45f0b2416f9082a45748ac916d22d059e0b94840522da1420b2c8aa522ba11e4534169917ea45318c48be5227809205427d6d227245200bc0198faca453489c76f80391d95489e0188037007a3b32912c1ff0739) (ReplayFast.packedGroup 6 0x40a214ec21105390e861c583a084f70e4413d4253841e094a12bc20f04ad0956107825488430e9c210481b83f649022a1c5290a850f361d283cc87a70e941e9430b871e0c2a13ec39104f910761d3841c860f0e3c1834279872209e2151c21105450a7e108829e8f7f0e2c912439d87160e721cdc38b07350e661c5839887730e8c1dc43b587460ed21dec3a30779122e1d4848a879f0e941e743d1874a0f42243c3a9090d123e1d4848e89130ea424444f98a5613e2226c52f08991dbe3df876e8f7b1efc3de47938f7e1e4a3b0c7bf0ec1073641a81cc8ecf20d43b347eb906a1faa3d8c83510351d3e41a874e8ebf20d43af40138f62004a3bec7b10ef91d163d887448e731ec439c479d8f621e72412c82910491fde41487f68e8720a43a148039052200a42ac85710a91fa642b87e88f1f215c3c7478190ae1e02404c86d10111e7e436879e901f21b4407485190f621e240ac87b1029201e43d88068f5321ec3d4483b910620ea39bc8830e6d204e44188129017220c40547e591061f923d3c8830f4d1e8644187a0907f2144430482390a2208a3d6c8510f59208643388208fe7219c3f947dd90ce1f7239fc8670e7d1fc643a87f0907321cc41c472590e61c923fdc8730ff51ba644386e8907b2214374483b91021ba22adc83b0ab520e641c855a8ee720fc2ad4771907a156a0e6c77103991dbe3b981cc8ed71dbc0e647378ed60732009c73700251cc639880128e5b1cb400947298e52004a392c72500251d960f985290a8620b443d876502f2069443c86a30d8e20ac44187a705aa0d8a957c20b0b024aba1b1c38d06c50d961c6836489f714ac27d44f78a5613da261c52d0985131e29684c6898b14b426244c98a5a1322228c52f08a1113e297844e88370e9c20d441f874e107a20cc3a7083112361d4848ca6bf14a42a0453f8a5214fa99ec1ff26794cce1c99332878f0eac1e3414d8a6605322a7c5310a9d4c7610a931ca60f0e4c983531587624c5295dc5a525754b4e0fe92d2a6bb1c6c42452e78ba24b9a114c0eb04514b0632b92c0a4f30e8c93c535b8b0a4ada3ecc38d0fb10a361cb828c8a0714cc281442f875e10ba340c2170d01117629b845c88b714dc22d44618a6e118218ec39506390c861ca832086470e5419144978762125a1b9c39306e50db61c9836c86d70e4c1b54233842608ca117c213045d08d61098234856f085c15b42bb842e0aea24fc3b1093d12661d88498845b084c11643eb875a0faa26ec53509b9136e29a84da89b314d426c431b872a0c6a18fc395063d0afe10b82be8573085c15c42bd842e0af2132c21504c90fb61d683ec87d30eb41f443e5875a0f921f3c3ad07cd12761d8849c89ab14d426a44d78a6a135a9acc61f2479142e299850a8a0f14cc28345058a661412284c5330a11152e298854a8a9314c42a4454d8a6215329a0c3ad26814c361d8930ca4e714d49395285872a4a129abc133173d4d560b79353905e1d76436875ca6a318c484b42318b4a08c23b6c76d03994d3e2b486788eff21b43bf534d8a262e7a408c83510211e8e43687a2a6971ad45d6534984b20daa9a3c183035d4d163e48862a6871d54431534180d616941f6533f81d6039c01543bb87460eea99ec5290e361502825d04b0956129c81e504ba09612cc8f74a41a67a0d14520533d94ae0ccc5e2449b8762126a99dc1f106ee4ce60bc81a4a3e312ac8f85337831a03840f447698f7e1da298fc1ff263d4cd60be86a5090a13da999c6ad06d94cc698290b9200a129485e45458a5215121e3c047078d4cbe30e861b0ae94cb6417886b90da21aa51fc52903e6146c2a0433586960cd41a38a3ea657030c0db4ecba6564cb40ce819f1d954cb677981991db54cae7748ed503363daa994c05f262f011404151fba0b247ec254921e8937195c24d4bcf979e4c5a993c181017e06ba992c71d0c061b42991c5350d220f6c26d449b824a126a990ca7100ea274298fc5290e3615048c8839e89eb05ec24284f4a63b0ebc2f08574a6372a6c03a89fe86df0e4c1b7531980be020a3c5c7b10f152f3e1a28333179d4c5e525832d14c54c5608d849ca62701140a59311803e020a987c5350a62138a986c5330a6a125a985c5a30b3e1c12150c2110541303658a8c0d06ee311a984c3b10236126a983c6ad06dd4c16982900909424032982c4af0952437a981c3b109352906520832d14ad4c060228088a5ff0c840b28088a5fb035c13e437187260dc297dc3930d5a0dc297cc18303694bde5b392f2a5eb18a43128574876f0e8c1db52f3841e025412b454f8e42153a978c3ff07f2478a977c5cb041e0254966825716cf498439d4a2b864e28ac9778b5f06922d9a977c32f066e2dfa515c327147228ac1988a2ca5db1c2c3635253874e174492992e6a5d700ec97252e987261924326836ca5cf083c04d8256a5cb160c1de527d8b06172c1d1820f012a00ec12b927d07791f2641487c88eab20a43aa52e38f961d5e3d88756a5c3080c96fc6f90dd615327d4cf9b1f52129c7bc52dda5ba12c42528f9ea5bb3e6c2558fa8a5b7159c2b486b6a47f169491f52d98df61bdc37a82270646078414642298df61bdc114828ca5af184c1c880d704f54b56387839ca5a714a438b84770a854b461d1858307714b3e2c0803325614b3604a8218a597)) (q (ReplayFast.packedGroup 6 0x4e745dd484995864de45bf871b109140de3ae87b7074121265618b7f03e24d7c41b87bd28222122598cb3113422dfc81b8bb726af1c74300881aa06f2b0c35388eb08ee11d42378bb3171a2e5c38f854d0a92073c26f8a39173e02345d3813326962eb428a8485206e41341bb92c1260e2dc29a5c6ab272d3fa638e942496632eec4d0942f17662b0c5bf81f1275a1eec3b3838516622edc390854914724d847f480af26ae06a27f4c9a10d4e3fa407b8f6b0c0a022c204844296632b0c5bf81f1275a1eec3b387b10d4e11bc5cb8b31015e4d841c281f1276e069c9f6817b27ae4d2c5b84b3195864d84353846f172e2b0c5bf81f1275a1ecc3c687bb0f621c3c1c293b708be473421f8b310bca4b5c9ed86a310f550be5618b7f03e24eb43dd88330a3a4cf2a16c3d908b950a688e8239216150160f98133280a28faa12c6a708da2e5ca0ec61f110f180431d46a78d4e507410088eb11d2030ca128887265606d4022817f030218349bb802b0dae164403f9254910f221c5dd534d808a1b640a74887910e2ecc3538b7f283a030c9a648878d4e2dfca0e80c304024bf444354258d4e5074a0fc0c3040248d4085541d973e2dfc5618a3906ae02341a2813320494e162af856f0cf94bee784823b1e39206e36a86f70c751a9e97d80cf13424bec353881a910f1c6c44346a7a8322ecc30686d7088610fc2c88415173e19f4353864d0c961b54378871d2462490c5db8b71175a1a940be850d09f24b4c95cc8151059206e4d08b7f03f62eec38792b9176e0a44598938510361d343dc941107414e6610193e0a5732dfc97d862f25722ecc9a6c203036a4be40c28b71175a0de49a691d2a5732dfc38789a103f64bec14a92b906f22dc40c1825906e21ad45d6850f110d4dc60fa807501fd4bee4d08ac303de2dfca0e8bbb273202bc13692fb176e1c741488b3127d61d343dc81ef0daa1ab45b88a3906ee4dc2a0bc39f034e4dfe3b387baa5f750749cc8267284a09b45dd8b7f1586033406092fb17661c7c36a86ad16e228e41ab8377068a45d297dc719015e23ac47486d726fe0ddc5b886ad25f64ccc97486d503b6061c15d86ef282e0a329bfc9a103de4efc9bf80d90a22507c5cb542381b203f29ccd41d17762dfc4d08ac303de1834a118bb327320ddc5b89429285709641374887a822221aa14d41d17762dfc56189a103de1834a118bb327320ddc5b886ad284a2edca13c71d0da950963178294a8471c7c36b844328431b542c886a70cf950765bf941d1585507e9c78baca83b0e149b091d2a8374f2c1dd54198e3e4db2a0bc225055e00aaa0ac15902ae0a843cc8730a7c705e49f1541382fe060401553e386fe4f8a9ebc17702f64f5aa08c3451471503e0c281b4a81b192c984540b862e0aeaa04c8150fcd501e2a29405a6a605d2a01c5910cf9500637686f50da94ffe3a2884ea7fb099413753e5a7ca4b4a9fdc68d0e0919463288704a7f3186413d53f78f7620cc2a253f58f2e1dc29f9c03b01714fc60308084a5fb143c97e81b4a7df1dd494153ed82f20ddc0d353ad870a4eb29b1d36301f94f061bf93c0a7d7035c07e53e9844a0c849f3c6fd0519150e28e870d0a854f96418874d10561e3406b861310f2090407f53e38d460d929f0c7210a994f7e2c89254a7bb1c3c9edc39f0d924f6642887b4a7af14245d653d58d564f4e0c29396a6df4dbc31a53d18a8a4d4c0b953cf882a11329e6c71f26e54f2e3be87ca8e8f1e343a353c9873a4f1e9b58172a78b491419053c38bfe15d29e0c6a302f20e3428e870d03e614a4415882d0f4e4a44428836506c606940d386c90d8e49c404a85cb0c82043c2f7884524c21e5441c825505421a2430b883aa6fb18449be53bf873e4e0c07e53bd8ed221fa9ddc17d0d4a0d929dcc17d09f14ede20a842325422eb29dac05f25114ece2118504a763188431d53af82ba05ca9d6c70f073d4eae0c28508a753184422653a780f203fa9d2c5a507d54e8e0ed810aa74305ec28b939f8d4213e29cecac316fe28e41ab808d173e0d14099851f20554e6e1238f96a7334de49bf5397884614229cac58527274d6c39a85f2a5734ae49bf5391884e02b29c7c42308bd4e36211818f0d6a14229c5c13303491d860b6876110394e260f893878e320e7a9c2c07514714e0e3a787baa7031c6c1cf537f8e360e7c8c88542a6fb0364226537b8e9a03fa9bcc51b173d4dde3069375818e110a42dc7bd10b54dce102854c8eb74a443ad5371868a0e629b7c8590a894db6101854ca6d71d7c3dd5369852626829b3c17b0d424d9624284f690b320cc42c53638fca1d1a9b0c51f173d4d2630c827ca66f1a8427b5335a5a6492407f52ff840617d297ec18517594b961f6840ea5ab016c02e81e8a58b073437452bf8c3e118295cc519173d4ac630f863aa54b0f5426d52a18d422182949c0d901fd4a0628e935ea4eb049432b82bca4e31b1c2c086c885670e54159526d8a5249c2929c3a3254149061ca92fea44b07cc95244f58a5613d22a0c7130a81465e01b926ca053160495c4bcf8b124a4a2acc5810ab1221e1c59196910b0e4c9a448838a664cda440c52b266921ee04d925290f30e4497e4335866a2f3a43ac38b25a921ce1d192e490db0e8c95f48678ba24b12430c52b2501215e01e9274906b162495848298e36) (ReplayFast.packedGroup 6 0x4a70824729e10006a788247000253c42bf8db1046a4a0c1658d28846b53c42bf8db1046a1dec3e494dd07710006a788db1008200e40198d150002538268ad50f1b6100066d88437290e53c40198039008236c411a8d2d1a2a34c46a79259086634f40008d36aa1f521c68a550d888e0f42a57c0c70529497e1ad94aea4b30fe41fb8d3c8003111c92c925f0001542e92f841caa1336c4a4387030de60e5c955863b0529541e1cb9505a5560a52a81c64b2605540635d9252a9ff1b04a634ead82220e4c1ca94b5057e193475654fd8faa1dc2a7dc3ff10d953e61c9839529ef046415f54f582ba513ca79c15302dd53c61ca833506aa36eaa73d4e7108553bea448dbaa9db1cec05854eb858636f2a74c015003e053a694d4871a5153961c98395072e539411654e78f920ee2a72c01f057e15a411754dd87e60ffca6e409f813e0992a71c09501695386a438d2ca9bf1f041dc54dda90e34c2a6dc393072e53662f080ab04c9535e2e58838a9ab1d540a054d3872a0cd2a68c5d10839533e29780df039953363e78728a99725941988966846b0e541cb85a500d608d2a64c405078d531e2c292830e6a49a2a62c3bd291a1f2aa61c7750ef61ddc9328743253a107405a846f0bdd53063bd874301710f362cb83cca97f18c42f754bd89960fae03083eaa977026c2e8841e9be30ddc1c28c0e8f4b1e943af816e9b6352dc6d8466d8ef220fc3364db19b6209146f854b98c9619daa5bc39506a952d61c983952967049432b82bea9634a742f654af8006001412b8785054552b63bd8743016952ae62f8337179952a61bb8b72a94f4ffc05c54a5812a02e2a51c35b0b964bcaa50c73f0eed2ac65598ab106f22b12a4fc3f90b2e527602983d2a93716441e3549989964c22a4bc6450226122aa4ac0452927046c0a754918b22523e20483c68cdf19bc432948d8efa4a0aa45c64b262952261ca834ca90f0e541cb948580be08b29dfc38310e94de61c686a310752db60e981db26f1273e4e78b7506f22db24e7c37d07062fba4e6c1fb277d271e4e789c718d611bc4e649c788ee11ac4e349cf939e31b42368c8aa907125426e46518caa1942a40c6a30d9151fe3909372a8fb0764285539783fa03649cb8544a8f70314a3cc201036951de0c786b50a0d51d607080e3005551ce38f854ca8e34e0c1d0546f82f21a8c1b1546d8e3e51ae30686d4a8d31a4c1915467840a17d2a11c1fd08da508aa32c1fd08e61512a31c51d034d51860ae8685098d517e14b865b05f95176922802b054e0c7aa2dc5170a2a3352a20d44108e211ac637545988e21194583545788d62be2185c33702b61a1c185545582d21372a29c50f143d51460fc8172a89f1a1434e544d8246047c0f4544b8e264f460fc93d0a89307dc1c1870f06760e72a23c393030607a2a22c18306e1277e4ef9445192211bc637544588d211d465d49df9406277c23389d0a88706142148508a817146498f522ba456502aa20cc9108ca32eaa1fd43f19f6280c2368cbaa87f50fc23b846f196d50fe4ff846b13bd50f631580ef08c14e460749390a87701340a747a98f521ed2a1cd2ad04f54e060ff9380a86f50dc4ff8cb708d23232a1bd43713be11944e8543788e611b4637543583064c1a9f2c1ef08ee146c9f25249a49203f2a19c26b06e119e62c68678a86301dc0b9542f826207b40d254258d421b223d5c7ab0349504637a868f0d2a4c2428353b782c20c6a9cbc44d0fd31fa44185379819e06ba9b4c2990fb14d6608c82b6a5fb05a426d4fe987620ebc2824bbb885606342844bb388462eca3adc75b03411fb63b787ec976f06240f44bb38dd61bbc5d6c509174f076c9334b97a77a069a3d5c7670f551dae3ae876a971b4ef436347658a3a1d925bfc38d0f4e1cdc1b18155052e0c7a5b8c1db0a1128e6227844d0b2e4fd420f49a1807623ae1dc88e9816a21263a287ca8d4f2edc9b486a710922edc9cc8bb303fa11cc2368b8d172e187c4d08bbb11d223ac5b881d3271a11845bf8a39175a0f542878ba702ba1814067933d036e110c417812908061d740b680f71fed26864248bb727323fa45d948eb90924edc474c8e906f22dfa474cbb7134223a45cb88eb17764b8638e941c91d726844748b9701ca2edc30f9267082a21249cc8bb316fe07fc9c087bb0f6208040629359036a4bf45d68177273d23a642482010d4e2edc9cc8bb311d623a42328b8d018a2e7e0db9235036a4e5c08549a190922edc9cc8bb313422e7c7f48bba973f21245db9399176626840fe8b7f27021eec4198b9f0a324cf25dbc849176e4de49708bb710921a9c23b8bb3040650645dd8b7f06f24ede5b8939d819e4be2970cbb710924b849bcc9a104024de45cb80e5273a2ecc2a6854b0dde11849db840727af030c96153b7a6f22e5c072884904024e745d9854d0dde118406292c3036e0184980539da6f22e5c42482010d4e23ac4748471171a031496181b7036a4e5e022807f28254de642482010d4e11ac5d99373018a14c437981b7246a1b640859361808a053a970c8490d4e23ac23b847508de2ecc5c68b9704065064970854d0a962eec38384df16fe2e9c5cf81fb073e1eec3d893d3175a1a84242851323b213dc44092c102ee0dbc5b84b31808a4b540154ac3a5aa020a424cb3110922ecc102854d0e3e))) (q (q (ReplayFast.packedGroup 6 0x49a43608d88aa672c3ca98c19f1b112c3e2988533161e2c7c28c860d164938d62bf92b69c4713b45224e138c9a046417982bc9beb38d41658df51c46384c93bc30d247131fe63f846b1901276607b844713b227522cdc0590b360f4254bc63f152e49daa97c5310a6a1024270473190021cc24ecc5350a6614dc4eb848513b154b60ae81f90e1a4d549af552b8e2649b2a94c10b2a4f14d429b8061080a0f9aa92c0f7088e2762a91c0af03ae077c2998129033606c427684a5161d54862988533162e333c2888cd4aa3f14cc29b951d81561784217551b8c9a0af2a8cd3d90d894d0e29a853329812a5e9a18670942f285ca8c8a910a3a2a5aa8cc5110a2e2a72a8bc64d0cfd4fe606f93f8aa2b101ca2c413da5c604f2a1cc0df0c3250e239fc73f0e594efe0ff871b0d42143c1c193bf27b21b1aa89c40b011154369878d70aa1314d429994c2a9bb192c98654c382361262a60c3b12581516603083e68d971c343655457962e514e2878b0ea7b71ad40c78370a74b0e141bf8a4ca7471c3c35093daa51f160c9474fab86ea0b543ec4fa380d64e927c7c5290a32198c2a0932d0d393c1ea2c945715dd285e50b945314313bd6a2693029ddb073c9d14d23812e348a401c5570919190e321864506c5122e023848310064b742454753812e1724a61448b808e122c7898803022200b47768f8f012e3dbc1718199017205043a987409ddb011c2458f131006044401684311f5616149378f6e8917200c1e08047005a18fc2558eed08623bd410582e92a1a12ac31f81111e0e201424584bb09ca3e82783c20b29b93bd60888f091e0e3c3c04b819b09da123440287ff0e8a1f7441080b3083611b42914eed90060f040238eed1e22082ca8484ab0c7e0444400848b097613947d14eed900612ac31f83c1008e3bb4174924f26b61de441f90291f413bb60238f09008e200c1e086311e1e1aec776884b909617c2776c4ab0c7e0444400848b097613947864803808e013477b8edf009600b4a898ef508623bb404b94c08f37200c3cd54c19dd23b2ca605513808e013477b8047009a3b7c0168eef0c623bcc35d85f1109e1df49578ee8aa231bf431d54c18b120b94a609282a4df0b8c0cc926f2505543e1058856aa1b066c93b87532a131de442b54f98c761c8427154f181ee02eaa77c09701695316123900ea8ab025ca2a54898b2e0fe402983d0a8ab172420e4d158b2e0fe468a5417861a0aea927c63f0222082c42b87750ff6122c25d84e49daf1bd43768deb8cea1b426f2c69528a9377e04b85c9249e10726e9c03900663b5a6e6c25f03160daa6e2c11305960a8c5f192828aa700f41ad810f04ae1e1c93087990eea0a8c2a992829b7b0bd4a444db78082162c1de4db38b1601049414d7b8e2a35661ce809f0d392f8e3ca8774967b101c0424ac783e2505a522c1130c8a123202acd3d00a9217e00782a28fab0b043d7c58b0bb30104a6245878b9617ca04fc7bd10e101565b98dbf1ab22914a778dbd1b7636dc16080551af60bd46f585870c8253e43d78db30bb2027c6f285c310bd1ebe6dd82f51bd653e46de86fb07261bcc1ad87af0da6303a3d7c6bf1bbd01566db81d503ba04a417e81b300a9065e3ea87ae80ab196c01f8dbd00aa12a46e98dd90c96065c6d985d9013e37942e1855f0b0619dc35c925307de13942658dcd07e237120cbc00107260e541cb835b032e2a9c182c21d158d065e1ad800107260e541cb8133032e2f8c59a8b37167a0c14a75c71529c31a7443887bd07412f8e1c98395147a087400040998e2a0e8202ac10f058201542ab85532a1253c46de40559b7a0b0408780991b660d6c01f82a30f3a015204cc5d9013e37942e1858329e101563e588732a11004e106809900aa004a522cd59148a36dca758be304da36dc000830329c237aca7cc4ad1bbd5386a708dd30942377a5e1c55f0ade19da5dec393072a2ef45e18385158d2d761c9839516ba2d7c1bb8aaea9c3379437d86f303ba046c325849d1bbe1424a6d8db30daa0e4c1ca8dbd0d820d6c5e14be39b6e0004181832507260e546bd84a90966374c6f5864b1b7a0bdc5ae867d06b6157c04f8db2948b36dc0008303072a29145e4834917c5353e19282f8948b0004181839514892dcea5a8d3d29c236fc6ac8dd316e60b046a78deb05e635ec75684a904da35ec6de82671b6637942e594f1807e0e4c1de87cb0f8a1d5c94e81410be60e14a6ac37f17e5353e69e8d592a1234f4a5a8dd329c235645b982c11b7e5354a7c8d7b29e2353c6de54d5aa1215bc04f8db30b9652d46e984a70c7e0b046de885f8d7a19c442f929d25952dcea5a8393072a0adc9ac82b9021a19345b952aba55621342f94b739bd6374c6df8d7b1b7a53545b9950984da3792a6ac6fb0de609b43684b73896600fc1c982e70d7a353c5b98b8110c60ddca6a54f1a556218aa70cd3d0afa36faa6ec77d10ad4aae3e49278a51f0ef494f85ee9d5b0434756525987260e546d8c64d05e20ae26a7c4ab0c7e4a3a04fc393072e027a69ec23b000134de0218105010917661c983970bb2027a698c397052934b62e585589a4713b420f4001800253c46d88247290e53946914d298e6a17ba68ac0532a1900060008d15086e1c0c379863b072e52ba68ad5091b62521c9558397046b181414a40019b62) (ReplayFast.packedGroup 6 0xed43e087fb1c4636e40598e1300ae357437c81df2865105e059841709de1ca437c81df1c8e0b2c4ec8e1c8e53015ca8644ef882e02cc02b950d086a349c39484ee9a4f542437c81df1c7a0b2c70a89d9a866384a394c0570e525434059930f1a4e276469682471a9127662768e9713b239c2696c5350a6e5162693c0490816104c0308d21820a020a394c057086e54322add30f1cb1105e0598057048a08ec123950d082e34846f9810505ea1a6220bc417083a349a20bc437086a0bd420b8d41083b041499444178a6e14d49a08417020a34d42078d3b088e2e0a20bc5370a6a4d042988417132e2e0c2368b88882f4ca420740b380ae355c6bf855b1b5615fc05984371b1a01041dc87c124ca10d46ca85350a6e1ca42ab826b1b06026c6cc841d088e105c6c840b3816610dc6c64729886a36541d3857f04161ca43e088390ba209ac6c1455b9afe15fc02b8d571ba234b46d7855b1b2a10cc6cc8d8d1b4e0fec02095008ab735fc1058d2d0afe36646e887291b5e36141d3855b253a18c42f586bb1b4d34b602b8d571a5a02cc6d185911b1934b66e88d2c9bd314cc29b80a1085d37462e485cb1b2a547c6c14da387de02cc6c68d9d80964952696cd2d0bca35fc02b8d570e021bc429985371b3a36346d384331b2a13b431d8d990c6232bc64284471b22100c6d14d9d8afe01046cc910d0771361629a85330c7e19046ce94c11b0936d62cb856c9a3f0fcc72c4d0d880649524f7c20f0af2535a335c33b0c0305bc0f3d36b073905266868b2c80af14cc29b80572a3e05244f785d7086210bc047860103ce3834702866b1c021f2c3a28d4483cf079c29985370bae10bc00e80170862370c33587cb0e8a538c07980831a3d079e21880af03ce14c40eb81df0a6e01bc0858db50e8a1f2c3358e5d1ca603dc71781b5033e26244c1860508d6262a6dac5330a6e175c217808f29c603dc74d8e391a8b067c05c49ef93de05246bf4d2da9ba36724f7cd450292015c6ee951f1b6a378c6968dc30b9615e46e894bf109a1d0c96689ee9a5b172c04a8579074600ec6968def2a12375c25092eb24fa1f043e587c506b21fec3a2929d1c2602e42f98db90a2e29126c4c5171b0314746644d2d874612b4696929f25d535160a48de89a370c3411640b381660fcc6c84d0d99ee144467e414980ae547c0a48d01815e09ba39ac5f10e6a4d6a279c2c10119052601c857f02921f2c2798d00829314cc02b85370bae10bc011808f002e00e43a2877d017238d41608193029254c46d34d018a66015c29b85d7085e008c04780170862363472e8d010e861dec71a82c1029d340601c80b9033e38ba587c2e51c6927bea978d1e8b37111c2cd49e3909202e2374c447108a4994a2a4699808a4c440a746978c8a0c0c150466b8afa13ca300c03b1b85173605c94a11c6913ce1dc83ff07e60fec7348d410c023a5a277c245047637d2261c1ff0e360e848c8933c889721241dc4417a682360411d8d7e816714d429b83ef07fe0f9c0308d1a80af14d429b80b30896369c6ca84ef1b46015c6c893410c0236041208d1a80af36bc6d38d8d095a15ec01d83bd0f82499404b80af03ae077c0d880570836111c6cc40578e5212b42bd803b077a1f1c41f87c10f9a0e9c68085350a4e14cc27684f31b3a0ec49608d850422190433586970d3220e42e684170dd220444f184c3098e0fcc02b83d093c714c429a8537194a144458047298a6a14dc2cc85971b024d046c8466b8c8219ac35f8d8889df368c2778d9d09da02bc0f381d70a66366439489d91b22549c68d810b0802278a4ecc5330a6e0fdc2238c688e53366405781e703ae14cc29b84030812364468d810b2a4913be1d58097074e14d429992c11b0a4c3424c82110ad21584086801f291e4b1c68d8d911b3200bc22380530e521f3ca44444b89de02cc22489d92a124c3c22549e381ee272a225cec1015e3a94251844a93b314c429a84e31d0d1fb63ac8172889b1fb422648598ed605b2300c5350a6e545229ec5350a6e37dc9a08e708a770114278c05f011113be057843f2a123aa474580af03ce075c29b84ef1cba01342c792551d363ad4a47840302162762277c0af076610ea059d5330166112225fc46b097b1c5c29f88590c691126057843a816702bc21f84491d0e3ad4a6e8ea5015e14c4299853709da112c74b80b301ee3524a938e71088e32b428c84771966180465740b39d2e025c05781e70a62075c2998537097a042ca938e711bba111c01c8cad0836146c3f18745016512f629885332a6a146c4fb444b89da079c29881d70a6614dc64c8cc91d2e111c2368e712a522792224c0af087e1644026925529ba079c298853503ae149c29b94910806042c6a28d0d1d023a2c73e8d3b1cca2c3c07b84f109de27bc4f389d513c614ec29e8449089612f425f92c493df14c429a84850a1a27ba6a2c0af03ce075ca48810b0b22013492a840329ba14dc6a28ea91d3627666a689d91ce9351605781e703ae52440858591009a495420194dd0a6214dc58784ed1d26351473680f7088e275428689da961f02bc0eb81df2a6e06d458755378a6214cca9b8cc90a3a183466755378a6214cc28d851f0c1a33caa9ac1d703be14cc0da8986aa67537405781d703be369c6ca81b11b3a13b4a998dab0af217246919265108a)) (q (ReplayFast.packedGroup 6 0x3642aabc2ad06dd555638486630d3914fe28d81330a7e4d4c0b6555182d255446f255538e061c0436c814a8c030cec0fb86008ccf04dc33394f2aaa3195c191460182620e04300554f8092052aaa6c3b1075a1352aa5c2170762195c2ba554985520c7a9aac1f902664d5451f5547a48e136aaa2c64b0cf9550e1bc86a32a83198c363553f80d6103aa80c4db2a021352a9ecc9518fa199c5c7553ba3d20fcc8ff433382b60ccaa9cc13702662a92a9bc6c7277b4ef40d253c982ba4f22a9ac6690d4d549e43588510cca549aa99c169110554c606284428e7f1cfc05c54f3a9e61a72a97c2a52509131e0b4832282bf057c2635529aa5e54a4560552f826204cc5ce5529826e2c4a951d2a326bd549e36286e10d395496030845caa471c3428c935eaa3f0a9417e551586920cbc5f655138e6605caa86c51d070a1efaa84c4df1c3554060b1849ca9f70a9498394f183b20c8a184c15b0611537e284850303124c0aa6ec68509914bc638b85448eb707b43ad816ea45b4bc491650b587fe0fe485a54d79e120ffc85b54cf88ce30da3b5c76b02dd079e0fb81310702079c0b8415382a605caa60c6c10d7a46caa5fc18f030e1272a58c17302a61a72a41c169064151be4cf8469172951b6a588776a8c7074426d545b83e2515e1c28874a86720543da542582f62e5ca124deb826205aa4c9c1870a6d06ee37b86ef1bd505d63ae815b02d505c60ba81bb02e125960e081a48ecb1c343b2432b972a267c2368bb086530ca44c98963065625924c9c3370686264a194c9a90d4e0ca44bb540fa81e1a9c5b28337146d503ea07834306562922a07cbed06522a7aa03ca610686317a9f6c34b14c14fae0338232a79307dc9e453d780ba13729d6c18f06e54e5e0359288a6cf30e42328c58a67b30e42368c58a61f05740ad8be4a45b48b47bb530d9f0e0fcc7bd52fd802e007404442eb83ee119417552eb80be017419152c98e2607e42a252c1a1224b0477f52c783fe0baa960c3f521254ad60188f0287970f2c264519182320aea3dfd33d23221efa175c71b27ee1efa05dc29705d502de05d8003016d49f60c1836ea4f7199419e917ea4df08040d7526380c20fa2929c141001e02e26e2c6451b893bd6a6e8ef48aa70b342a9524983f2501a159c5710565490e2c192529c871a347214ddd83f63772915c5852569351604a8d44a3c300e49374f8f8e123e3a886c02f29e13dfe2bc94be9efb11b49cb4f7180ce48aa7a1c1f328c51d961be87649b5f07cc6d74d7183fa35c268fc5111a3d0ef601d83bc9d83160c9344ebb8af24ad2752c391299d3a6e288945a9d2f07ec9f54e938a2a4d9a27ac51509e9150629485409d170e4493d4e658b1639926e9c0411ba53a1e34694829d030dfca374e7d8d5a51b273ac1f1275939c6101940e8a8707cc2a14e6d87464baa433c20f10cd1efe38d87be9cd314cc9214e6580820ee272cce591cca242c1bb88c89ccb0de41c288b69cb323f4491837f1171394e2be94fa8bb3162c25785d8882f12ac20b4e47812a172c12a4e438ae615c4923802b07ba136a71ec50d26792e7e1008b9e9c73109c074845c9c5f01142c8840524a9388e03084072601386e34a92fc9c2b1934178867c86131a1c18449db84b24f6a4e3c9db138d38360c285069c0b080c2a5433380f60ccca284e0188020fdc7bf4df38d5e37ca6fbc06907cd37d60ec81d1036137ce0c284910a0d276e6f989db08d211d465a49db9be6276c23389fc8bb7176c2174df388e611c423289dc9bdf01940f44de9986e11a46144ddd87324ab443c4dd78402038c0f44dcb9bae0fe46eb8dcb07ee3dca6ebcdd71b963dc26ebc3ff080247826e8c3f307f6430a6e5c3fb07e63df26e1c651057914de29b80e503d136e60fb816e9b5f14449af4dab83e207ec0fb89609b4720843ff4ce78a5214b46734d999b32368c5bc813114b5368e09c8133145936665088ab3026e2b826cacf0d1e860b2c7b44d918c4615d26c6c423176615340e781d30a121bdc9334d7181ae11dc92492d2889f03642378611089d34b63268676976f14cc5db4d2784024f5a68fc17b0a792a5e4eb846b13e1156e0f981a48a7b07cc0d3449f83e24fb220bc03d05d22a5a059c1d703be4c3c05994dd082e35c47528057025235fc0d880571d6a066c38086f10a6214dca918b1115fe3a1c2188e970c7611ac5894417816610cca6e930f0a7a14cc29b8e871d6a3a9427684371a4e3aec74b8631088e32ba059d30f0a7a0e946968d1f0ab615f424f80570166105ca848d8d1ae2377475d8ea51c36082c02086451b2220e4a6f4d918b8617246f48e869b1b4c3c24f80b31b0648e41868ddd048a38a26a4c2f10575127e6c18d49261e14f41e485350a663634325849f0032017ca894d8da61e3a940888d490ab6360c01f8d7f0afa4c3c6a08d711bba49bc7214d49a61e352498782471bb93616a2b8b109a83010c6a04d23993a334423689e8900713b44018d229b074c3c6fb48578416215c96488669aff4c3c6bf94dd1d6a12c47604d7f9d6a12947524d5d87de4952340c30d0d01355e1f780889a83017c6904d3b881234d602384f09a5b165c2cc853da61e14f2693c7010de218ea4ecd4b10f891ca6177926289df01240a744178166015ca8484171bae357421a84371b96370c6f1857d0942) (q (ReplayFast.packedGroup 6 0x8fc122906aa21f443c11d909cacc7006400f8088acc308541375581ab0249cab2fc01b00420222b2ec3fb237d448e86a823b2245596e1ea8e1aacb3446411d90acacaf16ec6695655a6e613a2b29d117047642a2aa9c0452aa559462c783c6ac9f4dac1cc564d8b3a114c931564b80be5882b24c1d90a0d591e41087c4ac3702a4809c4ff03213ef67de8199202547f60c58370a0134024b0d900ea013129c2599008a23f447c11d90b2a257444c11d90a2a027401411d9012a24300fc02090069fa342dc11d91209f7b3f4411d8fbc9f2343ac11d912a9c0338048fe83f91f2159161a38a9aac5f3b2c0cf962d848e58ba961c20525853c8e79182472c59590e2cf822eac83440c7a58239211d216e42d95f6ac7f0a94999563d9bca138a836c5c90b9644ca790cf2104763c32792d06d1e2208ec792506d848e41b29c3c85b270d58ee03d8172ac7355ec53756378b7e16f466b56358b7e16f454f485b90b657d2a68c09b29a158ce25684a11f3d3c8e791823b1e1d58c61aa8ef89d9f08ec767562f84823edab16c24120d5506e6d9858b0082506ab15c22506a93c5e78b8354a0db09048365629a04240bc2539026a79736cc9e58e64ac4f0bfcaf782f8ac4b0bfc78bc30d05f93be6b118f171df208fc77f4f17848a3c5ab11c249048e090482f56218b3e4a22b0fc59f050e4a2278bc23b1e2d134e269850aac3b587425984a9235158768c684ab23093d0631f86411e81586e25490e2ac3313742715617a0c6090478156158c7e19c2b09d6131e0208ec78c5613848e58461209060ac1f063c98355fb82960bf27c9c3772bf53c767c9824721a908f611e8f1d1e1108f611e824320cd4beeb0492fa9e3b08dc78e560da3060ffc7a9560b8482091c82d56098482091c8335607ac0e3d7c1fd8f64ac0f10041ff91baac0b0cc452155cd8cae5732b01c03d1dd558067b68247216157fe33a8592ab27129c3d74a199432564aafec78d27f157ee0bc8ac6a4530cdc5e34acba45245d2506ca0d159556a60fb83492bed564ead49592abf3513424c4a0d86922832af6c1ff115707dc455504da09a129c81f54cf82f614442ad5367a6ce30a4af68c2aa6cf4d9c23894ceabef1c641d055f58e3218d2af9cbd717a72f642358bd2abe32fac1978a98a7ef4fdc9ae55ef8232052aaf6c46b18454dbe38b936eabd7108c22e55d5ab621962ae9c01b0052085caea55b783a207840854a19ab5207dc0f88a1895ab56dc1bc838515a956de60d837716515106063843c991b1a8c0bc8c8ca77b1a840bd851709ed32369de86c895972b2c1978a1c837718a40dd86732ba506ee37b86ef0da206ec33992f49843510467d8cb708ce323256ccc2106f20e1456c4c21965e0ddc6104701935627122eec7030e02177413295b7014607a2af4c99908ca265aaf3c46d184557964e283871329578e93a8de482a705740a9944e97ef0e0c5fb538b8a3e4e2a940c709250126ae4be897f06fe26aaaf0d3230ae9577e33982fcabbb0dec1be8aecabb70f7426e41a9826206a24bec379070a25f2aecc60d2995575e0fb81ed12fd453680f914d05a2423aaeac14b05ed2fde1be8bf6aba7174cae8c6090ae9573e42886c2a64b1bdc992860303764cbaae6c1250939572eae595cd13860d0c4b355cd86760cf44bb55cb8d4e26541a48962ab070a94ac1836ea8c7518c2fa54cb8dee1bbc36a49a5ab96532c1a483371349572e4e18977065e26a2ae4d5c907060e144bd55c9931e0e044d155c7839e1532ae2c7150e222702ae1c6f70dde1b42ae0c46513c137a66f489beab7f0aa432c55bd828a06ba506ca110662283251eca4d066228f2abdd5bd2af629b2adec47108ce29eaaddc2a51b9956e612f80acab6f029cad055b58e2a0e725facae717ea0dfc62e5169a2d20b2c86d55b3a152456416991d4ab63046c0a54ad186f22b42ad7c4cb081d56b62ce83ecab57039422e5589ab122df45fb837b15d15456389871518b152ae37b836f2b412926524833114c147fea8a94aa9f0347fc20083f71f0147fe7c983f923fd2f96342868717c956a60ff81f303f22842ad3cb8f1712143c5c355a5957a2afc2878ac4ab4746fc1ff8f68ab431774132559f8a22146c63a559d9f260ffc8f45407a80e2df2acdc2cd22a956666308ae906fe2fdaacbd17f203e0b548a653258ce64c92aa3d54d2a8d56561ba838107062b6aac9ca5f03da2b9aac8c7150e3232420d4c3812ae64dfc0d4558f97720e145604b618d0a2d8293dc38324f556360f883812ae64dfc0d0558b954a0e145995589ab122b041bb8b6eab130e041ba8ad6ab0f01941f45585943204e451a558383b20c7aac0c1692a960c8aabfc023029555ae19b956aaafb0d24ab6481190221eeaab5c70903da04cc331956aaaf711ac5335579864a0c7293ec2ad24f955de37e81692aea37941d692f50426085c19155758c4a18a437e83b12a964bd41098322aae707c41c0839caae3124432c409f83e20e1443a809f2aa955be2b4856f0c5925960f68965073955b609981f7070a147c43a89658f6e1eec3ae876712c955ae0ad868729e555a619d86a6aacf05e47525565863e0c740b29288aa6f147ca9b5353a6a64d7aab1c1f91f1d558609994f2aabf060caaec2a506dd556e1098217063925964b2816eaab321dc3634d918c4e) (ReplayFast.packedGroup 6 0x1584297852b0a5210146f38d5b0c6211e43f787f50f9a208c1e68dc71bc2368c35d85251baa066cb628d7c880b163c2ae84051aee18c4297852b0a521fdc23c87ef0f9a49941e689cb048e35946b38d1724c659342118c83190a1c8431d47f78fee091c68b47f7881235ba202c58f0aee210c29785292dca1dd43bd87cd0fee0f3423d8e7701e603dc6a88047080a4fc2b72c5771086163c2bb92b705820ba41698da92dca387aac3c4552b0d210e29785290c6211e43fc87f10fee1df4423884326b617bc2f885550cca1702b72c04d0fc15b8e4229268adc30bbc04656df802e020a6efcddf0cd24d6ab6ec4a309623954a4c8d8a8faf39341e687d70efa2c3c71656db8a5e14b421c96d98846325ab6bc52f0a5218c423c56d59cca0ed42568de09c83376c5878e40ada7132c24b56d18c16164a747c52f0a563a3ab67cd6b1aaa3594a4c8d6ead931904169829e9c1f099c70756c78a5e14ac296852918ea32646608cc907aa137c2054ded8a5614a46f656c5a932376a243c52b0a5a18fc24354958a5e14a423d96ab07693b167118d8a9b4714ac296863f09463b146d184869d93598c0a54ec58a5614a435d84a30a413afe0308d369cf302840154e61a602362a6c7c2c105d252546c74ded8d7614826d6c7cd079d354e04e80a124cd12262448d53048e37b24e5c52f0a56172420c4489891236b43f787cd2d8e272c7308047079a39e4725c40501110f36297852d079936b624485290a5e11e44e58e61008e18c4764968d08123afa4e5c9cb1b5a122401f852b0a523b1425783b70f8e208c291819d1c953abe2658c729d1f025c20d4d79807e35762be83b8891312241fd8e60891312242008d528913272c6d683ef008e5a3476492550aba0fdc3188e791d7e01841f584cb1d5e11fc4008489094a3b1223fc52f0a521fd423f80f3010d1226295852d0222122240fd265103d272eb628e6113963a3cb6787ef0a5e14a46bc8ec90c625b246ae84789af35b1473089cb1d1e5b3c3f7852f0a5614b4294858f086e35746bc847b012e03dc20d8d530fb653243e783cd1cf15b3e297852b24ca106420d85c9012e3b2421b8d789abb5b14730804d1ab95b264e58e8f2d8a3984297852b0b1e3b242e484192d7349944228eba9a27046c01549cbad92272c2118d132d723afaaf0c3ab077e5782b5ccec92d8a3984297852d0a5218c427483ef0812100c23c8d531cf21fbc3e6949e9a273b2476296c51cc2013431881290dce14bc0df81cb0dbe344c9cc8c3914fa32ecb48c34929e5344ead8814b022e141c0a686eb0dee18ec5838c9d0a3e32f24e5cebf2d9e5b1473084332d923b24026852f0a5614b431889cb194632bc26f93992afe5a424e5d6c91d925b1473086312d9e10cc295852d084e272cb658cde93975b2476496c51cc218c46bc804d0756344c29384df24aa272c2b28d532d7211541f1802b010a042436c56b98a5639e4b5c83f719095b3eb648ec91d8a14bc2958529195a18c4677861f0c761c7467986c11c955b363908548939714ac294840101ee320c642947f13955b2e39092b0ad935b142188e60ad8b37b4b6282471aa55b16b6280451bda14bc2948e650f821f0c3e687f108f603cc04196c78a5e14b40288061079e39e2b56c52f0a525ab2b62c3f11d7e388c73c42a18c8a0a82b61c4a10f5d5b062e4841ead7f11dc2378b92a78717dc9e156bb80d65aeab5cc7210c3e15340e98460a16b42d4b5c56bd945e01d44cb56bb8b4a0fa2b5ccf0307e63c12b5bc07b00f2258ab5ac69109b554f6a9e9535170a199463d466f8b1219bab59c07514251eae0bc87ab27c554d63319534ad63194c3278704ad5f1a34382865309b942e625190b8a1bf129c86f56ad9cca11e4b55c7f30f89533e32486470e094e9e0fd8469274d4d2606f93489c530e14a674e279c52389c0f453f78e3207fc23893f6a8a30d14a2855d18bf65742b54c61108de18d2b51c1fb2d455a9e1ea92a503c21182b52c1fb00ea5a8ea3880fea8a301d4a28936b26b95a860ae86850e2a0e843db875d101e21ac6dc946109561a72a6ec15d29b950c60fa9430ad3f4dacafb46db8db60e822a2c7170a895a761ea943c8a8b07f423b8544ad370d249ae569980524c0a0f3c33b03cd5a5e0a380cb036d5a562eb842ead2716843825691ad1e10bc2af85d724aa110ab41c9cf2d055a3e21f843b2d1b163c92a568b84260a32a37d46f2d16265c2338998ad1711d42378b82a8df51bc5c5568983f64e1a9f3d3e706455a1e257905497e70df41c18bf2ad0b07ec1cf5683985e0dd460056818c96125ab3fcc7b0b7631e2b3ec08700b60184230567b8c1a1b5ab3cc1d303b6030c93795bd028e51d2b3bc1ff27ed59a637b86eb0c75050e1ab831e827f050c002813e97eb0eb4b344bf195be2fc41bf8c3c965b0de45964ad595aa2fd2145c28b2c9559d638b870d18c159ce6778cfd0a2e2c9a20bc589082d3dc608e8f70a3fb097c8fe55d783ea575aa8ac7112a2959c63558508aa931a3caa44309866e0c22aa8c6952aa149f6358927cacdf1aac9d554838d2a520a9cbc5a5272d3a1e0b18e86a8871acca21524f8956493a226c52f089950560ad9414acdb59ac94d53d780c24f5ab35c245047e41a2544c345068e2a22b34c59d0ae9599e94f83b4a217425c11d910aaccb))))) (q (q (q (ReplayFast.packedGroup 6 0x14a423c87ef0f9a1f5c737452187ee39ba279c489023e0ed472b801109e653246a344f3848e376a243c6bb0be10ed62bd83fb2dae1fc43e196d4823f12243cb811f1cbe0ed42568ec2876b15ec72f83fb1d720ed43e087cd0ff61f5c2438e771d56132cb6d852b0a5a330208fc26d1a1a1e5c24485210ee2047c24483fb09e612241fd85b0823f358c7278e8f0fb61f3c3f88d0b1a5e1f5c726840700c2047c72a84ab1cc11dc63cb85211a1a12243b88d631c9e3a3c3ef87db10021f3c3f884871a163954697811f1c9a1f5e1fb83cc8ee3148468684890af60fec1da87c10f9a1fec1e684870fae1dc440f8d668ee30fec1da87c30fe21f04932852d0ee2356c73f84071d5d1f5e6b287711cc514866868797091215ec29585290fae1ff41fd83b50f821f1c3e68823079a14847398d650a46067c718452189120fec2bd83b50f821fec24387c30fe214846ab89d71d4d14861fd8529091215ec1da87c7104614ac29086bf1ac20fec2bd83b50f821fec243949501ee34ac4eb8e3a8ffb12243cb8d0d0fae14bc2968d631cb61ff472688211a5e100468587ef0ff6121c72a84cb2db25b1a3fec52b0a520fdc1e687d310461ff429148219cb614ac29489d71caa121c3ff88210a46066c76249d7880e14ac29684cb28b2108c66047d7967a396c25884a31b1639543eb83f70802393469794990ad210823ebcb3d1cb6128c72a84b11b16046c6b1852f0a5a14a43eb847b0fde1f341e68e4d0996526424c8569084610844eb8ca5040a042c03283ec8faf03dc6978dc10fae047e203811e967b15ec297852907f612b42598d731b4a00ec1dc87c10f861f343f883cd1aae11ec739804500c203cc59e4d0d8f2e12241368d0d1cae12b47594d0d8f2e12242bd8e571ade0fec1da87cb0efa39023fec19f1c591e5e0088d25086e10c43cb8d6f1d0a3a3c3ed87cf0fe2342c6a383c729920fbc7154797802212243fe87970fde1f349328d0d1d1e35cc2588d169a1b523c2968e891a7212c4a4f8d931cc60134686479780221ff4a4784891aae12c43cb87db0f9e345c6858d19009a49541f78403079a34ca68bd48f0a5a345c6aa949f009a34346b24797a91e1e5a6abcd731a16352a3fec0110912523c6ab84870ffa1ffc3f887dd0f2f1e5c6adcd0b1d1e34e26abd48f0a5a355c6b58d170802356c6b283cd0fa21f743cb4d57a91e14b46ab8e8f1cfe34e42008d0b0fde1f34a4f8d5b1cc5355ea4787df0fb6208c3f88d0b1a86352ca47852b0a52148c0c9819b1a320134ad84d0b8a5e14a46854d259aae35dc6928eb900221224297852d0a52523c6a8840101ee11ec3f787cd0ff6527c2438e771d56356e2018eae9a1710046854d579d720044296804b1aae1f6c3e7948f24aa3544201949f1ced349675c8011291e35442008d5b1aee012c21992551d1a100c73b83cd0fa21f746924d5b80223ae4a478d5108021224297852901ee11ec3f787cd079a39dc20192551d8601342588da89aaf10cc7468d25880a383a3cbc7971acd34763f987d09a1703dc23d44f384da15ec3b8852f0a56207c1dc886d24f20ed400184a7083635ac3ed84f30f9e0f3240fc7c124ca1e5e20282691abd1dc601d8e8f24fe0ee22d8c26d0b62359a39ad6ab077116c62bd803b07721f2c3be8dc9161e38ca279d6cf1aca345c2b48d6f0843101ca5e44058a5e14ac04d85d108410f1638f9466823f018468594bd099615a4a2c84972606062400c811f010a1384102853680231224b68858f080a00441fb84011cee354403080471aad00461f7857707ee10041e284f3002234e46e48e631d0a493c7118d92802318fc1d4852b0a5a17244e587df0f2e200424780110b621dc2279c55d09e61cd440f89cb24ca2114915481f9a723a14a5e8e628fef17244e5924d0bd51cd673f96b9139511fe4e5881f1bd90f1620083f707de10cc3fb855d09e615841e2847e89e734746e38ddb297a375223fc6310e6a363c211847f0c8234941f58d5b09e63a8cae68e189a4b350cae68d249b1f0f949318d470996350a39acd651a6639cc73586bb1b1e1cd223fc47f1a8e5b4c6a1447f8c6201841f58d5b09e63a8c98a847f1b4220fc174902889e71aec03086310a5614a42658d6b0be211fc42788230efa1494a87935b032613cc6cd4d5b9d4e132c75947f78c6210041fb83ef0aca158c2ae852b0a5a18fc1e28da31a9639cc030926308fe109c4008d5b00551016b688489080a1fdc70f8dfa9bc3091c6f053f18fe21f6a725c6310a5e14a435d84790fe2211c2f84e1f8c6214bc294843308f21fbc93289cb048e37226fdc4892da210143fb86311bf6387a715c3cd1cdd387e2978529086611e474287ef24ca272a6fdc7f70c6210142ae852f0a520efc21984790fde1f3493283cd139634e47318e8907d6368c2658e7e9ab70434247484380c2392a412c01f02951fde2c78de7080a3ae41238d51020a102404544058b1e15842bb84050fee18c46f38d7703263b0c421852b0a521dd43bd87cd104a0f342918e770962128c6d48eb929323aaa421c245256e38ac16082e905a636a470f811905760c3411d8dfa8fef10140c9858f0aee14bc295852908f21fe43fa877d1046356c3fb8d771d8614942918669256d1fde295852910861fdc6b94d5b8a5614a46f38de10fef1aec29244058b1e) (ReplayFast.packedGroup 6 0x14ac293852d124a312c48a89130f2e115c216854d0c8e15d40e985a108c1249637387310dbe004432d869d10e21ef40df83a090ff11249b68449044221042248d8d0e620884295852d19c6312cabe8a8c908314ac2968d8d1631112611080110a5614b42948cdd1082112458d88690cee16442c68423087121a6324864b1c191126296852919d2149c28f8d110892187ca6787a10ced112629685290a56337437181c7037e3394674865b08464e343ef8c130c960dfc33b88690b221122434cb9725d9210611080110a5614a42968cdd0d56108ca6f864b0fbd1ffe0c786b506dd1f6e43f87bd073d1cc61108ce704421cc20d4c33b03511cc6295852d1b1a338222bc6ab0e0a07542a64405870a1012193c52b0a5a3382110c22103a60c9c22b854d0d2f14ac2948cf088af14a42958221064e1a5c3988c8307aa03944fb80110cb61b9c29581bf03961b7c2948a910fb62f9c19b84568fb7196c6f295cd250a0c9422b47318a5614a4193822101ca1a5c4fb801108ea33bc30f87310f43163431d473183ca149c008852b0a5203944fb847519de187ca6788870ced1a5e110845983a6153222bc0752961106e42292a8864f0c9c211845b07aa08840ed934b1b1a07942938011299e19dc27487da864f088422c84570fe90886110832707aa57aa193c41b064e13a22d6c3fb080234ba285c5650ae619da229c4012961101628f8b8d27150c9e6c68221891e106c008852b04420c9c933845d0c46187c1d684cb07aa0f8c22984f3080a321c4a88cf517ea11d42c6944113f113ce2c89255003615d2202c4050a56142a202c52b07f610042dc8e551a5e2a4c202936d2aa62c840998d8a88a7187c31180110a5614a44a38c8319de2fd423a85910b1a51044fb43278442106c008865b0dce14ac0df81cb0dbe14a41d7832709be0f542d6894719e22a4423095cd1b221644207806f09e652c2193c221091e106c008852b0a52249c19384cb09a61a5c64143278022088424789270a560c9c2298697990e142e535850b0b6b0d24613450b8a56321c008865b0dce06fc0e586df0a15123e31383e108c1114e247845309a70fec1fb8e4c891f11841f1832707f6100472a8d2f0a9a10161028e5b010a12940228d8a864f13a420d42218836004432d86e70a561b7c294864b080a16b429486df039606fc29586e70022134c325864d0c7a149c29685b5129e254c54a8697299e0e5c1ca83930002536c6878d071a0a0c9c5ad8be9182e0884089848f026a093c39846978a56187c2de8cf4864f192c326863d0a5614b41ca80011a1e341c6818113091e36f44028d090f3a0c9c34b45b58a521b7c0e581bf0a561b9c00885bf09a516b626f83d5152233c4a1e92bf1bca2d646778be7066e1a74434878d0f422102269c64d0cb6134a202c0110c9a106c32d86e70a5606fc0e586df0a52499c22e861f07aa1014269cc8314d6321c269850ba9e604cc9b68af489a70c9419b928517a91016008863d0a56142c4a4894d19ea0fec20085b50b5a10143ff84d31c9d1ffe31e94911a72134e2e493f513951016008840107f6134c008864b0c9a18f41fd84010809142e008864b0c9a18f431883fb0802134c202c7ff1c22101428547ff8c961584a4892551a8601346a584a51a31142e295852d1c9e39546b18113091e495c74744058a5614b413384371c9e39547018113091e495c20244d39cbe52446a8441b802214bc295852d09a6142c37e862b124a18f4326864b13ae136422981d91d0a3a8c70c8113091e1ffc3ee84050836382c04794aa924b1bf4aa68623002254041ea83e3124a164492a801b17e9249630f80110a5624946c8858d1d722e9c3188c848a17134c008852b0a4e14a493384610a160f541f08927174e15246414ba787f6395a3fec3af0ff924962958529003624944a38b3d28ce0212493c3af0b22495400d87fc89a7134c91e450ba99e192c32381e309b1134e2698423124d134e008850b0c961bf4aa686230c4e134c2ba492780221f6e2c889271cae0fec3ed89cb1b9218c4b5647db8fb61fc4b6b49278022163475c450b8dfa142c4eb44d38dee249c0ec842309a61172493c01b0c3e1bf429484db254a114c92a8d8d124e255c23a8b3d1136041421d4b718dde1bb4b534189831200aa59ece5707fa351a285c6f708a651f426c445583b6115428549d789ae13540f086fd08c1212e9bf839c90431c7c2a4481f87ae189c2304801808a56c23fec4250ae91fde0f084dc8feb116c22e86f716e11f7e28185050dee2e9a3a9c75326b51f3e296852919851e5e38f95c72ce11abe35786b30ae91dc62c484a30d7e0b94b0a45b181ca1182290c04d24a913ce1928337250a2f9a244c01b0052052a210c0172afd0ed613f9396823f0a3c9cb4011876a047c2908011299237846a5411f8a4213cc201811f0c621224008852f0a521084200824708f21fd44118ded096249540268d7c8843148427984030022122421084b1299249540268d188843122408f86310d7637b4411884a876b14842798489023e0ed4318857b1cb6368c35d8e550fee393c2d884011a5e10842b496dd13ad16c62448e4b023d148608f86310a421224297852908f21fbc3f887cd108e1f5c2438e728a4313cc244811f076a00441fb84011c9a523c69944f3823e13cc29086310a5e)) (q (ReplayFast.packedGroup 6 0x4429788210892158c2b2858d0c46199c0e781d10a9215c437686eb0a1216d424984db088615dc6328c7118461a5e637957d14cd15de20983dd0aed199e2a580508c4701442a58011005214bc0288e05174e2bbc209806f15be14b4580865b0dce06fc0e586df039e28543119273141a52c458446238a5a014470280290a5e2c042498011089200a429780511c0a2e9c577840b082601842c685650ac6152437585090aee110a2dac051104200a4008865b0dc614bc0e381bf0dbe14b4311444980a23814410802900221b8c29781c7037e1b7c29684490cce30cc5808cab192e196c2da46678022191c32586492c921362224c05110421122311cc97186632ac2dac40514ed15c628386eb0a910146294852f005201445828571002106260c681888aef010c73c45718a5214bc32d86e7037e072c36f8c9b196e29ec099834b29e5014600880290a5e14ac2948cad00a215c437381bf03961b7c2bb45ada4aa01340db457794f615dc32d8cb7036e04a4b488c368aef21a4219966f0ced15c60678011005214bc2958529195a01442218571180606dc35a8869030a0dbc179860d0cfd15c6294852f0052179461b85710c1a32e22b8c0110cb61b8c0df86df06f21f6c36243cfac8e148a028c52f0a5200a4496892b0a5a32942958cad002215dc2c8858d0ae20fbc2d68443085601447618e5f1bce39943e087cb0f8e1f343be88230fae39dc1ee83cf0326032c291802b0942124c75543cf9cbe01042978529160a14bc2958529195a099c94193db079e3922028c63100a10f3e1bd8c0280a316b4014852f0a5614a465680110b1a164421584430ae20fbc496892b0a5a329465a84790fde1fc43e688470b6a032c3118e0d092600ac02883dd079e3934b568dc68c471bac37b87a08b6b14bc2948c370a5214bc582858d0b22110c05785f10a5214bc0e386df070a2b1c28f8c9a8b5b00442c68591087115c600885910aba00a4297852918d6134c93185ac8a8f2c9c23a8988864f1c7433b402980522ecc193453789d2138c1ea862288a7164433b43b186920e1431895192b690c9e01485470e3e14dc192832707621bbc37680110a5619dc2c8858d08a6249426f875f250a573431183e30ae216b469b844288a700a429b83270a5614b4229891516e215c62da8a6a8a8f14a429583270a6e0d1c6284537864e004432d86e70a5606fc36f85290a6e1a7443887bd0742314229bc3270a5a00a4390852b0a6e16ec66f453780521c8429585370a8e321426f8b708a8f14dc014871f0e420c9c1d880110cee004432d86e70a5606fc0e586df0b2216b403794b1152514de014871f064e0ec4008865b0dce14ac0df81cb0dbe14dc26f869d0cee21c42c887bd0a8e297461394b100de16b22a3c1bf0dbe0e8229bc0110a6e16343188eb88a6f00a438f83b1089319dc0084327864e14ac62a834515290c9e193852b0d2e2a5462a83b100520044295871f08922dc464384530ced1156102854a889300a4295872119ea1c7c67c83b10022137c64384490cee11d4ab685910b1a27e4a988b22876300a437986ef0dda004432d852b0ae215cc326864b08aa0ec4390871f0cce151c398862307aa0f8c26884490cf61acc6438cf919ea2a5462a8475068a27e4ab6853716465a5ca0946b38762004432d80290c9a115438f87310a561acc19292850ebf1d7c1a48331148d1d7e52e833717951ace01483b10e3e0044333865b0c9a115439884490dda1bbc325862307aa1b9c29581bf03961b7c34e886f0ebe1acc52e8c2729e652c4a18813300de26f46938ae48e631b9c29581bf0dbe14b46718c4b19c21f3c4928d588ccf115433387308f9f14ac296838506f22c649188c108f2f1b1c9ec95b48e6314b42958ce11896249400886b38cb61b9c0df86df29c1199e01483b10022192c37684d903a2152a1d8c4550022192c2b985710ac200a437986ef0dda14ac296852919ba188c1ea8c83076213640ec81d103c2058c5489267084e199c29585270a5233247518d4729922cc472b84a91b41199e295852900de01dc59e89f7086656da1d8c52908aa14ac01486ed0dde0044325852d19ba0ec4311445580521bac37780110c96108c22d845524cd188e3fb846087630f54274422182622e6a014c221005214ac29483b11991114e0088591174d0ec622982210052004429484230fbe1fd41d8864b07aa0f84265893718ee188c5d686b30d5e13cc2c684388c47004431184f3174d114e11080290f9d11262958ccd09be31d454180110cb61b9c0df81cb0dbe3104216c34908a50886014852b26e608846c689e4844310b42a484df0052004432d86e70a5606fc0e586df1b1a31045418c75199a01dc110442d805214ac2968d8d198108861a494b080530884224887f283221041108731089221fc008865b085a1bdc2a681cf0cce3fa4283864b260600a46c885910f2d199e373852b037e072c36f852d124a5584546442d8cce0884398844910fe004429385490a9a073c0e981d524ce1184a6784e5075e0f5c2018797124a1aac21685072d3215d2492c52b0a5a2456625834915191e5e008852b03961b7c296858d2bfe36345d18c4b0c022a32333c87f00221e5c2c6928710fe00442c8858d2bfe1cc411086e70a5606fc0e586df0a5a2e8c3338a8c8f2f21fc22482210022) (ReplayFast.packedGroup 6 0x12721c9c2d305ca0ba480c4305860a0b44171915e860b40e4165901c832b036429787b70f761d743a781cd02d705ac0ca80f886074e0c07d42b986ee4e220d3c17906fe069a14fc517284906ce30f83e308c102e6af1928480ab38fc0ea81dd00aa367c0d980b9033a3ac205cc0b9053e2d740008397043a2a9214fc0551b3e0b8c6ec41e595625654aee8ace80ab3764758805508ae07942c8839301720e549ac8e1705961bec37981d503ba17d415c867f053e192c3608ea10a0e3adc21b84311ada06d4741819f09da2af215cc6fb0de651aa14fc67f17422ed4325850d0a0e2eba135c0cf0369079675e839301720e549ac8e170596000437d86f3072e3ac435f86d316d2087459940b98002078c0f281d503ba02e470b829f1b3e0bbc1358dd8853f376405c8e17296a3a8475884a51c7e067408882c10002078c0f281d503ba00f40a0875510c61dc475e925904d708dc71340b99bb202e414f82b9007235b205cceb103aa38fc1358e0906b60e4c0ee83971b3e06cc0ce80b8857338fc1358e0906b6015422b800103c61bec0f286f303aa077415c843705ea1b5471380cf06050ae614f803302523ac40ea86f30bea38fc1358e0906b60a5c37d83931d7a0be436986bf064a2fec60d8a550e361cd214fceb103aa1bcc2fa8e3f04d638241ad82c10002078c37d839303ca077411b8e2705ea3af43698641106a162435f8779183620fc3d686710a360e22135c26b0072099c6b6426b872e0e4ca6c8e8304d23adc71f82c129fe3ac2106c0f3052902e61828aa680ab38fc02a8eb11bb2083470b82cb017201042c586fb03ba4a0cb6185d90ef63a846cf87432916351428494db1c1102e66ec8ebd017238fc2c58041106a1dec3e48eb1095a0ef205ccdd91ada38fc05c8eb704d638241068e17008220d41ad877524c24b9c21a8e82841b0e4c1ca820d1d7a0a7c16082e926b2367a14fd4b51d420834ac98ebc841b52d475083b316e6162c1c9865b1c26367c75684a923c238fa05cc393072a083475e80b91c2e52d4709864d1bb23a846cf82b909521f5205cc0b9015e01561d98054817302e47048d6d1bb238fc111d4a3059649843ba935a817302e40208dd8817338fc1cb839329b23a0c1068ebd0b06088c1338d6d1bb2025c2e482cb26b64e4c3ba877b24ca1d0c20f80b909d60dfca458dc51d41088e71f83970726536474183b31b3e0b3411180af00a9088e2c18d6d012e066405c87430ef64a0c6ec420d9c7e37640208949094e3a84a5a8e17129a190432d85830bca0e8c000820d0df60e4c37983970d7a4abc36887750eee1e5494e8ec11d06536c70485cb06b60a7c41c8223167d0c0e1818bbc929b0b3c71f49499bb20e4c1ca87af05820ba41698d9f26b2385a07ec7bb0fd611bc30880d9279e036423787bb0f721d3c42a80fd2d5202bc2f2843e8a6b14d49fd492d88de4e1a493c28525112496a1a836f0d6219fa48ad1ff153d04060228d1281f703ec0de81008edf0e3c0ad876e9103439425890e8900f07641b744b9a6be12e4403882c90ff1c3c0bd8517158d21c6347832106460aa41ab486f8d62555a420c3d52b551fde2ae934e8fbf0d1c9ae429f8c820d6c14f46238b0a188a3ebd61d2c511f3e19f834b0d4d1e86ae68de48ea70bbc1ab473582e21cc60fb90368543044c15046e78dfa592c19046e3a3760fdc8db46df88765a5422146b3ab9a522c17c444b87f6112a34bc03b25a102c601c9283294202c2225c44b016d19be01d87350901199e1a393ec8c532a7c1a28c5e8c4700e43a945b5842a5a2a2bbd273247d158e70d93972905149e153831a89a7504c0d744579a7a36fa182c00107260e54182444983ee07ec4b9442d82ba514220ed5d10da1015e02b8de2880b4ffca5240b3841e025439240578166091c11d803d1a9a015c6fc43b1803a5b7a1a1c8e910d902ce123823b1a9a02cc6c18ec70686015c6bf82e90cde16fca0d8eb51a76397202bcda700ae10746ba43438c8218fc70e93431d51072e387833d10ea1edca9387b4837f143471e92b911010536289888080a320544064029872e18a438240118a5e0044014852b076201442968ca309be31a42df8cb080230ec402880290022196c373852f037e072c36f852d029a137c64b8c33195229dc1a4956129e62c040948203030a06ca0a6c0510052004432d86e70a5e149c0df81cb0dbe158c0a68a59187630c42028adf2ac204cc1928343066e2ddc5e38695250a54bc1798d8717e21c7c22b44058a5e00a4028814d18460ec42b1801128324db40c288690dd6141c33b84cb0b22134a0a6c05100220534a0c88690cee16442c681c7819e110a0a6c0290022196c37386e30a5e071c0df81cb0dbe05342bb842d193e2c242028a7e885b00a4008865b0dce14bc0df81cb0dbe11242168a14889300a4008865b0dce14bc0df81cb0dbe11242168a748893196c37386e30a5e071c0df81cb0dbe101454083850a3e3912202c405089115de6328c710d2e2bba2b8c475160d053602883b10ac6149c38f9473039e05342668457abb2115a2b1c4e5076111266508cbf187a0d24ab043b180a2004422483b1104216442a581cf297215c2224c449076314bc014852b00a230d4008865b0dc606fc36f8e050a9229e458187210e3e32c465783b1196511265d380510052))) (q (q (ReplayFast.packedGroup 6 0x3641bc90a9222e08e411b8d0291bf11ac44b48dd851e069246dd1110476427a25fc1ff097d236646d894711b2230a46dc8db1182143445f48db8a22146c49a48d98a2a24da1b9c1a5051e0dca468c105291e10f244cc1fb2bed106e22b84e486e72264067821711a21bac10a8213034a1bbc14681db06e61c7c20d4899842e2344375821504260694377828d03b60dcc38f92350837396410b88d10dd6085410981a50dde0a340ed83730e3e1c1c148850b1132236420d89390b7624f246cc8c50b76231a20dc1a50522106c469c95d0b76257a20dc1a50eb6147c20d88d311af16ec48f48d38a3e07bc10993890f761d3c469893108de582494948d38426198c7c84899913a225444788a11132227c44993890a3e4f64aa145b5842e08541b5836d03b61bdc2da48d1834a22c410b8213042a15340e881d327ce58c2467c0751151106e72c81a50522246c462895d0836241a466d62d1d9e3b32458c0210036020a452c1fb125922461a296a48eb703bc31585b480a31a2c02841a591a622c4468875b11be0e140d280210426006c1498d168eb7069444888d90e42234c45888d1042e084c10a8d110c06233c137837702f202bc2a69401114a074469583450eb60c8c0ad88cc9123234c45881a511a2085438d889111be344438e8603119e09bc0578f930a221b5435588d69123234438d88d3116207c410b8215070a147444888cf19ce0db446b869f10fe4f7405785e52cc1224646888d3116207c444880af1f25235603a817088371a8c0bc870f03e239d47c993dd0f661ed43d3885106ca49c420d8e4691a70694465c0cf0c0a5982448c1a511a259842f2860311be0de435193dc90eb477c85782d322b906966a18d4d11b6234446f887511620e140d288cb1a961eec3d987b90ece1e9c42a88d311ae339c4678e81060a344c44888d8860b04a416a830491a723440bd851717aa22920d2c8df11a221d4458838503e2353446d821711aa515c3dd87b90ece215417e812911ba236444888cf19ce235c28b81a4912323441c281f10e3205e499d81a10a2e02bc46b96611b1a179446996a91a1e224246acd4d042e353a43acd4d042e21d41928d2511a20cec452487591be351c46786a311a20de446d87191a66229446a81f710ea1ed442886c90a32144c46c88d71aa3033c7384d4d9a86142a6a5c8d1289222926a3c217042a2e8a6a1c215052a031c69c4d3b8c1a033cb304d398c1a09ba699c2150bca34be067826e9a5704cc46a4d2585f2232a68cc0210426006c68bc0832c250c1610b83052165339e0c78ce69a270e1428e81f3183638a42ad88cf11ae05dc67348dd9a2620dc0f9928111b9344e3de945b11a1344610b82152665343e9e688df0a3e2352312c62505191a760f99280855f0abc1b9416f8d0e056c3ae87a310d605bc184869d1a1b04a4a2f4d0b89963e8a684cc8f15ee145c6414d07895e12a48d34d058c421b9a09ec03f022204f41dd4087808e021a681c71b2d4533e67a08f490c8a3e7a679c5150a3e146c6794cf186fe2e02674cfe323a6066c8194ce7842e085435a837299c707c40f7889499c314743644cdf99be0e0c1c08b1699bf2e841c28ab899bb0fcc1fc8f5e999b3bb40d74cc98e321cd2661c1f72d3e36e265bd093212a111c84b4cb38c6240b2657c3f92301328e38d9676992f0fcc7a7415f8d16057a643c70d26bd31be20784e8829b1a1c0a643318d0e0cc434e4c69a382129c8ec414d866e558a028c15f00a20532625c1cf25bd30d60fb95f682bf12140af43af86624d721d5c3ab075e10e4136843a986705746dc4c1f854a0bda60dc37f2671305e0e783709827033c0db4c11ab9e20b2496c61112592fee1c2887e8f0b19143c24be9849a09ba5f3c57f1b892f561c2942f26fe51220d2c1f102f606925e5c6a10e1e1b1a5e3c0970ba2095a5dec1df0e092ebe17a814e8f0b044c1ad82a30f0a4b9a5d3c3f1088e217c93f94549747060c1b5441ba4c2106a553c3fb2a752a965538aa4972f0a9418e831b0dea201a5c6cf21048e09048344b738a1e54b25aec5830bde4a7c4364b5ba09647e482a84a924391b4637a86d096b30e4c1824b3f862a08ca59ecf251e461b04b094b3380ea3ea2596c61126dd2c8e03a8eca96074ea4a04886090a7214cb544ae5a43647d4253922295af12942508eea959f187c22d4747a8461d1c9fc446381de118a55ed17709da45ca558c6a11d261c2433188132ab12a9e1c281e4954b0794aca94a89527468c86d82d723a92a4654882e506092a46548900f059e3ffa548c2cd05ce423227ec70509fa0f8a546d6ab08f929e6152835694d7062cadc4a6786f2520252ec465176105d60ba87b68ba7174c2ea8704948f0f6c34a958094370b7c16b91dc941b182c2fe857493af54a450d8139146d254e5898c4519a2543466c495185ea0d5a4a7d215208a481486a8857228d2206440900a886b117c21a494dab32253456b8385183d25361bb8b2c898b12142624949814602942f147658afe15f42bc90be8e6711dc3b240e7872e039c05481e8898b05740b987330989218e1c38bfa90bf00ec1dc47d5acce17c233fcd2d05ed0eb601f83b882c70eb41ed816309b212542ba45d986b6217c12b457788da29f2263c15d2a26537222bc695098d10d62bb9340883f0dbca6c43e3ad62) (ReplayFast.packedGroup 6 0x85422886c90bca09bc98f80cf118511460d282710d421a8c48188b7072706144658305a8f60a5210fc0b1032639642448451043e05e447e89050a3a4c7a10fc0b1032639642448451043e1eec43e8e7512320c1438681f30a3a4a8a10fc0b10326396424484510ece087c3d387b310ee39d4182c21511fa2464351870d1e86221c670421f8f621d9c41980b1032639642448451034a09c41048213060a223447e89191d024f8c28e85431e86093c2ad92a10ede00dc0878917052a246c079846b29c6243c39d84230e4a087c88a43058ece085c10a8e750f6a21443cc89050a3a3d0c2ad80af025209bc2f286cb0cb60bf44708393060a420a3ccc5530a3a147c49b4451891202c40c98e590f3222742608451120e16ec48444c18426446c11d90ae88a3147c48885170a3e05e435185e5034a1c3c0f88e750f761ecc3da87b90f4e214442a8e8127c61b14260821d04ea09cc228889f1b1a252a260c21320c2445416984310f5e444a228c7eb0e1e069410b8213043a09d4139889f11ee24bc22b852f1d4a11444a184c126f1227e0d2870f0722085c10995f5002216ec9bc87370d06055419188f8913b06941388215106b52bc137481d84de0414b0947998326396430a47938a3e24423b7c215015e181413747698cc6447a30ad47f1a31154e73a87b510a21c3c0bc821514ce221c56344898162064c72c819309f2228445888af00ea24fc24481331dd113e614988d28347145449f40b1842e0854673836d06d6227434f86eb02ee073c0c180b1124623ec4aa88c9065a07c40d185530c2a13e22a9c81d0f7a0e8438a895e83470694058889d11f6087410b821506d6060c4648ce712aa073c1b686eb0426068c30a906b0ede0d642a9876889f713ec97346158a2215344ad4553a5ce161427dd2612dc5068e1ac80b1113a23ec10a8415034a0874109826d034643bc8308fcf25ce2d9c44f41a38162227447d8217042a0dac0c188c904da069410e821303463f240cf90f2834702c44918217042a0dac0c188c9070223b41ac889d11f609b420a81a5043a0cb410992e70ba2026c3c48743034613ec44f8fcb1f9a3f5c2a982f51f5d13ee1098fb720be41bc0cc82f51ff9068e1ac92e724c21dd43c387990f121d0c0588217113a23ec1368415034a087410981a320ba3edc92d893c8347085c109883524b600e47e540b1842e08541b58183039e05dc1b686eb113a069446e892d043a068c45c832d016213ec10b821506da1bdc1b5818311721c3c20a81db034a18541d087b30f1a4d2493388bc8c2b07ec063888e89f7339c27d88c08163085c10a836b0306237444e892d034622e419681a519ce230410e81cf02ee0db4375869f06b209bc058841509f71534461850f105250cc9cf40b191720e0c4598217042608540588fb71f963f247e989471f9a174404d878724c2154c3cc87751f5e0bd47eb925b106902c645c8383034a230410b8213042a24d44ab8039125643c487d809525e6154430a8dc5016213ec43c8793103924ae109821525ce43cc49588c092af084c10a905b25ce419249ac8c104261e243a1889f125641aa44fc0391279068e0d28217042a0dac0c188dd113a24b410e8ce7070a245c28b81a3113e24d24a3c213042a3f249738fd2927b06941388213042a181414a80f329c602d404b90f0926b08541c28ce7122e145c1c381a5042e0dac0c1889d125a08741ac821321e641ac7ea8095007224d43ba877b24c21d0c5e392f32542185440c878f10f202d249ac21320d638d47ea493182160a5244fc26d0edf084c89441a399ce0e1448b8517070e227410b821506d6060c49685e504de1da444f81a28ed3084c10a90f28347084c83585cb042a179413780af042e084c2c290ff19ce245c2958217042a0dac0bb836d0d3e0d640d2893109ee20743b481a30aa6036c3b788a89263191492f8dc4925b23c41c288b491bb0694496821d11b924b610b821506d6060c1b6869f113a339c47888f3116a07c428b887f110e4f7246ec35919ce085c10a836b0306084c8778177034a237445c88c10e1e0cb41cd87bb0f661ec43c69349125621ec9cf492b8a2622fa46ec2132236339c28f85171269227e0638ce2913b085c109821506da0dac37a94f0910f1794680485b84260854877823920e51d6e03a88ae8b6b22742dd889e86e716ec353423788ae138a0d2c1a5052208da11ec71d110d08de46e8373034a1d6c11e885b113a24bc4ab891b118a11b406c871b0b6a08dc483860d06ee598405789cc90b708f446e885a9123146c488485b86e606943ad85b510b639643069661015e225c448891911bf230c1bb89049123224448794230e9a20c42a2489188ee1c5c46f8377117a036444888a291bf11dc38b88ff01b222444534897912a224c1bb888e90b706943ad885b125a11dc46f485b86e606943ad82131256226c2379652847b23741b981a50eb608540678d4704de17943068237047a2464495890512b6226c237861106f25a2211ec23d112e225444988a10c2211ac0ff8379270d08f60108213003611dc0fe893110b6020c11e485b927a216c48789230c2212f428c891090b7216c1bc8611126524f647f88fd0c22216a498c477125b0084109801b2152445c11c80831ec908de1b981a50eb6084c44e892f12ae246c483895d08da)) (q (ReplayFast.packedGroup 6 0x4e043dd81cd02b622b4301911d0b0a17cc2b6884f001252321b0c91b0426418401286b90412180c44683932239093e10b8213043e43dc14c839f06be0694128801b037a14a41c8824f06c209f43c881cd02b622a21b0c0250c1a084c0d2839f01be418401286b9042a09bc88e85850be6211442792650efa53446d991150866444a127c2170426087c87b829b073e0d841af81a5049e094400d852907221c6c9c084bf0f761ecc06b80dd0ece20ec34484c5223a084c8308585003606f41cf80250d7208242b684f9111513163068024897f4e04956827c872716142b641bd83fe07cc45c401b82fa23d40d281bd07260084109801b043a41841238d211e310e4e0d28213043a3f3a0dec025042a02bc69c417d82fa246446182170426115c4a0852d03e208540129333120a05e40d2860d04de031c44d80d7037a1eecb42871512b106f601281a50722085c10984bf039905f610b8215004a4ccc0de817704e6183413780af018e4e043dd874f072622dc447817d284623049a588bc872705dc10b8215004a4ccc0bc817b1126240ca11934b11fd09ce47e8179117106f60d284c501ae06f41c98894837b069426280d7037a0e4c44741bd834a0e7c26293810f761d9c13980db01ba035c0de84f98426418410b90f7004a1ae410482150c1a09bc88e80af018e172c2c281a1111217cc087803d253a1cb2262c529042e084c01281a5072209c410a84f9052a1c74301826f015e142c262853d03e61cdc25fc155097d14f698f88b8898b1d8c3d9853d0989142e01286d50d56236227cc0250c1a084c10a881c898b4e0445c44bfa8020c8a25ec51110c1122678a823b1df50e7e1cf8919046a00940d28293112a0854301826f015e1d1c970890e873f0e7c10b8215004a4ccc0d2848906ee230c11a871d0526180c44b826f015e1d1ca0e88bc893f1ee41d04235846a0092244c21520e6084c11d90ee873f085c10a80252666241410b8215004a4ccc1c988fd034a09c414a8217042a009499981a51126035c45b81f30c0609bc057839f08a31eec3a780f900ea229a1cfc7df12110e4e0128293046b183444e421f843a06920d3c517285d068e3dc88550f761d3c0d282152bea221c74b40b1a7025a1444d4073802238da012c073043e02c401281931cb2068c14981a711ae246a0dfc7dd29a1069e44e85e5034e241c2a9851f1271069e73a87b510a21ecc3d3870f041216cc2d585bb1212154c28b83a70d463a049f186c50c8217449fa94ba834713e4039402580e6087c20a80b10346248c48588c905262274260802512ba17944aa895b127e07fc0d286130a1a12fc25e893308e256ac49483d5037e25120d1c073043e105405881a31cb213040128293113a179411a8919122e0e4c48881a7034a246c3098213097a11ac238890f121a349cad5806f11520f2420383d5122659ac262423586f2240c482850f0c69068e03980c7043e105400d81a32d1d069eaf6891903f222a20d1c21308765964204961280e702c40d28271042a0a5446586051cb209bc057807311722324447870f01ae07ec1cf87bb0e9e1142039c0b1034a09c414a88cb042a181413780af1cb218bc10f8ce300e6242c450817901ae068c0d380f910b61c94a5d924d0be1069e49182170e921d3494887b903420e64094832506720bdc47641a3834a01cc45080d70162242c4918ce304e20a5410a860504de02bc0d380f90e924a440d1849e834f01cc3ad88a080e702c40398895119e069444a80d711fa338c1388215052a181413780af01f21d249488793034d01ce67180b1034a09c414a88cb042a181413780af1cb2087c73a887f0f761d3c039889301ae03e442d85d1013652ec928825680e739d43d987a70f761d3c3b3887f19c60e9c0d282090aa605e430a8e8127c614740d0809b2976226c08787dd01ae03e403980710e59087e05881a504e2087c11a84891172009436444898912396401281a504e21b22012c203004200940618e7126e648d4377932b1c0a042c711850b2601122624481a504e2232436186c991960a52361c2130526257438c9613265622bc0378129068a1cd2244cd19040a0084012801b0912030c7389373246a1bbc9958e0502160224711850b881216c436f44898426231c2858769117d114607c8075114508d60588451046a12244ad83791209122611a8e59034a09c436186c9052a51ec0c286cb06f21222365c90b0a1e240a364c8cb1cb11b0e72c88cb046a069413882951cb2130431a837912aa1c6c0ff86a52772204c415935e8c6b229c1a284c2846b39640d28217042a248c47e89190d460df4386839311c6033c13785e5046a0a4c48d86130982245c9dc88171032204c3ae885510ee18d4361846b0cb6243c17e82f91a4e04a4192806f02e222a2260c18528f508d60d282710469114610f8451124622e448c84c107270694138850f0726245a228c21f08a223244ad84c11a3251ec0c2848992aa143449f4451843e1c3c24487b510a2114436480cf0d951c9610994288d93087c38784890f6a214422886c90d97230c28c88be8d930854137821f0e1e12243da885108a2085c1098d1928f61b2422b84e32cb11b260c280f3034a084c364821d20c244547e780390862445c889857f08951b2647a850f11e512261cf938111551146387821f0162) (q (ReplayFast.packedGroup 6 0x5ec27b882d25221e9c41787a3071a1c4c68f855b06ca0d8c321942f012e04bc095820d292e49b440280130f3a0c2c15048d7849e0a32033c06700c607a2469c46b12e5233e0928657282d0d0e01a83429197008c0a748c99192232c82784ad2075232e25084a3208123268269058918f029c0f448c583e20cec6f5487783d21c94459405780ae21da446c0571119167602b859c81cf015c07345d380ae174a27ec05709f90f8e02b83e28053015c01448c180ae4d3245fc0572bf122f602b96ae9173015c6e148b780ae5ac245ac057299d22ce02b926a9163015c6eb465180ae1942457c057288d22b602b944c8c33015c30c48ab80ae4b52454c05726151b6602b86d88e0b015c38241e980ae07a2453c7092a81212e0f8837710964cea451c0431a41228698386768c9f15a432793b50645075e31892a880af075c02b489f99ca119c652489da95a38d244dc293132d191652d8a8b06f2293a151c6450545225e13f826e91230d1c56c48038c7e27ba1dbc10f076d1be64da897d13a51bc62b4867c8d3b4f0434e466ba4ca1fec4014533867e0ce452b43b7807e050497183b6868703dc1a14531931e261c287898884d7224457e41d783ae1be437886d50c1a075e0eb853104d65482298c5310a6633cc335850d0a262ca2335c5330a6233cc5928519163d09ae0eb85310a6609aca298b1084d714c42998d8883bf07dc33541d783ae077c135489593ca14644fd489388de326a293cd3d0a4d22465688adc911f4e945078379142122360218ac291174e5c70d488982320bcc0a74887a7b60afa43fd27128aa4934959487d8e765292335c15d0cd5069e0bd81a68f27145c3c94879830a1e6243bc0691bdd216e0c786b52ab90096aaf82a50be60092414d41909c5207641b87bd2d3520668bd9177094245ba16ad0b305aa420a40bc0ed00551f7e06480bf0b691e66062926e8f2705ec99b943328b51dbe9cb845f2d751da623b81fd26691d6e14894d88e9353f41e840bd817a042a3a3c04d292516762ce969287570eac506472d875657420ddc3ab037504061d5810089e70eac279441d87561072357c3ab0d5d06261d5818889a70eac26947258756504a372c3ab2cf11b761d593c48d970eac9e146c987564c92362c3ab1b211b0e1d58b9e8d530eaca3a46898756517231ac3ab25e918661d58b308c2f0eac997461587561aa22f9c3ab248916d61d5924680570eac0154575875615d22d9c37d26d116ae0ae871b27a115668cb86bb0e821d1441f884f0ce2155c2ac456da59a4ffc2f74565884603722a9c3fb10bd14fe11d90008913582c244453d8a0e1b7a293c001047e36ea285c23b1f9913e60ee8bbc898b138c20844bf8e1e299a228c583174d11260228bae875f03649d341bd8ae606f2157c187055d06ce07681b2873f07fc224439382c2149a1c8c71b2ce900460088d9686f700447284361802234fa1afc0111d310d760088e24860f00446e742b3802235a214dc0111d390a660088e7a84ef0044748427580223a7a139c0111ccd09460088e94849f0eac13881a5267d08d61bf8c8c843f07b429f420d84225052104c1ed271506a60fb81a88387192c77a41bd8d1e0aca0d1c3752bb905fe0bf95bc804b1bd4191401b803634ec01240dd81ca499a06dc07501f1006e06d801b01ba16d200dc01b279a009206dc0db01bb00942b985650c06037436b83552ba619f20bec71f250d0376012801b0e3e085c1098603280215340e8832281630044703401b8162006c45c8217042a0094999891902fa246c0d2860d04de02bc0638897112235c2058c215004a34e410b8215004a4ccc00d88df02fa02c40d280dd06ee241c30980c7112e11dc0d183af1211037610b8215004a4ccc00d88df02fa02c41cf88b7118a03741ad81a5042e084c10e90fc82fb02c400d839f042e08540129333034a180c149826f112e02bc0be88df037a22dc1ad821d065a20a43db87b30f461e3418386e510f106f60fd81a501ae0ddc228882882fb0854012860304de18bc058801b073e085c99986b9034a084c48c88b911fa0d6c1bd821d220241742f88845109e49943be8db321f210cc87d90ff0a2252ea058c217042a009499981a50722084c058817d046a1c74301829311e222e4139889508ae035c489850b1152247c0ae952a82fb02c448c40db834a09c410640b180360e7c10b8215004a4ccc0d283910426237c29481bd0e3602c406d88b7116a23141ae86130c1a09bc06e92f1105620dc41d87bd0d0655e49ae40dd88ee031c44b40db842e085401293330036237c058860d042e0854012933300360ddc46f826f01b6146c48040db815e069448382131ae2130c44b8325020a3be2058c0250c061c74058850b09860d1c46340b1842a0094301801b042e4ccc38e83770a1618d200dc217042a0094999817d003602c447788b511e21c6c11a871d0c0609bc0578f930a221b5435588f28163006c0de839f042e08540129333041222dc05888fd034a08740d29381097e1eec0e180d701ba036c3b384f88163085c10a8025266622dc00d839f034a084c36e86130c3209d448388ff0c060a4c47e826f016202bc3dd876710f6347c88a84231205082600d81bd0a520e7c01286b9034a0e4410b82090426094410f90f720c20d7c14d8299049e184c30b827706c2) (ReplayFast.packedGroup 6 0xcfc5bd4a3586720d1451a4a45868a28ba3cdca450f360a826d4c31f2ab617ca3d2c7a504260c6a4d3c4a5134e47ca6d3c347068a28a26d2c347068a29fa5b3cb67068a0d2c62d4ae796f60e1c5734da1965231741c08bb49b3f31241c38ae08f2f1c243cb4d9b86360c8410b89368dbb556c36e42b580360ad41b84121824207a26cbd16f22ea0fc48b842ad855a0db2678d4ef27fe4aca604c2ab06d52dae66a8c0906f2310a15ac261056a0dba431ccf116d5068e0d188629b2722dc47d4d918b6a1362600c3771801363e224926e9443185c510497da3f625f48f888c89b172ad45ba8385171d36262da84cb00d9361e45683e29b0730f46188a5915be1c34a024d7f83c61372009c511002514d629a87049afb07dc0e5c383039535de84290d3219641dc3c290a88c431884b214d758c960bf26b9c6bd1f3135c685687af237d35be9cb8b8c9adb4e5c2074d6b86720d1c3534d69a72e3be26b3c145028e00aa6b2c3f71f0d042e10080c50215358e7b4840123a1358678093cb1ebd347e68f8d5f848a0924780444b8076112a69ccd39211e08fc8304d39848a34e21cdc7150735356e7ba82a11e7535662c196670bdd355e1238f569aab00e444e4d4f808a3b226a6d46d2505352e84d87af230d2976a3b849b14b9351e10d822f115300044544d4388ae4e5c6f24d3f809a5a3a2edc63b2562176a445c88b08ad2f1e5e38a57068e29c269ec3f91e1134ee102810a9a7308ec8814d33803606d40db80450e4924d61ed83dd126934ae0c485048df7077437d4d25a15e091c7b54111a06a476c8ad91d71fce472c85682d1094a0442690c1d9015a17ca0c5c1d9031619541914b5b89362d6a1b4c36902420afa68fcf4b048e423a0c6c58d0ced062e0c6818b0d6d34761ca85f3005607a409083229a3331f463b8d178a3a2bc2689cf59187f091c84e4b73987e310c52d8c4916e63102688c57d29ce1702541ca83150a143c5454d0f8db2052a553c8b50ced28b6a9d8aa707ee478a1a0c7cf145a0ce41a08a62945b28b4353494b9296311a421c0471085342634885a69a0715d44adc69112b53406882823b2121339e11f824520c528b61a583471459142e2858fb890371c7440d48139a12204cacf8afc8de71bcc381863a964b14345924ce5ac1a33862008ce099c71bb4a884ce187f63d3253cc32114f20c8a189c31306a9337636c954e99a70b0433d4ca58be60d5264dc55d0ad219da646c0a9031210ba62bc4011e092a3654692d097bb0d2c1a28aea97ab44448c9859b23312f1e1a583451859166e2e8809b088e542c2cd4bbd80da06225d7c01b00552e9e32090da973f111c5cad45527e211f25b3d64514bd2d8e5c4931f16e9029e053802a87cf015c1f381e896b3115cb5d8e1a967f09247864b3182d21a5415283229643223c50f4ad1916a194417e47a5926e0c7a185c15b0f4a0c2a563c04d2d192b0e49b83229443178c2ba41639c86058c7434a09aa72282409c8a208293052428e850f1641299e37a8a6687eb462c7ad83f52325299e2f1893694bb1ad49d64a4f8b4e15d2524c8b72605109e213926693af54a44eb8a86941f019c1164a0d926e1c124f7c20706aa0c4c0f449cd895e12cc87549a7895e23224bec8c9096647ea4b1c9b912da0cbc4d345d58baa1ac42ba45358a6a1a442ba495f946a0cdc5b1495d930a26e44f3950d13d9256e1ed85a692b3144c62849578a1a146462b4895912a143428789ec92ab07e44b3494b962a334ca868cda928f1abcab84945916e22b49814943928612bc258918c9287462425991b2928312b4815493f896612c48fa493d9ea60fe48c74939a05646cc25591a6926f1a4c3478574926b1abc0c485088e231c443898c8a926742ec80584af21c924be8bc869b23b924b61fd916e8dc71b8c1fd83f3238924a6494892d1ec924a6494892d87ee10047b0492b9e9610048ba491599ba24548db492987f24712491c5a3167d0c6610d80010ca20c642e9857483531c6c0d4491f9bd211944db491ba9ae0fec2008f0292333c5c1ab4917a912347423e491587fe3d82489d17f05d2407a15ac2b50ae92446438835489a3429c22390a487cf13441f3490f88e62dea486c2e12165242e08c802a9213016ca924907920e24244b1813912c12426099813712f5241e4b6899b02622612482d2f729c5240e7df9077006e538a093c1db03c2049a480c6af0a011d563aa877a91ff02a40f448fd8312141a47ac47111e923ee35785028eab00dc3aa874324a523e68ff8a49122923de61d832f17bd23d62328bdc8df71bec28447418f5a1d02479c5570b861234275842e91e3308c2378c2a91df538c059873a91db57a44ce48e388ce119467e481d88ce2c122efc81d0bbe119c52e45df903a2e542388b928a03177c21744f98a0213e2470c6c10be1237e9069165228e47443c2920491bb436486b86c121511d46af389b48cd719ac65c8469140119ae23995c082831abc28441118222066c01b866b0ea2050246cc189085602b2430d0d703363efa42ccfb9213a066c800481d97162e0c2358b88902714742878af4900b061c015479d82c2049a321c4731945156e354810a89ef2074964438fa7b657321b2cf6f01ee475216acb5905aa400a106c5b12cf904ae1c7815b10b1004e35281f30a8220ac4098861074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c8fb46c98c061b2431d4c9fa3d64f2c86b4b6b9b0e2dac500846f19712dae235847713c127565b589d51a45252e4a585bb12a529ae535802a974f0764191827f0ad64ed2053c0a716db04143614923974e4212053c1090206248c040807f014d2a4638a87349247041413781050d8609a449140a780360d541ab80a7152257ea491c01b010201fc084810303160d541ab8a9100562db40b48c731246220cae682fc96db020403f801b020604241ab8a9100560d540a582fd061e07a4054849b054a5894160818b07de18345b68409193e0fc452390a8993f0414149894d1cae327c72843f187e24f2c8db91b92226166c89e4b6d96da040c040810906ae2a441aa814b2c4a59625b6c4550206062c040807f003604241ab8a9100560d540a582fd061e07a4054845d11060a94b12829307de0c9456a839116d90fc68529073214641841f890a69b87184c3088aaa9b07483c8a492070f0a459a5b6d65914320a4c037894d15aa448c6e1846b142e360cafb87350f7606744198b0b2a462bfa224c08109a61b642244b5ba7963f424eac46b13a92a4636c811d05f9291e9e5912a85ab2a4416a418b880e210c03083550316291c5ad810502060424040828f28ce4e5c376843d0036392413742a19c3a2db49e587750ef61e543a180b51fda0a847ec4b5b948e2d6a728cfbd1ca139068ab82a123792c5e31890a8948f062c203845504d209b40c58e41080e210c0308295262e20841aa860b0bfa2c5c5238e4b051a074c2a54e578b76303258bce0500360d5c160835507de0c342d2962507564ba43258b1727964c141db8e55981a16ec4a64b17962e25347288e4d9c9a3fc40ce8fb29ca316ec727cad915d539360cf8199207d0ede7dd90832006428c1db90ae9c9302ac68e4b6d9c3a4a0a5adc84316b5264e15495de8317062c1aa884300c22db4082810302120204147801b04de029c21e8e1729b202ac2f9899300552db6421818b16b70184041842b8086110a0c5ce411c920d5c1aa840700c209b4134801b16b6040c08480810c1618342fe8937148e1c8c68e95bb03160764690939108560fb496d859c83170d5449b887106462fd40c543118d9e1b34506418b861e047418881e90056174c0c5870496b709a47208e4906aa101c03082950c1618342fe8a471c9a006c1aa893700c24c5c1ab8843064a076c0f08b6d1bde0c8c1788b5b22462574b2c895308ee2b52726c28d1c9718acad64e4986ae0d540308d41272e0c341da85a504620a3c98b826f1c8b084c721872315a20eaa721d5df0e59029e187811d014e07a2720c0610526020c021835706aa210c1488605272e10f467196691c820bc4191826f03b2107a720c84300c20a4c04180430c0a10f4148931706ae0d5417e826f054a53623fec3d70ff93306663850f198115de46984770aed26b64f68379135938fe1718db2886b10d49cb4a678dfa299a71ec7a109c5361e5028cfd08da32f2090c5b509b2101c26e411d823a0482639d273080e37924d3c95b07c70f8c35787048c6718cc4f5894c92fb18742d348c992fa232425889a6876f066c1db45ab98e629a463b85ab184913e627c8d869c771a9c2df85bb171538de5348b8502622bc2719d56f11692e46b1c957b14fa119454c4999ac9616c22acc4b10ab10cae19596bf133211ac4ce499b93362e442378b9c9c6308049a34e2d859e0b948424e2b82e207e49a94a458a6629145ba4e1997222e6c2358b9c92d70d24ab448d392ea234c4b545dd88ba116ca1e81d303c217724eac47713a9105e906921521aa386420b90449c3b010470e4e298b7e16f462f4a0d872a2832713d1d31fea06648234e25854a583a491d5b11bc90a2e491828b0e0918a633386289c3f146c28c8afc9c3b00e401e8fb29c2f385ca6c4e19a08a3fcc0cc91d09c2f1ffca8e4b278942487240ecf0715ee20745934bef870a2fba708d3cb095a43a258bd1bf279642b2569cad3162e0de457048939a46384423b88929c2326e426189e69c1f47d49e590e49c1716f42df8b2a980711dc2378c029c13390c99183aa960f2c1c4c5846d164d381e8f493cb21a9380e36284609bf71bd437b85a69bf30a943d2423583da04cc28f82349bdf0a941b78deb8dea29e244ec0371139327e9e590088c67327c3198cd70e12336264fc9eb150e335c64f8c449bb324dc36e4c9f9bb233124f5c5bb13d611bc64f4de780324c42440c88127962882365d3291bb5194618686510d95378e43392512975378617293ca9bb70ec402280830dba1d4c97541498a7205221a1c3fd0685075e2bc81d69bb30d249e4413d895204f2269c01b09a5375e0fb96a087e30fc42cd464f8cae193a6eac5850b0d0cc638a83309b9f193444346b181c202f20ddc01b03750ab635882ac9a9319346a44a3f8e2628fa6e4c46f26f90da632a83689153086c454419583ea06526e3c1ed2ac124960c18924956314545584a47948e386a225c57d08951eae1bf87aa8d87006c3614689aab61a22480c45f272d14f6480853c8d9717fc00d86cb0c2e169a6e1d14b2406449c909859b2411370615482f69b7f0d2c4e14dbda50a089caa54dbb85c60b9481742b5830e0ad2510d1f523f212c481e47818036288224fc781093d36869758d1c95cf36845738383070a2afa51ac2e5059e422219fca3514be) (ReplayFast.packedGroup 6 0x27da26bd273247e135426b85a327d5180e50d90ad05b643a22d5c913211d0af608e82bc88a31b1422d4449929a19442dd83ea883b57dc1d0951519f50fc6679851916490fae7278bf906fe318a193d5bb100a0daa18accdf1b3e2de2189c451185e0e1c56e428b812e4512012d4b7004908360b48de503d2127427f843a838750f436f40a7985a16ec6154025804a029ca4d8357004a0bc41aa80a701160a3c08292fd0386083413783130ace1a4c64d826525d61c7ca7d86ad05150c4e189808a841b022c147965f0b1a08342c6808b0cee15a4189d3b508ae139422a41c3814e022c0828443004a0d54053965f0b1a070c106d5d90d95070e012858d014e022cb2f829306aa0d5c16082f109d2070c147888b02060414b3186770e4615a4719887107d657ac0ec8a2d1b1e0fc20e1c28f020a4e5cb2593b5145a16c42ae85670ad219dc188831304dd00961ab8355014e022c08481032cc64bf4b2f8325064e011417786190a7600ac6528da108ae018443894690dda1bd437e841d041a4bf4b2f9663008a00ac030812901160a3c0828d4f09ca00940c292ff0386112451641c381160a4c037831503865962193c35705fa0d5c1aa80a7064a0c3c186951f01160a3c08292fd064e011c224c3c72d1a157c9fe43278116547c1478105064e09bca6c9440864f022c081810903d2547c2d584550c1a022c082966325fa0b041499123036e064421d844908460c9cb2e45ab811613a49e6808b020604240f48293020a598c97e81b70b5517de6f88ad329aa31222d5c43b2026232472a967f1c1633a41fd912a88a30e0c1c08afc864f448c19393668893220468c8e0e87e3204c70743c5939e5a0c5c74327903a0e144718cbd27ee32e218acc6518ee31e423585aa8387070c52b8c2b185e30a438585191c55070e0e184c30543143428c8c8883872ff41bc8c8e8317309463e838515e1029e0e18293014e062c1aa835705e20a8413483270816011c18a432784d20d5c178835505220a4c1d88ce32cd24bac19384e30e4218ec14595a1100e0c8a193cc7308ae192c9da88a90aba0c9a150c0a703860d5c178835505260a841378043062b020c67192ea8543163430186370c722a9a0e1c0a707e20d541ab81c304d2040c082810900fe112417882c112a202040c5828f05420c542fb863328ce0f1437686eb174e0dbc22846518ca22532228d65908a22532319c18b07e2040c084808106aa029c1ab82f103860a3c03f82a10bee09a420494408bef006c70b80ab0b621bf46d04315846e0414081801b04d20a3c2058591010201fc08483150ce6380c70b843e88a303cc2288631224511469058ff920a6439c04b889c862b1c8c33b868f0c6638ca189ce1708a10a860848103062a0c4c5d381e883870fc4082826f134e0fc422a83f1051e062c0828103021201fc040835506ae029c00d89a72a121124178895101e60fbc20485f70386163400d82c1060218342fe8677126e0ab468e808f0542214c52383b685433954998857f0541269e1f8810504de062c1f88103021201fc0408355014e006c4d3828f0b1a18343918e330ced269e2d886fd2c3e18ce71c8d1c8bef1634b0f93b50ace15a418886768a7b4564168903287e3029c0c5801b0762379c14a835506ae0bc429e83f10bee0a0413f840b008e16445278ca510e117de00d83b11bce0a541ab82f106aa102c0238083194a093c02f93e68a7b0d540218d4104ce329470e43f18812029c0c5829506ae0bc44a8835507de17dc26f83f104d2110a1f8cde72a060b0414a943d0762006c137858d0c66269c2b4867310e20ab40ec81d10a7a06bc5ad83f11aee4f2c8dd4b5b929a19445f8870108de2d6c6bb49a78b1a18d433b86cb8bf60c42319c26f0b1a17946f3950305820a5400d806f050e089c7218677154e0ab438381b7087610543658853076e1ebc31991ba90a74cc49e591c1206212948de46cb929a19445f8870110a63722328c5bb15b117de1ab82f106aa17dc13f82368bef0d5c178895106aa09bc2718457050e089c72240a7814e0d5a1f1c23b2249029e053818b1b0e0d5470d869502d231cc20485f707c659a42c986cb1bce006c148864f093a185c3288d4104ce169c4c9c57508521e02328c65108790f8e1aa8e1b0812164c34a86cb18e654246f3801b052a39241f18723132609bcb128281149d0f8e0b48695134e0c8c143822707c5269e34a830d055255dc4d34e078086350446b4df19be22b4a6c3cd8706aa029c1d8801b031617dc70380431a8217cc4388e509caf28041bc89ae9ca3394413384331a8259a4671801b077e185c2d387809ca3006c20585930c2e53e2703c35519c61b2c21f865184de0bf4152875a8bef361c053818b0c7218dc1aa801b0bee17fc49b86cb0ca20bf2228c4511c0d361e0c580a7052a0d546f383b1003639446c34e499a8239226edc49b05f9361e0538d870b26376c1aa96250886392614a8de70762006c02182670be6093c43886350519361e0c580a71b0e0d526edc29506aa006c9948ddb1c92097449b4e51808e0efc04185f3049e017c4388a4f8c6a0a3412e8937149d39266f383b10036011499482ef0be6387612793e69b0f0a5400d860b0bfa24dc36582fd2c4a0aa431a85a7075511466c393cb219a439c86284511f85361e85d91e71fde)) (q (ReplayFast.packedGroup 6 0x1b4c3558ac52b9a5b844644adbac663dd42518f7a958b0c3c38f86d30c12006c30a8269158a0d52231c46305292b1696c937305292a0e5f98c4906ea303a4a5cb9b157214743068ba08e1b1c342568e5e8e1b2c9c8fc430f861e0d5a1c8c28d05290c3e187826d07221c3417781b70c1a0b041aa82a50bee35c2386c39105821c34187826904da0bf4306894b028a051c5414a9d8a1e31d2541cba3246a48dc094801b064a0d543918a83153a35c43228ac5030a51eca0882950646089473f4ac596e633049ae936b18652a76b2b8cd0949329a403a89c887231c34187839105de2884256968687230b04386830f04d20c9417e81290c1a0e440a2814704da0c94134830f0e1a04a41c8923500360d543918a8304d20c94187870d02520e440128b8d06aa0e54391830f0e1a00945248e6107de3e8c9164a499492126414384c105292a0e1ca92730d2a386c22b806b046200ac39284fd01590e465068e8307e2146c28c839127b62c845768adb0e6a01ec708914306b64582506d1dd095a46fa182c01b0456089c392830492af1bb473d494798862c441c28cd48e1b0c3c012869f9f42091c87244bfa7b6573425f46538ca6146c28c860d1589194e55f851f0c1a2ed225fc36d06d6194ca5f430f8c1a09b41879235004a042c00d860b0bfa0d5449b84bf04da0c3c0db8c5d1cee2a0c2f28325052a0894113828707560d5c27184e90e460b04b4b894707de5a7450687250d3e06d40f5870d0986328c28c8b6a8e1b255c64f8c11287e198c3864a5188ee33da25fc26d061e48d4012810b0036182c2fe8355126e0c3c134826d036e317473b8ba3043600040948a83004a17941928295044a089c14383ab06ae138c27487232d2e251cb4e88b70e4a06d40f58b33083a2a743da8e8d10a234947d484bf14a238aa599ca5f137e25645994a9d953a33f450080751991294603a8a509d1b144c60a89f7195a22946774e89830a141273bc2ef06a13176136830f246a48dc0db85fd0c16009400d826906aa24dc19182ef11ca04640a78017283e0a54077828d0dee383436f4c1586f2144c60a495992b23172187ca83004a09a41368e77051e0c3c9cb8c6e861f0d5c1878237846e0d52741cad527b633cc594cb290a262c7a187c01b05de28d415482a7009e232418783ab093a4c0c35484e907b601b473fc8d9005539de2fe860b004a006c134826d052a0d5c73b8355126e0c34b12822709c613a421083ab2d3a251c36f4e7780360d54271816908ae21c417782a70c6a013c46b4a838c1a2a0a6fbd4e51ced2a0e1aa84e309d20d5c4a5860b07de0b04012801b04da0c940db923502520bbc0858e8308ae0a541c8969d044e0b847448c9f1bee39fc5414e899126348c23b8df692970c944a54e85aa3e58942fb96129d07310c66a89e7150a1c3c740c0750e6939fe03a92489cf71bd437e8534946b0bbc1c788c891cf023446448e5946a573234ecbb11582239c5dc8b6f11ca1a7251ad3db24e921d651a88749cf339bc8514e77845e283c1b488a88247048cb0d4e739e2609048374e6f895a12848714e6b9e260b3c77e4e67a1ba41ec8668785210d38b67169168946b28d487582cb22d92626583898908de2c1237fc6f50dfa1bfc29a4e63a87a48fc077446381de48fc2314e619c2247e472fc4a323dd0e3e1c794b2962b2c542dd8b129cbb42bc801819b1f752d565ab85bb16a935d6ae68d7509391a4634883aa953716ec54d4e5b84923b3272cc9b106ee26326d2c347143928c63538a3106922dda5fecda518760d2c5fe4d219a4217ba72bd30d07fe0fe48f24df38b922a22170d4431be615d2164ce5705c20b2480c4e57a0720b1c8af4bbd95ce11cc5de48c78a36130a051c0a3118d32be4c289e50a2e27b264bccaf07fe325a72ac2a91139243e48789949ca34c0c3eb4e4f87ae0f842704e49a98246d435f91b0990f31c44e9846d191d30464e2846d18791c363868c11190d3916a4184e09c87172c5444e2b9cae26fa6c5c2e523192ef6ae495e512fd0c4e1898d8a928707640ed8bbc9283250c8108941205d32be6578f4c9c3b172c94747518ea230a2690d29f07711b2600d871d0d91175e18e831b126e07842eb8d209c1f07846904df7912a279a6f8d48309c536fe16782e7202d368601a80411dfd367e8499071212e417c2cd90949b1f47f41b682ab06e200ac0ec81db00d9361e7a682472121352e14893969a53032405f86dc9a3344bc8b9910322ea166c8b84c898582352a544c5851a524a0a52dca8914b60d2c6234c73916e125a632cc65068a36fa632c967068e25da5fecda514b1276617c94f705fd0eee2c189d907752e9e90983f10bed15b62e5856c95b316149544a5581e21b62447c88f164229941bb8a5487d72b641f54901803e24021f2d6bb07c91e0e39093b08c07180c3c14b5b8b2252e259fc3dd00d92c967698afd848e3ee2569d09b2796461a27cc4f903d1291e49b832087cb520c1f28df70b420c82077c62b01dd286eace840107f63dda4d3c9a705191cbe39789cf848a2cfa077c0ef0519269ea4181e1257a1a4c1904319844e0c62489c0a10a01240600e819100cd209600a8824913b24dc18e480794de16ec53846cb886a1042328c935262918e648093408c6f3d4c12390968c670b948ba444f889e03649b146198a2e) (ReplayFast.packedGroup 6 0x332666484b10946410a484c909010933a602f8086977b2ef41894931930a279428b893094cb117c9cb8a6499bf03a466ac6c524cd15c623485709577260457c846f15dd27de4fb8ce88957332490784ab208d2ace55d8a0b1bae2aca664d0492422129490c4cc1a0a2488c255921a93cf23ec282822b0311234e4f388d28283530c0c2814093cf2dac44a89e71c552a5e4c589c1070a28124f3d52d152d225644a89e689f3270c4c6956d140d133e909921509464832266c4cf099a13e2656c72309c639ec26e4c9f81d211824cec99d133e11cc5d8499d88ea11c44ce4c998dee1bf417795d4884f00ac0748426980b30144e048c1a152067c7df41af918206ba600c1d30be92456600891498eb4c5426e4c73854a37ac1b64b618d0e2d8261bc90125110ede1db83fb186d31c6353953516e5250e4a1850698d333fc2378cbe96730ddc59c48e591ca0d4a619d3232a02551c0f0816711b1301661989be80cb019407849f7833a067c7da453d8a7a0b8c165901a929711dc2368c048ca7194c4a549e793ce280428989f698bb0c4c1e28c5184064e72424c8491ca5312e73390ac988300d401f8ede953b2a7463e4bef817e03240154b21822e0daa532c45d08b603b4b104141a612530c2b4814091930c540d184bf119126b64d689b8914b2a044bc8a65114a2a824f2cc9913ca31044528cca86ff0d5400d8269055a0a941b6804f075509ae1358b2117de0d641bf826a98930b94621c24704763c9a61bc4011ef5218e11d8ee083cb0b3480341a390c6079455281a2986711ac23b89b69823324c647846b18e1303e7b282472151218e552886303c92fb628e851719de314465688a513ed2c8e4a68ad508ee130c3804ac588de30da53dc8d314f611bc54c485388ee052240bcdc326dd03a6074881687c31b141f043b7a3da0ffc7cc404f96460d52014c04f004a09a413680290c1a163433b92e90cf60bd416094b91436104c4294029876e013c1348029004a09b42c6867b29720bd433b92e9158928361438a0c958b06dc16088530892581a429c1b70892214c56243b7809e16340148677004a09b470a94b90cf60b0417a826925d20eda396c46b13050ede1f781b70e5a17dc6b08247076d1cb60db844910a500a6027802906ae1b3c366858d1c2a006c339872d115213a42a681d128d20d52014c04f0d9e1b34012801b04da103c014872d0ce60d5a014c5a10b3a00a4a82468b97ca2fb43458cea87c30f846844c019cae0b9485a4bf38dfe13625e2c99708ee2e225d9ce2d2b652ea682e82411df92dce5c08ba91bae28ea465c01711952396271845711ca3792597c23b1e352c9e4f58d22963b02b42da466d8b1219b49414aa394c62a8c1c28a1c95c3091c7bb441b88360d520cbc1970711195632a9444930b2c4c5708985114a2bfa576c5f306452b962658c7295b72c4c23a898494d3274c649846f18e1287e52b8add185a55ac5e249319892336465088a513d90c9e2378c3c861f2bb45978a1f1bae2c72027c30f009e0c9c702475396e639bc5f9432784da013c0db875304da013c0db830f040606d491a9237004a006c19346d3848e2b6a193c20306ae0d540a38725064e139422b822512610c9e2a686ed2a7e0c8a182cfa9048e2dca0e1c35706aa051c1828322809f0d5c0e18327061e0094134826d164e0bbc027835514d20c34153871f0da6519c37b8ae4964f09a418781c316660c9c0128355164e17dcad184132cfd2cce1b6836b0dd6073c2fa4b27803609a4304871f0da6519c30a8b23a5b20a52473d62f1e45070e1ab81c3064e00944738a6895cb235c14a4ac5ac0e59fa534c2ef1d0a0d52473c1c305de0c9c187802504d209b438f86d30dee15349b981d3052a0a3495d840f1b9629a45788b231391070e193802504da2b140e1808d05aa2de455c8cdf116f3b2c1238e5c83870c3c1348b9b158a0c9c2fb82fd104a10841608ac5064e0c3c012826904da0d5418083950386581c2a693732cfe34940e881d3052a137c20793e71c964d0445b8d61271e32bc51a8dd30f5e15fc4739282946b3eec07b90a8916f22dc98448e797c639020e1c26d0dda1bacb03967f081e070c32c88e690232044a6e48e78036584c2d283aa8387070c26f840f261215a45d983ec8d573e6c7a28f6b1e621e147c54327804a09a435588e7064d1c363868ae491cf28d447288e6946b0bbc51a82a52c4a28362249612864f0d5c3558269064e2ccc3868b2714192cce57291db164f12fc22443278d560c3c012826904da0c9c5938b3297e742e48604ba1a79639ba599c2fd104a10841aa81c316662e6e1b68c4b06d52c9e13493db064e1aac1878025164e2cce56d8449048e39e2593c2fd104a009459384e5261215a46c692e4964f09a49ed82c1004a137c2658dcb164e358459990b32796470a599c4ad048e428a593c26b0a3e2c866008c2e864f0d5459082fd104a108416086ab003609a4136830103862c9c2248359064e00b45b9857f25062ccc3ba87952d92458c253916a96e743ac86f90bc966745b46e2921e8387046c98a84990ad2132c22b81c325112c863558b21164e09a49ed8448964f31a48ef46f9911e01ec03a86f896430bf441282c1061e00946c68b2109ca4c242b492e4964309a49ed80250996372c22490af27964702355c30f0e3e))) (q (q (ReplayFast.packedGroup 6 0x183424584370812100c21882d509be0f7c02a87530682304c24c8637049e266c638917e85ab006c27186910c1a304c27182690ca60d4c4728de5061a12fc16a86588ca7126435386530e061f3c6894753a876023408b8699840606d2348d43b0e8e0454743869109b9166e08a84dc8917122c014860d07de09b43eb84df011a1a641a082031ce24e74a61859b0d4e361c68985bb17422e722cdc59b0ea6347a3ebc269091600a4305860d00360a54452808d0e460a541a083ef00361f5c42988571cc60caa452c60d0e4609a4014860b058a02343ebc7d71be20c6614383188faf04643eb4893a45e46323a9ca830ea648bc6c54857a12e4f2c8c14853a50a138a3ebd1910caa0ada245c0290c1a0fbc134826d09320d040db848b211e4f2c8b747038b7628da380c38322fd1b4e707831e860b1d4c3698304892f573424b849d08ae0a1445646fb9c1e17449f4802a8b5715a43479564893316ac24c86fb121a400a37dc2db05b2403a2d5c5ab0d7f36ec85082e720011ade37686fe8d3b00ec4f1462d8c5a2a4c16d82df2151196635383730d3918ce6b68ef88817102c2098061262d116698984588c5b2a4c31990968b53423ca0d916e8b3748cc8bd44f98baa0dc224cc2dd05ae0b7c81c448b83460c5425f87d688b320941f0c2331df10dfe847901f225e45fc42b917285930b24acb4365a47e3be2155c2c51b9a068c49786a683d72df41a48a368387011c2458f0b04763c7a02ac01b005209b402a81eb1ce2080c2188e0526da304c91b81b50dda1bac026811706ae5a3c17784df093219640e183aa83d70d5c0f580290b1e09b4134805505560d9427280251e2e0dfcb09860d0036105c15683ab07c2547c22c84f90ae3100476544f98ae2260c2338a9688b32aec534818b070a287a20bc26b129a11d41d3c701135626cc1bb898e86ff0aac78b802525f50d962a5854903a61bbc1ab8f1707210aae014843103d609b469f424f8d4e023418a8c7116e62acc28f83851b3241620f5c35700aa09a4136801b0052163c2f2860d08620aac204840309be17f41e083df08b20d541ca89371c1e0a541bf8449082e07ac1918871054e093c52741eb852a0c941428f17025256c40a586d903d634941b28caf0b3613e4ae283a70cc6144c28f94f51631166e4b888a512de25dc5588960882f166c191849b082d166e78b95b113cd0d961b284cf094624c2267cf6701ee3f9222cc055005210c41ef82690bca0a541bf8271099e13ac22491d5227e4724854845910ae56c481944cf889244fc6f191c888b3474c8ea91c9239e128c27689e4882f250c6fd88fa87bf116c22e86ef08b10aae014843100aa09a4136801b0b1e0aaa1d3c98f13da27144d989fb0a2a212a155c5fd0782152c2a481cf03a61bb437780ad24ce0aac0b183a68557009414a828d2682104202ac02900aa09a42c792550862013414a827108be271c274894e845330544ac41e3a38e47348a0859b223507561eb862708b501561ab81d5005217f430687230b1e015420182fd0036138c78b822903c618d414a42298dfe340c56886571afd01560ea80290bfa163c02a82fd003600942088bf503c70aa41aa405583aa09b401485fd0c1a09a417e81b707821c8c218801b0b1e17941928025045210440f1849b00aa0ab49ed82ab19be2dac1ef889510a626245f68e83128d0f7e660889283c71bfc1ed83a72a962b440f18bf280ab126c02a8ad10aea16741ef8d2b25b508a617e81b707821c8c218858f04521bfc1d382ad174d0e9e2ba83db186508a624d84172426485435f91d083ab0d5c01483c10bfa1834391843104d209b400d858f05de08a4204840309c6075437b8703099e16a491b93ab262a32b20eac01b03a908a61778029078217f4306843104d209b400d858f04521bf437b83a7028a48dc91a80250ba210447048bf5028219621d3c7230dee0bbc1b68c990c5908a611482ef025200a41e0860d086209a4136801b0b1e0c941d38145246e48d45d192670ba250fc70481411d12009435b8f6923b63f9c07b88948d6f2dac4ea88d30cc63e9407b8ffa874f08a41778029078217f4306872304d20e9c0a58b210c5b163c00d8575086220940a595b1262e045c28286b700aa167420843a785de0b043918029086209a400d858f0ad20ab437d872300360c94412814b2b624c5c08a841117e60fb422f8c4b272e0e9c11d9118874f2c8c4a68ad508ee2252114c2ef00520f042fe860d086209a4136801b0b1e08a437e86f70e060db41d384090806131426785a9246e4eac63a45a9ab62052c08a8cac899f1bdc37e82ef0ad23a1c32c8c99246a174422e802b0c5a0a1c6c443a7886209a45e291d107d6253456a85f7242616a428683a684530bbc01483c10bfa1834391826904da006c2c782290812100c26281d58dfe07542ba85a7009e22a20eace87029648dc45e81dd03aa06d2114c2ef00520f042fe860d086209a4136801b0b1e2f1426782ad06da0dac6e68575022e00ac1148294978b0b041e0826904da163c0a29237246a1744704814111bd17460c080ac899f2e9c2ba8595074e13ac98a84ce874f44b4902914721aa48548b283a70ba252ec2c4864127e92e9e39186fb23a22e9c56a44cfa4263fcc8e884cf033e361237dc5690df6364a1b2c3651fd526764ce8bc51715) (ReplayFast.packedGroup 6 0x31524d6c17b26c923c647889b493570a4c04549a9906207249bd49a7868a0e8241ec1f70d0a0d24a75481582ba58ea406c4df07aa2dc46008460838b1a14350848528c220344078815107a071499b499b87aa262637786fd09be518a21dc42308762eb40ea83bf0d5d261e64584c31855095e2e582568ab31834221432f85262e449b3832f0ab223d45e9455985262e4419795f10ab22f5a4c2d23b235525c60e7850892df16f467f496182b657ca4add3730989256663f8c6692ab284c1c28a56929f10dc36b4947818a2432498c6bb18f924361008ccc87d30fa426f83ec9217163c014446588ca329a47bc4011ac90fe67cc83f9240112ae66484aa91cb138cad784e891bf115ca3483ec91ab14642358b0a91a7409c49c84b1235122f67058afb0b762be2452d6372cfd1e863d09284913b145467a4881842601ac015485f8c62562242cc5910a4113e600d84f890af4624683902a900b0d6470944cf899e344a378c55d0de11f5e2c88e148f2f1adc26e47858b024aaa3b5ce6b05960b947a442df992e42d416f8e568ebf2fac2acc46717b5029e71480a68a7b16042ac41e58a7a42140f290a8873f37340d140f1873e03c2383c39f0e0e07d44df473d8dc21e5a383c39f01e2297a381c61d12b51aae602933d08ee2b1234eccdb1516537466340f183fa255204ec09d01e119fe76d82471f8919666d58a108c8b581452c459b894a4612231cc03183111661158688861f1c240a9428d83f651c407c424f86d6373440242298e0a169c3574127829e524c2cd405184d209b4028860d0c0a182c014843107821d7c127867b05ea52e470a82950452152401286ef0d96049a114c67b05ea06dc0128228849f1814136805100521834204875f0cf60bd40db82690c1619dc97494b9003610c464d88fb0582385419285e5052a117c11484df049e0a342248397116e0c3a1cbcee9048e400a146cd250d560a2e4478075074d093e302826d00520b04218826909160a2a114c2952a0e19dc9748723141a2a9a095c69d10bd039e33f82fe80a30a3413682690bca1d7c2c6860d0c0a039c2188d2d05ee04a41e0801b0cee191c36992e92972326c47d82c1066a118c32c822908b20cd432c835d1c0a4db410184df08121c1c0da824f164a347c0bb812b00a20e5c07b85bb11790e5e79b8f291eaa1e147a8405180a231a407a873c84530a541cb8723164e2dac55382871a72443c44a87030451039e2fe86050c1a1d7c2c6828d04da09a433b92e90b1a34b417b86770582006c14a876b01ce4c4c2248d1e81cf05140a39237040621a421d864501ce5a523b5c295072e163433b86471a5a52e41f7801b0e462a9c143889d066a2b4c2718ef90762011409046378c6e09241228f088ebf18140a044cf84920914787428d8c0a183433d8140824f0a3409388d687af0f5c701430f930a0c3c2528513099e261a3a4c60d0cf51cf6289876b08de32c2028c9f9140e27cc4d880511351093e127875f1a251cb62108a5502951c0e286851914a11bee02696268bab0b5c6c545d1914a23da205c3491bad0fc6076942c86ff030c7184365842e242a0b7c33702dd058e2b08162867f0e943a443199b7a520a127cd8323a505fe6c283f11651050602a824f04d209b40bf801b05fe0be408c8319078210c41b28e05246a48dc2e88e0900560504a16833f00360a5437d8334867f46748d291ab235e128c5934319849e0bfc0bf840a849f0d5c19f8431078209a4136860b0bfa05fc00d824f0e8e02340a78e0502320b1438188df08c60caa127c49918260cfc21883c104d209b4305860d02fe179400d8295068209c422f837f0632093c0d1854b0e5a4c8c2ea8c16867f09b40bf83ef0052102c6098499110228cc55c87cf10b20d4ca0d8e4c86330c6450c832b067e4672322c62b08f70f64213414182821584984431989321f84162417f8c1a05fa16ac0cf2a9d05fe16a801b02fe015417f82f906ca4c4c77c840f0b4a1f5c91f417f84d209b418c84df0a720b541f785e50036064c101936d02fe4e746099697246a06d43298e710e0e1bbc09494c302ee06041ec829500aa0a34b4a93292682089419a835d0c6e04ac6898645164a03dc05b873d0fe211ec1238cb68c8b3d742518f548257344c0958abd13c904ae3228b25135a07d403a80f50e6a04ac5e4475f8ebe215a45ec9c113d225d46eb89f08ebf269447c875f08de229451e8a4314ee29d40288a80914b0d24914476b98be2a7c1c581fb261e1daa42bc9a511f211bc47b8a7e87b30f6464f47d785520eaa3a9c2471da913f61a588d486cb0f04b1343198c1a1c8c02a860b0bfa13f420382d505f2006c14a826906ca0aa418c8bf5134d1cb60ec81e116391c0e49b86d289fb13f416a805505fe0be408c814b26260f042074691960e262423b86908dff0d4c0cf819d1f611a46583872d1311196689a919522ea466c3c29150851735dc14585cd848e3b62145c5cd012a0a2a2e6c0390b9913f616a8c13019e48dc91a969700aa0be40a285fd0c16006c271860d0e461bfc0678269052a13f42e886fb00560e3caed44fd89c60a541cb82690bfa182c00d860d0e461bfc32c84dd071e195caba84fc8cb3006c71183db07560aa41b246538e4a06d2245c9f71c4d0d4e80f917b03363f6a19fc6a7067e07ac5968a3085ab)) (q (ReplayFast.packedGroup 6 0x43c0cc80b329d9023e0478409035e098c94d41f384764202049c23b2125023e0d78263020a023c28540918b964a64954408f84c602d40d78109020601fc04080f307de024410a80930006023c04b802b03e615f41dc87cb0e8a02dc16486d905722b2c0cc84bc857304240818091042a024c047802b012e0b2445686d90006003c2be83b90f8a4a743e087fb01e60d7415c9097213e27c484c8f7f151a111447942b981e615f41dc87cb0e8a02dc3e2929d2796236c15c85f086bb442411d90948593536c71042b9870e45320f9c1af04c63402049c0f3073e3402048c0f301220e7c8c1918b229e44c40eb884524c2528c8b7409186ba0a4c0798003011e025c0498091012a37fc89a90ed1bfa22cc898913b0afa16641dc844b0c62200c3e1866f151a170c2e385c500361cac0f98445191a00ac2e081e9276e1c4c0aa85b517ca4b1210bc9a11a0102d6084810301e6041413180b51086020403f8527042e04740158407011e06bc1f7850b1a020b2484d40b589ea06bc131807f01020fbc2b5910b0206042408280f3042e149c285811d0056023c05588db057200e405a8745109e08ec91591088ad709a427ac1af04c601fc04083ef13ce13d420484f5252a10c46cf44f59a02040c084810501e6149c08e82170056142c047839f807615f447542c9807623a473242bd89321a9a155c63111b5097e2e58802835f097c082807f0212587c081828f276a168c2b485670aba5214a43821304c602041f782ab04de0af412792850f4a36a40b084f5035e21a4164839f1ca215aa1cfc5670aba0c443fb42c9a29a0b24188839e8ad716a430681a289eb020403f810302120414a43828f290a4ed42b482ab057a097c2d184f4857b084c08e85f514d60af227ac26f042610c436942ab84be0414137808102120a3c9da807f0c1a1a9212fc109051e4ed4a429487020601fc040856b03d20c5c12f82f709ea343a12fc109020a0a3ca4282130102040ca43807f276a15ac0f485f3015609a421e8109051e521410980810206521c03f93b50ad607a42f9831708120aac064825e85571fdc4fb82aa84bf0424147948504260204081948700fe4ed42b581e90be602ac12f82690aba098c14988d122f2467442f91ac8beb084c08e831711fe00aa25eccb32049088e8bc91ad226e426c7ef822322a50ae684f8fb9212642543188b9e84c70c940828109020601fc04094d3066a0d04131821b0f3a0ae42fa834b097a2ff41478b45276a4e5c9a485a30f221a2450f8c4f02ba1a4c57580c90d4b326c4d6469383da559a2fac2930c520ae42eec5bb14c513d613f80c9276a326c17c42b9821201fc1a38345057228740828d32897b040c03f82632c3e047c23042b9868e0d14040807f0206042419294d3066a0a4c31483410036098c3ce8725151e14b438c838d05721eec3d987b109ea00ac2f98689176e1a0c3768693152a4ed4352883b0c2229fca1e845f080e10542fa84bd16cd13d61498629010201fc0818109020a098c3ce82b90f761ec43d9837703e205e41a38345064a534c19a834100361c94547852d0e320d641c684f5152a220c0aa81cd11b209fc1da80ab0bba28a406f8bfc89eb1e9c296838d066a1a943ec93bb052e09343d48e0f082a13d452d47a9866a534c19281e9063e02a43418a65107618445fe47258d2a4a140b48689052e07a444181770e4a2a5450e86a506ee0ae43d48362943f54cc3d0479d80360d0419a94d3141a0a9450f802b0db222b40c3879c943f0d04add8334941b28341a2834b17f1283652983471499098e14986290b760cd41a08081064a0e4c03f801b005656ec1318a0d16da0faa506c3251a71098e00d8341066a0c94131856f0ac23952131c60d04c6279e082826e84c70204192833506820e4c03f802b2bb2041405589e704d2098c21e8843141a169c2ba86752c4d283676b89368b570aa42d549ad9a66589a05ec1d103c202f24abc28f00a11d860ae81ed0a2a26b4099876089ab255c26a49f98b223672459d07513f2091445949f9848e3cb2459c025226522662c7948e90ef017c69b47d580a2022a3d6d08d0f5a09148aa47ada11a091c0128f48835f21dc45981d9035d1e1e30280288cfb160c1fe8d208bc31e1c3d683888193033c30685e10885009eb3d89f313ce18342f086b9235a461c013867d036e50344c280c9233919f62f089f3230e18348d6858304ce426c89b80410b96200c8ce40c98b061f52013c0270036032433e47d587f618c43ea467d804e500491b954509b1032606480bf0cfa06e43258d9086070c0c44c42c9859236fcacd902e8173520c9cb80b893ef232c99349f393ce0d023efc01b0fbe37d24f8d001212212a484c49e79826033c30686d705e609bca1a86750ce605140a385e113ce0a3ca6c844093cf183413794cb2802006c9ab829504b609fc12e802b0aea169c0308ef890d30804040807f09a5178630680cf036e59ec2c8801b009a033caec9255280248d491b8889286a10fc13785e129b209fc19189e31c5e100c434951d08f605144f2c34d1df121a62c8804d24aa39a443495e12819278e23085a72a3a21a498e439184ce0e42368c6ed0da127560fd80f88e3b1c7431d49bf87ca37924d9d665221d266e981870c900718c41fd8d2087530ea4401480d933620324d8cc530b76) (q (ReplayFast.packedGroup 6 0x16d449e475190d2247c3a848698ea211cc6f4485f8822367241fc2050e4520ee6658cd9188a2fec589417f82fe3a6c6798d81199d19c625786708147000405182648fab4e5cb1085b088b3168c22c47c385261f523d4cdcb0f3b4e5c97d4309852e0c223c2c6730cea15d2059c0b310f91d7e06c80d715562ce45f842e78ffa335210cc2e70d7a08623a0c2cb256d19c625682c8872f0e5c8018245004a407a161c67100a109f616b82c305b23ffa13dc739068a1ce40fb82932b1e57dc3d9878d0f6e1d74147958b0c2609ec0b9827d049a090413c427d8e720a4cac7827b19861d040638eed154a4f6c1b886f504fa034469d8ae709860674ad2427d8e7207dc149958f2bee031c147958b0f661e342de83130cb2184c5528e8b04fa1cc410d8a7884f72a943a080c70526563c39c81f7051e562cafb87b30f1a16f41898eed0cb2184c0e4815b04f609f4398824d043637ac1b847418526563c02c85bd06251ce651d838514151cc6398873916be0e145b44739870e0e045e8473195922abc1c18acc8cdf30942348c308cb30164adb46458036099c066824e8ba3500c20745618a421584a4c45c58e6236e22a9c5d10c8a29fa293c5c52bae1962285c57d0aa500062858001043652dc77c450b804a149a087c10f02750aae2e5857282eb192ca4c407f820a03cc680910b0a1600ec1fd8d5d0f961d14155826900fe08ec0ba42ab87f615f401d80f311b60aac546866f088a14e410644cb8996540a392d39713311c1e0138d4e8a77017c29d8059262d1a0632b868081d303a422e46ffab861c72231c94b08c51bce44781330bed1b4ea8e843e8d6f07c404c46b1944224fc2579222843308642ab87848107016404146a5ad662602338c29300510e263a083888433160433893451cd901f607b802f0e721d1403e800b0431161e35e85810b96161c42284f5a4c21e5427a45d986b613ea27ac6410bb109569258254806313d480380311e11174e2ba86150ba61b52349c83f179d1a3e1868d48800b001494141638ade058a344c58325650f6634795be804300841ec465380c6249a327c32513e5061e0c38c0881e31c1c29c80f082170164085462780b21ac22ffc5ff1215186647396128beb006c6c7441da6ba107224bc01b149d0e561ca84968ae7160c69041638ae6058a1ecc01507b10cde00d865286170cdc1854249849230fa188c58d0621175e5c48b830bbe11b444d45c79352512a2e2c1ed03de07c44b343f991ee0fe21fbc5c507ee315a2e2cd3d218516d61fb84011e9d16a62518ef086a71bfc1a98fe1033240aa232c6b709cd0f2e30386150a690cce2d48c10841b016406383cb004a0424081828f2cc60ccc1ca816929060f944df84f10c9e011c106433380b20a4c9b38b91068a07dc037846506661d7c0ad93c705261072199c34526ba23d43db875d0665119602c829326ce2e441a281f700de16d43db875d12c205ca1e5c3cb00b20a4c5c89367069230821e5c059052611945c8806f26ce07dc9d7875d0f6e4d74037829300b22e44232936703ee4ebc3ae87b7186a01bc1498059172211949b385c503ee4ebc3ae87b70eb2202c0ae8cb50db60f2a2e2c05905264d9c0378b9103ee11949d7875d0f6e16d661a935d191511964ac889f08e211922d4c8e3197a11c465c456b83ee0e04b2788c4810b011c20480848aa310dc01444f5806600f477744bd94da25a423b8a6e894f30a423b8c2a873f0e7c313845b0b4a2e3224ec57f0afa42da225c3a715aa11cc135439f8c4e03740ea808a86bb13acb6042c98592531477b431d85820d5a164d00f048a00948174257908a498412b42b991da11a42398b928363076c0e981b084c70bd4274808d283219ea111c5b50f2d05260a49672842f147430c41dda6820c720dad1a117aa44ea0c0c181112646ca0c0c181234e129c8c44181a45e128c8c2414fa626009e0138105029d009e013808b00a209bc0d681ab03022232013c26904ce009c221414f804e110c91b804500b213c410092f91c260c6c0da81dd004e0cd40a741818de634c2013c04510b20164041805d2652222418d805b076238bca488027257e014400d843f2cd2338caa3940d066a3834a8e8222804f011442c80590106016c99485911c5e524469881f3087e0a54013826f0506278c3768aa6829f48dc91a801b008a053c1018e051ce2153436c81e91c461bbc0c08c9f0dbd053e10b81f3246e0114b318089011622c40c2948b029e2614644421789d207ce02c8050835f39248bf917b0d7645f20c4d2b3012e529a049c26706e1023e6738d0080b3009402c40818312127202cc26300b202040478843012502d616593ca811f06bc13181050a16023c13180f307de02d4848803b0afa0ee43e5874504d205d6a719070816b08ec040c059011e06bc131810501e60fbc7e69107108609a403f4059811e02d40d78263020a03cc02c8fcd20be43d4134910321da0b2c04a8d5480ff417c87680950afe085a02cc1af04c6041428580b504c607cc047826904c6016411d907080b306bc69c809500b20e940d7826301e60fbc1ad82b900fe340401d89a10aa2241203fc081020a023c05a81af0036163c2eb826300fe01bc00d8293051e093c164835d166e288c59a81f702ea30d21aec21d0b762f02164cb3b043a2efa15cc095006e) (ReplayFast.packedGroup 6 0xfbc30b93192529185e84d87271eae011c0228ad305c602aa2f5c72701163d5a2ebd09b0e4e4a5c7ab45c38bca2fa22d0d09b00b2355a2cdc89117e115de2bb8a7a8b13215c683859a8a7f01046204531807e00f495a452f811a0e5a296c7150e1e33fa295c11905de50ea294c97127c1140e219850289572e745be8a3708162e9215dcf99048e436a15bc2b70caa0aea252d2170956474c90790d7243218fc2524511848e3db2287d3971e45142e17182e5059112965e788650efa4b3ca878ef288f300f417194fe880b014402c841112ae35ba1a1c46f1941097ead88dda8257101495440aba04a400423c8ee701564084023823b2022017c2888088815702ac816812b1dce09a4136901506863ec2055c63104be405405582671f61097e80080410b1602ac7d8826d04be40b21a1d001012a162c1a140ab80760fec28587c5253a1294095902d03ae143c80a901f254e15cc75d85f10592170c81186b9015609fca4293b504ca307c3fb4511894a011c02c93190a1f14fc80844a59dce11e61239000883317243f987dd253a11e420c850f0bd504ae09583ed204104ae1368fb104d2405404a90010afe12941a9812a894b0fec81243ed83e659420dfcd15088e06fc3e8427784ee1fb20f6c4a50a22284a0eed28507da16840ee41cd88da2ff20b5c07503da1edc3dd875d0e9e05ac0e645238dd23aea288c133027228ba252c133026e2ad2246d34100d600aa002c2e50b1218fc3b884ed10ba21943fd877d000a1232213c01b084d11fe3bc855725150f3e0199602842f14c410b89fb0a2228021e6c4a3094a0b221dec04906f7033caf742b98572175a14cd29105310d9694f8dd486c30bc41ab435f9ef22b5c7ba430791524a220e2c01b0c2d069613881a50c69002e00581c48567002c9bc429b80162dfa14cc00b0ed9073600581cc84ef002c39b427586ca36a2139d19f0c6246c2128c67b283213a20cdca210d6219c482840b18162323c57b851f18ed02c670f8d1718f901ce1e28ba30625004620193de80171f8c1b0801100c2228c005401184e600441bd83f301621f343e0807281630044345837a80e700441bd8e65060d004600887550161004600583ef079a10dc21987d1053609d414c400b80e6002c1af847f056614ac294819f0db6148a005c07306be0acc0cf847f094209dc128819b002202c4325949904e60fcc183847f056614bc296858b1cca04ac3e0800b1b59066e23f82b30a5614a42be835f095e066c1e783bc88ff02c423f83ef06f61d56a4d880a8a4b0b8c71a447f88fe0acc1bd8011036e0d7c0cd80b10b2214bc295852d0a5214941e08755160a230c58f8b1b084624d43fa475586be02c42c8852f0a5a013ca5c8277094a2bfc4068b0c8a4b14bc295852915de2bdc6c68af488ff0acc058847f06f638bc405447f84e60dec1e687d30fa2208c3ee879905360d7c039852b0a52067c360852484eb1f744e540b184ea02c414d835f0eaa11fc1bd8ded0db7208c3e38db7060d11fe1af875501620a6c13a86db056610cc23f82988eab09d436d82b3094612b4258827706f609440088307048e0d8440080c5035606b444680848db702c413a829b06be0c1c36d80110962066ca8782e90ea9158620185608db7205413b86bb0db6091c1b048159b460d7a405c3610fc7091c1834581a8aa1f8c3be85811bbd1b6e08d852b0a5220049b081930582149436d935a8f3310c47478298816309d413680b08db71df441340b184d20acc058830700e600e4587877b0e8635141af468b87e60f3227bc095012e22ca264c9d9034510b65a1868b16aa13245ab83d7132207ec38a842d16a6289c1d080750f6e1d749d78b5109be5b32216ca2716ae1c541eb899103f61a2c5aa84c926ba13dc21684c328a201d474087bb08da2d440e481290e9e2d3c07c83d5015e066c95f81b115591a2e5a1834716ad13265a485bf16ad0f5e147829316a908865428221162100ae015849311f90c2e1128b3e82bf07dc0ae88150eb21d7440587b70db61322027c60d0e3e236c36a9401279a006cb3d86730f32174c0be95d926ae39f432d941907ae239c0258d9d0182152426f840303aa5244471826702be3854027415f8436116419a85270616149c68f86370d1616ecafb87191cb230343db80fd101e32a4658815f17bd1a2e26789b113d616ec28a8aea86171a2c68f84cf113a53ac5e68ae914c20674185489d99ae227459548e791b6239c1ebc71f0c1a500400d967b0ce61e642e9817d086615242a6826f03a654741eb88e9891e1392473c60d087d238ea0085a70ba5236e306967b0e3e50821b1c17906c516a696e82c90b523bca3ccc6070b221b5a1e5c05925fa00941d9807f0036182c2fe860d1a720f2c5208a45148e37645cb81d9008a1e6413543cb804a0fec11fd10b048a08fc833400180020f2a2e9c0010ba523660008d0e89ab000426a48d180023372396c0010e5908a60008228899b000426648c5800230da45fc00115c922e60008900823b000408e48b5800238ca29ac0010a690f9e00083e6916300044f748ad8002283a033c00100cd015e00080568b3b00042ce48ab800222fa44fc0011171226e00088b491270004456488d800222aa36cc0010db11c16000870483d300040f4488380a209ba43ec2872c9521a600089448b6b))))) (q (q (q (ReplayFast.packedGroup 6 0x70e05680250526154414780290bfe09a469d93cd26e617f4218835706aa076c0f080e30dd6006c37283710a120fcc4668ac32c260bc415395cd04d6223c354807b03850fce056829300524a2464d8ac712310b2635c82c887a7023448380aa8633292403d807912d9090ead38b62827f08b403186da82770144060843e821f011c484403fa72e48fc7d1831924e500363ab803f021e00342fd8f45048e4222006c03f0eae04ec086813f095217ec0948619001a0f4c3478243001e133a1e9c00d0eae17ec791424387663e6c982824310ad003e17888ce801b1d5c09f877d02520ecc0068db3126500363be8db30c320ecc1098765007e1d5c09d810d001e132ca8184bb001a17ec863859707e60f4a007c03f0eae04ec007813f09521df43a28db321ba4fcc7e0865904ce41e232cc21321c2172c33c90d28c331df43ab813f1b6627321e9c3d30f9a1f041d645fb895e04fa2cecda51421116e219845a825f04bc9388cf08b3707dc40880988ab7005400e82250db9154e30887171ef914d60128dca89f30fbc6e5832f0115116629d823e865f372c0828dcb145a084c22142b18ade0ac41324051815a0142161c9a511f211bc2a9426d84da11cc23a8a9884db25d42388972810307a44498080831b285456f8b0908162c02061c0c30c6e163c05683c68187163c05683c704da3be4adb8eed0b1e02b4134828f0bfa1834218941f2b56030c3d2818d05860cbc4948bc6865f0a4c135859b08ce2532161c2a5068106362da870504d60a9418940c3ab560a4c4568205103a0cbc9b38333070a1c12056c059031a3be402c80c71dda0a3c306818d04d2047c2078431018602b411688ad104a0814161836b05ee13da161ceed071e14140bf84ce815b016408f840f01860f0421880c71dda196400d860b0bfa063413487a52bde0b0c6e082a707561aa405684588587047c1618059081e030c0c684310c1a09a40d183410e0913de0d18d1e858701640c680c71dda09a49ed83710f421bac4ad42ad8782058caf0418d80b20b0c156860d086213dc0c685ff018e251c2ad891900b23bb4ad58269052613e429a455b85860f0402c80c70c1a13dc00d818d040a0d5c1aa855b054e0bf229ac5352c2513e61b88dfb09f114d62fb8ad5129a4bec30c88d51e450ab61618403023e1fca0c6c18d0bf6006c9e686cd0d9e163402c8535055a104229ac18d0bf6006c36686cf0b3a1e141ab42adabb214d4271418d85260b0c2c694b90cf60bd402c89470862006c13486c3031a100c21b8c9b055a56acadb828f11f622d41aa88710dc62312361c0590d961fca061c0c30d8520fe1a085a0904f091472d4823823250ea173c2e71c050eee2e583ba902b257c353480b8a36147c5da4807941210b2401ce7528664e823b4c4231081087e23b821f03921da23c7c403077e25f42ba42d185a23ce22e1c6130f1e215496b85c32be920064b78c948ff70cd41aa85a08fe701645c640bd9bb202f4523458797ee161a3e1ca6715d91cb6376854c8a83513c99685408e0f0e942bd8db48b0f2df41bc8b6e83ff07fc0fe89c2859f0b3c2c34705a2ea3d2c8b9912f037e45c20d3c387034d109e30f84268d7f059c59f42d985b21afa0b1c68d02c514b638c852c879f01041e746e3852620fa36fc5912a89008600f80208d8b365c68c467d8036264a048c20f012117e6412872c800317e4000400b8a26002a33cc57d100515ae19d856a8b4f00d433e424f8036093a266c4cd10d1119606c8c9c87cf01649cc931287970914803436988462992109c89903e6022c149802504260da429d83ca86d3126417f8e3a842700940f9870704260da42c6867086d34f34045421384261fcc3e187228427084c0f984650dea1bdc00d86490756169c71187f3004a022c084810306d10f2e1e5808e86d3192427086791c9e520c17b836907cd11960f99491004a084c2c6801b0bfa09a413692fd2cc611943828e450dc61c1c17b864d1b9e1b1436f46e3a922022c515807e8623085c40984750291084e02f8083002e09a46a0887d0a76084ca4881f301160094149811f051e16c49da822d0dbe4f6c2b38311036e22f422483530dc62f1a3f9c6cf03e6595404547eda6a2427a185c16906151f8eb1a88068fbb5adcb5e47db911a020a3e9c183054a22123e8c04d11b11f1e26f8404867b501c4b58a37067a2a7a3ccc1fb03ea29823b8ce0d104a23f2074c01b01d11db61e28d388eab16c410647538b2219340e2473789ce1682393c92b09e224b2374c70f0fb62f2a36dd3972c861182358c2fd06ad1a2e24c82ff13390af617f82bc8ce3039c33d4655808e020a278c4f10812011cb2c863f80be020a15ec92f057918d634881330aed13c602384f1058f009469c4089872e453416e82c72105020e041808889ef0144136878700360164149843107823bb4134828f28f6023441295ef2b620b04127863508aa100c2248269181e18fc27b87528c7f41cc85290a7037e3c0227bc26909ee03cc6aa46359a5601640bf8635080658f41168f228c6b0164287841083db023405581ed1c6d185e27485a08bd702346cc80aa8baf023405542c98cf654d416442db8dda1bd437e9445113d0b6616d82d90591106620c87d08b431c9c7ab91790bd616842eb8089008e4a3430b45eba2f2426c3938f570bd6) (ReplayFast.packedGroup 6 0x76c77682950c5e4afc70b803101623e5c7848df31f1102c60588247200e43647df857903320622188c9190c6d0afe014843e83870acc31b82b3038608e213bc5cb04ed070e01492fb06220c3468d822f003e15a434782bf110e09bc08386eb288a0dc40e780c7129e0a549f0838f02fe1292083c30d2c8600a40e1863b020e0a52188c029106a00a4b34836d0526303c014826f1036304c219828b1f123e5c7778f0908f23e52184c63f047d0ace11c82b305d7009411f42b3808e18fa14dc04501050a5e1cd87b710d60cc213bc64124be13d49f7423984ee08e47b94277804a460c12290b68473091c85b4219896608620f8cdc90fd24b4a0f3c62916ce11c45e341e19eba077e12390a083830b0429e41a98b1e014429041a7904e2c920cdc045104a020a0cac3cf2505005e00e8017010505eeac28133026e2afa0b5cfdd033245d20afcefd1e8e3b443118f3c82af00f4721415580ea4eba0a9c5851a9905260ed81d325be141a098c589015504be0fd81f113150446298900482170bc411b40f5900a3cda071c2671e51037e4cd870d0236066a06dc3ef1355004e0bc838d069601d438481ef0d0a05749d784c702a609dc3ac85bf0b5e16dc32e80d501b21e9c159833f0b9e4f8a000cc450026000205dc08d13ae02aa009ca87188a07dc0098ccb017633649e68cd10e3603245898daf106e1ef44d340bb8026332c3508c450e1e1ae454381f701e60fcc1d087b70f761ed43ae87b110a202ec06d8b1310760e1428b8803022204bc4b240db950e006c372810b18f201ec0b880d18252304a05dcc450e1e0fcc54381f707421ecc3d387bb0ece004c66580c7173a0e0c0d38b13017604a41bf8c0b0b661f647d58be1052e4efc66893731bea1bb40a140bb950e07dc1d087b30f1a1edc3cf83d70e6a17140ef806f02b633146938be1193a4d2410d82390176115a009cc45062213045898c45002633641c280d1173a031c54381f707ae254ca2d8d8d26e61edc3dd87b319ae327437687a30f4e037c0bd8ea502b62f8442d8c0b27c61a8c126829b005209ba009ca87188a59ec66b865b107a331400988a481a32a1c62284c1162604c4160808d067603161ab80aa802731143b48c9d00360314068801319a21c6c06d4013815a016400d80f5018a327462280d119a2004c07140d189be1152009c01b018a2c4c5438cd1002603444a940e38e362c4c54383d7173a02344eb81a906763bcc82390572ae6212c3d992ef2bf9031605682010216031443c94430c4e07840718443055a359c3a383bf08061e5a06dcc45150e07e41eb80f312762c4c28e8cd900262e744eb83810c02079c19d839d0382055c0ac87b32b1a1e3401788ef27f1004e6228a87015a335c1a48013181638943ff86d72472031c1b083528027311438d853903e212ec1bb8013258e0e7466587bb0f6620cc3c680db18f203d464e8b2707ae02b49fc80c717d103d61ea84230fe9036e38d946505d627a464e95d90ac90346622834919ad000654389e900023344a28834513d200040a481fb00ea33449ae87bb0e9e119422e4001868a036c589800101a203d43a687b928b5036e4f48075068a07eca0c8cd90e1e0e843db87bb0eba1d3c06d8c9d275e331440688a481b70d140fd941919b21c3c1d087b70eba01d41d78c791c0a4ebc26f8cc481a302bc1a289e903f603d4387838528b61eec3da87b110a2034406d8c9d1b1a332c40185170d4221fc08840db868a516c03a838b032a05540ad815d17c2331434a841a81a30e140fd85e500a2044463c8ccb075e363464e4001868a00043a687b90d6e335a000c9e902d601d41a2819303f6006c06d89d5085a03440e480d90ad63274a1e845f173a18ac1e4842918f2057c6628309084a123c38f878500021b5a214c9e903f6036c216807513aa036464e943d079205ac1a2880d198a166c66b416b80ea0d14668871b051a0724a2840f593d201d4622834519b207ec1c5842919a205249ae87bb0e9e117465180f502d611960ae8cc52d3a0a5222ec9e9193a2c9c94944298c1a02bc02784428837006c1d78c7909be136424187931996124421f844308525782184cc45107627546c6846481b7035c06d417b82f205ec6058ccb10b61ffc1848be087e73114188c345150d0526668864318f1044640193bd09da4e8a043c1a309e101561058211210900a6306860500a201542c68029086252e404387d709ca106c1aa876f1bc9021e02a858d0c0a00a4a5c843100a221642a881490116021c1ab8355036e0bc493985490a961bb437581cf03a20c8c1b78fa31f0209ac08840558c0a052402a41c3861a37da076cf69048e42b2043c05109d205240768605005233a40438f1c81db009404392fa8163091c865408780a217fc0a487870c1a181421b8431138e117c53280871086143c4669613033e16b40588adb0a8e1464239898e810f271c532845d0fea03b491a8311010e3c8a0a4c0ad004a0a4c01485511dda51ec30684310bfe070c13485e502920fcc290848a87e700941478eed25f62994607829307e60dac186835487e7286456a88171299052605681c3004a0a4c01485511dda51ec30684310bfe00941478eed052614840a485090dee037419988b71039052614983f3102616f40a443f38526143c69295ab06674d9c40e83850665)) (q (ReplayFast.packedGroup 6 0xa4c1d887fb00ba1b72081c10300ba0c846948df482071fec013c9ab004e00f42714027a9060a4c00d86050812101c381966919c60ec40c18103008a009c09094b305f1060e00d860524fa51140c1826704c20dbc0db85752472164a081c7df09ba52cc17b405d8c0a338a01ec9ab007a1c8430281030086020c02e83351a0a18ea081c10303131814221403d852618141d88de702061c8431d887d031207941f380ab0e42181431d898907de4e649ab803d0bb6086452e85f71a7100f66cf86c5007a0b8c0da42199282540c09841b58c0a18bc6cf81b520da2a220f2c605020601840dcc42b010506263028103027b099c22141038e42006c30289ab077e10242a7863b03a2186c43e8a4701b70cd42d040738e42017e30292b080ab06e402a808b00be21dc08181092c3e0a3c08f84f90eaa4f34221821304d20bfc03982bc80ab022c02a84e529060cd403f4055837211540f386168063033c3f0400d85220034018800d027a065c159819701b6003415d862f0162062497d805500820d820cbc0cd004a0c2209ec00d0476065c0f282e3027a352c75f8407224507966a09116827b02c400683b30279065e05883b3001a4bec607939705c604f627c93ca81b7099c006803184c602c2006c031053e036c78482bb0c0a065c8548239200e0664058821907fe0eb4120837f21b61f2c833863700ea04f400681e521a508e605890a90c0a00c406d8f090576065c31783ff10da1f1494e92a70be218dc86d86b904ed079600781e4806300c405883ef0766374475f891a806300c47848239200e009422c4239816204a415d826720ee172c31791210ae500c611c806f00620aec13390770b9618bc2b980b08473015415d826720ee172c3178b5d04710aee30290d90162098c30282bb1a824e6a15dc60507c5098e06d82910766098c31b92fb05664e5c29a93cb05c6303a131c0db0c6e0e7c1d980db053e0aec1f78a1b04c60eda15dc58b0c0a0aec97d939b24ee1a5c3e5877d181e1d041238f3e873f0ecc06d82910f52378460740db804a036a0cbc57f032d036e06d8291053e0e7c3028ce32cd218bc058803b0afa0ee43e2929d078e436484b85730d1217c42aa90cb0d7234443ad823f0d3652149da90db2b061fda1e3c605279608fc160862d10fa4ed438e87f6873f1814317829f073e00ec058439f816215f41dc87c5253a0e7c95490d9048a46821cfd077048a44d21b0c5cb272e13e42b942fb97ba1672166d2af02a61de42ab8692853f0a7c7df41b9816a022a093c591009a0bd404681b90cf6049c414429f8b9a09140128fdc84fb18ac373426d815e170a06bc0d701b22d1a0c6c18d15fd088e0df9140810f183404340dd84da12f2043c0510862006c2c78029158e021c06e89c70bfa1a2c32684f308a2393c1cf40dd80a2163c56380871a5a014456383610b1e014456380872a2e01442c783c7158e00a424c80dc8353138c2d0412f9196088a043c605010e014401482cd05f606a41d9812f133a02c2097c3ed00a2021c01482cd05f606a41d980b101bb10dc0db802928de0374097857112f504be0db85e508ea2ee45be8ac1025e363438783851d962eac07b829e81bb06dc55a83131abe0d4a043c051086e10c401482cd05f606a413480b5010e177cad580dd0dee02d40db836d0346047c1a0827c810f00a41348437059a0bec0db8b9b010e13da1e8c9ed18fa11a465043cb8cd6321a166c02905ee1d2213ec7270ed906a601481a90113022413e80ab05c60b3484043c585f2216417b4351a87a04fa0a9c6bd02a5070e02387da816b0ebc9ba80b500de05ae0148636816b02c405a83b3078a03cc08292fd004a0a3c11f93b5093a14ec08f94850ace070c27c83ad0f961d140b58a450a66307c9e58265120505ae1d687cb0e8a03cc7ee816b016d02d678483b31eca18dc97d811f09f202d49e58f3f05820d421e2c3af00b20a3c3ce8059081d0ebe1d980b0873b164404693851196249413242218e6e139c7d1922d148905ee04680ab02f60882039c07306260f147b888ae87171824aff437f909202da1b0c02905fd0cfe1498a6d18522d2c6458c6b287230d219dc2471f8d0cc6a8182f116b10c46b13808c85d7052cad881152c310a8e08d86512605044e08982a284ef0bd433d42238446138a0cbc57921b102c6058823900ab0c440128c0f062214ac188895105762ecc01480551e123e5c79f857f032e09dc797419785763cfc320802905d63e5c7848bb304ce3b6458780390eee19b494e85bb0be1015615d8bb325f6091c491802921b21af48428055059e41dc13f83b507ee430c02985970e0e172413390cb29b2385c1ac90d7088a23040cb83d08623116431b42eb9f2e35cc7b240b1847202c4023863f05d602c20e1c3cb015502c631b80b10472070c97d827f20ee00a486c9007006209c41888fbf1c8e1e243a1886129490c4683b802921b215e421990cb10ce498442288dd24d1070e01880b105664bec13f827103850ace1238eee83870624014939b0b96161497d81c3048e3e6415992830eea4984607825306b60d6479f830d1b610ace1718f648387543c3bb929d0b964b2c6074189848e3cba058c2390566070c97d8637062216443eb80b10312536420f86491141062613382be816318dc1888029076a099c3eb81e5181e) (q (ReplayFast.packedGroup 6 0x3cac7b28631000e347c4a8815502ae0e5a003c57f1e563d9431896130b9617bc42288470e563dbc00480910b2e3d843ca8d1f012a48fc95d8ed506023ce401880071c8502467b286310b820ea41f78d631252342c7b340098afe172c2f7884f0efa543c1cb869b1e9614ac09d8f391c8619042d78009012100c60258f6f05820b4c1748f3900620e5a086c27f052900e601c857f09e2043412386311a3e584c04a8f610a463d8c09b85cb1e5609fca6c835902aa4a0c3ba87770f2a4a742f886b902263dbc2438f6a822713c42c887d729723ce40898f6682ab13c409d8f6f12a21f5c168839682770b0427882e905a60e5c4118f38826f091c1f79613012a3d842cb83a50c6200e42bf820b1efe2a244228847058220e4395863d0b82197c2e88f6e812b4e5c1da82711e5602542e5825503ad043608684f10a2104360568086820701d408141098c0a1bfa082c6050d5a509a081c5c7259103ce21c89130885030e5f493f8812f198c3428d7a80ff07946418c770a26323a030cc9118561c540308af900aa00045378bc70266102c05d85c5015632040ad8bd92a5e4a145ff95ef1c260ddc425804d22de12b48bf4061992229bc1a58c910002015453780611926198c2d084e509d230ac0fb94eb00fe1a1c1bc838317b22ffca978b8a80ff080c000866314de01541cd81f729d60a5c3d987b50dc22f643c68851114e05a4a418513043632140c28d8d03d231b49a482851699018632794190c2d01566158a6f00c2324c02a941915f200a40be8c850002145409983252b22212c73e8bfe80ab29bc64581f900020184649805500520c9464884e90e2230ac4c3935d118e102c28687b715f2320436b8c8502de39a49ea8bd909260cc2030c325000201846458519130d0186648832514de30ac0fb807f04064e745ff83790002198c067806080ff000457c956d1855015602a8af9171629bc03f8c2b0186324c0678096818700a436b409783ee0004334838328160184645407f94de30ac5c5805515f2025c067807e812f0e0c0648c9280ff07dc32d8001171604dc02a8af9064a0e643db879f05da0184645871b048e1cd2030c0011ce250646428c930a261ba202acb8b00aa0e04615405580022e2c09c81930a5d014e0fb80990f6e1d740aa402f80523be2007c07f001e00a4221400f80fe0a3c061811f005209bc02a810506aa005c776802928f20c041868061123220942108521009a56c494487d507de10442b38e172c7a099429c8359002e3bb4a3c804d02960434ad880b5005e003c1238102805f02d400b80f3021204ec01782472192434484583a500a6025c68a8211299904ee05a801705823c447ce815f00722f9a084c33b1db903ce05a82c10c6202d407984810fde1fc43ca8847053a4a9c3d64061802e3bb44508060820b030c03f8017051e3bb4a3c855d0b224a244128918818701fc014826f002e0a3cadb8eed06aa37bca6c82be80ff005c77c80172b6e3bb4147807f0aba159c061826f021208142cf811f0b6251e414980f30582069c68f8105027608b400e882504ca0bdc1ac836711521c8c19a86b906a60e2405b413b8ace15743d282a529b204ec1324105816a0a4c08283328213028c6fc88ac820b005c0d3824d051e4f3406d85b5016a0a4c9b3881d067e067c26140c380fe005c1478eed28f202b41348059023e167c06184f91a3e18342d880b5002e0a4c082826b040a0dac15288ac820b0ccc68f407f80aa006c1d58017051e3bb4a3c807f00b208bc9448825183d020e37d82fe80ff0a3c1378061a9b210fa02cc0171df1015600b8eed10de15bc2b4828f2b6e0154014826f04ca0074944891080ab005c2b4828f0b5608bc77c40178526016411d8025002e01fc197806100aa020a03fc059004a005c5e38261051e0414a42807e820b005c1478059004a08ec14981050dfa592c9208055808a0152082c01700b2009411d82930b62015429d948309ca098a06dc0b50526079a00bc059004a042405a88430386076400b820d0eaa09f427480da802f041408481c300b2210c0238083002e11542a682390dda16c4023925509ca157c9eb84ff085d041601288430186041421f423b820a08ea130c11f00fd08ee13082130476110a130c23b004a0984131c5a100b22f1c19a83e5065d09861478725004a59b211dc059293508e608482198dde15320f2c2a11539070600790ac836b192c151400f89e23c040078fbb215210dc21990b1215e070420181b48383003c7dd90af03820e5c4fc90b3096210dc85886bb129e42a42788f01080231f20e0c00f1f7642bc21b90b1086642a402584f11e0210040da85610806004485590b3129e128c49841b58c6215e420090a7214a134420c8d14801f13c478080af001e06d4858400f815e13c478085e5048241840e090a7001e09ba0e0d0a909e23c0412090610c6210040578a35173e429420196bb088a2e520dac26904de00a40378d1e801f09fc7dd94d9215228d400783b52149003e200863100de347c007951d088a245a007d0af28ee1ffc0078681119e42cc0e08396830700a468f40878c0a021a090c36510e5040e7b78f6d1e723b547b182d30c45009e0818027107d040e4d586050812071a013c0270526181429d82911a820ec417b93b5290a09bc2b382a504c9009e0138103008a) (ReplayFast.packedGroup 6 0x70c01f816902ce183401782330b4a0d2c64d80b4807f01440e1803f2d6a136c3468260807f06e401485fd0c1600fa05ac60d071e02d20e1c05109c2002401489cf0e6d067ea07823908ee20520b5c463038502d601482f9001f0144106821302d619ec0078605016a021c014800919c102d619e84750475003e00785e5170a309405a814901ca35f409e40b598fa07ec0e58c7a801f003c30285e5016a075c5c7832f16ea07ec6c68b870a2631749d140b5805254f40cf8bc7016a1c0464a419faa7a18140078029185e05542538d8d184e144c52291b2816b18142dd8060801f1d24302822700a208441e8860d010e00a400782d304760c8c332819f01690c8e1fd918c85a718142f2847508d21e6465e81cb1871003e30285e505c2003c6be81cb03f604f215dc19f016a11a465e419f88ea119c0cf429b84760ec2113c0510052002431b420d80a20024014872e837300a40c4c0091df104fe1138200820308341a482d2810b48fc1a8407d8382428a011c4072879008630f8021004601f404286550822352c2d087fb06820e4c1e08426810b01f430f802107ae228c0c4407d804600942088d4b171900c63028ce30c3e354c0258baf040a0a9c6a583228047181430f96cb2cd2338c38e802300421114006862f07de04042018085257e2b3ca1e84e30a6e076c0e98423084a0f0422d95cd084e134c20f8e8702fe0ea409f9285064a0d5c1608fad006206e414d867f01ee01f43fc847c853719fc03a826308fa04cc3fc8745221906e6302862f1f4e3c3c7218f3082031814b658ce30c3e008429b81b911c9008e30f80210536017c08086eb0dda187c0108331009a0efc2138023022a046c08c84110ff609d4191835712a229941ec82ba8663104c080c05f0e421bb430f802109c614dc1ea811b1c720cc4080804d11c90f6e6a5832087af3be41488d6c87a74f2c9418be31ab50f3e5398075029106d61438200822314fc1e78110801f003c478410d801e043200dc01b0369021e0078086829f003c0a740dd801e03721e8c00f28dd0f2e00783ca878f003c31a412f803604ba1dcc00f07a101960078064876f003c3ee410f801e043a1d8c00f07a507fe00781fe875b006c3e142c3801e0b0a156c01b0559020600d80808757006c3c243a980361e3a1d3c01b0ee10e960079436873f003c20b4217801e085a04ec00f01390e6e00d8bee8733006c2464391801e220a15cc00f057100ae00d802a8633003c18c4389801e149a1bfc00f0ea10dbe00d85d286d7006c5614367801e1a921b2c00f08950216007808486c3003c1c8435380362bb21a5c01b09a90cfe00d843a81e3003c078428b801e0a2a19dc00f0bf1050600781408667003c3554331803611ea114c01b04510cbe007899c8657003c44a43298036250a184c01b193d0bb60078aba85cf003c5de42e1801e29a2169c00f0aed0b4600786f8857f006c17042bd801e243a15dc01b0ff90ace00d84508547003c99042a1801e319214fc00f074d0a760078b6a852f003c1954295801e1a42149c00f1bcd0a3e0078b2684fb006c68e427b8036329213cc00f12c509de00788b084cb006c49b4263801e2572130c01b0755040600d810084ab006c357423b801e572a11cc00f065108760078daa842b003c4e34211801e277a106c00f287d082e007931a840f006c30a4205803617ca100c00f052907b6007820683cf003c4ba41e5801e268a0ecc00f1329075e00789968387003c4d741a9803615d20cfc00f13c1060e00789dc82f7003c4db416f801e25e20afc00f13fd055e00789c882ab003c4da4149801e274a09ec00f12d104ee00789ec826f003c4dc411f801e27f2089c00f13810416007899e81cb003c4e840e1801e25da06dc00f140d031e007897e817b003c4c640bb801e260205cc00f140502d60078a04815b003c4dd4095801e270a048c00f1305022e00789f480b3003c4e24039937a003e063800e802f001c12381c0801f005c0078356802f00e400b83ef0c2e005c1f7803901b5005e06380170172016200bc017051e022c0488059015a00e41498215049a0d0405a80e5012a2864221808d0bd602ec1e083bf015657dc17388070f6615bc309878d04f2086c10e80bd0e62590205ac0590122022c1a080ad007202d4149867b020a038404685eb02f602ec24c846b1c322adc40584c2820b19ec00b828f1dda00e416285a109c63be468f9285115a080413d85ea81c3005c4868823088502e6056826e812b005c69340918122022c1a0409180b2022c01c81a9002e031c05695b70b424ddc20186d728021b7c26e408b818e003a02ccbc70072185a02ac823058901069a096bb07b60fa201cc0c7001e0a3c02c8205002e3bb408f92c3007201042da854b115a13940f68c510171010605a8293178e18a42338bfc8073016400b8d3b0ca6159c2ae95b7040a0a3c77688ad0f4a0384961811f015a542424d8149085e10fa018cef3048e4032004c0170115001e780800704ce00c468f8f65000e00241348f6d0c623b5401c805512520ed4b0940319a3e3d94003800904d23db4318829104ce3b54b0983b51ec2148c7b194d906b204147b5815526b61dd43bb8795253a121c0898f6e801300242f2813d000f3d9479580071ebe581c02081831eda18c41554007800e00260c18f6c800f)))) (q (q (ReplayFast.packedGroup 6 0x28545848adf1602014c0484065802a2bf202bc76b000d00ce254879a804f035407f4015802a009c004403182721682013c0150062009c01e802107de350400681390066066c0554033802a01bc04786050c5e35e43e587c50efa4a744d98d391c7e238484f4031804a005200eca7f08d2038200ac0cf047200cc00e8267029e0c3400a80310826286c1b6935704d603b200ecb8d002b00cc02e803100ae1c84039823b0c3a019403683e9002a0074034860506aa0d5c438835305e2164c0e2406d806213e4207806500ae099c9cc823926ae0334163826b0bea0c4a032c0570e4200cc12a8267273201cc11c803126ae18143178041020e103c27c836d04d6001c123807d20e600d415590b080af015c0188d4b18dd015e0198267063a015c018840f09120a443028f2500420fbc018862f019e03040f6806500da2344088406d8b9615cc721961680af00cc006935700ae187c6a9835506ae139c0d984571662584c153836501962eba02bc00d26ae0f2c3028b3c8063033c025803300ba08e40a780c1052200c43908057003e0c1c1a982a706ad015e060804b175e553c01893e1039e020c0398291029e00cc1929357015e0d5c02b82f116b6350c00b838907d60844447829f00ea03e43a5874d0eba1ee40b893af0132072c571405780660d5c01893e1039e020c0e98239086614a4b66804b029e0304102935712320bf403695cd0806005c2fb82d10b5100c6060814f0096099c11c800d086600cc9ab8031003e027402b85090a06076caa7835716b6246408e86bf04bd04761b2961280af007c0f682050472017445c819106a6015c4be835712220bbc1788269077e35d4095409d8096053c060820504ce08e402e803306da0c3453c4031829e00cc04e861f08b600c41ab409d8472053c025826701822ebc15781ed052201740069357013a047413e88931a96350c2628365002d053e1aa80328257584c791826b0bee0fe42518e008127091c00340838472024a031d0c720fa06fc867403380c6012c019805d019e0304095872104760cd41a08da90ea6020a095c06308660034019812b029e299477c414f829e0e92095c0210271018e0198ef91a96018c2078bc680c73be46a584f8806700cc1488ef900ba033c412817480670a446b480330006099c9ab85b5019e10cc38280ab0c0a059c1df867101ce12640d7812a806700cc77c8d4b04ce054477c8d4b192e347c019829126ae326c33d822f183e18cc067826a80673be41489357009200cc64d867b045e4a24179801d00ba36a2019cef91a960a4413380332512033c4124033992e347c77c800326ae18bc2b385690b3e168c0ba801d00c608ac06784c9097e4f6c230842f030200cc0a94175809208b4060827482a3078405581510966361a0a9c0030c0a091c84f4033a0da35648c690910baa00cc0a9416786ce067412441518222000c302862f093205440b390a125824244838908f0d7a0eea0b3c62f02ce4634166916e82cf506c1fe800c82a3462c84f83f52835053e1a3837e82730a840e68b66825f2d9c23982a0825728ec03a81e4824b09046ee41219136114a07ac605024a195caa58baf038a252404040e395b2026c12b401992a20064071872e8033038c77c8215005e03d400c943b09de110a00cd38529d2006408c811b0242103c2c8812e81eb038c77c82f301ea006400f8145024204ac11985a305d504ae17988528243077491f40f581c63be410a80f50296553c026839104fe35b207ac02f040209fc69740e3804a053a047c003008e00240f9808f1a82110a023c003008e1682002c6bb05d20012023c409001100ee20480471a9e033cb47400380063d4a002c4b102cd000e07a8f5d00763d340438f5b01c63d442e48f59000e1b0477f847905ca4b2c0558005298e21147aa800324ca1d1c1ae86b281eb00ec7a680871eb6038c7a88f59000e03d405584791dfd03d601d8f4d010e038c21f8f5b0af23d447ac80070d82099c79485d901ea13ea071c0071eb200ec7a680871eb6038c055804d08663b4c2bc863111c2213c3be81211eba222479b87411dfd048601d8f4d010e3d6c7ac863111c2213c3be8b0f1dfd038e0038f5900763d340438f5b0c6210cc76988e1109e1df42928efe807700ec77f82c127960ecc672403b80763d6c306800e80770ecc01d8f591dfe368400386c102560484071412b82563bfc0248f59076612b42508f5d0b423d540ba811b192e033c0a893ca82570ecc77f8f4d01563d6425787af05c6001a01dcef9007618c47a9403b9da63d3477f803b1e520ed4003812b0be24a9c35c8f5d192e334c9e5412b9e9a21343e48c971cc900ee01d8583025638747218193058204e42eb42bd8eba13f20ecc6a703b216ec5be41d983b24e649ab808d1b322e041648b7883b32dec15e8b75001a0764236847716ee00845be42bd857a0032169c7130a810b1e163961283af18140eb427998d2036a134c6050f01098e302843e828303ac185406b8c0a0502020c06b00810986302942684ab18143c1423b8c0a18ea11cc6052cd1089e3e3802e84231d7c14f41d784aa19f20e5c1930de50016251800483870d2454841378cde04da0dcc3451d01002e384800a82cf16149ad847f272902d626f8e04807f09e4131402f805e0144274402f8c1617f413480510012) (ReplayFast.packedGroup 6 0x39c24c83150346076439c83cd097e25ac469400d819e10dc0ba894f2996116c0848149001a133c00b819d020202aa0bac0cf04ce10cc0c18109023a05d40a48385239a471c111800683070efc06780c104ce0fbc219804b08b607543fa80e905660fc437b817f056a06f411980218042078a09cc139020d05d60cf8106807b059c01e416f8306041a0a1c075017103ae02385bf02e90266075803e81170974312406584e200fa02cc26d1d2d011e03085bb192900f60a18059007a011c032816f08de2a0201ec03d0001016602e832700b1011e0fb83490132102c045804701fa32aa0cfc1090a3e04720cdc6a703b22d84a75415f88ea11c40af41398272060c05541938c623c4200cd65700010036006801882d700340b54191801a06d209fc00d027d04060068100831700340cf410d801a0432030c00d00c1037600680dc831300341e84183801a0f1a000c00d0001060600682c282eb00344004173801a161a0b8c00d0f31059e006852c82c700344eb4159801a12aa0abc00d073d0556006872282a70034ac84151801a0d820a7c00d1179029e00680a6829300341994143801a09e209ec00d065d04ee00681ea826f0034176412f801a2c52095c00d0fc50496006841c823f0034224411d801a0a72089c00d052d04260068294820f00341474105801a199a07fc00d129903e6006951481ef003410a40f5801a079a076c00d158103960068b6481b7003460e40d7801a32ea06ac00d14f9032e00681828187003454c40bb801a329a05cc00d023d02de00681128167003408240a9801a2ba2052c00d146d028e0068ba4813f003462f409d801a2ec2048c00d18b1023e00680b8810b00345dc4083801a33ea036c00d14c101a60068c4c80cf00345954065801a2a8202ec00d18c1011e0068cec808b003465e403f801a080201ec343027500c600682e1001a0aea015c2070bc606a2010c00d129a2b5423b829e803b0034314401585961eb2006d357003a00ac39082550476187430d8015007a18cc1d983bf035200840478065001a07449f04021866a16ac1a0400d803a00ac390823b0c3a186c00a8255007a18cc1df81a9047200c400680f7053655246a39622802b00543028443003a00ac1ab83550e4208ec30e861b077e06a41548021002a1814048843e8057181400a8443002a0074302843f00560efc6968021012100ae00e83c1047200c40068021005600fc0f68139067656c43e88047074e0a040bf800d002a18143178fe1236246cc89c857b0ad900fe015803103da00741e0805d006200841aa8421067657bc3e8828506a500ae00e800d004204e401584e3003a00fc015802108224d045c6403f876601bc012808e805700fc00e802b0812210c70d402b807e05a400e805d005610441ed803f003a00ac208801d07ba05a49919273002a181421f83bf078208e4018802103da03d422b888b00d20e640b18394805700fc00a801d0c0a10fc1df83c100ba00c420181ed00560d5c022823712fa2cc4aa88e3d0eb6075a022c01d078200fc201803103da2464015cde502d20054302843f0472017419087a1177613fc033802a807f00c40068015008a0d5402380ab034e133c0ef80f7096200fa022c3b300de0d540474031852200c43fd9399003a138c25d804508060ecc036800d004204e4047803103260fbc03280f7016e1cec3e69623045e1654a4e8247212500c600e823900da4e640068021006201b400e8045077e0f049cc840309c6520c6f287a1057e2eec249822b175d01b61ab801d0472181400a83552abe0e443ad843e808b181400a8442803b01b4022801d0c2d01b65e3801d025e0032022c04506a9017e02f8f24808b0074274802500da020c5c6801d09d2011436480911a960da47c0807f0d3d020e00a826280db00742748025061a2e32022c04500120d5c77c40458106007400a8605001a017402280850212110c03682e7246e050a048c0150c0a0a4470b826e810b4d5c33d406d9a6a005a022c239008a098433d40459a9601b400e800d05720da453284250c3e1a9c0848083062e0054302943d08c2074c137804501464d1c17385bf048501b60848083061a003400e84991a9601141d2837f24f60f2a022c0150c0a09bc148811901060c3400e861f06d238e418482b1008a013498a822109d201b2041c009010600341a7801d13ca0214310823d1a3e0f2c1c1837e810700341a7801d057202140c4407380120edc001405f8d7a00de6218e72803b1c8402f800d273200dc00e80730b7e02f2039c4690b7e2c2200ec037001200349ab801d063204dc1dc8385000d00760398469003a01dc0998083197e070c61e4083810616fc61d408397fa55b2039c073003b16fc00e4073826601cc06d805900f6070a039c2a12ada16fc04a4037a7324d5c01b80e502ae055409e80bb2afa052201bc255273201cc06b8bc707120d9c56e8a1315f62bc457788bb15521c5404c8735051a1edc3d98037025a1d743c6817327f205640594073978e1c8411d860f04aa4e649ab8073079e01d44aa8a57024a2892039d3990712002412a935700e6062c0034073978e01cc52b8a7314e2027c331851f070a1cf2039c13302e201cc64a956d185901ce3ae87b70eb21e3400a86050132308c0618b4080db49cc26b963080d30294054827680a7)) (q (ReplayFast.packedGroup 6 0x29c00580010016007405b806d00ea0114012809f0046017405084df1c0a3e8428f80a2801716ec04a85bb14c600e40058d8d0b7601d462a8021014a002c4068d8d0b761a8428984850ec22bac1018e0500263e6c06794c3036222aa01cc00b101a00e2005c00b004316ec623400b8166004c0528021001500e62dd8c4e804316ec61d802118aa298c237851300ea3e52005c0b309be0294385817b015a025402d82a10c221a14331815d0016371c01c8d51018d02d62dd80948167101470280a50b76008462a809518762bac35081ef08de036428b80b116060ecc20a843d015e113c1e481970819029601185bb18c5028605b805d013e05c400086630141028e2dd80a8814302dc00e806d00ba01a403a830e813b246417f409b912e00fa04bd69d020d023e17c82c5009d02260af808308e6023a043c2dd072d021604383ae80e30bdc044804e80c7126417f804e80b703d42dd80e0809f07641b9804f00b603b4011808500c601c4353406380c61a9a039c6852aa9018e2dd80a480b7013c031805b0d4e20342dd815880b7013c02d81fb004601cc04b808517321c6407e9684812f1a9c2dd86a700e6013c031805b03f604ec70284df0002025c0514073809e008c04d80731731026e027805b03f6008c039808514761c6435380fd2b5101ce027837318a205ca038d57d0001018e6b5835700e5016e35385bb01650156096873e809f013c353402780e2009a027c5bb0002016c07280a502b61a9c02a818b009e1c4c0a69355010a0324076405b8d4e02cc0278001014a016c0768163147e0af4417405b809e1a9c0008055022604f405981fd00b6032404285190cc6548c7c782d3105e1a0c051880907aa596c0b484dd0026120c47283b30969016e3e780a480ab013c35380b3014a07f43e7810280a7004c004404f86e60272022c0170005010e0018017001100ee57d8af3107a284a011c0232832023401d8341018900eeb3d8e7d0e3e008c0278559104250640b1808d28e6074c0e883890076181c21c817d0daa532ca0080a10a02118445f80432a36007c1ab8341114604c42dd8c0d1a3d010e32d8357063e022451586a7033604c42dc84df170900ee378820728d5008e306947303a6208402780230e3e59ec33986750daa50041b780f3103e23a2018c095013e008462d847703fe1c5c0188c6300762bac2a1851d105620b43d3929110a2010c5fc83eb0e661a8c1b18c1b0d4e3434363404393b6027c5a280950042316c01d8aeb27ca311a01dc1850062318c04a809f0042316c0178c470a324b4c4178809007607c420a8505019e120c22083b301a212da01dc02118b6025404f803118c6311c28c92d3105e20240c2802f1876108c9e993b30dee120c0678441067e13a41d98ff7244243949048581096900c60108c5b012a027c0188aeb27aa59bc61d84150aa500c60108c5b012a027c018802114c605dc04f8c5b0e2e07fc04a8477005e1b5c32d8c470a3604cc91284b9015e0ecc22084150846154c61d4031ace24d2c20a8c3b03e2146c623402180422fe401881791aa22baa018c09514c607d40108bf90046027c6c68c3b0c220364237838d0076372422687e702ba4a446278c47008602d401840438086318a01dc03b012a298c0118c631b1a30ec0108bf909d6248448e809f082a4eac57583eb188e0364237861103ea1a8c385851f026608d4a9b82090f56179c2f486610ec6026c3f28a3880872bac1f5820880771bac531802318c6363461d802117f200ec627803109be1522018c031013d00ee375809501b2057404a81f5071a4db46238aeb0a3e04cc0bc8299183500c62de8c2c804718340be4021831e1ad4284841506e2025404f824d04b22d1496b87910fd637246c68c3a802f1684009c2130812110c0098023007d004e0128d411a72102413380cf00860a4c16a80132c4e59ec4644013804a10246a08d3904260a4c16a88a300b608fc13380cf0272004c0108151039e1bdca658371002e17da010c8a300b6350410c8150802f4cc412281308027137c1499502801b0ecc05884330026005c010800d008a10cc02593df0076013c21b803112322cf200bc021009e0034022843300964f7c01d80cf04ce14ac5cd8157002d0116006804b27be01140298055077a0f1202ac05300aa0622029c49905fe0622022c433002500ee01284f100760b6417f810f03110086006843301ee004e22f803e801b10dc025843304ce0efc067800d0026100c20483ef008a116c0ea87f501d21bdca65819102fe0ad40104045864a041c0848149118e00f44a787d7266605ac1bb8016807b042408e8385002d004e2018409009e0f7c26f8013008a005c01e8053048e43440df90c880a7091c83f4045800e00f4022820f1e65011601e8f8d008a3e1201ec6c10c6200f402e4045888e06340ce804510f63b8c79995b10e52049c36085c919f21c1c79a404586b20ddc5f84013864a018c7988fa71f063e2c787820f0c62111c02280d70196035402980e3002602ea031c24700c500361df80cf04ce100c2048433009610dc006804f07be040400b814b0ce2039c24c83150346076439c84bf12d624e20a5c14b011a57bc1888115030e19dc323831f01fe06041394101819e099c02580170202052caf78311022a209433b8c9b0c8e0c7c1f041018ce2) (q (ReplayFast.packedGroup 6 0x1c16093cb0056008406680cf018200240338015050a0d541808225175e00ec0f68001082500ee3b2800500121b644498111048e0f4a00ac02b001e0fbc00382c12796019c0048d6c800f013c00a8951000d00ae01080cd0182099c00780050012003421983bf10be0d5c1aa827b075a169411888810d9618e424a811b055a00ac5e19624804300841378009005f00e401f4021801e0fbc1ab82c1279609bc086806704de0434007800507820efc01f825b04ba0152007c005001e01c4047885900d60172007c00f00420b0400e93cb00de033c0028009001600fc1aa802f00ce0894322826b004613a4570402f886602c422f8137005e03da010c00f009e033c0468006801f0014007802105820f14034801e8043003c02e4013801209141238002801f09bc00e800f00260b049e5810d00cd004e137800f021a00740028009007e096c12e800b00de23341aa84570026196c17a859100be0dac0cc80210075004e002800905fa004c02680470da20d4a007c04f000e003c0048005048e3652003c247000d005600a806e808b19cc1c5802a800f0014004800705c60b2c7724015800a0b9400a4005808a1934002804a808b00140228823000a013c285806e8097500c022400580960bc41778005008a003448c80091719012e00280cf008a001402585910c9a00fc0048ef9050e099c00684370866016401585a510bd016600280450012012c2c882f31df20034037800b00b2307c91f885e80970114025837b00c501661458058800b002403682ef05e200a404d803700be3c9446680051e4501b601f804500123be4042889680b3001c4488002808b0164036804480df0024049406d809e00a401f8009069a0c34b0982e31892017c08c8e1309de50aa02fc00900bd0166022835500120114014876505820bbc0ca877b0f9204441868f2500ce00749684045807e01ac0228119001e08340368e1304b209bc02c922680db013c00580090672000c68f82e503bd01ae00f82c100d300749e54067848e0024597405f848e218a02ec009008a003c39740458012013c02280ab05c6347a00fc009003d011616b8086801309140378009004a011202dc325001600fc0a88347068a0cb437e855b1495015e0278603001e018a02ac35504ca0d4a017c3850046011a009c05f2c2500462dd82a2801f0234008800f005e071a007c08d0022008c00781c68023004c0068403010a14842ae8011011a50ec21f82032b0e1b62008c3b30162004c201808510460134008800d1c46013c07b843f08460374b3d805710ea01fc03b832a80270d5c0094041800200fa009c0550082004c207405984ce0e6c15b82db0ab50156020805100260034411826f011e00e41ce4041811a0104006943b022e1a6427440418012013c12880410052033c48a86d700aa001c123809b2c21015602383830015010600480c904a2013c16f8047148a000c0f08669063100e613f8ef8803b00e42df805507de002400e8023007e002c020834500060d542de80eb000e0e141bc80670fa6036a02ac5bf00720fbc00e802301d60fbc0048007009e0e1c1be85bd029e314406d404187de04aa00ec5bf003900e603c807b00b5007604485bd0106002c00e8ca2800300e40288001088500e6000805104de100ca1e805100020a04141827f0072010402683c300c61ac41ab83550552125a020c001080650f4141827f00a200e420184df00260efc3698d5100820ca424d95b10d62023a020c6f50dd608a201cc4030026008c5ad812107821bac19486d2803f09146c34001801a137c009802300a2002c0b380cf081e0e241e4801f000204bc52d83a10f6e203c34e8385000e58041238b16803f00e4009800d081e007c01180cd019e002c0b3867b00aa04a4af782f5104a19140208d5f1031007e0118c9b09be540cb40801f1b1a0fa202ac023007219ec160800d00260fbc99893cb048e0d7a01cc0cf00710106005829f0372223a01cc00b0712008c0b380cd001a0304133803906220c941d087bb0ece1edc4078355011a553c0c381152b622094af78129015e137c009840f079201540208d8d060a002c1c4812f0bee1a745fd81a102f2301a02ac0ef11bd00e6035806312320d5c1aa827b12220bf415388d70b260692018c0cf0135009e013801d0b7a2f1a013c00b0672013c19a8c13028a051c01381ab017e06b41cd8205013207a2013c03100160ce40278c13028e014452d8335004e0c9491b92352a9200fc44b831b011622246cd83bf01bd00c60058339009e304c19a8027064a138c0678147007e080c19b872d0ab5009e192801d066a0a8401384df00262d9c23b854510621d3419a8325250a0a9ca4182a1003a089c005805901360e6c0a08da6804f4a141539483044e386c2b183dd0736225a010c16102ca0e6c6fa400b8016008462d85bb00a9008602a85bb0072015402e81f925e220c43a6882f0eba00c448e8921012a311c0138c5500ea4dc428680fb0392034c10f802102d901762ee80558016027c0488039016e07f4082810300d900e602a80390152002c04f80f9012202dc02e806d00ea5014000405d80aa007201cc00b00aa027c0a480a7003a002c0488001016e07f4064805d2a4620bc4358073007201a202ac05508ee02d202ac00b0b76316a01cd69d007d008609a80548017) (ReplayFast.packedGroup 5 0x6000400e8bc700c20044021400180520002001c0510002003400180c919a6004a001c051001a00040048051001a00040058065000e347c0178375000600141c08383001e15e42e5825324c221142f685bb017a01d450e400d801a013a009c2c100ad0016002909e801f0014838400d8002002c01f800d002e009c17d800f04fe096469c83771419003e149803f0722381c6a088a30512016a006c03f0016000401c800d004e003a006c0010026010401f80390016000c00a800500060e44838909f0fda00342e585a71b0d0056651820b0b76050c061400f85f60cd41a28347001e357a009c0010e5d003e1bb8aa32c7e294a004c017000f0ce40054001863a001c02980090002001c00e84e900462cf40234009800200c410d800b064a087400e800f02a6127a000c04f007e001c00080090026033c00a82ef046d00560db8013800a013c0048f25007e001c00080f104e2002c19281250f6e1dfc0098267001a12243b29617041e172c1d18015005a044492e80352b620bbc17a878b049633e42cc8772802b001402780091e4a004c13384890b96001c00696172c260fbc00c8015023d00661338355054a006a009c03f000e000402780092c2609bc12c811f02161b5a004c031007e001c00081ed112e0a144688005064a002c01f800700020d5409f828504ee013c44b800d050e043448c80092c7e011427181232662025c651801880130014192821b001603c409287b70efe092c1aa830d060207b4003803f009e225c0578287050a04340aa84cd0012006c0094009800a01f41cb9083001242ac2758032802b1ae4921400f800a0184008824a8013002403a82170f7e082c2dd80b88013285c3df8a9b0185001e0128007000a013c00782f505de0024792961309122ea4167803680270014010800a801300fc142800f009e09bc02480cf05de00241278015023e008c0f688d8801f001c027800f0026007c00a402185160a7c07f81930605007e002826f019a033c060803f05e20d5413d801b023e008c33981bb03da50041a98285001204fc040804507564cc4212810721a9006e06680c104f60d54322800918e5005600290ac80270014007804f03820bc401f827100263c4477e8edf1df63c3c1ad85cb04a61b040ce85e08027001401f826f07660bc406784330162117c009802302de402a009c005076602c400581c1007a2ccc145400f809e02745c64005800a00a40094009ac5600fa003c10d171900160028009001e0fbc01080cd000e01c40478ef900ba0b049e5801f001a10cc1df885f003610d2003c00f07de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33453 : (runProg 6 (evenMask 217) (s33453,get4 s33453 0) p33453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h110 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R Z7041 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4900,(R Z7781 u104 104),(R u79 Z786 79)⟩,⟨(R u52 Z1837 52),Z5671,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u102 Z2793 102),(R Z6308 u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z180,Z3880,(R Z7215 u82 82),Z180⟩,⟨(R u88 Z1158 88),(R Z5035 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2056 u38 38),Z5776,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6608,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4486 u106 106),Z7330,(R Z379 u24 24)⟩,⟨Z1341,Z5166,Z1341,Z1341⟩,⟨Z2340,Z5882,Z2340,Z2340⟩,⟨(R u127 Z3260 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4758,Z7643,(R u79 Z646 79)⟩,⟨Z1512,(R Z5541 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2546 49),Z6108,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3512,(R Z6851 u44 44),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3745,Z7108,(R u65 Z26 65)⟩,⟨Z934,(R Z4952 u76 76),(R (R Z7844 u44 44) u110 110),Z934⟩,⟨Z1897,(R Z5707 u124 124),Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6462,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4046,(R Z7237 u82 82),(R u65 Z227 65)⟩,⟨Z1259,(R Z5055 u76 76),Z1259,Z1259⟩,⟨Z2141,(R Z5822 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R Z6654 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4547 u96 96) u124 124),(R Z7355 u104 104),(R u65 Z449 65)⟩,⟨Z1392,Z5184,Z1392,Z1392⟩,⟨(R Z2369 u38 38),Z5968,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3298 127),(R Z6774 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z692,(R Z4824 u124 124),(R Z7671 u104 104),Z692⟩,⟨(R Z1631 u24 24),(R Z5571 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6151 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R (R Z6874 u44 44) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,Z7136,(R u1 Z45 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4981 u76 76),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5733 u96 96) u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2921 49),(R (R Z6515 u44 44) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4170,(R Z7256 u82 82),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1288,Z5112,Z1288,Z1288⟩,⟨Z2209,(R Z5838 u106 106),Z2209,Z2209⟩,⟨Z3197,(R Z6688 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z484,Z4678,(R (R Z7440 u94 94) u110 110),Z484⟩,⟨(R u20 Z1409 20),(R Z5454 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2477 u44 44),(R Z6004 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3376,Z6812,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z731 15),(R Z4856 u96 96),(R (R Z7693 u94 94) u110 110),(R u15 Z731 15)⟩,⟨(R u102 Z1751 102),(R Z5596 u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2668 52),(R Z6195 u82 82),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3632,(R Z6911 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R (R Z7177 u82 82) u94 94),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R (R Z5009 u76 76) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),(R Z5751 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2971,Z6567,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z328 79),Z4374,(R Z7281 u82 82),(R u79 Z328 79)⟩,⟨Z1304,(R (R Z5141 u96 96) u106 106),Z1304,Z1304⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5855 u124 124),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),Z6732,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4733 u76 76),(R Z7592 u44 44),(R u79 Z550 79)⟩,⟨Z1465,Z5515,Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R Z6059 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3439,(R Z6830 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z751 79),Z4882,(R Z7734 u104 104),(R u79 Z751 79)⟩,⟨Z1808,(R Z5635 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3668,(R Z6978 u110 110),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R Z7047 u82 82),(R u1 Z7 1)⟩,⟨Z811,(R Z4906 u76 76),(R (R Z7808 u44 44) u110 110),Z811⟩,⟨Z1859,(R Z5689 u106 106),Z1859,Z1859⟩,⟨(R u86 Z2797 86),(R Z6330 u44 44),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3895,(R (R Z7223 u82 82) u110 110),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1165 88),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2105,Z5782,Z2105,Z2105⟩,⟨(R u63 Z3036 63),(R Z6615 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4506 u124 124),Z7335,(R u88 Z396 88)⟩,⟨Z1364,(R Z5170 u124 124),Z1364,Z1364⟩,⟨(R Z2345 u110 110),Z5907,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3265 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4764,(R Z7648 u110 110),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),Z5547,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2550 49),(R Z6128 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,(R Z6856 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7113 u44 44),(R u65 Z31 65)⟩,⟨Z962,(R (R Z4964 u76 76) u124 124),Z962,Z962⟩,⟨(R u102 Z1905 102),(R Z5713 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R Z6476 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4078 u76 76) u96 96),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z238 65)⟩,⟨Z1265,Z5092,Z1265,Z1265⟩,⟨Z2145,(R Z5826 u124 124),Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R Z6660 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,Z4586,(R Z7393 u110 110),Z459⟩,⟨Z1397,Z5189,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5986 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,Z6781,Z3319,Z3319⟩⟩,⟨⟨Z697,(R Z4836 u124 124),Z7677,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5576,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 Z2652 52),Z6163,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3591,(R Z6880 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R Z7157 u104 104),(R u65 Z66 65)⟩,⟨(R u52 (R u20 Z990 20) 52),(R Z4988 u76 76),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨Z1983,(R (R Z5737 u96 96) u106 106),Z1983,Z1983⟩,⟨(R u113 Z2943 113),(R Z6527 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4186,(R Z7263 u82 82),(R u86 Z290 86)⟩,⟨Z1292,(R Z5116 u96 96),Z1292,Z1292⟩,⟨(R Z2214 u44 44),(R Z5843 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3201,Z6711,Z3201,Z3201⟩⟩,⟨⟨(R Z506 u76 76),Z4697,(R (R Z7470 u104 104) u110 110),(R Z506 u76 76)⟩,⟨Z1413,(R Z5466 u106 106),Z1413,Z1413⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6012 u44 44),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3393,Z6817,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),(R Z4861 u106 106),(R (R Z7705 u94 94) u104 104),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z5601 u96 96) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6203 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,Z6917,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R (R Z7183 u44 44) u82 82),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5014 u76 76) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2037,Z5763,Z2037,Z2037⟩,⟨Z2984,(R Z6576 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z341 79),(R Z4414 u124 124),(R (R Z7286 u44 44) u82 82),(R u79 Z341 79)⟩,⟨Z1308,(R Z5145 u96 96),Z1308,Z1308⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5859,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3247 63),(R Z6737 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4741 u76 76),(R Z7617 u104 104),(R u79 Z557 79)⟩,⟨Z1492,Z5520,Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R Z6075 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R (R Z6834 u44 44) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),(R Z4886 u106 106),(R (R Z7749 u44 44) u104 104),(R u79 Z757 79)⟩,⟨Z1814,(R Z5645 u124 124),Z1814,Z1814⟩,⟨Z2764,(R Z6228 u82 82),Z2764,Z2764⟩,⟨Z3684,(R (R Z6988 u94 94) u110 110),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z7056,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4910 u76 76) u96 96),(R Z7822 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5693,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2814 63),Z6411,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3990,(R Z7228 u82 82),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5047 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2121,(R Z5786 u124 124),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6631 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4526 u96 96) u106 106),Z7341,(R u1 Z415 1)⟩,⟨Z1371,(R Z5174 u106 106),Z1371,Z1371⟩,⟨Z2352,(R Z5939 u110 110),Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R Z6762 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R Z4806 u106 106),(R Z7655 u44 44),Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5559 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z6136,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R Z6863 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7118 u94 94),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4971 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1956 102),(R (R Z5725 u96 96) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u52 Z2871 52),(R Z6499 u94 94),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R Z268 u22 22),Z4130,(R (R Z7246 u82 82) u94 94),(R Z268 u22 22)⟩,⟨Z1274,Z5103,Z1274,Z1274⟩,⟨Z2155,(R Z5830 u124 124),Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R (R Z6674 u44 44) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z471,(R Z4642 u124 124),Z7424,Z471⟩,⟨Z1401,(R Z5429 u124 124),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5994,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3323,(R Z6789 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R Z719 u110 110),(R Z4847 u124 124),(R Z7683 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5581,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 (R u20 Z2657 20) 52),(R Z6170 u82 82),(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,⟨Z3613,Z6889,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7163 u44 44) u110 110),Z88⟩,⟨Z1038,(R Z4998 u76 76),Z1038,Z1038⟩,⟨Z2003,(R Z5743 u96 96),Z2003,Z2003⟩,⟨(R u113 Z2953 113),(R Z6543 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R Z4326 u96 96),(R Z7270 u82 82),Z300⟩,⟨Z1296,Z5128,Z1296,Z1296⟩,⟨Z2224,(R Z5847 u106 106),Z2224,Z2224⟩,⟨(R Z3225 u94 94),Z6718,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4702 u124 124),(R Z7571 u104 104),(R Z510 u106 106)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5488 u106 106),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2510 49),Z6023,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z6821,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),(R Z4866 u124 124),(R (R (R Z7713 u44 44) u94 94) u104 104),(R u79 Z743 79)⟩,⟨Z1788,(R Z5607 u96 96),Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,Z6922,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3864,(R Z7190 u82 82),(R u20 Z147 20)⟩,⟨Z1129,(R (R Z5019 u76 76) u124 124),Z1129,Z1129⟩,⟨Z2047,Z5767,Z2047,Z2047⟩,⟨Z2990,(R Z6584 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z349,(R Z4426 u96 96),Z7299,Z349⟩,⟨Z1318,(R Z5150 u106 106),Z1318,Z1318⟩,⟨Z2302,(R Z5864 u124 124),Z2302,Z2302⟩,⟨(R u127 Z3251 127),Z6742,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4746 u76 76),(R Z7634 u94 94),(R Z589 u44 44)⟩,⟨(R Z1497 u94 94),(R Z5530 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6084 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,Z6839,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z761 15),Z4891,(R Z7755 u110 110),(R u15 Z761 15)⟩,⟨Z1819,(R Z5655 u96 96),Z1819,Z1819⟩,⟨(R (R Z2777 u22 22) u38 38),Z6246,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3690,(R Z6997 u110 110),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7096 u94 94),(R u65 Z21 65)⟩,⟨(R Z889 u22 22),(R Z4917 u76 76),(R (R Z7829 u104 104) u110 110),(R Z889 u22 22)⟩,⟨(R Z1892 u38 38),Z5702,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6431 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4022 u106 106),(R Z7232 u82 82),(R u1 Z206 1)⟩,⟨Z1236,(R Z5051 u76 76),Z1236,Z1236⟩,⟨(R Z2131 u106 106),(R Z5818 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u52 Z3082 52),(R (R Z6639 u104 104) u110 110),(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4538 u96 96),(R (R Z7348 u44 44) u94 94),(R u65 Z440 65)⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨Z2360,Z5959,Z2360,Z2360⟩,⟨(R u63 Z3273 63),(R Z6768 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,Z4818,Z7665,Z688⟩,⟨(R Z1627 u24 24),Z5565,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z6144 u104 104),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3559,(R Z6868 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R Z7127 u94 94),(R u1 Z41 1)⟩,⟨(R u20 Z973 20),(R (R Z4977 u76 76) u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5729 u96 96),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u88 Z2900 88),(R (R Z6508 u94 94) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4146 u96 96),(R Z7251 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1283,(R Z5108 u106 106),Z1283,Z1283⟩,⟨(R Z2162 u44 44),Z5834,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3177,(R Z6683 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z478,(R Z4662 u106 106),(R Z7430 u110 110),Z478⟩,⟨(R u20 Z1405 20),Z5446,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2454,Z5999,Z2454,Z2454⟩,⟨Z3359,(R Z6807 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z4852 u96 96) u106 106),(R Z7689 u94 94),(R (R Z723 u94 94) u110 110)⟩,⟨(R Z1735 u38 38),Z5585,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2664 52),(R Z6184 u82 82),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3617,(R Z6905 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R Z7169 u110 110),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),(R (R Z5004 u76 76) u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,(R Z5747 u96 96),Z2022,Z2022⟩,⟨Z2961,(R Z6552 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),Z4354,(R (R Z7276 u82 82) u104 104),(R u15 Z309 15)⟩,⟨Z1300,(R Z5136 u124 124),Z1300,Z1300⟩,⟨Z2238,(R Z5851 u106 106),Z2238,Z2238⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z6724 u104 104),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4714 u124 124),(R (R Z7581 u94 94) u104 104),(R u15 Z517 15)⟩,⟨Z1447,Z5499,Z1447,Z1447⟩,⟨(R u49 Z2521 49),(R Z6034 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3432,(R Z6825 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z747 79),Z4878,(R (R Z7719 u94 94) u110 110),(R u79 Z747 79)⟩,⟨Z1798,Z5614,Z1798,Z1798⟩,⟨(R u113 Z2733 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,Z6961,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3874,(R Z7196 u82 82),(R u20 Z160 20)⟩,⟨(R Z1151 u24 24),(R Z5031 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2051 u38 38),(R Z5771 u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R Z3013 u124 124),Z6599,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4462 u124 124),Z7322,(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5154,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2319,(R Z5868 u124 124),Z2319,Z2319⟩,⟨(R u127 Z3255 127),(R Z6748 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4750 u76 76),(R (R Z7638 u44 44) u94 94),(R u15 Z621 15)⟩,⟨Z1504,(R (R Z5535 u96 96) u106 106),Z1504,Z1504⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6099,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3493,(R Z6844 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z765 15),(R Z4896 u124 124),(R Z7762 u44 44),(R u15 Z765 15)⟩,⟨(R u52 Z1828 52),(R (R Z5661 u96 96) u124 124),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u102 Z2787 102),(R Z6280 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3696,(R Z7029 u44 44),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,(R (R Z7042 u82 82) u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R Z4901 u124 124),(R (R Z7787 u44 44) u110 110),(R u79 Z788 79)⟩,⟨Z1846,Z5683,Z1846,Z1846⟩,⟨(R u86 Z2794 86),Z6311,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3881,(R (R Z7216 u82 82) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z5779,Z2083,Z2083⟩,⟨Z3018,(R Z6610 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z385 88),Z4494,(R Z7332 u94 94),(R u88 Z385 88)⟩,⟨Z1343,Z5167,Z1343,Z1343⟩,⟨(R Z2342 u110 110),Z5883,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3261 127),(R Z6754 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4760,(R Z7645 u104 104),(R u79 Z647 79)⟩,⟨Z1513,Z5543,Z1513,Z1513⟩,⟨(R u49 Z2547 49),Z6112,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R Z6852 u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,Z7110,(R u65 Z28 65)⟩,⟨Z935,(R Z4954 u76 76),(R (R Z7845 u44 44) u110 110),Z935⟩,⟨(R u102 Z1899 102),(R Z5709 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),Z6464,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4050 u76 76),(R (R Z7238 u82 82) u94 94),(R u65 Z232 65)⟩,⟨Z1260,(R (R Z5056 u76 76) u124 124),Z1260,Z1260⟩,⟨Z2142,Z5823,Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R Z6655 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4550 u96 96),(R (R Z7378 u44 44) u104 104),(R u65 Z450 65)⟩,⟨Z1393,(R Z5185 u124 124),Z1393,Z1393⟩,⟨(R Z2370 u38 38),Z5978,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6775 u110 110),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z693,Z4825,(R Z7672 u104 104),Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6152 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z6876 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R Z7152 u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z984 20),(R Z4983 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z5734 u96 96) u106 106),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u49 Z2929 49),(R (R Z6516 u44 44) u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z287 86),Z4174,(R (R Z7258 u82 82) u104 104),(R u86 Z287 86)⟩,⟨Z1289,(R Z5113 u124 124),Z1289,Z1289⟩,⟨(R Z2210 u44 44),(R Z5839 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3198,(R Z6695 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z485,Z4682,(R Z7448 u44 44),Z485⟩,⟨Z1410,(R (R Z5457 u96 96) u106 106),Z1410,Z1410⟩,⟨Z2478,Z6007,Z2478,Z2478⟩,⟨Z3378,(R Z6813 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4857 u96 96) u124 124),(R Z7696 u94 94),(R u15 Z732 15)⟩,⟨Z1754,Z5597,Z1754,Z1754⟩,⟨Z2700,(R Z6196 u82 82),Z2700,Z2700⟩,⟨Z3633,(R (R Z6912 u44 44) u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R Z7178 u82 82),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,(R (R Z5752 u96 96) u124 124),Z2029,Z2029⟩,⟨Z2977,Z6571,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),(R Z4378 u96 96),(R Z7282 u82 82),(R u79 Z331 79)⟩,⟨Z1305,(R Z5142 u96 96),Z1305,Z1305⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5856,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3239 63),Z6733,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4737 u76 76),(R Z7593 u110 110),(R u79 Z551 79)⟩,⟨Z1470,Z5517,Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6063,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R Z6831 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z752 79),(R Z4883 u106 106),(R Z7736 u44 44),(R u79 Z752 79)⟩,⟨Z1809,(R (R Z5636 u106 106) u124 124),Z1809,Z1809⟩,⟨Z2750,(R (R Z6220 u82 82) u110 110),Z2750,Z2750⟩,⟨Z3670,(R (R Z6985 u94 94) u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R (R Z7048 u44 44) u82 82),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4907 u76 76),(R Z7810 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5690 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6331 u44 44),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3903,(R Z7225 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨Z1168,(R (R Z5041 u76 76) u106 106),Z1168,Z1168⟩,⟨Z2107,Z5783,Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R Z6616 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4510,(R Z7336 u104 104),(R Z401 u104 104)⟩,⟨Z1366,Z5171,Z1366,Z1366⟩,⟨Z2347,Z5915,Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z6758 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4765,Z7650,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5548,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6131,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,(R Z6859 u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7114 u110 110),(R u65 Z34 65)⟩,⟨Z963,(R Z4966 u76 76),Z963,Z963⟩,⟨(R u102 Z1906 102),(R Z5714 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),Z6487,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4106 u76 76),(R (R Z7242 u82 82) u94 94),(R u65 Z239 65)⟩,⟨Z1267,Z5094,Z1267,Z1267⟩,⟨Z2146,Z5827,Z2146,Z2146⟩,⟨(R u127 Z3153 127),Z6667,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,Z4634,(R Z7394 u110 110),Z460⟩,⟨Z1398,(R Z5190 u124 124),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5987 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6782 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z702,(R Z4838 u96 96),(R (R Z7678 u44 44) u110 110),Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5578,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 (R u20 Z2654 20) 52),Z6164,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3595,Z6883,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R Z7158 u44 44),(R u65 Z68 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z4989 u76 76) u124 124),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1984,(R Z5738 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2946 113),(R Z6531 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4314,(R (R Z7265 u82 82) u104 104),(R u102 Z291 102)⟩,⟨Z1293,(R Z5125 u124 124),Z1293,Z1293⟩,⟨Z2217,(R Z5844 u106 106),Z2217,Z2217⟩,⟨Z3203,Z6713,Z3203,Z3203⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4698,(R (R Z7479 u44 44) u110 110),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),Z5469,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6015 u110 110),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3394,(R Z6818 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z737 15),Z4863,(R (R Z7707 u44 44) u94 94),(R u15 Z737 15)⟩,⟨Z1770,(R Z5603 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2707 49),(R Z6204 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,Z6919,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R (R Z7184 u82 82) u110 110),(R u65 Z130 65)⟩,⟨(R u86 Z1112 86),(R Z5016 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2038,Z5764,Z2038,Z2038⟩,⟨Z2986,Z6579,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),(R Z4416 u124 124),(R (R Z7289 u82 82) u110 110),(R u79 Z343 79)⟩,⟨Z1309,(R (R Z5146 u96 96) u124 124),Z1309,Z1309⟩,⟨Z2295,(R Z5860 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z6738,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z586,(R Z4743 u76 76),(R Z7619 u110 110),Z586⟩,⟨(R Z1494 u94 94),(R Z5521 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),Z6079,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,(R (R Z6835 u94 94) u110 110),Z3460,Z3460⟩⟩,⟨⟨Z758,(R (R Z4887 u106 106) u124 124),(R (R Z7750 u104 104) u110 110),Z758⟩,⟨Z1815,Z5647,Z1815,Z1815⟩,⟨(R Z2774 u38 38),(R Z6230 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3686,(R Z6991 u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7058,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4911 u76 76),(R (R (R Z7823 u44 44) u104 104) u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5694,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z2815 63),Z6420,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z199 1),Z4002,(R Z7229 u82 82),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5048 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2122,Z5787,Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z6632 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4530 u96 96),(R Z7343 u94 94),(R u1 Z426 1)⟩,⟨Z1375,(R Z5175 u106 106),Z1375,Z1375⟩,⟨Z2354,Z5951,Z2354,Z2354⟩,⟨(R u63 Z3270 63),(R Z6763 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,Z4813,Z7658,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5562,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6139,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3543,(R (R Z6864 u44 44) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R Z7121 u94 94) u104 104),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R Z4972 u76 76) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1957 102),(R Z5726 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u52 Z2876 52),(R Z6503 u94 94),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R Z269 u38 38),Z4134,(R (R Z7247 u82 82) u94 94),(R Z269 u38 38)⟩,⟨Z1277,(R Z5104 u96 96),Z1277,Z1277⟩,⟨Z2156,Z5831,Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R (R Z6675 u44 44) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,Z4646,Z7426,Z472⟩,⟨(R u20 Z1402 20),Z5430,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5995,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z6791,Z3324,Z3324⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4848,(R Z7684 u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1712,(R Z5582 u124 124),Z1712,Z1712⟩,⟨(R u52 (R u20 Z2660 20) 52),(R Z6174 u82 82),(R u52 (R u20 Z2660 20) 52),(R u52 (R u20 Z2660 20) 52)⟩,⟨Z3614,Z6891,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R Z7165 u44 44),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R (R Z5000 u76 76) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2015,(R Z5744 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z6544 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4338,(R (R Z7272 u82 82) u104 104),(R u15 Z302 15)⟩,⟨Z1297,(R Z5131 u106 106),Z1297,Z1297⟩,⟨Z2230,(R (R Z5848 u106 106) u124 124),Z2230,Z2230⟩,⟨(R (R Z3226 u94 94) u110 110),Z6719,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4703 u124 124),(R Z7573 u44 44),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5490 u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2511 49),Z6027,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,(R Z6822 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),Z4867,(R (R (R Z7714 u94 94) u104 104) u110 110),(R u79 Z744 79)⟩,⟨Z1789,Z5609,Z1789,Z1789⟩,⟨(R u113 Z2727 113),(R Z6210 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,Z6924,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3866,(R (R Z7191 u82 82) u94 94),(R u20 Z153 20)⟩,⟨Z1141,(R Z5020 u76 76),Z1141,Z1141⟩,⟨Z2048,(R Z5768 u106 106),Z2048,Z2048⟩,⟨Z2998,(R Z6587 u110 110),Z2998,Z2998⟩⟩,⟨⟨Z353,Z4450,(R Z7303 u110 110),Z353⟩,⟨Z1324,Z5151,Z1324,Z1324⟩,⟨Z2303,Z5865,Z2303,Z2303⟩,⟨(R u127 Z3252 127),(R Z6744 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4747 u76 76),(R Z7635 u94 94),(R Z590 u44 44)⟩,⟨Z1499,Z5531,Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R Z6087 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R Z6841 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z762 15),(R Z4892 u124 124),Z7758,(R u15 Z762 15)⟩,⟨(R u52 Z1821 52),(R (R Z5656 u96 96) u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6248,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3691,(R (R Z7017 u44 44) u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7100 u104 104),(R u65 Z22 65)⟩,⟨Z917,(R Z4918 u76 76),(R (R Z7833 u44 44) u110 110),Z917⟩,⟨(R Z1893 u38 38),Z5704,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6432 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4034,(R (R Z7233 u44 44) u82 82),(R u1 Z213 1)⟩,⟨Z1248,(R (R Z5052 u76 76) u124 124),Z1248,Z1248⟩,⟨(R Z2133 u106 106),(R Z5819 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u52 Z3086 52),(R (R Z6640 u104 104) u110 110),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4542 u96 96),(R (R Z7349 u94 94) u110 110),(R u65 Z441 65)⟩,⟨Z1388,Z5179,Z1388,Z1388⟩,⟨Z2361,Z5960,Z2361,Z2361⟩,⟨(R u63 Z3274 63),Z6769,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R Z4819 u106 106),(R Z7667 u104 104),Z689⟩,⟨(R Z1628 u24 24),(R Z5568 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6147,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3560,(R Z6870 u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z7131,(R u1 Z42 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4978 u76 76),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z5730 u96 96) u124 124),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6511 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4151,(R (R Z7252 u44 44) u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1285,Z5109,Z1285,Z1285⟩,⟨Z2189,(R Z5835 u124 124),Z2189,Z2189⟩,⟨Z3194,(R Z6684 u44 44),Z3194,Z3194⟩⟩,⟨⟨Z480,(R Z4663 u106 106),Z7432,Z480⟩,⟨Z1406,Z5451,Z1406,Z1406⟩,⟨Z2468,Z6000,Z2468,Z2468⟩,⟨Z3372,Z6808,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z727 15),(R Z4853 u96 96),(R (R Z7690 u94 94) u104 104),(R u15 Z727 15)⟩,⟨Z1736,(R Z5586 u124 124),Z1736,Z1736⟩,⟨(R u52 (R u20 Z2665 20) 52),(R Z6186 u82 82),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3618,(R (R Z6906 u82 82) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R Z7173 u82 82),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),(R (R Z5748 u96 96) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z6555 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z314 15),Z4358,(R (R Z7277 u82 82) u104 104),(R u15 Z314 15)⟩,⟨Z1301,Z5137,Z1301,Z1301⟩,⟨Z2240,(R (R Z5852 u106 106) u124 124),Z2240,Z2240⟩,⟨(R u63 Z3233 63),(R Z6727 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4718,(R (R Z7583 u44 44) u94 94),(R u15 Z518 15)⟩,⟨Z1452,(R Z5501 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R Z6035 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,Z6827,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z748 79),Z4879,(R (R (R Z7723 u44 44) u94 94) u110 110),(R u79 Z748 79)⟩,⟨Z1799,Z5628,Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,(R Z6971 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3875,(R (R Z7197 u44 44) u82 82),(R u20 Z161 20)⟩,⟨(R Z1153 u24 24),(R Z5032 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2052 u38 38),(R (R Z5772 u106 106) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6603 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R Z376 u24 24),Z4466,Z7324,(R Z376 u24 24)⟩,⟨(R Z1338 u82 82),(R Z5155 u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2321,(R Z5869 u124 124),Z2321,Z2321⟩,⟨(R u127 Z3256 127),(R Z6749 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4754,(R (R Z7639 u94 94) u110 110),(R u15 Z622 15)⟩,⟨Z1506,(R Z5538 u96 96),Z1506,Z1506⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6102 u82 82),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3495,Z6847,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z766 15),Z4897,(R Z7765 u110 110),(R u15 Z766 15)⟩,⟨(R u52 Z1830 52),(R Z5662 u96 96),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u86 Z2788 86),Z6287,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3697,(R Z7030 u44 44),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,(R Z7043 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4902,(R (R Z7798 u44 44) u104 104),(R u79 Z793 79)⟩,⟨Z1848,Z5684,Z1848,Z1848⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6312,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R Z189 u76 76),Z3883,(R (R Z7220 u82 82) u104 104),(R Z189 u76 76)⟩,⟨(R u88 Z1161 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2084,Z5780,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z6611 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4498,Z7333,(R u88 Z391 88)⟩,⟨Z1356,Z5168,Z1356,Z1356⟩,⟨(R Z2343 u110 110),Z5895,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3263 127),(R Z6755 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4761 u106 106),Z7646,(R u79 Z648 79)⟩,⟨Z1516,(R Z5544 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2548 49),Z6120,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,Z6854,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3747,(R Z7111 u104 104),(R u65 Z29 65)⟩,⟨Z960,(R Z4956 u76 76),Z960,Z960⟩,⟨(R u102 Z1900 102),(R (R Z5710 u96 96) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R Z6467 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4062 u76 76),(R (R Z7239 u82 82) u94 94),(R u65 Z233 65)⟩,⟨Z1262,Z5088,Z1262,Z1262⟩,⟨Z2143,Z5824,Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z6656 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4570,(R Z7381 u104 104),(R u65 Z452 65)⟩,⟨Z1394,Z5186,Z1394,Z1394⟩,⟨(R Z2372 u38 38),Z5979,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3317,Z6777,Z3317,Z3317⟩⟩,⟨⟨Z694,(R Z4827 u96 96),(R Z7673 u44 44),Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5574,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6155 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z6877 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R (R Z7153 u44 44) u104 104),(R u65 Z63 65)⟩,⟨(R u52 (R u20 Z985 20) 52),(R (R Z4984 u76 76) u106 106),(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨Z1977,(R (R Z5735 u96 96) u106 106),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z6519 u94 94) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4178,(R (R Z7260 u44 44) u82 82),(R u102 Z288 102)⟩,⟨Z1290,Z5114,Z1290,Z1290⟩,⟨(R Z2211 u44 44),(R Z5840 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3199,(R Z6699 u110 110),Z3199,Z3199⟩⟩,⟨⟨Z491,Z4690,(R Z7461 u104 104),Z491⟩,⟨(R u20 Z1411 20),(R (R Z5462 u96 96) u124 124),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2479 u44 44),Z6008,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3380,(R Z6814 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z733 15),(R Z4858 u96 96),(R (R Z7698 u94 94) u104 104),(R u15 Z733 15)⟩,⟨(R u102 Z1757 102),(R Z5598 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2701 49),(R Z6198 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3635,(R (R Z6913 u82 82) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R Z7180 u82 82),(R u65 Z127 65)⟩,⟨Z1075,(R (R Z5011 u76 76) u96 96),Z1075,Z1075⟩,⟨Z2035,(R Z5761 u106 106),Z2035,Z2035⟩,⟨Z2978,Z6572,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),Z4409,(R (R (R Z7283 u44 44) u82 82) u110 110),(R u79 Z335 79)⟩,⟨Z1306,(R Z5143 u96 96),Z1306,Z1306⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5857,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3241 63),Z6735,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4738 u76 76),(R (R Z7613 u44 44) u104 104),(R u79 Z555 79)⟩,⟨Z1471,Z5518,Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z6067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R (R Z6832 u94 94) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z754 79),(R Z4884 u106 106),Z7740,(R u79 Z754 79)⟩,⟨Z1812,Z5640,Z1812,Z1812⟩,⟨Z2753,(R Z6226 u82 82),Z2753,Z2753⟩,⟨Z3680,(R Z6986 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R (R Z7049 u82 82) u110 110),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4908 u76 76),(R (R Z7818 u44 44) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1866 u104 104),(R (R Z5691 u106 106) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6336 u110 110),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3931 u96 96),(R Z7226 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨Z1181,(R Z5042 u76 76),Z1181,Z1181⟩,⟨Z2108,(R Z5784 u124 124),Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6623,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,(R Z4514 u96 96),(R Z7338 u44 44),Z406⟩,⟨Z1369,(R Z5172 u106 106),Z1369,Z1369⟩,⟨Z2349,Z5922,Z2349,Z2349⟩,⟨(R u63 Z3267 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4766 u124 124),Z7651,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5549 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z6132,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,Z6861,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z7116,Z35⟩,⟨(R Z964 u84 84),(R (R Z4968 u76 76) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,(R (R Z5715 u96 96) u124 124),Z1911,Z1911⟩,⟨Z2855,(R Z6495 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z244,(R Z4110 u76 76),(R (R (R Z7243 u44 44) u82 82) u94 94),Z244⟩,⟨Z1268,(R Z5095 u106 106),Z1268,Z1268⟩,⟨Z2153,Z5828,Z2153,Z2153⟩,⟨(R u127 Z3154 127),Z6670,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z463,Z4636,(R Z7416 u104 104),Z463⟩,⟨(R u20 Z1399 20),Z5191,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5990,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,Z6785,Z3321,Z3321⟩⟩,⟨⟨Z708,(R Z4842 u106 106),(R Z7680 u44 44),Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 Z2655 52),Z6167,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3602,(R Z6884 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R Z7159 u110 110),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4991 u76 76) u96 96),Z1023,Z1023⟩,⟨Z2001,(R Z5740 u96 96),Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6535,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4318,(R (R Z7267 u44 44) u82 82),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1294,Z5126,Z1294,Z1294⟩,⟨Z2218,(R (R Z5845 u106 106) u124 124),Z2218,Z2218⟩,⟨Z3208,(R Z6714 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4699,(R Z7567 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5470,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6016 u110 110),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3395,Z6819,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z4864,(R (R Z7708 u94 94) u110 110),(R u15 Z741 15)⟩,⟨Z1786,(R Z5605 u96 96),Z1786,Z1786⟩,⟨(R u49 Z2712 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3642,Z6920,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R Z7186 u82 82),Z139⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5017 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2039,Z5765,Z2039,Z2039⟩,⟨Z2987,Z6580,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z344 79),Z4418,Z7295,(R u79 Z344 79)⟩,⟨Z1314,(R Z5147 u96 96),Z1314,Z1314⟩,⟨Z2300,Z5861,Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z6740,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4744 u76 76) u106 106),(R Z7629 u110 110),(R Z587 u44 44)⟩,⟨(R Z1495 u94 94),Z5522,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6082 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3462,(R Z6837 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z759 15),(R Z4888 u106 106),(R Z7753 u104 104),(R u15 Z759 15)⟩,⟨Z1817,(R Z5650 u124 124),Z1817,Z1817⟩,⟨(R Z2775 u22 22),(R Z6231 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3688,Z6995,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7070,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4913 u76 76),(R (R Z7826 u44 44) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R u63 Z2821 63),Z6428,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4006 u96 96),(R Z7230 u82 82),(R u1 Z200 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5049 u76 76) u124 124),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2125,(R Z5788 u124 124),Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4532 u96 96),(R Z7345 u94 94),(R u65 Z434 65)⟩,⟨Z1376,(R (R Z5176 u106 106) u124 124),Z1376,Z1376⟩,⟨Z2355,Z5954,Z2355,Z2355⟩,⟨(R u63 Z3271 63),Z6764,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,(R Z4815 u96 96),(R Z7660 u104 104),Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5563,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6140,Z2594,Z2594⟩,⟨Z3553,(R (R Z6865 u104 104) u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7123 u44 44) u94 94),(R u1 Z39 1)⟩,⟨Z969,(R Z4975 u76 76),Z969,Z969⟩,⟨(R u102 Z1960 102),(R Z5727 u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2883 u24 24),(R Z6504 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4138,(R Z7248 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,Z5105,Z1280,Z1280⟩,⟨(R Z2157 u44 44),Z5832,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z6676 u44 44) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z474,(R Z4654 u106 106),(R Z7427 u104 104),Z474⟩,⟨(R u20 Z1403 20),Z5431,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5996,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z6792,Z3326,Z3326⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4849 u96 96),Z7687,(R (R Z721 u94 94) u110 110)⟩,⟨(R Z1733 u38 38),Z5583,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2661 52),(R Z6176 u82 82),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3615,(R Z6894 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R Z7166 u44 44),(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),(R Z5001 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R (R Z5745 u96 96) u124 124),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z6547,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4342 u106 106),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u15 Z305 15)⟩,⟨Z1298,Z5134,Z1298,Z1298⟩,⟨Z2236,(R Z5849 u106 106),Z2236,Z2236⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6720 u94 94),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z512,Z4706,Z7577,Z512⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5491 u106 106),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2514 49),Z6031,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,Z6823,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),(R Z4876 u106 106),(R (R Z7717 u94 94) u104 104),(R u79 Z745 79)⟩,⟨Z1796,Z5612,Z1796,Z1796⟩,⟨(R u113 Z2731 113),(R Z6211 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,(R Z6928 u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3868,(R Z7194 u82 82),(R u20 Z158 20)⟩,⟨Z1142,(R (R Z5029 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2049,(R Z5769 u106 106),Z2049,Z2049⟩,⟨Z3009,(R Z6588 u110 110),Z3009,Z3009⟩⟩,⟨⟨Z357,Z4454,Z7320,Z357⟩,⟨Z1330,Z5152,Z1330,Z1330⟩,⟨Z2317,(R Z5866 u124 124),Z2317,Z2317⟩,⟨(R u127 Z3253 127),Z6746,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4748 u76 76),(R (R Z7636 u94 94) u104 104),(R Z591 u44 44)⟩,⟨Z1501,(R Z5532 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2540 113),(R Z6088 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z6842,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z763 15),Z4893,(R (R Z7759 u44 44) u110 110),(R u15 Z763 15)⟩,⟨Z1822,(R Z5659 u96 96),Z1822,Z1822⟩,⟨(R (R Z2779 u22 22) u38 38),Z6264,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3692,(R (R Z7018 u104 104) u110 110),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,Z7106,(R u65 Z24 65)⟩,⟨(R u20 Z922 20),(R (R Z4919 u76 76) u124 124),(R Z7836 u44 44),(R u20 Z922 20)⟩,⟨(R Z1894 u38 38),(R Z5705 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6436 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4038,(R (R Z7234 u82 82) u110 110),(R u65 Z221 65)⟩,⟨Z1256,(R Z5053 u76 76),Z1256,Z1256⟩,⟨(R Z2134 u106 106),(R Z5820 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3094 u44 44),(R Z6647 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4545 u96 96) u124 124),(R Z7351 u94 94),(R u65 Z446 65)⟩,⟨Z1389,Z5182,Z1389,Z1389⟩,⟨Z2364,(R Z5963 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R Z6772 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,Z4822,(R (R Z7668 u44 44) u104 104),Z690⟩,⟨Z1629,(R Z5569 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6148,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,Z6872,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7132 u44 44),(R u1 Z43 1)⟩,⟨(R u20 Z978 20),(R Z4979 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5731 u96 96),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2912,(R Z6512 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z277 102),Z4158,(R (R Z7253 u82 82) u110 110),(R u102 Z277 102)⟩,⟨Z1286,Z5110,Z1286,Z1286⟩,⟨Z2203,Z5836,Z2203,Z2203⟩,⟨Z3195,(R Z6686 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z481,(R (R Z4666 u106 106) u124 124),(R Z7434 u94 94),Z481⟩,⟨Z1407,(R Z5452 u124 124),Z1407,Z1407⟩,⟨Z2469,(R Z6002 u104 104),Z2469,Z2469⟩,⟨Z3373,Z6810,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z728 15),(R Z4854 u96 96),(R Z7691 u94 94),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),(R Z5587 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 (R u20 Z2666 20) 52),(R (R Z6190 u82 82) u94 94),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3619,(R Z6907 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R Z7175 u82 82),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),(R (R Z5007 u76 76) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2025 u104 104),(R Z5749 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,(R Z6556 u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z317 15),(R Z4362 u124 124),(R (R Z7278 u44 44) u82 82),(R u15 Z317 15)⟩,⟨Z1302,(R Z5138 u96 96),Z1302,Z1302⟩,⟨Z2241,Z5853,Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z6729,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4726,(R (R Z7584 u94 94) u110 110),(R u15 Z519 15)⟩,⟨Z1456,Z5509,Z1456,Z1456⟩,⟨(R u113 Z2525 113),(R Z6036 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,Z6828,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z749 79),Z4880,(R (R Z7726 u44 44) u94 94),(R u79 Z749 79)⟩,⟨Z1800,Z5629,Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,(R Z6975 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z163,Z3878,(R (R Z7198 u82 82) u110 110),Z163⟩,⟨(R Z1154 u24 24),(R Z5033 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2053 u38 38),(R Z5773 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6604 u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4470 u96 96),(R Z7325 u104 104),(R Z377 u24 24)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5156,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2338,Z5870,Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R Z6751 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4756,(R Z7641 u94 94),(R u15 Z634 15)⟩,⟨Z1507,(R Z5539 u96 96),Z1507,Z1507⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6103 u82 82),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3496,(R Z6849 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z767 15),Z4898,(R Z7776 u104 104),(R u15 Z767 15)⟩,⟨Z1831,Z5668,Z1831,Z1831⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6301,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3699,(R Z7037 u82 82),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R (R Z7046 u82 82) u104 104),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4903 u124 124),(R (R Z7799 u104 104) u110 110),(R (R Z810 u76 76) u96 96)⟩,⟨Z1853,(R Z5688 u106 106),Z1853,Z1853⟩,⟨(R u102 Z2796 102),(R Z6323 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z190 u84 84),Z3885,(R (R Z7222 u44 44) u82 82),(R Z190 u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2104,(R Z5781 u124 124),Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6612 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4502,Z7334,(R u88 Z393 88)⟩,⟨Z1363,Z5169,Z1363,Z1363⟩,⟨(R Z2344 u110 110),Z5903,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3264,(R Z6756 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4763,(R Z7647 u44 44),(R u79 Z656 79)⟩,⟨Z1519,Z5546,Z1519,Z1519⟩,⟨(R u49 Z2549 49),(R Z6127 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3522,Z6855,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,Z7112,(R u65 Z30 65)⟩,⟨Z961,(R (R Z4959 u76 76) u106 106),Z961,Z961⟩,⟨(R u102 Z1901 102),(R Z5712 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z6474 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4074 u76 76),(R (R Z7240 u82 82) u94 94),(R u65 Z237 65)⟩,⟨Z1264,Z5090,Z1264,Z1264⟩,⟨Z2144,Z5825,Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z6659 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,Z4574,(R (R Z7388 u44 44) u110 110),Z455⟩,⟨Z1395,Z5187,Z1395,Z1395⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3318,Z6778,Z3318,Z3318⟩⟩,⟨⟨Z695,(R Z4831 u106 106),(R Z7674 u110 110),Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5575 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u116 116),(R Z6156 u110 110),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3589,(R Z6879 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R (R Z7154 u104 104) u110 110),(R u65 Z65 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4986 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1978,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R (R Z6520 u94 94) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4182 u124 124),(R (R Z7261 u82 82) u110 110),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1291,Z5115,Z1291,Z1291⟩,⟨(R Z2212 u44 44),(R Z5842 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3200,(R Z6700 u110 110),Z3200,Z3200⟩⟩,⟨⟨Z502,Z4694,(R (R Z7469 u44 44) u104 104),Z502⟩,⟨(R u20 Z1412 20),Z5465,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2499,(R Z6011 u44 44),Z2499,Z2499⟩,⟨Z3392,Z6816,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),Z4860,(R (R Z7701 u94 94) u110 110),(R u15 Z734 15)⟩,⟨(R Z1762 u106 106),(R Z5600 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2705 49),(R Z6199 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3637,(R Z6915 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R (R Z7181 u82 82) u104 104),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5013 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2036,Z5762,Z2036,Z2036⟩,⟨Z2981,(R Z6575 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),Z4411,(R (R Z7285 u44 44) u82 82),(R u79 Z340 79)⟩,⟨Z1307,(R Z5144 u96 96),Z1307,Z1307⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5858 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3242 63),Z6736,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4740 u76 76) u96 96),(R (R Z7614 u104 104) u110 110),(R u79 Z556 79)⟩,⟨Z1491,(R Z5519 u124 124),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6071,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R Z6833 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z755 79),(R Z4885 u106 106),(R Z7743 u44 44),(R u79 Z755 79)⟩,⟨Z1813,Z5643,Z1813,Z1813⟩,⟨Z2755,(R Z6227 u82 82),Z2755,Z2755⟩,⟨Z3682,(R (R Z6987 u44 44) u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7052 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4909 u76 76),(R (R Z7819 u104 104) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5692 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2806,Z6343,Z2806,Z2806⟩⟩,⟨⟨Z194,Z3978,(R (R Z7227 u82 82) u94 94),Z194⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5045 u76 76) u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2109,Z5785,Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z6627,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4522 u96 96),(R Z7339 u110 110),(R u1 Z414 1)⟩,⟨Z1370,(R Z5173 u106 106),Z1370,Z1370⟩,⟨Z2351,Z5931,Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R (R Z6760 u82 82) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4767,(R Z7653 u104 104),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5550,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z6135,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3540,Z6862,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7117,(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R Z4969 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,(R Z5716 u96 96),Z1923,Z1923⟩,⟨Z2859,(R Z6496 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z247,(R Z4118 u76 76),(R (R (R Z7244 u82 82) u94 94) u110 110),Z247⟩,⟨Z1273,Z5102,Z1273,Z1273⟩,⟨Z2154,Z5829,Z2154,Z2154⟩,⟨(R u127 Z3162 127),Z6671,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z470,Z4638,(R Z7423 u94 94),Z470⟩,⟨Z1400,(R Z5192 u124 124),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5991,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R Z6786 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z718 u94 94),Z4845,(R Z7681 u44 44),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5580,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u52 (R u20 Z2656 20) 52),Z6168,(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3603,Z6885,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3817,Z7162,(R Z87 u82 82)⟩,⟨Z1037,(R (R Z4995 u76 76) u106 106),Z1037,Z1037⟩,⟨Z2002,(R (R Z5741 u96 96) u124 124),Z2002,Z2002⟩,⟨(R u113 Z2952 113),Z6539,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4322,(R (R Z7268 u82 82) u110 110),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1295,(R Z5127 u96 96),Z1295,Z1295⟩,⟨Z2219,(R Z5846 u106 106),Z2219,Z2219⟩,⟨Z3214,Z6715,Z3214,Z3214⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4701 u124 124),Z7568,(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5481 u106 106),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R Z2505 u104 104),Z6022,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3397,Z6820,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4865,(R (R Z7712 u94 94) u104 104),(R u79 Z742 79)⟩,⟨Z1787,(R (R Z5606 u96 96) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2713 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3644,(R Z6921 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R Z7187 u82 82),Z141⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5018 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2040,(R Z5766 u124 124),Z2040,Z2040⟩,⟨Z2989,(R Z6583 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),Z4422,(R Z7296 u94 94),(R u79 Z346 79)⟩,⟨Z1317,Z5149,Z1317,Z1317⟩,⟨Z2301,Z5863,Z2301,Z2301⟩,⟨(R u127 Z3250 127),(R Z6741 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4745 u76 76),(R Z7633 u94 94),(R Z588 u44 44)⟩,⟨(R Z1496 u94 94),Z5529,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6083 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3463,(R Z6838 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z760 15),Z4890,(R Z7754 u44 44),(R u15 Z760 15)⟩,⟨Z1818,(R Z5653 u96 96),Z1818,Z1818⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6232 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3689,(R Z6996 u44 44),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z7095,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4916 u76 76),(R (R Z7828 u104 104) u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5700 u124 124),Z1885,Z1885⟩,⟨(R u63 Z2824 63),(R Z6430 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4018,(R (R Z7231 u82 82) u104 104),(R u1 Z201 1)⟩,⟨Z1235,(R Z5050 u76 76),Z1235,Z1235⟩,⟨(R Z2130 u106 106),(R Z5817 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u52 Z3073 52),(R (R Z6636 u44 44) u104 104),(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4534 u96 96),(R (R Z7346 u94 94) u104 104),(R u65 Z437 65)⟩,⟨Z1381,(R Z5177 u106 106),Z1381,Z1381⟩,⟨Z2358,Z5955,Z2358,Z2358⟩,⟨(R u63 Z3272 63),Z6767,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z683,Z4816,(R Z7662 u44 44),Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5564 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6143 u104 104),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3557,(R Z6867 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7124 u94 94) u110 110),(R u1 Z40 1)⟩,⟨(R u20 Z972 20),(R Z4976 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u102 Z1969 102),(R Z5728 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u88 Z2889 88),(R (R Z6507 u94 94) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4142,(R (R Z7250 u82 82) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1282,Z5107,Z1282,Z1282⟩,⟨(R Z2158 u44 44),(R Z5833 u124 124),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3175,(R Z6682 u44 44),Z3175,Z3175⟩⟩,⟨⟨Z475,(R Z4658 u106 106),(R Z7429 u44 44),Z475⟩,⟨Z1404,(R Z5443 u96 96),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5998,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z6806,Z3327,Z3327⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4851 u96 96),(R Z7688 u94 94),(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1734 u38 38),(R Z5584 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 (R u20 Z2662 20) 52),(R Z6182 u82 82),(R u52 (R u20 Z2662 20) 52),(R u52 (R u20 Z2662 20) 52)⟩,⟨Z3616,(R Z6901 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R Z7168 u110 110),(R u1 Z103 1)⟩,⟨(R Z1048 u22 22),(R (R Z5002 u76 76) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,(R Z5746 u96 96),Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z6551 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4350,(R (R (R Z7274 u82 82) u104 104) u110 110),(R u15 Z308 15)⟩,⟨Z1299,Z5135,Z1299,Z1299⟩,⟨Z2237,(R (R Z5850 u106 106) u124 124),Z2237,Z2237⟩,⟨(R (R Z3228 u94 94) u110 110),Z6721,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z513 15),Z4710,(R Z7578 u94 94),(R u15 Z513 15)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R Z5492 u106 106) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2518 49),Z6032,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z6824 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),Z4877,(R (R Z7718 u44 44) u94 94),(R u79 Z746 79)⟩,⟨Z1797,Z5613,Z1797,Z1797⟩,⟨(R u113 Z2732 113),(R Z6212 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,Z6931,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z159,Z3873,(R (R Z7195 u82 82) u104 104),Z159⟩,⟨Z1145,(R Z5030 u76 76),Z1145,Z1145⟩,⟨Z2050,(R Z5770 u106 106),Z2050,Z2050⟩,⟨(R (R Z3012 u106 106) u124 124),Z6595,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z366,Z4458,(R Z7321 u94 94),Z366⟩,⟨(R (R Z1335 u82 82) u94 94),Z5153,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2318,Z5867,Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z6747,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R (R Z4749 u76 76) u124 124),(R Z7637 u94 94),Z618⟩,⟨Z1503,(R Z5534 u96 96),Z1503,Z1503⟩,⟨Z2541,Z6095,Z2541,Z2541⟩,⟨Z3491,(R Z6843 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z764 15),Z4894,(R Z7761 u44 44),(R u15 Z764 15)⟩,⟨(R u52 Z1824 52),(R Z5660 u96 96),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u86 Z2783 86),(R Z6276 u44 44),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3694,(R (R Z7027 u44 44) u110 110),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R Z7107 u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z923 20),(R Z4920 u76 76),(R Z7839 u110 110),(R u20 Z923 20)⟩,⟨(R Z1896 u38 38),Z5706,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),Z6443,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4042 u124 124),(R Z7236 u82 82),(R u65 Z226 65)⟩,⟨Z1257,(R (R Z5054 u76 76) u124 124),Z1257,Z1257⟩,⟨Z2135,(R (R Z5821 u106 106) u124 124),Z2135,Z2135⟩,⟨Z3124,(R Z6651 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4546 u96 96) u124 124),(R Z7352 u94 94),(R u65 Z447 65)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨Z2367,(R Z5964 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3293 127),Z6773,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,Z4823,(R (R Z7669 u104 104) u110 110),Z691⟩,⟨(R Z1630 u24 24),(R (R Z5570 u106 106) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6150 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,Z6873,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R Z7133 u110 110),(R u1 Z44 1)⟩,⟨(R u52 (R u20 Z979 20) 52),(R (R Z4980 u76 76) u96 96),(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5732 u96 96) u106 106),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u49 Z2920 49),(R (R Z6514 u44 44) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4162 u106 106),(R Z7255 u82 82),(R u86 Z281 86)⟩,⟨Z1287,Z5111,Z1287,Z1287⟩,⟨Z2204,(R Z5837 u124 124),Z2204,Z2204⟩,⟨Z3196,(R Z6687 u44 44),Z3196,Z3196⟩⟩,⟨⟨Z482,(R Z4670 u106 106),(R (R Z7437 u94 94) u104 104),Z482⟩,⟨(R u20 Z1408 20),Z5453,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2476 u44 44),(R Z6003 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3375,(R Z6811 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),(R Z4855 u96 96),(R (R Z7692 u44 44) u94 94),(R u15 Z730 15)⟩,⟨(R u102 Z1750 102),Z5595,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 (R u20 Z2667 20) 52),(R Z6194 u82 82),(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3620,(R (R Z6910 u82 82) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3845,(R Z7176 u82 82),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R (R Z5008 u76 76) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),(R (R Z5750 u96 96) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2969,Z6563,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z320 15),Z4366,(R (R Z7279 u82 82) u110 110),(R u15 Z320 15)⟩,⟨Z1303,(R Z5140 u96 96),Z1303,Z1303⟩,⟨Z2273,Z5854,Z2273,Z2273⟩,⟨(R u63 Z3235 63),(R Z6731 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4730 u124 124),(R Z7587 u94 94),(R u15 Z531 15)⟩,⟨Z1464,(R Z5510 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6043,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,(R Z6829 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z750 79),(R Z4881 u124 124),(R (R Z7729 u94 94) u110 110),(R u79 Z750 79)⟩,⟨Z1801,(R Z5630 u124 124),Z1801,Z1801⟩,⟨(R u113 Z2743 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,(R Z6977 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z174,Z3879,(R Z7200 u82 82),Z174⟩,⟨(R u88 Z1156 88),(R (R Z5034 u76 76) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2054 u38 38),Z5775,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3016 u106 106),Z6607,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z378 u24 24),Z4482,(R Z7328 u110 110),(R Z378 u24 24)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5165 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2339,(R Z5872 u124 124),Z2339,Z2339⟩,⟨(R u127 Z3259 127),(R Z6752 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4757 u96 96),(R Z7642 u94 94),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5540 u96 96) u124 124),Z1510,Z1510⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6104 u82 82),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3510,Z6850,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z768 15),(R Z4899 u124 124),(R (R Z7777 u44 44) u104 104),(R u15 Z768 15)⟩,⟨(R u52 Z1834 52),Z5669,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u86 Z2792 86),Z6302,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3701,(R Z7040 u82 82),Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33453 ok33453)
