import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 972867686445547556) (lf 57349)) (node (lf 57727112241161) (lf 7084360458003596869660) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 16644636792) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127590605) (lf 108864469893190) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1663115) (lf 3219847) (lf 8707755008982864412714) (lf 1663115)) (node (lf 6863008549520194945170) (lf 12482723880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076869) (lf 122608834625544) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 81370839941128) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237074) (lf 117653516222499) (lf 1062950674377801784) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 112163608428588) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 891802892548751396) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 120953259130888) (lf 974959) (lf 974959))) (node (node (lf 778263) (lf 819754091852234776) (lf 778263) (lf 778263)) (node (lf 516151) (lf 900825490804703286) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 1004411580500721714) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 909808495569223700) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3342681) (lf 8707628905994274553894) (lf 1335431)) (node (lf 837765199679471754) (lf 864776895999770652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629963) (lf 138552156323916) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943823) (lf 990907379560972370) (lf 16040943823) (lf 16040943823))) (node (node (lf 112160656195722) (lf 10939105304) (lf 8707691962986127622194) (lf 112160656195722)) (node (lf 3825639461) (lf 112155823800360) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415315) (lf 12818743304) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 828753594659684360) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 918813493921415184) (lf 118754235842628) (lf 14429642899)) (node (lf 136902151184567) (lf 16912449580) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 105014367256612) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 6272640663966070390804) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 109964048203800) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 8855301948771138011194) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 1004411580903374904) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375405) (lf 81371645935636) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3342691) (lf 91266444984358) (lf 1105927)) (node (lf 11745452175) (lf 131951865233436) (lf 11745452175) (lf 11745452175)) (node (lf 7583948877) (lf 1135043453861691476) (lf 7583948877) (lf 7583948877)) (node (lf 140753663541484) (lf 1062968266563772504) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 102265520603180) (lf 945853786067976242) (lf 13892706439)) (node (lf 101167217918100) (lf 1135039055815114792) (lf 101167217918100) (lf 101167217918100)) (node (lf 48934106603545) (lf 891817739512496148) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754200232120) (lf 93466273333256) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 3959644179) (lf 136349106503696) (lf 8117540285406610391122) (lf 3959644179)) (node (lf 855786745484361882) (lf 9150404814656219037748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942181) (lf 945847187588923430) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 765693307493105684) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 13825064984) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 1117002671636545600) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 122608834625604) (lf 16040960235) (lf 16040960235)) (node (lf 3277117) (lf 7969759141945038684196) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 801734199140040746) (lf 79790579942186610048679940)) (node (lf 32439284441139) (lf 819754091852234792) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 111063492976714) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159701) (lf 12818743400) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 12080144436) (lf 101162854940728) (lf 10134659219)) (node (lf 100617327796375) (lf 1135007169977434156) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 1062972117538930708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067565) (lf 111055641018376) (lf 8658067565) (lf 8658067565))) (node (node (lf 2214830101) (lf 112155286634520) (lf 2214830101) (lf 2214830101)) (node (lf 4362510365) (lf 1135017069340753972) (lf 4362510365) (lf 4362510365)) (node (lf 1892515) (lf 891817740988891178) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 7969822183543728963604) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 864776894657396764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 927853686846767180) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 129757338239044) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 828752499174735908) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3277139) (lf 8707854084876131860516) (lf 548869)) (node (lf 57728185999369) (lf 8855247889082935050268) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 113263388508236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416012) (lf 990902975072010314) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13624369291) (lf 3359103) (lf 8707809052178392956970) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 105558753935400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 115461539381256) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 765702099425329160) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 14362632278) (lf 1062958370958917700) (lf 99516339626131)) (node (lf 35737953542185) (lf 136352864600108) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718556749) (lf 1004413778584485924) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105591) (lf 7785480200) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 1116991671687872536) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 9150449851752004452406) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 97863514710066) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 8117513229723985657876) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3490139) (lf 801732000922091558) (lf 1335443)) (node (lf 8633913991695749628042) (lf 9298023790048298139676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129757137707210) (lf 117661569302606) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855513644349823500462) (lf 115455701016658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239499) (lf 89620667007004) (lf 945853783786160178) (lf 3154239499)) (node (lf 64325255864357) (lf 1135019264605519912) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 1004392886789505044) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950943320) (lf 91266444738568) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 963870385950048390) (lf 98965710602256) (lf 1062970465587003460) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 900818893197967406) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138553297944732) (lf 860285396503117862) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 7748380189865518874644) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214797329) (lf 1116998268757737496) (lf 2214797329) (lf 2214797329)) (node (lf 11953868503918561476612) (lf 13423296570) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044900) (lf 972882535221231672) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 6789149506826970382372) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 909818391979180070) (lf 4764803079)) (node (lf 96218744414351) (lf 98959536521256) (lf 96218744414351) (lf 96218744414351)) (node (lf 184725470298188) (lf 138552827412566) (lf 184725470298188) (lf 184725470298188)) (node (lf 7852679251) (lf 120953259155548) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973577) (lf 1335340) (lf 990889781536456754) (lf 1140973577)) (node (lf 1499191) (lf 837768490630152236) (lf 1499191) (lf 1499191)) (node (lf 1549304248486494232) (lf 1004413777510744084) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 16980599027) (lf 97863514603528) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 837755296490422296) (lf 1062964968028962898) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 102266661453876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 990896932522786854) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 801722102096216084) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 138546787287064) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 9298077853035035983936) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 115461539381316) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 6789203550022498926628) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098951421958) (lf 3195253) (lf 7969822195638356869162) (lf 9740061028098951421958)) (node (lf 63225878437907) (lf 98961684070440) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089990970752647314) (lf 105014366601224) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305913909) (lf 129755190820972) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 12483584058) (lf 7969939296925250109496) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 102260219002924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 860278799299035172) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389501021) (lf 129749620391944) (lf 8389501021) (lf 8389501021))) (node (node (lf 121506572230805) (lf 136347495235608) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389140509) (lf 927840484922605620) (lf 8389140509) (lf 8389140509)) (node (lf 1597603) (lf 972870984376451114) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 828743703081713684) (lf 3293461) (lf 3293461))) (node (node (lf 127005338427527) (lf 1116978477548240924) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233317385855918146) (lf 1080976074177642572) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630988) (lf 909835989198389318) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 990882084149559332) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 1062939679798427684) (lf 548875)) (node (lf 58827026571307) (lf 900822190524940316) (lf 58827026571307) (lf 58827026571307)) (node (lf 7315497035) (lf 1080976068271833164) (lf 7315497035) (lf 7315497035)) (node (lf 7584211051) (lf 122609103339594) (lf 7584211051) (lf 7584211051))) (node (node (lf 13758603403) (lf 3506559) (lf 8707836073776157229098) (lf 13758603403)) (node (lf 31339638579221) (lf 1135012667535654952) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045589) (lf 120959097602056) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 909817289648668680) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516703378) (lf 9663873040) (lf 1062960569982206020) (lf 98966516703378)) (node (lf 66524279119913) (lf 1135019264605519916) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492372788973043788) (lf 990896932388569124) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2056439) (lf 6567779561946705330196) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 918834384642424856) (lf 1269911) (lf 1269911)) (node (lf 12953526433) (lf 113261912113206) (lf 12953526433) (lf 12953526433)) (node (lf 7986798631) (lf 1062954527366152242) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 8117540251321749930004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3293533) (lf 8117396146029278461990) (lf 2483101701)) (node (lf 7315234853) (lf 1135017067730141212) (lf 7315234853) (lf 7315234853)) (node (lf 131405532717255) (lf 138552290541646) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211049) (lf 1062972121699680338) (lf 7584211049) (lf 7584211049))) (node (node (lf 81605370723237347941498886) (lf 864780749122306076) (lf 1062947375842623538) (lf 81605370723237347941498886)) (node (lf 7852171285) (lf 136347495596072) (lf 7852171285) (lf 7852171285)) (node (lf 135804116066455) (lf 765693306889125908) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955257345633878072) (lf 828755793682972680) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945329673) (lf 13422952464) (lf 129750157590596) (lf 48929945329673)) (node (lf 1531963) (lf 837765193840148526) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 105014501081126) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 8707610881700160389140) (lf 17249050873) (lf 17249050873))) (node (node (lf 12953329821) (lf 136352864600088) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 12482936890) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028456) (lf 105015709335608) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309875) (lf 8117315080136474017828) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 8707836071577133973542) (lf 11208417415)) (node (lf 16174669969) (lf 13422133288) (lf 16174669969) (lf 16174669969)) (node (lf 184725470281744) (lf 9298276025712291807322) (lf 184725470281744) (lf 184725470281744)) (node (lf 7718199347) (lf 1062972122370768988) (lf 7718199347) (lf 7718199347))) (node (node (lf 1319057) (lf 11678277678) (lf 97864320352306) (lf 1319057)) (node (lf 93696104730989123407855638) (lf 98961684070444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 1004421474092253204) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315739) (lf 909828284765110280) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1116978477548142616) (lf 990910673062690904) (lf 12550627475)) (node (lf 8389140539) (lf 864790090139303988) (lf 8389140539) (lf 8389140539)) (node (lf 1892581) (lf 1062972118746890278) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 7969795161945964691476) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 16107044888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 1135012667535818816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 120952655151172) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 801730900605157412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033287691) (lf 3342709) (lf 909820588183814186) (lf 5033287691)) (node (lf 92487031319405306755432466) (lf 109963377033256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610195) (lf 105014769303560) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582258228) (lf 747678904554258440) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161436819) (lf 113263120769102) (lf 945857084602859576) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1135009369000722476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 1004396186398179364) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606910172) (lf 111058459639816) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14832378013) (lf 102258474057752) (lf 14832378013) (lf 14832378013)) (node (lf 8388976669) (lf 117659824472116) (lf 8388976669) (lf 8388976669)) (node (lf 7852597349) (lf 105014769811498) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 990873288056537108) (lf 3490073) (lf 3490073))) (node (node (lf 1035923583015338118) (lf 864776894657429532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 13826064462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824868412175078228012) (lf 1004418178912763974) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3244363) (lf 8707755005684329529380) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 7305676356389798494246) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 8855274910680699322396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241755205) (lf 117661435084876) (lf 6241755205) (lf 6241755205)) (node (lf 16175194347) (lf 111058459811914) (lf 16175194347) (lf 16175194347))) (node (node (lf 13758603397) (lf 810737552788455440) (lf 1062942977796407338) (lf 13758603397)) (node (lf 7852171315) (lf 1638440) (lf 7852171315) (lf 7852171315)) (node (lf 103366625961301253300994070) (lf 6980100104) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150697582724241866934) (lf 1062939679260966920) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 9664004112) (lf 115455700910148) (lf 3691192343)) (node (lf 66524816023577) (lf 14362001452) (lf 66524816023577) (lf 66524816023577)) (node (lf 105181121517887267174711324) (lf 122606553202724) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023663) (lf 7969732111551181389844) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 864793387331960856) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 900825491073138746) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 105015709040696) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 990873288862040084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 909818389160558630) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 1116978477548601372) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 999912930287337614) (lf 1135026961187029076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969257) (lf 122609640308818) (lf 8657969257) (lf 8657969257))) (node (node (lf 13892722831) (lf 1335336) (lf 8707773027779420438578) (lf 13892722831)) (node (lf 99517816152213) (lf 16107044904) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 860288693830090772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477880) (lf 972870983906312200) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84628054252200188107210760) (lf 113259361976336) (lf 990902976481296458) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 6863008549512073887796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 1004411579695415334) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 765693305077186580) (lf 17249018049) (lf 17249018049))) (node (node (lf 319523) (lf 1080976068271767576) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 131953878499386) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 105015709433912) (lf 7315742795) (lf 7315742795)) (node (lf 3473719) (lf 6789167521225479897124) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 1062940778773151782) (lf 13745036271623)) (node (lf 16107552912) (lf 131948911886376) (lf 16107552912) (lf 16107552912)) (node (lf 102157552558725185994768402) (lf 105014769737770) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 122610311397468) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 963869287243235380) (lf 972878680487919672) (lf 3422724115)) (node (lf 135802102669491) (lf 864791188308672556) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 81370840555540) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 101162049536008) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 100059182333976) (lf 120954064535644) (lf 14698373275)) (node (lf 3959791645) (lf 109963243061300) (lf 3959791645) (lf 3959791645)) (node (lf 1876131) (lf 860288695306485802) (lf 1876131) (lf 1876131)) (node (lf 3457291) (lf 801722105317441556) (lf 3457291) (lf 3457291))) (node (node (lf 1026919682161262724) (lf 1135039055815114776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646790) (lf 136352327729216) (lf 1646790) (lf 1646790)) (node (lf 62129722712109) (lf 6980100164) (lf 62129722712109) (lf 62129722712109)) (node (lf 3227973) (lf 7969822192339821985828) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9814001136677396004875) (lf 3449251) (lf 93465468239914) (lf 9814001136677396004875)) (node (lf 102816485367955) (lf 864793387331960872) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995624981) (lf 12818350088) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 81368424022024) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 1080976068271767587) (lf 972878682367131704) (lf 46731190542357)) (node (lf 31339772813337) (lf 12885426220) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 105014366863396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105000063196) (lf 990910671452045320) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 778273) (lf 5637505048) (lf 778273) (lf 778273)) (node (lf 11658900736126092673052) (lf 138550545711156) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 7315693637) (lf 860288695843356722) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 891794097059708948) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 1080949679992438812) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 138551887888468) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104127639757) (lf 108864469794886) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211601) (lf 8117513238520078680100) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 8707836070477622345764) (lf 90117)) (node (lf 31338833158153) (lf 900818891990007836) (lf 31338833158153) (lf 31338833158153)) (node (lf 8043708269824413548682) (lf 16913072252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007368016167116) (lf 122608835002438) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476787339) (lf 3416479) (lf 891806192492920874) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 1135009369000722472) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672078421) (lf 111063492804616) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986798647) (lf 1062930883167813640) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 117653516222531) (lf 101162855235640) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 13422460972) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 1004411579561197604) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 1062970465587003400) (lf 974943) (lf 974943))) (node (node (lf 778255) (lf 864790088797028376) (lf 778255) (lf 778255)) (node (lf 516143) (lf 7527136373262611120182) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 909824987639660594) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 8707773011286746021908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3391835) (lf 765703203903062054) (lf 1597575)) (node (lf 1053944579064422562) (lf 105563585773596) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832738507) (lf 963883575726997582) (lf 14832738507) (lf 14832738507)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791))) (node (node (lf 112160656146564) (lf 98966985670680) (lf 828760195756130354) (lf 112160656146564)) (node (lf 3825639445) (lf 13690830888) (lf 3825639445) (lf 3825639445)) (node (lf 119311441748119) (lf 7785406472) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 91264028819464) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 9664036880) (lf 1062968266563715140) (lf 12282159239)) (node (lf 136902151184565) (lf 1135039055815114796) (lf 136902151184565) (lf 136902151184565)) (node (lf 139103053652125) (lf 90167738884132) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445859000902036996286) (lf 6567788569145960087572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 918839882200645656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 9150449853951027707962) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 1004413779926663224) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359023) (lf 1062930883705405460) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1062940778772856870) (lf 1006706695)) (node (lf 16040452267) (lf 136349911810076) (lf 16040452267) (lf 16040452267)) (node (lf 5302231057) (lf 119861129461846) (lf 5302231057) (lf 5302231057)) (node (lf 1990771) (lf 118755041148991) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 105564055535660) (lf 8117540267814424346674) (lf 13892968591)) (node (lf 828761849185206420) (lf 1135043453861691432) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426882073) (lf 891794096455729172) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 97861098684424) (lf 2056315) (lf 2056315))) (node (node (lf 6107127827) (lf 138548129792016) (lf 972892976018292818) (lf 6107127827)) (node (lf 1126004372998078634) (lf 7084387492795500675124) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876647) (lf 1004418176765280294) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 8707628896098669903892) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 119852807913496) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 1135017070146060352) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846266603) (lf 111063492804676) (lf 16846266603) (lf 16846266603)) (node (lf 3309885) (lf 8117333094534983532580) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 801734199945347114) (lf 9739988966106397196292)) (node (lf 63225610018867) (lf 837768490630152232) (lf 63225610018867) (lf 63225610018867)) (node (lf 1089990970954113218) (lf 12818645087) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867109) (lf 7785480287) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 1080962877555081268) (lf 7969885253729721565240) (lf 10403094675)) (node (lf 135801968418983) (lf 864793387331960876) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 105013293514772) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 115454224400392) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241361941) (lf 5637472280) (lf 6241361941) (lf 6241361941)) (node (lf 8389140533) (lf 918833285667848244) (lf 8389140533) (lf 8389140533)) (node (lf 1990891) (lf 891806191083634730) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 8117396136133673811988) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 109961632088092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 112163608494156) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 12818743364) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 909817289648930852) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3293523) (lf 990882085760368676) (lf 90119)) (node (lf 10920940896786378440740) (lf 9297969746852769595420) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679437) (lf 963882476215369804) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 1004423676739420234) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624500363) (lf 3383707) (lf 945849388021465130) (lf 13624500363)) (node (lf 1482805) (lf 12885426216) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 115455096930312) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 801730896981164040) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626117) (lf 14631067738) (lf 108859436351556) (lf 99516339626117)) (node (lf 35737953542169) (lf 138551887888428) (lf 35737953542169) (lf 35737953542169)) (node (lf 51132995575837) (lf 945860936114782244) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 129750157590536) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 1135006070465789976) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 9298023804341949300790) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 105015306682418) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 945837292588253204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 828753595465138214) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 13423050780) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 119860592590926) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 122609640210514) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 810737553593761820) (lf 972875381953036338) (lf 5301723147)) (node (lf 64325255864341) (lf 13825065000) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 860278798225293332) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 1062940778772611080) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13745439023113) (lf 9297969740255699828752) (lf 120954064437316) (lf 13745439023113)) (node (lf 136351858475188) (lf 7600869301964008489006) (lf 136351858475188) (lf 136351858475188)) (node (lf 1135028616763637916) (lf 1004400584578973734) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658034801) (lf 7969741118750436147220) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346521) (lf 1135012667535654936) (lf 4362346521) (lf 4362346521)) (node (lf 11953940561512599404548) (lf 1135017069743407162) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960349040680) (lf 1004421476508172344) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162419) (lf 747687702660694052) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 945847188192903206) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 100059182366760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 184723188580368) (lf 131956025983066) (lf 184723188580368) (lf 184723188580368)) (node (lf 7852679219) (lf 122610311299164) (lf 7852679219) (lf 7852679219))) (node (node (lf 2214731785) (lf 136350381572140) (lf 8707854092572713254962) (lf 2214731785)) (node (lf 31339772796967) (lf 864790088797028396) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 945860935041040404) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599019) (lf 1062947375842476040) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 864776894657298456) (lf 115456506396754) (lf 10537361547)) (node (lf 4362559541) (lf 8855274923874838855732) (lf 4362559541) (lf 4362559541)) (node (lf 876611) (lf 1004423674323501094) (lf 876611) (lf 876611)) (node (lf 3326211) (lf 7305712375291212873748) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044227608610) (lf 14362001432) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489772093634) (lf 113262583201856) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943787) (lf 115455096930372) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 801730898189238308) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098951421956) (lf 3228021) (lf 828755796904312874) (lf 9740061028098951421956)) (node (lf 92484965266054652776169490) (lf 12080021544) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8929206034056095482002) (lf 90166329114632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329169461) (lf 129750157590623) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 1080966176089964602) (lf 8117513249515194957880) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 12482723884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 1004393987374891044) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 7785185288) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345243) (lf 138546786926616) (lf 14832345243) (lf 14832345243)) (node (lf 3557138461) (lf 113261777895476) (lf 3557138461) (lf 3557138461)) (node (lf 8929278100447367282850) (lf 990896932791222314) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 909808493555908628) (lf 3326229) (lf 3326229))) (node (node (lf 127005875298439) (lf 1134992876326158364) (lf 127005875298439) (lf 127005875298439)) (node (lf 99739700883462732043010058) (lf 1117004871196672076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630956) (lf 909835982755938374) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342663) (lf 90166933356580) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 6567806593440074252326) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 7527109337371195686940) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458688581) (lf 1117004865827668044) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 1062960575552520266) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279621) (lf 3539327) (lf 972870985785737258) (lf 10537279621)) (node (lf 64325255864371) (lf 112163608428584) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 120952655151112) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 972867685371379720) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966046916740) (lf 900805697044971536) (lf 111058459639876) (lf 98966046916740)) (node (lf 66524279119897) (lf 13825065004) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839352759550854397980) (lf 990882084351082532) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056431) (lf 6789140490831622602772) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 12214255640) (lf 1269903) (lf 1269903)) (node (lf 17248559289) (lf 12214501430) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 1062947375842844722) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 972858890352525332) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 828753597881057318) (lf 4630585349)) (node (lf 1351139264859291684) (lf 112160655638556) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 113813078204559) (lf 9298239990318203011150) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 115456506216511) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956875) (lf 10940022812) (lf 97864320057394) (lf 9731956875)) (node (lf 64324987297813) (lf 138546787287080) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 1004396185324437524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 93463052107784) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48932092846101) (lf 1117002668415320080) (lf 108859436630086) (lf 48932092846101)) (node (lf 3959840811) (lf 9298023799943902789678) (lf 3959840811) (lf 3959840811)) (node (lf 778327) (lf 91265841004582) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 747678909788897300) (lf 17249050865) (lf 17249050865))) (node (node (lf 12953329809) (lf 138551887888408) (lf 12953329809) (lf 12953329809)) (node (lf 12027736550504854511682) (lf 1135009369000935482) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 122607895380024) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 747687705076613156) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 972868786762481702) (lf 13355901063)) (node (lf 16174817425) (lf 112155286667304) (lf 16174817425) (lf 16174817425)) (node (lf 1728595) (lf 136355548954736) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 120954064437311) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 819754099167117364) (lf 1062947376379822130) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 12080021548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221000) (lf 990873288258060308) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 945857082320945160) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 1134992876326060056) (lf 1062968266563846232) (lf 14698111123)) (node (lf 3959857197) (lf 105565196386356) (lf 3959857197) (lf 3959857197)) (node (lf 1925349) (lf 105014501474342) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 8117369114535909539860) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436549) (lf 16643981336) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 119859653066816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 122610311200836) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 8707664933691781955620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885902347) (lf 3252619) (lf 945849385739649066) (lf 2885902347)) (node (lf 102816619602099) (lf 918834384642424872) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 122606955347976) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434528969722038816768052) (lf 765693303332175880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 1638563) (lf 8117540271112959230008) (lf 7748434236364146507923)) (node (lf 1515577) (lf 109964048203820) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 860285396368900132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754468946156) (lf 972892974139195400) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14832345237) (lf 105557411594264) (lf 14832345237) (lf 14832345237)) (node (lf 11658630516849915559964) (lf 119858847760436) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 7047258181) (lf 105014769909802) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 81370840334356) (lf 3440925) (lf 3440925))) (node (node (lf 1035927981061849222) (lf 109961632120860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 1080977173689270350) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824881924623227781164) (lf 1004421477447696454) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3260747) (lf 8117477209723059650596) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 7453250308979743342630) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 9150422815860589019164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315497029) (lf 119860458373196) (lf 7315497029) (lf 7315497029)) (node (lf 16175194343) (lf 122609103437898) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771571773572) (lf 819744752043212816) (lf 93466273841194) (lf 85771571773572)) (node (lf 29140480991253) (lf 131954818023464) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 129755190755336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 90167738400776) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 810727101253910544) (lf 1062964968028782660) (lf 5838675991)) (node (lf 66524279021593) (lf 14630469676) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788570325020) (lf 1062954526426628132) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 2023647) (lf 738671709728833556) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 918836583665713176) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 7527136375461634375738) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 101161445654584) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 8707854076080038838292) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1220741) (lf 3228003) (lf 945847186716393510) (lf 1220741)) (node (lf 11142328850567594852366) (lf 1134992876326518812) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 16107044948) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 990910671653404760) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 131952334995496) (lf 909824989048946738) (lf 11745222795)) (node (lf 101716973625493) (lf 16643981352) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 105013293121556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315055288) (lf 990885382684229640) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107194376) (lf 9664364560) (lf 1062960569982451786) (lf 84628054252200188107194376)) (node (lf 138001260109995) (lf 7084369478396991160372) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 909832139229970470) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 7453250299084138692628) (lf 17248952513) (lf 17248952513))) (node (node (lf 352291) (lf 1117004865827602456) (lf 352291) (lf 352291)) (node (lf 127007486189767) (lf 136351925076026) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 122607895478328) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 765702101170208804) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541129293831) (lf 3285391) (lf 91267250585638) (lf 22541129293831)) (node (lf 131954281660560) (lf 136347495268392) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438002440724053245970) (lf 105015306608690) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 129755190755432) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 981883685752750132) (lf 990893079265837112) (lf 5570207763)) (node (lf 101717107859607) (lf 109963377033260) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 122605479460884) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 1062950674377408520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 102258474024984) (lf 1062970466124005468) (lf 8043618171440365453450)) (node (lf 8389091373) (lf 963880283500363828) (lf 8389091373) (lf 8389091373)) (node (lf 1925351) (lf 1004403883382341674) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 828743699860488212) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 85764860084252) (lf 1368103) (lf 1368103)) (node (lf 14497161414) (lf 138551351017536) (lf 14497161414) (lf 14497161414)) (node (lf 68726792478765) (lf 14966128708) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260741) (lf 8117396144929766834212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171595) (lf 3506553) (lf 1062942977796112426) (lf 1171595)) (node (lf 133603213615283) (lf 109963645501480) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158341) (lf 6375899144) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 909808493555515400) (lf 8121147507) (lf 8121147507))) (node (node (lf 46732801155093) (lf 1135019264605519907) (lf 990893080071340088) (lf 46732801155093)) (node (lf 66524279136309) (lf 1080969471201902636) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 90166329376804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468831452) (lf 118754235842568) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 221207) (lf 360472) (lf 221207) (lf 221207)) (node (lf 1564735) (lf 9298239976024551850036) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 105015306387506) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 891794097865015316) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 1116978477548273692) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221707) (lf 14362935382) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091621) (lf 1062958376529264710) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244369) (lf 945846088681275428) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 972867687250853924) (lf 155653)) (node (lf 57728185999397) (lf 810733700471226396) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 1117024662405972080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399416036) (lf 945866978798223434) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 3441021) (lf 909820590197129258) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 109964048203816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076821) (lf 111057050353672) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 81371645247496) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371454885892) (lf 1335380) (lf 909835981346619460) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 1638444) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398229021) (lf 909832139095752740) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 120954064437256) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 109963242799128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 105565330604086) (lf 1581247) (lf 1581247)) (node (lf 15839568036) (lf 1004418177570586674) (lf 15839568036) (lf 15839568036)) (node (lf 3260709) (lf 909808496374530068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3440987) (lf 801731997700866086) (lf 1204363)) (node (lf 1053937981793255562) (lf 8855301932278463594524) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906480331) (lf 13825114190) (lf 15906480331) (lf 15906480331)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055))) (node (node (lf 112160656195716) (lf 100066497314840) (lf 891810587452407858) (lf 112160656195716)) (node (lf 7852204085) (lf 1080976068271767592) (lf 7852204085) (lf 7852204085)) (node (lf 135804250415303) (lf 860277698713649172) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 972868784883023880) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 900818891184701456) (lf 118755041148996) (lf 14429642887)) (node (lf 105565532897460) (lf 1135043453861691436) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553297944780) (lf 122606553301028) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658067577) (lf 6789149498030877360148) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830105) (lf 12885426200) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 9298023806540972556346) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 945860937456959544) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440943) (lf 6272640672762163413028) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 91267250290726) (lf 1543577607)) (node (lf 11745419407) (lf 138548935098396) (lf 11745419407) (lf 11745419407)) (node (lf 7583948817) (lf 131955757547606) (lf 7583948817) (lf 7583948817)) (node (lf 7986913395) (lf 118755041206360) (lf 7986913395) (lf 7986913395))) (node (node (lf 7600842263877932630150) (lf 117658683621420) (lf 8707836078174203740210) (lf 7600842263877932630150)) (node (lf 99517749035156) (lf 837765192095219756) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426865689) (lf 1004411578487455764) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615707) (lf 945853783786012680) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127819) (lf 85764591550488) (lf 990907373722501202) (lf 6107127819)) (node (lf 1126004372998078618) (lf 7527109350565335220276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942183) (lf 972868785353195558) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 765693308298412052) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 688152) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 112163071557696) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 111057050353732) (lf 15906726091) (lf 15906726091)) (node (lf 3326269) (lf 765702103586127908) (lf 3326269) (lf 3326269)))) (node (node (node (lf 9740061023700435124228) (lf 3506545) (lf 828755794488393770) (lf 9740061023700435124228)) (node (lf 63225878454323) (lf 864790088797028392) (lf 63225878454323) (lf 63225878454323)) (node (lf 981902380672499858) (lf 129755190755423) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867093) (lf 14966227048) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 1080963977066709046) (lf 7969903268128231079992) (lf 12013707411)) (node (lf 135801968418967) (lf 109963645501484) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139091) (lf 81371645861908) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389566573) (lf 120952453627912) (lf 8389566573) (lf 8389566573))) (node (node (lf 10478164982626875818004) (lf 327704) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4362444829) (lf 112162266251316) (lf 4362444829) (lf 4362444829)) (node (lf 1925283) (lf 909820589593149482) (lf 1925283) (lf 1925283)) (node (lf 3227925) (lf 828743702276407316) (lf 3227925) (lf 3227925))) (node (node (lf 100617059360903) (lf 85767544438812) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829174317131) (lf 963882483865796684) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722466349) (lf 7785406532) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227975) (lf 945846087204765732) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3342675) (lf 1062939679261524004) (lf 155655)) (node (lf 10920940896786378440712) (lf 7084369465202851627036) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5167996997) (lf 981896874993287244) (lf 5167996997) (lf 5167996997)) (node (lf 1135039063399366860) (lf 111063493050442) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10537279627) (lf 3408255) (lf 8117540263416377835562) (lf 10537279627)) (node (lf 3825639475) (lf 1080969471201902632) (lf 3825639475) (lf 3825639475)) (node (lf 64327672045637) (lf 118753631862792) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 828752495148040200) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 16107462768) (lf 972888576092618820) (lf 810733704834072708)) (node (lf 66524816023605) (lf 112155823800364) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 945846088077295652) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 6125057704176870785044) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 864791188308672536) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 13423263798) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 122607492726834) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 8707809040083765051412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3244381) (lf 7748461264554416341030) (lf 1089541)) (node (lf 59926403964965) (lf 1080973872201596956) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 131955220676686) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946281) (lf 1062964973599031378) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 819744752848519196) (lf 990889780730953778) (lf 5301723143)) (node (lf 3557072917) (lf 117653516222504) (lf 3557072917) (lf 3557072917)) (node (lf 118211661586583) (lf 1004393986301149204) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 91267250044936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143619751945) (lf 105562780467216) (lf 129749620686916) (lf 18143619751945)) (node (lf 136352328261814) (lf 98967723868206) (lf 136352328261814) (lf 136352328261814)) (node (lf 138553297830044) (lf 860288695038050342) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658034753) (lf 8117315071340380995604) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 13422460952) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 9298077849736501100602) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 1004423675531460664) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227955) (lf 7453232293481722200100) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 945847188998209574) (lf 11208351879)) (node (lf 12953444497) (lf 102258474057768) (lf 12953444497) (lf 12953444497)) (node (lf 1513271052682756112) (lf 136354072559706) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 7986896947) (lf 1062970471157170268) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784712) (lf 138546786959395) (lf 990889782341763122) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 109963242799148) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564376776) (lf 945837291984273428) (lf 14564376776) (lf 14564376776)) (node (lf 16980599003) (lf 97864319909896) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 109961631989784) (lf 1062964968565866578) (lf 12550643867)) (node (lf 4362559533) (lf 9297996781644673400884) (lf 4362559533) (lf 4362559533)) (node (lf 942115) (lf 105014501376038) (lf 942115) (lf 942115)) (node (lf 3350935) (lf 7453286327881157722132) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 14630469656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 12885590080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 122609640030276) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 7969795170742057713700) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3277173) (lf 8707691958588081111082) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 1135006070465789992) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133264076883) (lf 122606552645640) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582389332) (lf 129757338304620) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 12886237248) (lf 945857083797553208) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1080966172666970156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 860280998322323492) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 108859436351496) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805813397) (lf 98959536521240) (lf 10805813397) (lf 10805813397)) (node (lf 8389042221) (lf 12080283700) (lf 8389042221) (lf 8389042221)) (node (lf 1876069) (lf 990885382885965866) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 945837291111743508) (lf 3424537) (lf 3424537))) (node (node (lf 819750800901554310) (lf 810733698323677212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 1135019269706186828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016382146554406048989228) (lf 945864786217418822) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162443) (lf 1062939679261229092) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 6789167522324991524902) (lf 1106053)) (node (lf 58827831894059) (lf 837755298235498524) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710789) (lf 1135019264605585484) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 1062960569982378058) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758505093) (lf 89619861667856) (lf 8707854088174666743850) (lf 13758505093)) (node (lf 3557187621) (lf 113263120072744) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 122610311200776) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 990882084149297160) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 85771570872336) (lf 972892974139195460) (lf 810733704834072708)) (node (lf 35737953443865) (lf 688172) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492372788973043740) (lf 1004423674189283364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056415) (lf 738671707312914452) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 1080963973643681816) (lf 1564827) (lf 1564827)) (node (lf 17248559265) (lf 119858981978166) (lf 17248559265) (lf 17248559265)) (node (lf 16040911047) (lf 105015306780722) (lf 16040911047) (lf 16040911047)) (node (lf 3457321) (lf 8707836061681529323540) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 8707691956389057855526) (lf 2483200005)) (node (lf 1433647) (lf 113260167282716) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 14362001492) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194665) (lf 115461539659858) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956871) (lf 1080953531236483100) (lf 8707755013380910923826) (lf 9731956871)) (node (lf 101716973740197) (lf 14362001448) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 860285395295158292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956054201) (lf 891806189405683720) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107210772) (lf 1135017066924834832) (lf 1062958371496099910) (lf 84628054252200188107210772)) (node (lf 3959840795) (lf 13423198254) (lf 3959840795) (lf 3959840795)) (node (lf 778319) (lf 122606687125542) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 6567806583544469602324) (lf 17249050817) (lf 17249050817))) (node (node (lf 105563922071696) (lf 112155823800344) (lf 105563922071696) (lf 105563922071696)) (node (lf 12027736546106338197510) (lf 117660227125306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 1062954527768805432) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 8707610890496253411364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 990883184466690086) (lf 13356032135)) (node (lf 12886327440) (lf 5637505064) (lf 12886327440) (lf 12886327440)) (node (lf 50033618231379) (lf 138554572243056) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 120959097798748) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 837768497676632116) (lf 909828284765208632) (lf 1543675923)) (node (lf 101717107957927) (lf 1135006070465789996) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644776136) (lf 1004423673115541524) (lf 16644776136) (lf 16644776136)) (node (lf 16846250203) (lf 972878680487821320) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 2953117720) (lf 118755041280088) (lf 12550627467)) (node (lf 3959857181) (lf 9150449850652492824628) (lf 3959857181) (lf 3959857181)) (node (lf 1990885) (lf 122606687518758) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 801722104512135188) (lf 3326217) (lf 3326217))) (node (node (lf 98967120789636) (lf 16912449560) (lf 98967120789636) (lf 98967120789636)) (node (lf 14497161414) (lf 9298140903429819285568) (lf 14497161414) (lf 14497161414)) (node (lf 1941613) (lf 6979878975) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 801730901410463780) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033385995) (lf 3375481) (lf 972870983906525226) (lf 5033385995)) (node (lf 100617462112403) (lf 12214255656) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995625029) (lf 105015306240008) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676543674628493180980) (lf 801722100888010760) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1220629) (lf 1638595) (lf 972878681561825336) (lf 1220629)) (node (lf 35737953558581) (lf 918839882200645676) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 1004400584444756004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468946140) (lf 990907372917112840) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489084564) (lf 13422133272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11658900736126495391788) (lf 131953475846196) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 7047258149) (lf 93466273767466) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 1062930883168206868) (lf 3359007) (lf 3359007))) (node (node (lf 8486322024707295297670) (lf 85767544471580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 1638484) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104396091627) (lf 990900776048754758) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342667) (lf 909817291662245924) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 8117333095634495160358) (lf 1138823)) (node (lf 102816082649227) (lf 9297996768450533867548) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315628109) (lf 131955086458956) (lf 7315628109) (lf 7315628109)) (node (lf 16175194319) (lf 972892974609006674) (lf 16175194319) (lf 16175194319))) (node (node (lf 918820095555354756) (lf 10939924496) (lf 1062942978333311018) (lf 918820095555354756)) (node (lf 64324987412517) (lf 136352864600104) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 129749620613128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 765703198936973320) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 837748699420786704) (lf 115456506216516) (lf 5838921751)) (node (lf 106115288719541) (lf 16107044908) (lf 106115288719541) (lf 106115288719541)) (node (lf 139103053766861) (lf 1062939679261450276) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023615) (lf 8707601874500905631764) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1116994970222805016) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 864793388674187322) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 122607895085112) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 990873289667346452) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1351813) (lf 3260771) (lf 972868784883269670) (lf 1351813)) (node (lf 11142328850567594819598) (lf 117658213859356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 16643981396) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194349) (lf 118754235899992) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 98966985670700) (lf 945853785262669874) (lf 13892706443)) (node (lf 828761849185206420) (lf 16912449576) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 81370236354580) (lf 1777753) (lf 1777753)) (node (lf 136905708208312) (lf 93465468026888) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1269787) (lf 119856431841296) (lf 111058459885642) (lf 1269787)) (node (lf 138001260109979) (lf 900819993112264756) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 1004413778718703654) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 7748398204264028389396) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 1135019264605519896) (lf 417827) (lf 417827)) (node (lf 113812943986823) (lf 138550948364346) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266859) (lf 108864469516356) (lf 8255266859) (lf 8255266859)) (node (lf 3522871) (lf 7305676355290286866468) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666164743) (lf 3375473) (lf 1062940779310055462) (lf 22541666164743)) (node (lf 16107700368) (lf 138546786959400) (lf 16107700368) (lf 16107700368)) (node (lf 102158438020455122562727954) (lf 12818571332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1126035163082014898) (lf 129749620686943) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3422740499) (lf 12080021539) (lf 101162049634360) (lf 3422740499)) (node (lf 135802102669479) (lf 12214255660) (lf 135802102669479) (lf 135802102669479)) (node (lf 104575551798932480008470554) (lf 1062954525352886292) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 101162854842376) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 105557411561496) (lf 129750157590632) (lf 1286173)) (node (lf 8389091357) (lf 13423247412) (lf 8389091357) (lf 8389091357)) (node (lf 1990887) (lf 105014769516586) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 7453313349478921994260) (lf 3375377) (lf 3375377))) (node (node (lf 30239724216359) (lf 810733698323644444) (lf 30239724216359) (lf 30239724216359)) (node (lf 14497161414) (lf 9150666030031676768320) (lf 14497161414) (lf 14497161414)) (node (lf 59930564993069) (lf 129755190755396) (lf 59930564993069) (lf 59930564993069)) (node (lf 3293509) (lf 828752498369429540) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1269899) (lf 3539321) (lf 93466273546282) (lf 1269899)) (node (lf 102816619585683) (lf 918836583665713192) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 14965833736) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 945837291111350280) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 13825761358) (lf 8707854095871248138296) (lf 46732801187861)) (node (lf 35737953558569) (lf 1116998268757737516) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 122606552907812) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 1062968266563715080) (lf 1056887) (lf 1056887))) (node (node (lf 778267) (lf 136347495268376) (lf 778267) (lf 778267)) (node (lf 532543) (lf 7527109351664846848054) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 97862910771250) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 7748542319452104507412) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174537) (lf 1134992876326191132) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 14631370842) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057823949) (lf 1062958370959122502) (lf 132507057823949) (lf 132507057823949)) (node (lf 3260753) (lf 945846089486581796) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 286725) (lf 3227987) (lf 990882084955062308) (lf 286725)) (node (lf 57727112224777) (lf 98966515908636) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058123378647646346) (lf 1135039060915486832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218402152652) (lf 972888576562495562) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11476885643) (lf 3506557) (lf 909820591002435626) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 918839882200645672) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610181) (lf 122609103093768) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 747687700647411720) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371656237060) (lf 1597524) (lf 108858631045188) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 131954818023468) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 909817291058266148) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 129749620686856) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 12080021528) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 8855301946572114755638) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 7969939277134040809492) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3473755) (lf 8707664934791293583398) (lf 1335435)) (node (lf 1053944578863022218) (lf 9150449837458353291292) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906611405) (lf 8043744299713359953998) (lf 15906611405) (lf 15906611405)) (node (lf 16040714415) (lf 115461539561554) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 89620666974236) (lf 909824986230325298) (lf 3154255887)) (node (lf 31339638464533) (lf 1117004865827602472) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 738671709124853780) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 990883183660941320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 810727103401459728) (lf 120953259130948) (lf 14429905047)) (node (lf 1116998273120780468) (lf 6862999539014284247086) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510666272924) (lf 860280998456541222) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067569) (lf 747678906567671828) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 1080969471201902616) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565911115702338) (lf 918844287629230138) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 66528037642281) (lf 1004418177973239864) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 6567788577942053109796) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 8707773021182350671910) (lf 2617319431)) (node (lf 16040452263) (lf 9298239962830412316700) (lf 16040452263) (lf 16040452263)) (node (lf 7583932433) (lf 136353804124246) (lf 7583932433) (lf 7583932433)) (node (lf 8255348851) (lf 122610042962008) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187857) (lf 119857706909740) (lf 972875383832248370) (lf 1187857)) (node (lf 101167217803412) (lf 11677319212) (lf 101167217803412) (lf 101167217803412)) (node (lf 1549304248486510676) (lf 909808494965243924) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255135803) (lf 972875381952888840) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 85764859985944) (lf 990907374527807570) (lf 6107389979)) (node (lf 1126004372998013082) (lf 837768492375031860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843843) (lf 1004421475300212774) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 6789203541226405904404) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 136347495596056) (lf 1351717) (lf 1351717)) (node (lf 118211393151111) (lf 9150503900445091135552) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726059) (lf 122609103093828) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 8707628904894762926116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098481635332) (lf 3178869) (lf 7453313361573549899818) (lf 9740061028098481635332)) (node (lf 63225610002451) (lf 109963242799144) (lf 63225610002451) (lf 63225610002451)) (node (lf 1089988771729391762) (lf 105013292728328) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867061) (lf 129750157590591) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 864793393975787578) (lf 8707773031077955321912) (lf 14161191059)) (node (lf 135801968320663) (lf 918836583665713196) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 122605479559188) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389566557) (lf 6979878920) (lf 8389566557) (lf 8389566557))) (node (node (lf 10537361557) (lf 131948911853592) (lf 10537361557) (lf 10537361557)) (node (lf 8389140525) (lf 9298077846437966217268) (lf 8389140525) (lf 8389140525)) (node (lf 1990819) (lf 945849386612178986) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 8707691946493453205524) (lf 3277077) (lf 3277077))) (node (node (lf 127005875364007) (lf 10469310492) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174300683) (lf 13691846732) (lf 58829174300683) (lf 58829174300683)) (node (lf 68726792233005) (lf 14966227012) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260743) (lf 972867685371641892) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 90167738957860) (lf 155659)) (node (lf 32438747504683) (lf 7084387479601361141788) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241755211) (lf 13690896460) (lf 6241755211) (lf 6241755211)) (node (lf 1957999) (lf 111057654505546) (lf 1957999) (lf 1957999))) (node (node (lf 13758505099) (lf 3441023) (lf 972870984980430890) (lf 13758505099)) (node (lf 31339638579237) (lf 1116998268757737512) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 122610042732552) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 90164517175304) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 16912769148) (lf 111057654333508) (lf 85771907383428)) (node (lf 31339638497305) (lf 13690830892) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718491165) (lf 972867685841567780) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 6272631656766815633428) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 109963377033240) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705568800) (lf 1117002670965456950) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1062947375842582578) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 945837293393559572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 7969822193439333613606) (lf 1409359877)) (node (lf 7315234859) (lf 1117002669220626460) (lf 7315234859) (lf 7315234859)) (node (lf 5302181903) (lf 136353267253326) (lf 5302181903) (lf 5302181903)) (node (lf 7584211053) (lf 1062964968028889170) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 97863514751026) (lf 5301985295)) (node (lf 7852171301) (lf 688168) (lf 7852171301) (lf 7852171301)) (node (lf 135804116164759) (lf 860280997248581652) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445145505848) (lf 801734195516096520) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759285257) (lf 109960827142160) (lf 7785480260) (lf 31337759285257)) (node (lf 136352328261812) (lf 9297978763947629002798) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826911) (lf 1004403883113906214) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 747678908983590932) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813393) (lf 1638424) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115943859833552900) (lf 113262180548666) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860044840) (lf 101162049593400) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277107) (lf 7969741127546529169444) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 972868785957175334) (lf 13355835527)) (node (lf 16174817455) (lf 105557411594280) (lf 16174817455) (lf 16174817455)) (node (lf 184725470298128) (lf 138553095848026) (lf 184725470298128) (lf 184725470298128)) (node (lf 8255332403) (lf 1062970465587028060) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187983) (lf 138546787147820) (lf 1062947375842918450) (lf 1187983)) (node (lf 93694038668630720082395158) (lf 918833285130780716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16644776150) (lf 1004418175557320724) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 101159633616904) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 10469212184) (lf 8707854113463434182744) (lf 14698127515)) (node (lf 4362559517) (lf 900825490670485556) (lf 4362559517) (lf 4362559517)) (node (lf 106994141370981130044981282) (lf 1062954526560845862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 7748434233061047418900) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 1135026961187029016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 1116998268757901376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 118753631862852) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 8117369123332002562084) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885804043) (lf 3309941) (lf 891806189405896746) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 864791188308672552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369477) (lf 122606686879752) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676557187077582389300) (lf 738671705165299720) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161240211) (lf 113263120072739) (lf 8707809059874974351416) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1116994970222805036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 765702102982148132) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224653533) (lf 1062960569982205960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 100059182366744) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389042205) (lf 1080962874132299828) (lf 8389042205) (lf 8389042205)) (node (lf 7315726437) (lf 1004423674591936554) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 972858889278619668) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981531652258) (lf 837755296490553372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233316286277107722) (lf 113263120121934) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630434348) (lf 945864779774967878) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195211) (lf 90167738662948) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 765703200681836582) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 102265050841116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625469003) (lf 8043744298613848326220) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 111063493148746) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758603409) (lf 89619861700624) (lf 990885384295252010) (lf 13758603409)) (node (lf 3557187605) (lf 13422460968) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151174) (lf 12818645000) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 90166933094408) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966516703364) (lf 9297861653864642740240) (lf 990907372917112900) (lf 98966516703364)) (node (lf 66524816023593) (lf 138546787287084) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788972978204) (lf 105014367158308) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2056383) (lf 7748371182666264117268) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 1116992771199516696) (lf 1826971) (lf 1826971)) (node (lf 1153027620231119008) (lf 9298276005921082507318) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911015) (lf 122607492825138) (lf 16040911015) (lf 16040911015)) (node (lf 3522857) (lf 972858891157831700) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 828753598686363686) (lf 4630683653)) (node (lf 25841409253391) (lf 10469670940) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 14630469716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8657969261) (lf 115456506323026) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745239183) (lf 1116982328255512604) (lf 891810590539431986) (lf 11745239183)) (node (lf 101716973740181) (lf 1135026961187029032) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1004400583371014164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200477912) (lf 909820588183601160) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 84628054252196339615170568) (lf 112159850332176) (lf 972888577971781706) (lf 84628054252196339615170568)) (node (lf 8254873651) (lf 11677630510) (lf 8254873651) (lf 8254873651)) (node (lf 1827035) (lf 891803992060379174) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 6789167512429386874900) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 13690830872) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 119859250413626) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 1062972119954849848) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 747687705881919524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 891803995751956615) (lf 3309933) (lf 990883185271996454) (lf 891803995751956615)) (node (lf 16107700398) (lf 360488) (lf 16107700398) (lf 16107700398)) (node (lf 102158438020456222141603906) (lf 138555109113976) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 120954064461916) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812111379) (lf 107214463991860) (lf 945857082321043512) (lf 1812111379)) (node (lf 101717107957911) (lf 837769590141796396) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 105013293416468) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 990893079265738760) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 98959536488472) (lf 1062968267100749912) (lf 14698111115)) (node (lf 8389091381) (lf 9298023803242437673012) (lf 8389091381) (lf 8389091381)) (node (lf 1876163) (lf 860285396771553322) (lf 1876163) (lf 1876163)) (node (lf 3391755) (lf 8707664924895688933396) (lf 3391755) (lf 3391755))) (node (node (lf 125355399856260) (lf 1117024657037197336) (lf 125355399856260) (lf 125355399856260)) (node (lf 14497161414) (lf 131954281152576) (lf 14497161414) (lf 14497161414)) (node (lf 62129722712141) (lf 12818645060) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195205) (lf 828752495953510436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033517067) (lf 3424633) (lf 990885382684442666) (lf 5033517067)) (node (lf 133602945179827) (lf 1116992771199516712) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045651) (lf 105015708942344) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187076642734132) (lf 828743699054886920) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29139004497941) (lf 13691543628) (lf 8707836081472738623544) (lf 29139004497941)) (node (lf 31339772813353) (lf 105558753935404) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 860288694903832612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606910172) (lf 115456506216456) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270359) (lf 112155286667288) (lf 270359) (lf 270359)) (node (lf 11658900732827557789724) (lf 136351522422836) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 7852630117) (lf 122606955954218) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 81371645640724) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 10469343260) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813212455051) (lf 131954818023508) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057873101) (lf 1004423676470984774) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178833) (lf 8707773020082839044132) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3293529) (lf 765703203097755686) (lf 1204359)) (node (lf 129205167055019) (lf 900825489059872796) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 136353133035596) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 1004421478253002834) (lf 16175194287) (lf 16175194287))) (node (node (lf 112159850840196) (lf 89620666875928) (lf 7969822200036403380274) (lf 112159850840196)) (node (lf 64324987412501) (lf 138551887888424) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 7785144328) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122665) (lf 801731996492808200) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 109960826814480) (lf 990910671452045380) (lf 12282159251)) (node (lf 136901614297269) (lf 16643981356) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733389981) (lf 1062972118612672548) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958111) (lf 738671710534139924) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 1135009369000722456) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 105565599039546) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 891817741928415288) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326251) (lf 1062930883168501780) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 990883183661187110) (lf 11074183301)) (node (lf 11745452199) (lf 119857237147676) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 16912449620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 122610042863704) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 100066497314860) (lf 8707809056576439468082) (lf 11745222791)) (node (lf 101167217918116) (lf 1117024657037197352) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526426882133) (lf 122605479165972) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 1062942977795899400) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6107144219) (lf 131951059927056) (lf 1062960570519355466) (lf 6107144219)) (node (lf 138001260044443) (lf 100067638165556) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 945860936248999974) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 8117333085738890510356) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 113255335444504) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 13423345728) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 108858027065412) (lf 7181262891) (lf 7181262891)) (node (lf 3178813) (lf 7453250307880231714852) (lf 3178813) (lf 3178813)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 801734196724121642) (lf 22541666230281)) (node (lf 1466419) (lf 109962840096808) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222074355730) (lf 108864469721158) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 129757338239080) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 12080930868) (lf 1062950674377506872) (lf 5570453523)) (node (lf 135802102669463) (lf 1116992771199516716) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 1062930883168428052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 108856349327368) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946378261) (lf 13422100504) (lf 1946378261) (lf 1946378261)) (node (lf 4362510381) (lf 1080973873812209716) (lf 4362510381) (lf 4362510381)) (node (lf 1892547) (lf 93464864260138) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 7748461254658811691028) (lf 3440913) (lf 3440913))) (node (node (lf 56628540203047) (lf 837755296490520604) (lf 56628540203047) (lf 56628540203047)) (node (lf 1769673) (lf 9298239982621621616704) (lf 1769673) (lf 1769673)) (node (lf 62129722662957) (lf 129749620613188) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342661) (lf 8707691955289546227748) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1400971) (lf 3187075) (lf 891806191687614506) (lf 1400971)) (node (lf 133603213631667) (lf 102260219002920) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 108864469516296) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 990873288056143880) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 1080977167783411747) (lf 990893080876646456) (lf 83417800140907063963435012)) (node (lf 35737953558553) (lf 1135012667535654956) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294605) (lf 891817740586237988) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056863) (lf 118755041148936) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 138546786959384) (lf 188431) (lf 188431)) (node (lf 516155) (lf 102266795671606) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 891817741525762098) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 8117477200926966628372) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999399) (lf 6862999529118679597084) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416439435) (lf 16107765872) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091597) (lf 1062972120894373958) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293521) (lf 8117540260117842952228) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p34210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5617f830716a926268b6898913020c044c15207837601dc10c41d9837e0762902c579075d1f7641987dc8ed320cc3b441d9807a0762901c7df0ed71f1c3b552018e261c1c2c186409deb3bd4782847b1dc947fe2ad855d0db547f62a985550db543a62ce90e8a3f71c5c389871103ce0bc40cc824aa3f31c5c38981e9049547de1cc841b0af20eaa8fac5770dca17c28f9d1910efd47c68b887310e4547be1d0853b0a720f4a8f6c1310916040a8f2c077042d4686325848b01b219d48d082708f5721fc3d551e3a3c6178c2f28c20a3c72c3c2f08b20a3c33fb42bb8feea3bb03c423542d187020b42031c0330756018c3a0c7410fad476601983aaa39b0e8402780c307a507c60e08055048e07c28e5c2d521d1470e0408402a37b053c0a58402a35f14e4306802b0292068a3d1c88b0f4545c636586c90ad502962e486288143028400b80a4a1ef07040f850f381021012874c1c122e1439636685210ded438e30a81dd047910ee29d80c30875427e0408406a0d300f40eb502f8076468c0154f618c321c8a5c1c537070e1b6439148538cb603c414248458a9e47942f8478b853e124c06c81048ea30c541818b828e9315d40e7474580ca1d0e3c0874191021d42006c00d21e91536157823103a114ae0ae84d70dba14aa006ced50a9a3f6410381b7235e43e42b691cd1daa43648d7800d21ca0e7487c856d0f0e1d243ee83ab075a104c24990f31ec200ec0b991dd021d1cfe0db877f0faa210c0e783ad0cd216b22a6ced5235e0034872839d0ada160c86c90f7082a0eac3ea87d70e7e1d043c588370ea221142a687430e8a40bc429909f21c6163483491e2a13f155c2a8805507be0f42834c5590aa615440dd81bd20d2427c11f822304e607ba429d0f90aae155432491e123951d160dc858f0402011c0f08065239e16aa3a1c55903a915362ac854d03ab00f40ea454da1f23b548d7800d21ca0e7486c856d0b0643dc20a83ab0faa1cfc4018495237a43a43ed874510da1f643a188530f1616e42ac85570aa60a2c0e982b91ec21b9424985e923aa19d433b822f0a8a15342d3906900fe08948d3802b046a40bc02081e0a1d3034c8f080f121d211ec22d51bd9daa43648d7800d21ca0e742b6858321ee10541d587d50e7e20dc87c85590aa236a484f91bf037a192c8f1858d0b1e438c8b8902e8d831b3c39146bd8d821c2435e51af80664362006c00d07324362006c00d21b12fe60b980a2822b47443c1400d810243e42b685590aae154c8e187d90fb61f743a187450e92214c4368787237a00348798115080e102c5fc858321ee1b8c31a803d0bd215248ec867497f33b5487c856d1fb22fde0db82072399045600690f9237a045421290f321f243dc37183df0c6a2fe45fb87330d9a1bc208ac00d21e643e48de83df08322f8a006d0f9237a020476a91c30fae1d043a887d50e7e200c8f684d709c646bc8748f610c92117400680d301be427c08a83df17c6106c87b803b02e602742c180c71fb2081c03241158842147c2c2803f057204528f6c0810aae154c2118406a37b124c246847b1ec243cc87480e72379470e2b685570aa60eac1d6840b091a11ec8e18406a3d7081c0e651e98fb218d43a188530bd9479e3f087d4a37b155c2aa847b23794796427887f106d478e1ce85b90a9d4786324864b21d203c484f51df8dc6124433a51dd8f0e1d243ee839921f215b407390e908f60eb28edc1b7055e08ac0e851d9851607528ebc09b02ce05b40d151d5875617c48e9c7d923a321cc42951cf846a031c3158258a39b0abc0e751cb88ce43a28e4c5590aa608928e3c2af238b1b9433a51bb8c6a16aa3ccd1bb0f31470e87984e321d147063a2886d0ce946fe34b812705d946f687484e308d11fb63f691bb90fe1f528dcc173021d46de2be803709260eba8dac47f01b604128d9c57f056607428d8c697024e12da8d7c4d709c643a41cf864901b611728d6c10523571e143b3c85b0ecd46a608d867f02721abc08bc771106a21ea088c117003204422f9c07f013517be1d191a88a7f17cc29f85ee821b468c08651a98ba2022c202519d8dae0d0a003c007000a46728d3c07f047e08928d2c10d004a468c068809aa347038c07081a2a3431eac43f8866a32b163c8ca85ad2327464c3c5443b8c4e10ea7e1c53b0c4e10fa7dfc22f1f851bee1178fbe8df31be438386faa33f014c015519d8c9609ba3c8c53b08751d363a68790a3371e3c3f4c8330fd1466611f8258a307460c3cc519790fe1fb23f0c73f0fc1465600380010b1e07828c4c007000a0a648c4519390fe210a8c8c87f0f31463e2dd85b920e120263a28808a31b16341da518b8e8221128c4c3330c9609c23d7c7450f5d1f8e3a087e2a30f06fc15d81d4a30b1fc44398806a30721fc42751818b0644b28bfc1bf03a945f6072811483af06fc0eb517b90fe1e2a8bcc7ad0f3721cc3cd5177837e0762306c121024a00aa304c60d0aa618228bac123023e00aa8b9c6cd029e13da8b8c05503e545be15b80e5050945b68b6916f06260bec4c6516fa2da2e2417c89a8a2db0c3417a830b132d45ae1a98b9ca2d3052c0a78406a2cf123423a90f0839b06dc0e65163a2c60a9414682a11fa945963878707029a0d128b1d16305320abc7e451639fc20a54851516188822fc28afc03b0229) (ReplayFast.packedGroup 6 0x469e420854ea34b187432051a181e2196c143518d838a488a39fc57d0e7d3d8601d91a4968300ec8eb499787324752166c1b90599224e0de91a080c70e640314891898646a2447c1c1248911ce7c3847289bb14c426e488d805e47b2445c57723bd22262bf91c69107069c06648818a6248d243fc38b246121e60198b408d971b2c7b0459187061642439d229132d21b61cc920490c70e648ec48618b7e479241ac39b231920ce01a91b2905315fc8ed4749836e1d223c5c0370f151f4e0e191a684d706f4135438f86fa0e3a11dc383047508660dd8218843706ec10d42178376085a1f8c39d07e10ece1cd83b2876f0e6c1db42d387020b4a0f1c1b903c507860dc81e0847b0e0c11e43ed873a0fb2167c381059d08e61c18238839f06dc0e741cb836e072a0e8c1b703a109c60de827084db06f413643ab87320eaa1d3c399074d0ebe1cc83ae88b70e7c22d43b587360ed222bc39f08ad117e1cf845e88b30e7c22c44e18a62138226dc53109b51d6e3e9875a8fa31f4c3e847bd8fa61ef23d4c7d30f511e5e3e98796830b20d40c247c7906a20a23b8c8350ee1004e3e380128f8b1f1c3e247898f8e1e223aac7c70ea91ece3e387b28e8f20cc3a34831906620c240fc833103d1ffe41987fe901720cc405474b90c61d2a42dc86310c11e9e43187a68f2b218c3ca481190f2204203cc88300f1208e44188229073222c41c475791161d5a407c88b101d1ed644587b49083216c436482f90b620ba40ec85b10391f0642d87c0816321cc058482d90e620b23fdc8730ff51fc643987f09033220440c47f991021fe23bdc87f0ef51cf643f873c900721fc401470591261c1241fc88d0e0920f644887049077223c382483991121c122a7c83d0a9d20de41d854e8efb20e42a7477b906e153a3bcc8410a9d1dde41f854e830b1dec0c247758ef206123adc77d03091d663bb81848eaf1dd40c240b18eb602c203cc75700f11d2e3ac807880271d2c00947478e8e004a39ec73d002515360db85770a99137e29884de892f14cc24b449b8a66126a24cc53309311276299849c87d70e741f543ef873a0fba1f4c39d07d111761cf845ca467070c9245227870e48ca90bc385242d48661c39218a40f0e9491351cb8b3a472a0eac1bf03a947e62df9206817f02fc8fc51bd874646f28e1c3a32385477632d91dca13f0e8c84f51b7873246da879c3a321e546761c3919ca2e714848b95187807e461a125c38b049510fe29d843e8443070c110422583860892111c1c3044513ce29b84f288130e8c20444038746100a200c3a3080145be0e2916e887314ec21c44378a7610da21ec53b08790bae1c482ea85df0e2417742f187120bc2231c3a508c50d261c3834886870e1c1a14341870e0d020f9c1c103e507be0e081ee83eb07040fa42278386089a140c1c505010a160e2828488d70e942354465874a11920f6c1c103d90f461d083d0897714e425d44b98a7212e225bc539096d0ba61c482e885db0e241764289838a0a22141c1c505050a1e0e282868453070c11443d387420f4a1e7c3a1079d0f2e1d083ca879b0e841e6440587461012203c3a3080d11a61d28468896714e425944b58a7212d21cbc385072d13ee29b84fa89ef14dc27b44f58a6e13d227cc53709f145a61d19168a4830e8492052218b0641a2904c3a5244115a60e19208804715a401151b18a7246c2429c1c510a546fe1c491be8edb21e43b65255a1d20f6a0f8c59d03e1494e01b83aca4a30414927d20307591e4e43c879290271eec41a88128f6f21e43db524d8ce6492e1d6921d8fba21ba794cf292439492612080830449491e3b4886ea48b013490990f6a48717d42fd856aa48301542ce83d2a47f071436786c90511484e05f80bb00550eb61cc83ac9f0f3e1c238848b090e3db27c3cf8708fe11ec7b74f879f0e124c88a503da07a484c4af82ff14e1484e18a9212a47b1b3429086f4a07b26845c083031509119e1d284669e5748f481e84931e5548f624584871e4d3ca691e8f29092640ea91ec47f08f63c9a91dc55103ad48e623f9116a46f124c23f9118a46b051c363845509bd48ce3678342a463087c1a1522f837e08fc87b801d044112fe26284bf139548b630d86190ad548ae0a4802a90ef21e443b5229a45248ac4ae830112b148ae18c830714dd48a618d8305062e2632239cf77224a11cc88e4a779f3a44ac23e914694370e6401b810324060eb2233c65b08cd265e53b899693f72bbc5138a1b069a27ea90ecf33209a11f48224b8999ce38e423e8de688cf03c42334933953a26c402f893289bb04fc22a84dc95df487457e834f15dd157e01d85f28047157c01181f2868b0e1c1a2479f8f8e1e7a53bcb89062a0bfc53b4b89951e0c0c5c44997932e25a417e89a8a44f039c23452258a72133a911c289005608740aa8346a44314dc29c8462a43f166c2cb872284df06f4137521d86b20d945d1521b874a039c23352198d9e0d127b0c7331ec1485e39a8396a42b0e942335213931e0bf44d052118b06075a907c58d009216b4033920d90961d4e4198752a217442c21691128b23029c11e42cd8b221934166854f03c61d344204347870e0d1a905c3870d9e0d1a904c5d10116089a8b6c5730b590ea61cc83a896ab130c6004b418ae60eb24c4d16d13122d5459d83191681)) (q (ReplayFast.packedGroup 6 0x7b40f78cf919fe346c020801d0ab615742c38399006608a467685bb04ce3414202842b106a1f843f187d50efa218c328933b1a15099e2dd8399037a0e1c1c4841500ee0eac3ea877b0e7a09a41338b7ca657352499a8dbd19fe37ec01c93371bd210541d587df0f124caa99bc0391a924c9c6b0822d266e073299acd490e421c3c99a8cf91a3619041ec863508362fa299dc3890716107c68884e3010211a4203801f0ab607d299cc033266f1e1c3ee91f6a66b1634024803126564cce3bf87870f021f843a9918b266320d403284450b554cbe018858d00920e2c1c287df0fae1d54996d18b250f019494385aaa6570a543a45329806216340248389070a1d3c3bf884300ce1d242d6828b06261a6c1948db4a64f0e1c1c585d1011608a2992c55103dd4c8e018829d0e914c8620885eca4e349c42d5531f8b761dea98cd31918314c763b48104a63716fc1f65319983e130c4db488d9a5a491c4464d2d8ae20a7c69653178aea49cc3a44d2d8c9634b2970c6510ef546ae5f88443126135261c4838b1a77167402a81f49a6300d4153812f2355100e1c4838b0802100c694c55b003a07d2693c5c5213d32ae6558d3099d30e2c1c28254995732ac6a48419262d32ae9838ce925c20a2c6938d310b0200e40e887870fba0eac69893191a5232ac2068d3b007605cc8f253199a62102c98bcd27260e33a4970828b26271604986c03903a24bd63c392e58fba0eaa6a9c58d076534a66948d53092634c269fc4e3213d34a69898d3f0f0a2104970828b260e33a401a87870ed2041497a8d531a524b84145930d06d219d26a6c34f06d22eca69fd30719d200d469f85751a9934fe9838ce925c20a2c69381d09a5b1a8424586729a53354c9838ce91a9a15d4970828b1a4e34a401a81d10f0a21043c3876901ea0e1c1c2930d058a4c4469f91b508fe19d41ae8ae29a5332ac9708d2d056e4b946944d2d9a5a4c1c6748d4d040a349c1c28a4ea62b106c2f8530d8c964c34694531381b6036469f8d2926230e1c1c4930f81e2196c144530d870e0e243218649051203c469f52e59a4e4b92985d1d10bd54c260018005043245e41384d27a60e33a4118822b1a4d1ea63d48704a5cb0e1c1c28ae325ca353e1c3838b25cd349e6a793051a4d4c1e390870f07160e1412b92210c814c161c3838b24d94c0e1998af0a6030c0417f8103248e19ca97fc17322bd204e40992d0a357040c8d58748a5fb163402483b6a5f7040c8d581cea5ef16348b652f3893e486a975c65101be116a971c0e702254b869718d2925c24baa973c07f04414b961998d26a5c734c497a92e707120e146a992e519564bcc01b849325ee2cec325826f0f621eac3b48867020619cc18c92e2a5f30e1c1c482830502155400c9176a5ef4b8414f8d28a5cb354c1c38389070a4ab497592e51a510c9e9748326a5eb35342b98d30a5cf0e241c2832525cd4bce1c3838901a603641408d28a50f031c94352f190261272973d2e7070a34b4977d2ef05fa0c0c4c152ef92ae0bfc53252ed87120e1419252eb9aa60e241c28d4d25d22ddc19386a31a594ba638783890e3a0e1419286b8a5cf4b846948389070a354c972c29325c70c9469652e1870e0e241418281255a155400c8cab22ee354c1598ce8a59f130c96752df97fe2fc42228930a5bb499c0e652778cb249da96dc19109f54b660338743039d4b5e023803300ce1d041d4519f83464b0c8cf52d582b21b6427b40b3816602d401552d38d2a0bc2968c685023a0b4a967c11b0cfe126a964d175005609d4176502f80fe070c81751e3a592478c58e52cd8a0e140c61f52cb860e046434082d2a593478c62a85e718394b1e26184c518692d564d78b5517f54b1609384baa58703bc07581a293b317944ec49419282110c61752c1870e05340d1528b8182187494552bf829a0d1a1fcc14f07f213e294ac2250c424a5295ecc531282111461752bb8c4e030c21e52a5823a4a9293ac2b924e94ae603f92b78b8e089295ac14d2431496e1fd815924b60d1a959c19324660d1a958c04703c54abe38886910d2e486c27b52ad81ca0a02955c12709714aa63de8704a54f05340ba52a58d0a0b421fdc3fb02ae13e2951c13925431db43ac529f8076026a94ed18b0ef94a6e8c587d6a53302e430e83b908791f3e3e7838ea52f468c0895279870e49e294ac5d10f214a4e2cc83d0a46b1b3491a5291877a10e2947c5ff0c81496e11282210ba2496a946d17f03b2005c8e4528b877a10f237bc6f70e2619020b2c0f902c94a2622a84daa50f18ac12d528589264a0e93383aca503024c8d7527f8292052c015527d83460b84125520b829a482a93dc68f0e4549e6369834524ef1954391423b8c2e08ea93ac03f22ed49ce2d69271a3161e02937c6d7068d49b62e38222a4d704e43b6875ea4d3073c933c7890fbd1f3e3e78138a4cb45d417752638db213ea930c685023a127292fc5550509497601d809ca4b7056427c5259877615aa92bc58303b149260a784f8a48b16741e8523587e613e2918c3f3087548a60ac86d909f1488e1dc8438a40b187c32051ed887609628f2c08101451f3e3b887cea3bf04fc362845509bd476e30b823ca3b320243ed51d78d8a137a8eac7dd0eed1e7e3cf8778a38f020c0458790907b061441e51b38c3a10f28d4c57d2499) (ReplayFast.packedGroup 6 0xc9c0e381ca9b2309946b84d7f864e00c406e840b075535862dd85b91ae24c9c7064cc186664c22193ccc1064e2df467c4d29a442377267fc58d0b55317e8cb83ec864f0c9c6608cf8864f32ac62f83271a2d317e62f8cc1864e32aa62fc38b19560e240f785870ae6037420583ab0fae462c62f862b0b5231a634d8cfe98bf0e2c1c28256932f1b8c4cb4be1a5ea073a5bec039006631a23dec0db262238d23cfc0c701391c1606c80db19e64c44685461180660eb43a0806481bb32ac19380dc8b7b16fc3cf91f8864f0e241c58326880739a42468e4c864f4c9419343b78ab6182a193c389071607b4134c01503ad09961c383890716088c694822081bb03740e5c1cb0aea15cc67c41cb9bae160468b40dd995603740e542638f6e1d620e5cd491bf2375c0cf838907160e140f681ef003a156c12b91b3080a0f64706842d081a2f8206eccab076e099c06e8cab04c61a6c1c4838b03de161c6f181cb040e32820e5c0390395098e34d8389071607bc99e858704c631e46bd820724e64c8a131c03904ca072e0e78781231645b206eccab076e06dc134826304ce072c6c88399007209940e7877f0f0e1e043f087ab0fba462c193886310f2124c23d8b7d1b3e45b42d5869d0d3e19843bd861108060bcc6558d4906f6317c9828cc11ac20adc2de8d7f0e0a0ccc3de827104da03741694d9f87120e2c2c381ee96fb35245be858d1bda4c4415f4b7da2da16ac3518d9f08070124970432784ce0edc1328d4907120e1463f8403065a0c9a132c039073206dc1c383890716081c0f681ef267a2df400e855b18ea08a43258c7125d21dfc3f0877b0b7e0992974c387071608a44148c709b23364497492ef9c02073a974c781231632ac6a48dbd0b1a16b41c483850d460cb46cc4d91840e31e20e5ccab076e098c13392e91b2221343c481cf039600e4982822b1ab94ba61c48385040a081c1968c769b2336446f14e01806231e26c8ccab1a9238042c68d910b554b8622083b49c2715442ad86069b2332ac13383b70b1a00e40e787870ea61dfc3f08d91194137ee1c383891bd303941444d918092019422283b49b17045c09a43b7876e33e26bcc3d909a1355e2e290f299ff0e241c28873065a33da1dbcd4919fe345c1c4838b18d207b40f7933d002a007400f855b0aba33cc1c3838b045233b40de80490b1a0e646ab87d50fc20ed41db842b092a101490a8d051a1616fc9704d57873221e4690848d092634448dc8ca499231c7435c45d389c6118a134c26904ce174a4c4d2ef14c1174e68b8389070a34849748b770d460ca467b426984ce35241c4838b04d237e46de8e01073200e42e9869b18fe081c0e787870f021f748c5887922da11ec24985871bda33040fa80e7002a044a2e9cd4907120e145bb86a30652367a134c2690ba64ba41c4838513120ca46d845d387120e1419285d2880700e420181ce8ba7163401c870f0e3a1ae45bb83270092081c0e7877f0f0e1e043f087dd23160ed41d584410b550c9e65086a318ed0a3601a812f04064b62134cdd718f216341c48385040e00c40e78781231616b434d898906523662133c28b2676099c679828d25da33da133c28b04ce09a4147832687cb005400f8112864f4bb46dc4269a6763652133c28b26760a7415492ed1af1098e134826305164cec13383271a2e0a746c5432785164cec1c4838507ca33cc149832719ed0f96145933b07120e2c14e8d5684cf33e414e8d7a84c735241c5838504c636f46eb8cf90b1a31e402482070062073c3c387810ea64cb2131c2691a923644325932b04ce33fc6fd8263040e4cdc9918de90f0e10543ee886284c735246fd82630ba6320c2dd93271ac1099e99582671a360f9464d44038f02462c97b43e58072163432581bd073201241039329265e1f843bd83ad07560ed4246847b08560f947268e2d1c26138c2014267a656163432581bd07320e1c1c4838b267231a4024803303da07bc00e855b045233b42dd82670eee34143f48c9108094ce6325838707120e2c99c820703da07bc2e9801d0ab616ec1148c709b23364499e8d8a9b23364499ec38707120e2c99e81eca67300e40db858d0732073c39f87870f021f748c583ad07564bdc2d586610bae1dea134c38707120e2c1348e611b224ce499ec01f051215740f7533987120e2c0f64d9187120e2c6bd8cf31aaf36440f6933d0ab600e41c3838b003a08a463a8d57040e4ce411681cca67b0e241c581eea6770e1c1c4838b05060a042ae801f03e94cd63ee83ac84d309a46eb932b9a2e396c64b8d491bf2012401c838907164cac70681ef070e0e2c2ad858704ce088c6b8532b9a921c840cf8389071607bc2ad843d21e5324621583b484d309a49958c791922326a986c33315c932461318c83264e32442dd8c709923098c64185d30ca23242972d18b0b55324601c8389071607b40f78265003a156c64487e1080e1f5427183ab083e32422e9c26307322df40de877d0fc609966a48389071607b40f78041003a156c63f8c83080a10ac41a426380720e645be81bd07c210542dc85d304ca098c972877696fb35242c68c7e8ba71c5c1c3872107120e2c99a855b0ba607d400e822084cb10549864263870e0e24132826316f94cd61c3838b045a088c638532b98d209a60de8d49070e0e241c5932b040e))) (q (q (ReplayFast.packedGroup 6 0x1f7a030c06103be088c690443f86ba2e72201cd4f19d9088e030931103be100c21f828b19f2088c6fd8ca5070e0e24144801901a60094685847b0c921384634867289c300dc23d886f0ed21f7408291b702ba102c0514223a622342c23d864905160e642b1822319da138468d87050f7a21c433a88671006117426b909f1a0a16fc3a44871a622342c324847b0ac6088c67688710f7b102c21384251a22341403b85bf09b211748c283ee8e0b138468d93111a1611ec324828b000a1c1465287bd0fb6210433a86dd0dce344421383268f7b158c685847b0c920a2c1cc83af08161ef433a88718dba0c9a3dec8670076088c6768717032a1d242df8d050102349c5fc84f68e9303740dc877b0b1e345a270c563044633b49888d0b08f616ec27080050dca08bc3a487dd08360eba270c563044633b42dd93111a1611ec324828b0dca08bc33a874910d6202c8e8845d23ea135c20584e0887f4c441c3838905024ab4141801901a6009421f474990ae4c52270c415213e341221fcd211a1633e4652847d006e190c0c681950562138421f8d1b064e109c68881750dce058c50544e18e2e1c3c36e86f30dea19d4213886f01461da40ae91b483bf077c97c443f892600dc1c3838505621b941328b4d16ae21bc1a7931c83bf10fc270840326220a2c15a874903be366465c8aef1b49077e3a482b5051610fc2708403262203740dc81df1b9232ec6a7839f0c9209946ae88670b761dec2c78dd683bf0a2c06e81b90732077c665864908f6353c3728caf0cea16ec433877b0b1e335a0efc3990e1e175438b86f305160e2438e803709261ef4713864901b6353c35c8d71045e1b94132887110ce2c940ef830115c12bbe132886f0fba106c8db487187120e2c1c28b3326022cba3dec70f0baa1c5c37980dd0e3a07fc35186b90dca2b0a3a4c2b50516138420193111bc6338c71a8db90f7a11f4650812f143510fe21f92211cd110fe270840326220e1c387871d070a34a49108cdd1c5a00dc24980db0c921d246da82ab0d7210fc72d4749856a4be2301d17b03c113861c3838905724ab221fc6a315de19cc92381048807100c2b8857d1bad100e6f185731cc101860e381cb00c233a21bdc019004a027a10ac5bb0bd9084600e809e80c308541088cd706f6100c10880dd0072031c0fb82a7039e1e1c3a98061192d0dee2018215042210fc27080392622318c7138e6105660dec0e744e1a622332c671847b018e037463380470c2110fe06e81f9192d100e10a82112622037462e8dc9197600d42018ce91bc610fc1bd81cf03f231e21bdc64908fe036c1cf80dd03720dec3bf87870f0a200c3b4884108b611748da81030ce619d4261867f02361b14283813f034a1c94357889110f6011c3e381850e7a01c4270443f818e00d406e81f7039e1e1c3a98c7900c3011c097806088070acc6f143298b7617c41ae91f884cb11fc32491c4842b08441328dd683bf03740dc838707120e1456c8ae303be08543bd426587120e1c95682b7051600e413288710f1208a40e7426587120e1c956828b1bf6158c32180e5262200ec13282231cc219d419486e7237235aa194c643051619d436e8039105222243c387dd075e102c72d83278aaa158c3054223870e0e2c11142fb807646e2132c03b04ca00ec23d848d23723882132ce3508ea46e472a422981ba07dc0fc8c76842303740dc8387071207ec2c78265073200e41088dfb01ca4ab432185630aaa0a2c3a4877f0f0e1e043bd87dd231600ec06e858f0e2e1c3c1d683ab0b56102c2eb862b021e05cc37a86030805084e35186728423099498882111996084c23d8ce2842700e41cc80dd0b1e07ec1c4838518ce011c43c87d50fbe1f5c8bd87892316078c3a4916d05f60a2c34d832919710846132803901ba07ec10887490f0e1f7410984930759084e01c80dd03f61d249888e350f0e1f7423e83ac8423099401c839901ba163c0fd931103720e1c1c4838b05160acc140828301a600943218563045235cc71a847d064e07341d687d50ef608441098b30864f0e6406e81b90efe1e1c401877b0fba11742dd85bf075e135c7348e170816349a132c3870712099414592ad1bc60acc65d4267884a349a132c0dd03f64bbc63c878123161e1c3a980dd0b1e07ec1c58385008e00c494340dd81ba099421f83271956081c99e8c7481bb0c9c6c88327087e15d40e380dd081632ac13387490efe1e1c3c087e10ea61f748c58c9b075631e264dc327087e15d46558d49190635fc6de4c838b1a01249984c7f804a0a2208ac1150bd931c60248d6098bf019490685aa84cb367c1328c5f18f210fc6558d491b7a16341938575040e012499981cc98bf09946cf8327087e15d462f829503a1317e193843f0aea037420592f484cb367c62f8cab04ca0c9c21f857501ba102c6a483ab0faa465c6e18c7f18e208b464d8425190601dc2df842d07d9370e3ef87891956367c193843f038e081c133874898bf32ac1328327087e071c06e840b1a9236f46ae822d1bba31e42128267040e370c3a480770b7e10b462f877e9b3f0c9c6c8c0391c01358621683b4887f32ac6a48df901ba1c840cf8d611cb6109421f8e0d07b210b45f84d61864e32ac6b0822d1b21358664b8d9f1bae35fc3ec91d11ac20374205838b070a17b431582569b3f) (ReplayFast.packedGroup 6 0x48ec6314c518c6a3012620c71f0e1a1904056871b1bc2367431a86b91bce1a8c6294c398ade15cc6f04b978b721dea55bc1bb0ade4c7a378c7150e1a48843789221156e2e5c5eace6d0dd239625cbc6e70dca394255bce61244202b4386871b230e1ae455b8e511cb236b43518b25172e41a42a987d3045e35ba5cbcdad033a1c6c1778d4b172e0b2c6c380e50572497c93a4ab78e1a1c6c8c386b9015a2adc6da8c3917aa380c62b4bd589b202b438f870d188239b470d89c917aa35da620c6a308ee310261ccda7187213646d14c399b6e02b438f870d1392356c5eac641045e18d45914ab7831e461c38683970a6e31445ea8db51c062adc6dd847718712ade29b8317156d398666a922119c2339c37187150e1a1bc467080ad0e3e1c34320863518a9397e01f81d69cb7009400b810e9cab141c61b4e4da53645b2725c28b057619cc3518db69c7f037c1384e35885a270a599c355166538ae6c687d68b47168c3bd4e218b1e011c10081e09c2315d48f54dff8ae60eaa6a8cdff24823542701ce390d46369a6fbc5c7044d37b601f92109a07163c2c68ceb99d649046814de38a7214ec2c7858d195a33169208cc49bb7376c35186a11b55376e72386a71b75375e29c853b0b1e16346e1cd35248237026a3c5390a76351c9208df29aab14e429d8d552482380a6d9cd4b248237da6d2c5c70c0936368c585a897f316045fc4d7f90ee20ea68ccc3d0a724b1a66dc4232385273e36e85249387012c2c983b4936b020420440ad8a7214dc73280ad0816376c6e1857d136a384472f84131c96270c293852502ba05cc36e8cdb006e378c3528e2b074a47749048d8d0c8637b2352c6491bf246d2056c0ad1bb519b629c853708ca482400f855d23dd02b673289c3015a19b46eb8db28cdb19b471f870d0e360bcc6d2466d815a00e468c803719b639942be870d0e3612f435b83a70fb621046eb8db30d4a0a943398b770c960ae46c640ad815a14e4336869b244a4b1c71f466d9cca273c3248e210afa0ebc3ed88410cda35fc71a86e51cbd38d636e8e4b084e26fa6bfc4d90dc6384472f84251afd273e732857d075e1f6c42087d50f561f7c29c85371c560e948ee8d8d139e192c3b5857d053e1e2c06c867506ba09c2448c31b112138b62a982269387124c23d89c319b5389e8e087da876f15441db4de385160acc6f14ded853e14dc2138ded0a4a149c6ed86dd02ba15f433a92470f15388629b8c369bdb124c6ed4dbd875e499c5fc49cf9b6a336a4e5c02508c9272629b853b0116174420443e3803a026a056c0ad1c5614dc6f683e30dba14a40b989c51bb611f466d40ad9b6a02b24e1cdb51c5526fe29b8524936b370c20a8e1087c70f8c056ccdb138a36f46ed40ab815602b439e43e387c6272c29b8db51c5626d44e78455139126d638a870d0de50f8e6f684270a6e27346bf8e11136a272c29d8db507c6115471549b599b638846bf8e110a6e14ec7328ddb0926270c1f1c9b507c626fa710c4271bdb388472585371bda2732710cdfb13a9385e29c85371b31383601c92dd075d380607281129bf71c5438686f49bf3491c33a4ded8a0227126f1d2571a3108ee057823a9baf00e401b8d19230e336a6e4c8190fad370e29b853b238536f62498e64939714e44e54db989862dc26dac5390a6e367a6d2c6b92449367e073846499af14e466b924c9b330e948ee4d918d3648926bfc5370a7610062e284009ae71b640ac83469ae30da41ae89989ad701549224d498e6e1afa360c7330d8134fe94d85aa9a530cc41134d278ac6089a690c71309e5346e40587b09a231cdc35b8d0b8e321902682c6a1098d33ce36684f299db171c3034ce9847e4ada66bc69b099d332e349856a9977156c87b4cb98ba2101a65ac4d5194a1cdc3914cab8a4a053c2964ca589aa1a2c2664c9b8b7218d49904c978b1a01241da4c718b1a31c263cc2d503e531d636786f298d3163c9584c678d2e4b12631c3df07952fe601c81d0964f037c14a8271164e07425d9c02501452e762719206967309c43c58b3386ba19d2597c57f0c96073c1378b278f561dfa577c0df0ca21172570c4150b7217c2201c22300c22b8416280611af60a5406e838707120e2c6a784031ab92b861628ae0801f003c1384ae1870e2b845938cb5052a2d1c1998aee964f0e1c1c282ad168e2d441a68ad095c32b8465a84931b292b8614a8ae115de124c597858100720e1c1c28b271cd208c42dc841503a21e0c8e885f115922cc61a88aca965f4c146b94b279ae64c9c70b4aef9a9e32ba570c29501ba0e1c1c4838b08052b163e8887c88070ccc59384031671088e0308cf304460a646904223870e01846798cf90446353c676833307122ce406e838b164e100e0ee8a62844733cc5628ca50446100a3a4c84110a9088e69082230afa00ec1458717070e1c3c199874901a62b8408781730dea2eca570c387070a1b9c6888173142a0da45ce47498666192c13887b10f5a1eac405879b10ce1d22111c03b04451d2633a86dd0dca1b9c68d8d1102e61d248fc8d0504ce135c271845d1a152b1607a82c490e3108c69f477984e21ecc3bc47bd8f561efa3a6cac503ba29323a4c387070a1d2450e8367141d1d261c3838506ca0dc45d2470580761386073810e844711ec2468d0b1a22039c8dc41df8e9a)) (q (ReplayFast.packedGroup 6 0x3382732c56f237509961588264851b0a9c1464e618db2496a449c29f112536e62bc8db89a6b12fc69a4d298b0234a2681c5751a0520ce01a88328d830e1c3604ae18af22b8264dc56f1935392e28191de89bb140c26e4e318706438a6f1c5811bc538460188e1098d3080463443f98a3e0fe243fc51d24691b5e36b887e90f30e6443c48618376218261cc0f51871380e05c91b29be314dc8b94de380720eaa6ebcfb71e1a124c7d54dc38ae6218a6e0c57d075936f627184069b771a5c95542d18d020b426dcc415074d36de0a784f69b4f1c64389865d245936863688da09b47014c1e64da1829e118428f84f69b3b17242044d918a3e11a26c6c04f034536166c28f51052a3c626c2c2ad052e3f326c0c1af016a068a6bbc48d09263e626adc58f03c1355615b81749aa349dc1434d478a7602e40d14d4383820e842ce91709a7b20b44034c478a66311a69ac9d30982311a698c5d10116148c29084069a5f18842b54d2b811213ac2034d29807236f266bc07f044d333e39886b6997f06c41cb4c818c9609ba1d9c42d0765310606d80d91b092cbe01a91ad039d203e407887490670a9c0e741b7836e20cc8f9886091af1104555481387b21332011c0230ae62ab21edc2b11a5d008e0118ceb0de20f6c6958aac87b7204c0118ceb0de231bc55688d71a8e0f6c09889ac91af31bc0118ceb0de200bc38685390e36133c34d8d550d72235c14582b5249a192c66748d78562493446b8c40902735543368c81004633ac378847f074231043368c810a7614e49208c6f004633ac5978209197e204c8f7855120d1204e1cf8c6f004633ac09985370a76005400e9211102641a42a98409155a34f443c85b90faa1dec0de8ccf056a45fa597c39f165e1a6c3508cd6965f31bc09985ad165e212a675c5390a7633aa409c5390a763542011c0230eee204c6da8c80902735541cf8023102631bc6948787165f1f745974d2998de2fde018857517ed2cbe43c8aad8a7214ec6e148138eee14e429d8db51902204c9208d5508f63702409c7771b6a32046aa847b1a69008e29c853b0046204c640847d1b85204e29c853708ca48246aa801f0aba124c8f78dc0804734a46a18d4718de00c410385751ab6073c3bf87850f56200c4208d3125f635dc65f812b0046333c6c08aad10262cbc6aa4aad8a722ab2409c81309313606328826f08b64b4434292f080470b540118d55188236443394d2981b603646948c810cb6333a6bbcc6f040e00c42ba81cf0f0e1f741d68d349ab70acc6aa4d4398de04c410389649a7349c40e74d298a7214dc06980db08d63202620c5390a6e19243258c8123ba333a353c7ab037a1dec13885b31a5104ce353858d0b1e355409986f1055e3102099c58d0b1e355409986a70516161c159829f1882333c69c801522fd34e68f78c791a71333e29c853b199d1a9e3538dd69a5f058c37386a49a07081c0e746a78b1a163c68186a71a57124c6aa46a78b1a163c3538d549a33007c0f94cd7a44a351a353cd03006e16342c786a71a8e14f42a28cd699c314f42a28ce09a0716342c7853d0a8a1bc43bb8c411b6a00e46408d5508f6338692683ad0b4a49a2353cce10b1a163c6aa86a1097a1c6c38686b70d4e271a670c71b097a1c3435b86a71a3133563ec91d10bd133260b981108d4f16342c78d550b1a163c238848b19aa3202099c58d0b1e33246a38ce1190204cc2378dd68267163c2c68cbf02661bc462082051992351c353871b0e1a1afc5584ce1826633566da8776999f36049208d2a826733242c6858f1a8e32fc099871b0e1a1afc35389d2990314e429d8d43248237c2637c5390a7632049208c6e99931c3429c871b198b1ae42674cbf8a7214ec6d092411a5d32de103932299670adc7004cad83f6081c6374c638eee315e15b80e518a300ec0894c418a7214ec68149c980fe08924dac5c70fa5265e2068e0a91ff011c96c48f99b72261a3bbcce70eee338405686f1195232fc620853704ce33241ce8575036e378c01c840d07561f543ef877b0f1216cc2df8cb311fe0abc0e74777815a1bc465485750a6e14ec47c8ce70eee33244e491c31966102c2118cbf045a335401c89968eef1bc465481b7015a15d447c8de319ce31041ce877d2316104431a85a90eee32fa47fc1fb0fa632b247dc5370a7626d247cc5b90b7633244e48cb2906f47a41d546f198721bc49108ce08de330e465f8c390a7614dc67386f1238633242dc839d188202b42b88de3082a20dc47d863511f21dda47dcc390a7614dc67386f12386332420a88370b7217541ce8c41015a15c46f187150e1a18ac3bb86f311f520de61c853b0a6e339c37891c3199216e42ea839d188202b42b88de30e2a1c3441b862b0b52210c379877b11f71b9447d48378a7614dc8e18cc90b720e746f1863511f24a742d446f19872310405685711bc61bc438f870d0816108c2138cc9197e3384320839d0b7218d441b877d0eee363241bc5390a7606e447f8cad085a33123bbc8370eee47443ee85e90cca0e9a620c5390a6e19243258ccf1b3232da61cc6f10a6e05cc61c84270a4d30e637881730a6e149c0568c39230e36d401e840b188231447188e6d08f619241d387db1082392c8bf4c51a30e1c7c38686410e361ae4912870d0e361ae401e80ad0a7214ec6ed8c5107aa) (q (ReplayFast.packedGroup 6 0x3b129e7d035045a40529dfd3bf1cf239f423d8e84a77f4efc249847d1ded4efe775847f1dc54ec623e8ffca75307e49e7539d88364dca5d9c0191765155e2a880d127ae033c910939d0486093431385570c0248842aa871927624c8c9bb93bf275227da9cec0d1019e1804389870b273a1bd27d5cfeb1f56080474753e59d7a07ec74e53e38c9219d29f0cf290402403c91b8f1aa7bf3f9478a847f1fdd4f360fc93cc958b169c56253dd840e1d122abc7130e161bd42ac85570aaa1c8438f920b012602340b9816b058a068c074917505114f6e9db800ca7b32fec26089aea743188484f9384a73b18f42e086070aaa48849a78257242e0c749ce93a0a7af091c12b81ef063a485a8b0d16117cd4f5654d8a9527a7110454953d1a7a208041038fa4a7a33f140fc901ea79f011c3a253cd808e15ec3a2c0310e8a073a052c43101494f2e7f6822b20f54f2601b849323514e5632d9394a78f00d473c53c59f6608b480f53bda77a288a9e1ceb1045a3a329e0d065045a3f5a9ddd3bb143e2bcc1ac8b98a77f27e41b2938114654ef65cf835915f14eee9dd8365069e2b929ddc9f3069a28426c5c3071b154ee660f89b7098a303a562c72d158a0e3a576c7210e3e2866961846493f32bb44fc834d143145868b08bfea76f4e4c4d753b58e5e0e3a0bbc58102ed4ece25c8b54a7631c4c38593a10de94ebe072810ea75b0b4c3dc8238a3bb477431d539d82e6482c9ce53aba752285c1a689f695db0d941a78aeca7530d941a78aea897f4b1c25f89c4a74f023c04a9174a6af489c9ab9218a74b0d345d453a387b24e1c1ef44978cfe125a9d0c52726ce35cc9ced39d05894e7e9cf835106d2285a9cfcbbd069e29129c7c71302a24e3c1a4539da71e0a22562cac50d594e6e8d08c6683c7012c0f15399878212ea3dcc7a70f714e5e2218c2ca72b03c4234536b84e64dac1a25393980213145fa539184ee197271fc64b1c7d4ce6389871926714e3e390871f01d204e29c6ca23173e0d745ed538b893e0f629c4c59507a54e1e1dc84cea70b02e421c4bd78e5a2f5a9c1c033006200bc78a5381888228d205ac0b500ad4dfe2bc841b25b14df66dd8b54a6f716541e55379816a048c02b53758aa24dd29bbcbd7179611045e253758aa618a29b9c57923dd4dc603e807b0345172e2e58224a6df021c0d1536d82ce028a07ec94f01fa261a9b5c19105d94da600a801d01454d9e01d80a3004a043a9b2c3070e4a069426280f90cca362a9b1c03d0be547ae389870b0de6109c37a427b84f647aa9b0c0e525fd4d7e6b98526a6bb15742b186289b1704643408d8aa6b70c2c5bb47bd8f7a0dda4f7c9ef13da0d3c56449ef86c20d2c4f7535985da0bac09190f6a6af055411246b1963e1ac458a53558b8218129a9c14d04e60d129a8c1c1038a0baa9a7c5cb1391392e2998e4b0d8a208e411883ea69b1704303534b80621d147084d2f8c4a34ba9a4c27b06891aae39286650d554d1e1b789f0a68b2c244ba84c516054d0e01d810ea6830e941d084b2a41305ac05144df8d8e051c26f497982623c3237ed20912da25e407e89468d6313144bd46ad8d621bf4356533f829e11a2334c0c50345199e334866715654c9e25c932709654cee0418224a67313ec0c884baa66f19ac5bb53338cce1994534533186d227da924c5212491362e6c586aaa65f009400f80c4a65b049c178411d823a126a904d32d241227b2996c0f701f22b42995c3210d714ca62138608a5530e0434292a925a147ce22a849a9a8f06bc6a3411782320c1c08b91f2a64f0484234532584e64862991c2732432064417842d182320b42990c4f909e6054c90a449d8cfe127298fc119026948ae03e85590aae024c91551a7a34e19d298ec039075d4c56024920d19fd4c468d18128a6171c8438f871905e24c2619c81a2a6031a0418386aea5434a8409a413981da068a08bc11702714bee20a886ca5f305640a88468a5bb049c177529b8072073a354c8770d51180e301877e82ef00e40bb4783a6161e0a934d269163d05de96e8de282771c4c38586f2826f04ec0bb81369a530acc2498d28a2db45b494d83a6a5ef13ec2945247881a491a97ac31b134d4bc602881f2a5df178c2f28bec9fe73fcc7fb8fed08264022974c05521ed496e028925aa5c3178c2f28aa8a5b3011c8f752c58b1e38848c9d1930b554aae02984a707a11d3e3a78064a50f3dcc6bb8fa087c700541f152738616293a938c313149149a62618b18a4cf1054431525fa3a621b292dc2db03e549363e587b725a1491e8798ff6a48b00bc747523b860e0c6c525523581ca0a12916ca4b14b60c1c4aa520da41a0192912c0250135482607d89f4a3e71a043574ff39fe63fa420b8fe29fe7105420f8ff2a3df00cc8f751d5a3aa46da8f7c0650e831d0443151eb829a0d128f4c42321e5477e6bf86aea3bb21dc42f435786ae0d8c1a58af086af2b8c1ab8afea38b293c52e835114992bd603f809e90eb2c44573835115e91ed63da8874a37703a41424aa594b22a942f38ac0a37308d471051ad8f5609c28c2c64b01b209c269fcd3f0755077e6e181df1c4145ce548837113c1438e15a83449e330364640487590ea1aaa736c01d04491cfe1cc873e8d4b11fc3524b278ca22c9a2dec39d0b79084e2b8821287b711e41ed4ce18072) (ReplayFast.packedGroup 6 0x109c05085210c11517e2988c369c3b121c2468e3b1c3a2e74703545d846a0962661c531198539ae23d83ad23b2386272bce4f1c2a21c47174e198a6214cc32484569a3714d42258d1b074d37961f48d758b7e357a69ec17304ca32f217dc6490a6214cc22f80d301b60bec65e4d238a6214cc32484771a4634f422b4d238a621b8c23b851099cb35f48e58d3299871b8c2884459891a124c6fa8705198500fe6ba803f19ca14c42998de5006e106420d840d1cae39ac70c85c510e238dc06d847d08b220243ed83ad0b024884691545b9006205aa22c07b01021e426bacd751bc9398e29a85310b720fa26a9c5350a66354a6bac03f19ca00dc6ba85350fbe1f5c3c487f90892398c31a8e6b2442348c651803f19ca0ab46814833840a20ca6bac3ab0ae6398a01fc03f1bc9145e29a8d74807f00fc6918ca30a6a51146f187df0fae1e243fc844b1cc6031c10385171c2151162068e190832106c72b8e6b007605cc9fe4d759bc6346c22541418a6a511201fcca30066050429a803f08961fe43eb91f7244239aa01fc03f0832103472b8e1902e647920a0c535018e05047318dc30fae1fe422492210c6a39aa28bc1410a2e2f820a0c40b0832050405045178b0200cc29883ab0fb620bc1b5822b06da35d428b855f028305cc72b4073a32201cc10c81410e795166328826ea8af16e41f751c78c3a471c95b54558dca15dc2f551ab888a2daa43ed1ab17cd1e5e3cb887ca8a70e243468722912306a402f88909973022c65c544d80aa5132a28c68b0d71513e00d8027013d51362ce83ce89731a4c25c544ba4ee0a0a4a6c9e300be2532a24cf9b1eea104c7c153378cca4cda329c6570ca61c8a7f2c4771fc9511e2468ff988f63fe2a22cde30892346e3fd87d89903192c06f8c811a36116a375c6c50a021baaa21c1090216484a8edc34501e61b6436984629b5702bc8ed4da99b5636a40d1544183ba1642a1fc6890d0e15aaa1ec5c719ad50ee39c8323197d50e633f84c30d5d127608d84c3093945ae061862722d610eaa1bc7110996333aa1ac3b9257550ce013840680d702e430e87910c3a1ccc320806b04cd272e30e873313961902a18c7330d961c8c366909ea823009420349cb8bea18742ff80b90f22272c6f8909e9397380c2fa861d0bfe0ee405c879100d6272c203406b8e6648f2034c7330c810006035800100d1146624891b728221462a17c57d0f16192c6fc542b8b321c8a333c667285550b623a848d229550ae5bb8ab10cd62b0a9d8c1c1049545ae2b4824a95d3013c1e6434ba2d64ec4568834b15d14ec61af834d168d45ae57b916b16a12d869d8912e959b2d3c5668af306c62c2a5a7d42b169e0d9c5b0542b86be0db45e154298aa2156c30254278392169ca12d00d284708bc7e24b3187960f44027879095932b245988ad4958b0c5c56254218b861812a0fc7130e0e1902083c32f237d04060838005020150761a889de954f0e84553539f862a0bf44c94a7993c22a441ae8a78a71b4e7c9c653f398062efc1b48a2a84cb15dc13252e98b024fca382c1730e092f5e3958bd685a30c1c1684d038062340a13dc6d304f549263669248a5bb1a5c96e527d8b3a4ba21fcc6d507f1467e1d0919e8ef306f43bc4329845e0ca25c7c38b24f92e06313861d04ad0c061808b8f060a0c5c5c04b8f971e0bf45e05269862a0c5c4e34bc7a4d225ea553c5950ad526ee553941d13762f1aa0ec3170636268aa0dc5e92833474c1d350d5882243527d8c1ff040a3ec2a0bd03121f607ec7ed52c782e64d9a4ddc315137534d669a8c3d258e27128f2c42323c91e5622088fc8edf1e543b75415877236eaa09c4731f0e12242378f8ea82320b43ec45058a0a30da5f0c58100722f829d8d14b08fa3e8278bcf1727623c7a78bc47b09263c5aa07cf151e4e07ec7b9524b8afa00dc249924b0ced235e55c88d715454ff604084250145274e18b89d29d4f0ad41784b879d4e4ff410381f920a9165e2cb81ee970b2e1418189a4934f2e1c18189a686032a1454e830114e150365428a9d0632257aa05c273244d2ad62608ab4a81334d455750599d7a07fc74e4a7392c22a1c17f8a729e0f293c4aa831914b53aae82c8f0703fe3aaa82cc20903fa4162a03cefb1d4a07ec74953fb888230ba9dec11b09314eae9d59059201a07e478353aba7563a640fd8eaaa757081c9fd4abfa7564ef2546ca8b13ce0d9452b4967957e2a3418c8966a80b4dd49a6531b80ee4c6a57dc9f915f5500e24684751ded3a9e7538e9503f63c02a00c1b3242d4ffe389870b0de94ff680382011f614f8679481f927c14a0e1d083d897f32fe42c0803925054fb69f6832c9feb15f480745578aae04ea553c961154e0c645434fad9fea08047d653fb9f6a08048064f5f9eb63da423d8f5e8aaf18f42ab53f9858e4ebc15f53f7858e4fb616a82c49f6711ec8d44ea99f663aa474b8e8703fe3a32754d3ed040a07dc75453eda7da3b627d9d3f7041207f41018fb2a7ef4fdc7d482011fb94fde10381f920654fd6206841b1ddd4fce2bc857320193fee78d847d1ff54fc62ba857b0b0244b2823c40d208d4fbe2cb90f68aaf04ec2ab91eb26994fb60fd8ea0a7d7163c0fd9316a7d307ec6ad53e7806646a22abc55702754f5e9eb849308fa43c29ebd0e108fe435a762c6490c96))))) (q (q (q (ReplayFast.packedGroup 6 0x160c67d8dd90aa615b429a8531040e340c3bf8781232e200c8c588071b8a2e7422385ab0a86163c1f88d3300ee1f4c6af4b9d9bb2160c67d8d030efe465c10385530ada14d429893a90e8a34cc00587d31aea0fc2418c457019a00fc2a9856d1062160c67d82af084e2e74587946d045602846af80c70fa631ec9d48d32973b160c67d8dd90aa615b42138b0f045618246af862b25721f4c11a8d3318f607ec96248078aa6201a418c457019a00fc29a8ddf10621fdc22486351bb1145669e8e19013a11fc28a48318aa6465c4018e631b8a201e43882fb1b951fc629986a1098e122c2388cbd173a372a22bc0cd08ae376228ac03b1979115e0668dd1007e15b422b840b083a377c2c18cfb0fe2373c28a8dbf1aa61fac3f08755108631ec0188049040e01942238cfe8a2b31ec2aa88290b0633ec2988bf70efe1e1c40188310dce386428a8dcb02ba201a414c4770922372c9798cbc900f127c2aa8bb324291fc60668dd1007e115c29986a10906131c40b881b10321f8440187fb105a21a46a98e191b7e372c0668dd1081e371420e8ddf04ce13b42a9840b21e610c42c18cfb0102317401f85550ada14d4298852f0fe2145436e86090c5618fc2278723018e12ac94247f18816057428780a30cee00ec1598cbc88af3744298853308ae373c3508483098e206c416946288af15546e885171bbe154c29a85310a6633bc6e5864908ee115c40288070ff21fc441684490a2218ac36e8609084a20a46f28dc499df37446778d010aaa145c6ef8425181d34363f18d531b7d34066e28cef0aaa374428b8ddf0b0633ec2a98d01197a20a43fa8d5e9053335c914945e8feb00d429a853100ee0fac3fa8789105134066e285550aa614d429880e725e611a46df92291aa6335c3f28d5f0fe201dc1f54cef8aaa374428b8ddf0aa614d42988491197a481c9798dbf1aa61f943fd87f1089633bc6e2922907d601dc66b8d5e99df10940638cd9810200ec04f4c9d884a31ae040809e8a2f14d431a8d230892372c3fb87fd0fc220bc6a98cc31b7e12442418cbd25e6373a066c03f0aaa15b466c80cd0a2e31ac01b8c9d083212346e483a70faa308c653c8031c3132762aa856d1c9e334c20d8c271b921fdc3fc8e3b0fc21f5c6a983a71bea11ec9798e2298d7145c2aa856d1cd6060c61183ab23ee10647274c238faa1f5c3f087f91aa6309c7278e2f1bfa10642468e41093e118c29a8533181610a41f98c22984f14d420d86350891145e2b685830a2e106468980390e7e060c6138e3a830714cc24386a103060eb2613c56d007239ac711855525e6334c24982b3075a1f7c3c48d0319251cfe01c8df50b1a354c3f0873f040e324a28bc5830aa615b429a853118d61f543eb87e122f6465c3fc8d530892145c1f083eb07d2000c005806d00ee15246138c9d1ac608943e9823527d234da64ec56d1cd637242a98ca7193a359c11287d3046a4fa46a04ca79ad208943e9823527d2351264ec5550aa64bcc24f84632452089c6b68cb1091a0acc5f085a72351309e29a856d0b0631ac3ea87e11aa637242a985310a66343c6808d0d19de127c1138225245210ec6134c6b9bc60e9c2468d128a2f160c29885171a0232746fa45178ada37242c18ca728ce31ac68684250a2d3436a238d0d1c3247641d345178a6200e46f185171cd61f6c0638e23105e1234a3254678a62343c71d8de30a2e123421287db018e20bca32c51302ba0282635c56d0aaa14d4635849f10c61f5c3fc844b018e1094942c37b242949ae1598d02981714cc6054ca78a62341c7048c9d9bc61234a324c6b893e15542a8853308c6485400f83d307e6302c2468c928283127c23140cd819a00fc2b6814108f639ac70c803310121f6c1d3841b18d6160c64e4141807e336406685550aa615b429a85310282160c2138d0d10e2341c2068dc91a1e329c6808d5319c31f943f087f10faa0fac00183aa994f14cc979849f194e124c6054141807e336427e85530282106c2068e56828313f42b685350a6633846a98dc90282124c8db87d70ff2112431a8e2f1c8237f470ec49f1869372629984870d420e9c0c1cdc9098d05062aa856d0a6a05041d387d70ff2060a670c5530ada14d429887e50fc21fec3f887d508920eac31a800307d6395a0a0c5550a6a05040c1c4490c6a38bc66f8e4125e637f20a0c5550aa615b429a85310fee1fe48cb87d71b860eac00183eb28d638740a08e0525e637aa0a0c55328e9033666c803f038e16140a0840d081615b401c8e6b0aa64a14304862b28e602840ae817328d60acc01c853502f206040c18493075a33843ef87d70ed61e248c587f928ce20cc68185a9089e0334350926aa8e718ac29a80c7089e20043c4856d007239ac2a982af1a0651cca3ac87119154a160a0840d081615b4a39856d007239ac2a98871213e148415791e5191600ec6819285199951ce01c8e6b1c0a0abc6428d030f0e1f741d69471892651be3828cc68283145c0a080c70c56109c30480a128db14c42908c1a99b3336401f546b998e21c4666546982e64a7aa33c4930566040266cc56d0a62326466c8e490832123443194658fb620bca31c6e70a2133662b680331cd638a42aa8e0f240e3364a30c49328bd383e29a84e31c1e103443187d50fae465c3fc8e630896112472e80c70c56) (ReplayFast.packedGroup 6 0xfc0c183e9042614cc6e78dcb0d4211c440f84c6842700fc0c186350ae214d41f886a1042611243fc87ff10a2212c2d485430dca17a2109c1830c6a0fc46a0803f0d420fa42b880cd083a37146e884e310e2158c3f89207103a206465e884910d2122c41085a91a5a33ec2a28d7d007a084c8bb82b51b350fc601f81831b9e0fa631a85710836309c6a08dc90fee1fe43f087d71aa646dc1d38863091a11ec5fb8c8d074e11ec43183e919160e9c2468863093e324c1f5c5310a66108c2718c1687d311ec22c8dee830700fc0c183e91bbe0fac246849308f62e721f5c5711bbe102c6e48e410a660e9c3ea87e11006354c70c8dfd1c3a38ba1f4c183084e0fac2888dd1084a3714205803f0a6a14c428983f10b66158c1f488291a1a1fba1f8c18307d6144401f84271ba2144c23b8dcb092232f4073840b084a3714066853511e2357c1f887ef0fc61fe46a9844b089236fc063862b1052127c302865708ca49241fd929e8a27060c20583eb0a22109421380cd007e144c6e88dc50a6a14c44788d5f07e21fcc3f7882f0ff22422289c4271ba210946e2840b0a6a14c42d985630b86171c1f48d5f0fe61fbc404882f0fc61fe470c85131aa6112c6e5815d1b7e031c24f92f308c632f43fa83fb19f61e7e01e809a8a23109421384bd081600fc2b880cd0a6a14c43cf83a71a361f543ef87db0fae031c3f088030f1220bc3fc8d531c32112431587ed1c1237ac70285130a22127c0ae86dd0c0a50842b18baf08c632141fd926b013600f468347ed8a6a00fc2b8879f074e1f5c3fc84490c561f6c41787d5232e033429883e907e216cc47886051ada1b74288479f8ae21234249847b1c12334c711879f1aa637d4979856311e2324c6b688630fda0fc23cfc5350a6233821f5c183007e102c2b88427084a0fac6e48dd109061e7c01e803b19f6208465e43eb8ae214d42988dcf1c0e38ec246945f074e48a43ea919707d60fc40368df71ad11e7e2b885351b92201c6e28dd1102e206c8cb87fb105a0fc4225879f1abe031c41849098892144431586dd0c0923c629a853119ae2724914843b185520c60ae85f2903f516c70c473f877230d2250c53518490f563fd87e48307207c0c1803f0ae203341ea8e6b007241a468e43d59c5e0f5470a840d0942393c6078493106112862b88dc90a6213f424683a71816308c2308c0c87ab38bc2b883d509fa10642468dc9074e308c605856308c2427a1eac3e11c5e393c72b84e30ac6481ca308cde830700fc06689cb0832103439f8e0907aa171c6b2857109423814a3885711aca128470288f11212060c1d68e070faa1f842338d53093e37aa484c039006e341c93a8cc691e335946c1919d10170ccc5d844a188f639ac70c8039006e20346838cc70f6649d48c48d8287ab31842b8852f0c0e182c39986dd0dda0f54321863d0ca649dc702880b1b050f56303863d0c16181c3998c610ae214bc39183d51c0a39ac0198c8487ab14d41d2890919ca12ac250869307aa23c42b54909874a14cc21b8599095624242b5473f8ae214bc1d185c504ce43cc303860b0c3a1ccc665801b005a00f401d8e6b080650c45f28d6710e2194c689856b0b321cfa6b3c533199a124c61a4d338c7a1c8a405c47b0532386433a880b10dd339629a85331851272e066803f0a6a272c672844b0892031c31586070b8a02842989249183533962b88dc90a6a14c43fb87f90fc2465c3eb8d53075646dc1d3802d0006123423d83eb175e181c5fb8ccba7fa0204879806b013d2fde704946f1c092ebe2b185c51c0a37ac70392f3198d272e01f85711b92033429a85310c1618242d985630b8a18ac22487f70ff21f848cb87d71aa60fa48db83a71bd6381c663847b25e6381240fcddf103e3174066803f0a5e2ebc303860b0e662fdc665861d1396513c67283a304ce37c4329925907b133969248bb5086d332e29a853121e649246154bf78c5614d405080c7089e1fdc40091970f12094495c8d5f07e237149fe803d007631ec67d926b19790fc629a853100ee16fc1f84baf98ba14d4298852f0b66156c2e185c10b8a171c6e28d5f00ee0fc43f787e30ff2354c6df8baf01424da4063844f089618ac20786091ba2033c37783df0f221c8c25283d2975f2ed49248bae976b14d4298853318860ee46154baf8a6a4afc5da83b9162630c41ad8bae976b14cc5da8b1906b6312240fcddf2442207a5f2c6070c16187439986cd0e461a3c665481f807e33ec63d8bf719f6081c018803f0ae214cc3bf87870f021f843a9918b1aa636fc40f8dcf19ca372c24f8be51ad634cc2c780470b56111c0324ce58efe200c70c847708fe37449638cbc903f1e1c40f8cfb007e20844038cbd090611c46e887051b9520862b8848b006a0acc4038817104220643f0878910d2354c41981cf1a5a36fc6cd81fb19c9358e24f84cc84270aac1094d458a8617a26a0c5350822398c2248d378ff21fba623c5350a6630a46238d0f8c3a341639b86409a031cdc34586b699df007c087479f8a621e7a5cece4f1c5e20c63828cde900f14cc682479f8906144a17dc5310a3e2ff2066c0cd05f6376222bccbd0076479217dc03f019a115c41888071bbe154c2088dc510e2372c205808105f6200c4338d3d100a1fe429a86350b0a113c01e879e900f160c67d82af18f6)) (q (ReplayFast.packedGroup 6 0x35721ffc58f0b550ff61c38389056e0a021fdc5bb0be10fc664a83fb1a2a1bc4017844907e202b46e9839907fa15cc6e187d50fbe1f5c3f0875523160ffc641845d004601b40dc873c87ff374c1fd8d150de200bc22480ad040241a4011855307fe10c222ec0ad1ba60ff42b983fb1a2a00f42248c39031e065c8f780c702ea026a1fdc3fb1ba50ff629b853b08b90fee2c0803907f614dc29d83fd039a1e1c3ee83ab08bb102c8e1899688af111458944498a7214ec02380491b6510c647d8e0a87ff10342168dff23ce20d21fdc3fb045635ba1fdce590afe1c540cb82af0462394403f92b90b8e33a411382351a960d1470b8e25015a04cc0fd83fb18c636b43519195262d0fee15783fb0afe0fc401a847f039e2cbc3c2837123810fc606d80d907e10ff6056820719290fee325864907e3361c70b8e2487d7036c23f83c78c9211721d2c3a51eb211ec7a743a5892611f486043a38c0607321d0c73b0c81054e0ab815285f710dc1f8879081ef03dc5b6419f864232fa0c6c3b907d505960ac821308ce05920bcc15902cb1b641a2413597ce24c42238bfe819b0f6426a409d9232111c55c403f826a027401f818d033e0594299873f019a067c09a853305f503360cf8179026a033429983a50742067c0b285330e7d0e8661a8461120a0e8a17dc3eb1869054e0a9802a833f00fc04e81350a6a30940c6c18d1c79059629a8bf102f204d4066803f0a5e0e841d2816508c223cc5fa8d2f074612ac1e281810ad60ff43c88193033e02e427c872312620f1c5ff844717ce0bec43f8c030cca300439c93f2878f14bc36587371806199460043a39a5e10dc21e83fd033212e42b543a18a660e8404e803f074630d21d0c179026a0fac1d087190e2610c496d84b6874305e41fd81990f220ffc090813507d60f1c1d0809d007e38a41d18e1910121f6c04e803f1bb223cc2be83ad005a00aa1fdc13507d60f141d08179019a12dc388868f07e21e441fe88f30ad50fc60c9843309f50fae25a84b303321c6421e43e9a86615aa0c6c4871bb105e62988bfd026a2ed41eb41358a6a14c4299813502f2310c615843b031a127c21b93850c3a09620c6c18d013a00fc1d1ce2908f637620bcc09d007e05e40c6809d007e376464c857d091a383c724421382b2498a0c6c0cd026a084c5fa85350a6230944828c37120e0ee40c6933908c234ba109c5331869063621b8791093e0f140c984fb03031b4436a856a82fb18743c8413582fa04d404e803f1c92376420c848d181d05f60c083f3026a027401f8e490a6a05f46124183817210f20c0c135013a00fc2988c371c9205f62468dd8826b027401f813509c605e664c8dd91c5200cc2be8e6a82cb14cc5fd413588ae05f40c1816502f204d40448423080d05e60c183a3019a00fc29a85310a5e06240c5818d121630ac0bc8181087a12945da83c5186e124c23d8ccd02de14a48f884d483031c6421884ba82f3060c29a85311856062c24f843d0c3a312c0bc8c1b0a4e111c0d7893c82f3060c29a85311856062c24f843d007e10840bc84cb17f905e6389870b0a6230dc62686650de6313a09ac1830a6a14c46158213093e04d40cf8721087904d60c18213272a128c0b284bd013a00fc298852f02f206040d180851b7a30dc2498bfd099627346268665189e148c90c8a3f176e0fa409a82f3060e46fc5ca43e98e0614c437f877110f60d3c3578bd305e6485a109c183013a00fc1f4945e830700fc04e817d09c60fa4109803f019a02740b2817d03060e8c2978c0f120a106c1f58be51cb90fae1c38c65260a018462c880b18b5084e01f809d02ca05f4879818389c614d41f983e9184900a600d8029021d05f604e8dd882cb17342e4818309c60ff425084fd0a6a05942658bf082cb12f404e803f0a6a14bc0be817903021bfc6178665186237c451a89c101f205943b9876d10ee04d4980831917222f2c1c486970e6a1c8a0c1c5c50306027472e418387d6084c0c143eb8a6a14c41fa8c2a87d311ec71442138a62306c2f28b1a830717242e285350a62312c61586410e660fd4292409d807e14c40c1863507d2084c1f883fb18ba0fac20584111b8a02042278dcb0892117c252809d0a220ee41fe8bfc8a23102c29a852f10fa30b426586cb184a25043328c30813b129c0408c5d0a5e47a484f8433077213ac0d18171013a00f463d8cfb098f081c54c445f9b8a175422f91e9086214cc61a8c45188e190433287331891117e29a853308ae0ff461444578a6214cc621444f893e138c6de856308c511261f48635089205cc69e8cbd10ce11fc6534449818e14d422488050ff2113a224ce1908fe115a1f5c3fb07e2084c01f818307d214c429984c71b8a11243fb87fd100621041f58dcb0c92386422f8d3d08fe034c9a18cbc87d7127c1f544498c6a14d422444c78c6a350222cc23f24f90fee01f818307d2374401f818307d210746918dcb0c6a033429a85170892196c40087fd1afa1e244178c7b196e330c67d84911cbe32f21f8c03f03060fa431a853507e237446df841d1aa60f5422443f1807e060c1f48dbf030618d46a0803f07d215c429a839b0b1a354c3f387e50fc21f8c42088090ff6210c224844f0b52102c06383f11b963714040851487e315c46e284e310e24e54a2f85b31afa19840de877c8427) (q (ReplayFast.packedGroup 6 0x225444b820f06a622646a5889b03ba3e9445988c0804f22e400d88af113e1ccc0d8873f188622c422e81bf0382070c014802703ba051c1078fa5289e08c42ff9020828f232c4638531028e11740538383115a2282013c45d014e0bcc1c181c50382009c46588c7117e14c40a38821118a22a4450402786a6117410781bf0382070c1308d4b114a017c74e8e8903f6009a130c45d014e0bcc1c181c503820cac46d8b771146208429881470352017c46c84c3033f046c9514029803622c4014819f04c222fc1a988d284c311740e281c103ba229c45e88a104c2017c74f48a788ba083c1a988a7114522c60e281c3115e489c47448ad8352098c19988a69153130c08d81a900be4a8a453c45d0382070c0ee805f1d39006e00d88c8913f517422e401b803607140e188af244e117410788e8803723240e281c3115e489c4748359003607140e188af244e117447e88b50c2a0d3445488b10052500418e889f116e0bcc45388ad03ba046434093ac91fb07140e188af244e094c6ab88b091cf08d412a48d58ca2330459348d19f6a08ac81048c1837e07040e18e8704563a72459c1bf0382070c11593d0804f07140e18026915f243c46481c503860dc41ad88e9191622ca014d43b005122ae41084ce805307140df832300520af2454c8ab115223041b588ae91530d4c1aa88a8915722f446a83591155227678e82911fa51176468845d04a22274468845d0c3e093c6a988fd119223b422188f706ce243c461c733251d117622e88f7121a23446a9879488bb1174486889d11a2354c22288fc88bb2344126809708ba355c46188b106b2239a6abcd5711520d3c4604d57869a0d94457445d838a070c1a0834303261c4c22e4d538186189c22e413780be04da013cebd06663b2200dc0270036026a311c6230495352e18e8cbe989b1c443848c4d0689350647a809324fd34f624f8d6a9a5b0d141a08d238b9e272268ec201040e3eba407d439101e127268dc23f04ad34560b9808124b9344e2a18cd497fb300c515850717f9318e247847d21d5317638c870b0d6d11ce7c3847318ba318a686c2011e51341e7628ecd0ca23bda238c48708e2445a236c483090211b488e4cfb8a0614346274cf989aa36ea674c253065933969f093be91eb4a0c47a4ce180be4efa66fd3c31db50476342811c99b31cc435c4cd383120e5a666c2f31d51332e34682ee998f3e247b8847b14ed1d06019874082f7115424d817b23ad198e331865f23a9330e38886f4997b19fc4118880997706ac9da411d88aa0472606c1b1029a303265bc30f06362dda653c73b197d32660cb8722992b160494d4c938d1a0baa646c33304e245e48fc4c8b829a0d02642c427014531ee2c08e0c85d309cc17582e90e221f9a632c57924cd07362c081cc8e831d0403341e38b26078a631cf9708fa450a630c7110de5317625e941298b7178c9d54c5985ba07ca626c187072d311e9d586e9170d310e0d89216985f0f6496f48918e56169c4484c2d832206240ba4c29a282447c23d9150984f309c7df9008984f08ac11890948def1ccc37b4c238c3a10da60bc0c31f8530361a383410e0e355465f4c0b84e611225fbc2af1f992f960a4810902e92f7632b846297a7132c6804bcb836205d25dbca4f14ba0d8c5244bb5976a0abc4054bb5976a3c7c14c8f10976b0a5c1588fd4975f1bbc3768722975b09cc1974b9d81121022537c30b05f229ba5cac5c10b861c8a334d3710cd12e461898a64969b0b849844b2f965e3fb42068ff6965f106c2088fe2896f048425b4ad7a7e24ba48f046bf8e721afa4ebc68b0d2e0caa4e6c73518e9272e7bb84831ee1265e4cb8f95090e3e8a4cbc4890926455a110c2250442173c1a24941a3160ffa498c5990d160f4a483c41b120d242e2a482709213506429f49078822443a25bc68b096d21a64348907090e124c7c949079f4212248aa4869857621a2482c4251aad23ee78d82971fa123ce2218bca91e3110c555487f806e0eaa434d0f5090e440a425c64b04e121262b9858f1a7d057e0af80d70209003e199800f043120d630e9388906302e40be482da49e0402414ca51123e017c4ba48218d2e4cb240fce4d1b85206e1dc81829033173427484068117022c2e88224902f194c234480b855a0a547ac46678516199a131c11904c60b42404c22f0be2460c8fc4807a73646fa402cb4d16ae0d3456a480181a611a23fec53924f51fee93b82888feb091487b47f389620f4a3f8c1af02e91fb611f8cbb0fa51f9e0c883448fcb07f410086ae8fc71b4c9a4477d8e7206cc1cb477387724e12308c0470ae618423b6c1ef03da156c736474d8e7232fa0cfc739033d1cfe0a792490a4243940ba8703884a336237fc5230df1020e110808326dd1b5618e92dc84db192c199826c8d7f0c8434686be8da3139423146a39ece11f486f468fa7ae3d7a32dd33314d9180e9ca8c66841b169c106452f81be516228bc5c5080d145698881a28a2715942ac860a8a231444588835115cd14461b3834d175912e69a084b70346039c05944ab8af215cc2be915c894315cc7fa4461862e4bd222fc9d7062a2f7222ec1c3276104e61c4811f0272112634682ec886310c40308d7b1a9e0ccc6ae4431889203741c3838b08621d32224c389070e2b5c218d30719f208c41158ddd260a) (ReplayFast.packedGroup 6 0x331e2589292998b02242034cb591664da2656cd7327290bb613982ec9953160498e4c998ace092a647c23f0115321e028804d034531f60c991bd22d2188421e4c738c922432637c441162531b62be925298730a7c78c4c3389261e2c9018dc097ab059c0d14baf998e2ebc7c7848d1ed92ebe23a84771eed2e5636786f4971f1a3499546ad8b4e0c6c3564b8997122c1c58085e116152e269778be90bce301a011c023193123d601188f491b7008c46d4b4d804634ca5a0c023289519a601186689583008c5ca48178046205a55ac023175d2ab60118b4c8a2b008c28a4a1980464a5a041c023010512e601184b88ff7008c3fd4139804604e24dfc023143125260118d5091ff008c9b846538046194a45dc02328a522ce0118d808d83008c3604777804632d2391c02324ed1c7e011919e8e37008c9604715804622ea386c02325851bc60118b8e8d97008c93c46bb80462d02336c0230d9514ee011921e8a6f008c459410d8046043226cc02323450fc60118f6087db008c39141a38046068a1dac965156a2aba0c7c02311ea0f3a099c5490a8a0fb400583b4815b152433a402387e2063c3bb866d190e371c6848581015a04cc01182071a062f843a28781088e4b921f8c4d907e214dc29d8cda8cdb02b4099818f0d7631b467e80330cda10342b983ab0faa1f5c3f0917b232e462c3788445085a16ac5ea8cea8de3063c6368133192e4c6c6758cf117aa388403f8e65046a4adc68f46bb8266063c3bb85750d76103401c83ab17c21f541038bd5195a1f848cb8c6f085a0ed498d80410fda31ca35dc57502661ddc26c83f10a7631f435d82071a061e048c58e650b5637842228447084e302235dc18f0eee31f467e802327b919b62b98133081a063c6e180230faa47bc3f0820717aa358467545398f02462c67f41a1849e0cb20cec031262d065e01881f911fd063e3788539031e065c61c84cf1a6a33446698e47191e00bc05685711bb6082490789c71be611fc3368e1e832f1bc4386871b0d71063e378870d0a721c6c66286f1034206743868539031e065c38d86bb1a6a36a2378c6f1244202b426c83f10e3e1c54386853b1bc231f43798de70dca26fc21186411b8e18d45608aad18651bc691086f10e2a1c343798c390eee13641f885390a6e14a4292815d0816075483482b50aaa25242318d5f09262e2255bc649156d2ab6100842d155926fe26c89bf07e11dde6b38ca91a4a0ab43bb8d9719ce039414584d925fe0fc2654cd670eee0a2c26c83f1055e0ac467a93611951359e14581d499930094113477785160a5c26c83f119921dda6b2c22d07f5334e0d0819d031e065c66948d586662352416c0371059357e01b810524060ea26aec6750a9247d2697c29f285d334e6d48c8f025e3342627cd2f18492f560ed8cad040231b226cc70d0e2a13f437a84d9189e2f5461f4c4f8a6e33ec62785011489313e29b8c4d99f628fa620c5010a0629142ff8a4097ab136451b85371ca9252629c853701a611946204895802e009408944d9912a13f40c7819702ea36d426c8949187e1b9c71c49499b9a123471c44d9912a252429b8c4d186e136462786e717a9313e3738e1a989b11dc23a8de697ab13f429d890517a9252629c85371892313c22a8c3e912b13f46fd48878ac615543034023808e01240114211802a0842442c4690d921bd2114c22911291f1e6b8894906a2252a0bdc8870f8e2214408817a85db0c74626936b05da1c1c6694d578e72334c2244d338c7e34ca6a5c5f70bfa15aa6a4c5f90c02232a697c4451875345e4b28abb098a2aba64cc3850e76194a605c25310e52c9e93e8dba921f192c2bb86e50b7619d443391910f56003a486c0db08fa116a47ec57d091a107c3718e2710d923e66b9828890a7214c10943498d860d22159c2b31e8d23de58a897b09822c6247ac0531b1923b60a687f091d71cd491e48e9818200aa473d27d08765132472c4451231238e36686f291bf01f49b645b1a5aa47a410945af8e321c2c35c453d8b6214f42d748db8b2a50aa0c0c8f50301054e47a815291b323d494048d391ea49fa465c8f5287d232647a9442918f23d493248c591ea4e9a460c8f51a5d22fe47a8da6816723d405948bd91ea4b2245dc8f5205d223e47a888e916f23d492148b591ea4632459c8f523e122c647a91ae915f23d48b848ad91ea45d2306c8f50c1900ae47a802a8ad723d42b548a991f22dda453c6e30a7d22961f98028914715e403148a181b2192c3bc489fa7a24f94744489b9a020cb244cd3cf1f51225e410832c912b037468b81ff19ed20ce34584cb1a911fce0ca8c988907133c1ee4471890611c2136c29904d9073601c81cc8f2b0c7c605473f8b321fca368c6570da112862c084a08b7b15d441943fd81ca0ff22b3c8f5046a11749094561a742060a299c2072695141629992a8898706ec2de43e98a161412130cf0302623e6a013c5790bd1006e0e281c3115e489c464801b069a23a200dc8ed11ea009c00d8097119222bc0e281c3244e11742b381bf0ab215940e0856104a61cd430388e921ca083c1a983e911be155c01488d7028e4f4446088af0e6a232400d81c50386489c22e88eb11760d4c0ee88e31a9623920a3c79511ed00a605c8790804f117447388b1115e227c399801b08ba06fc0e081c3004e)))) (q (q (ReplayFast.packedGroup 6 0x41a43158e030c3203441ea81330ada155c6b88a29203646bc83841338b1a41a42b681d507b24d3c11780c71f7a04cc21688ee9f7b155c51443d587b24d3c1ea822f20fd0f560ea8557269e1c841ea8e0ba7de467c64343d583aa155c11780c7203e41e420d83d5210a28a68798a1f812e287a37dcaad0c8209449a78fbd018e18ac556864104a24d3c70582531c06186451493ef003a1c840688c871d120f6437d90f31b3a025c0ac93ba8df735c48e086fa9c1709445568641269e377e1189422945328a49a780c71c1647048c182011bbe3eee1178fbaa307031c8e08fa49c174d3c7444a29a69e4f1470580c7145208b4a114a299f8a28a483c4e9f8072163c74f50818aae0cba74fc1fb1a7d1d16115908086034034115909880c70f64024874503aa41a42a8856d0aa6018c74f830103de437c8c4903480c744b4880806308161034879913a8e8b2b5c3a2900d1fbe460c7f64745809245e488082030e8a2a741868a84a3af08ac74c51d584563afa8e0c57522f133e667c84d2a35f00cc62f4fbd846208bc7de413387363adc21685b9082204ca556c25104a61c1c39987370e121c3c55651a9868e2e628d1c2b506862e62744c231045e3a228cec4d926852ab6556919ca31308046ef4e9fa3123a7a8cfca1f029a2e628cec3d92319465646289ba955b03440678aad25ce0f64197832d26a6287a8bcc03122f12ab64e4855b1bea4b9c5568ea907b22a627d6c03118bd2ab60f78aad26b1317e1008c5e9ae310446b84e919f5a3a428c6cb99257e287a8c4c2731731460e1048ddea2f3081c98a442d9d6e10b475a51778b0207e496c5091845642428bac22b184e106483d5047a08e410a8b9d3f51dd134de216844d1a6e4c6a513c31b062a289a8b8c8ad06590f5671a842d07a91cfe0688d5111ea1cfa031d1ef00c62f0618d83151781445e20592469f4b08bc7d2506d8af21234371941aa02708ac8364a29808e07e49ce4a1da0262874507835b1451439634b84ce93a7173c1f649a593a626927c3c38706723e1a860c33b1bf135a647a8d690345428634b812705de0ad4410509587960f34134c55104d1419e29388e30a5925a6410944d1b75255e4ab895d061a25a2817d00104123a4a114cea9045214ec0f7501d824e1a5c13982f0979307940154a1d869a0d9c50e4b9b8f8e254a288c51117360d6c5e440b3973202cc1a2501386ca0dc41ac8ba49fef127c2354b999fee2f0c1ad8b98a0131ccc3794ff786ce0d345d540b3969e287c13c81af012602cc38d4ff58e460b127e9c35f06d60db45144fcd8cb20afa7e4c5f50bf622bc7434fc38d1604a27dfce0d05e13c0e1838313167d104e7778f0308263ba27dac72b0d5d3ebe23989c49f5312147ce48df8076237a7cbc8cb0d6d144e04b808d0a2623627cacac10c093e2604688d89f0f068c0748cfc9ec32b0436d4f5f91fe028a2b2c6010bf238322acc5650ab218126fec01d1bf93d3e25284d29e8f23d41e94f198ca64852762c3f70f213aee25284ce97432e8421981a2971f1ce45c74e9fa0d215449ac4e9d990e07b2743ce0d07d939b67f08fc9053e3c4a735c0931b35398e73183d885373f7c14d8f669cc70f7c26593889cbf1a3418f8cd89cbb1cc445d4e598c3e08d422e838b0e6e232c1f64e57897a4df272ac53b03e539461f6853b1c1a07ca727c2dd07d939362498f1a9c93123c24990969c8f37fc8ad4e41891e2eba71ecbaf092629da71dc0f3005538e63fe86930ad538be26a9451099938a62aa84629c4b0efc2cf4e23807a2bd270fc61f046a11741c585fb0a6d38763298e1b8e1a48524ecc5e713b1386670c848f0922438270cd0db092643fa70bc48d1ec538562498491223d1216244848b090a44aa707c8db079d383634a86910ad5382e75e822d1d2d13e60a984f89c1312949204e078b9a0fb214dc29b214138162a98cd69bff124c24891289bfb00940944dfb8e4645ba254c4a9025137e635986b507d937d64e48df38aa641a26f7c4a50d3137ae1b889aa998f155c9aa4ba180a6331a512ca2506b22e826f3c0610ff537966fc8104941b0dc45064de19d7e41ec84c90811bbf00cc2b993149bbb232c35c4ddba0ce10348324dd995822ad43054dd387b2129c1ef4dcf9d7610647594dcd9b4e1c4466c4dcb8d9e369a6e4c07f0441371e03e809a9b7f405c74e8f212046404c80e80331b7d37162c18da49b7f058c6194c598b3631626dac48f1abd36ce75b8ebb08263aca6d6c1db01ba1c8c1718ac10ad536a603e92089b4f1cc43794d9b83e6234c45681a29b2f234c3f84d8d8326062c0ba4d6d8e221c1c35c4a1f9b1a35b450f4d8d86ce0d945184d8782e205ac0d14d838d822e0c2924d819b020d9c1b28a3a9b032f441b88a20826711343fb87e1232e04cc3bd4d7d80fe17442b485b1081135ee9f6832e9aeb45cc1b2836713d535c62168c9707ab0f542264d6fa1d20f6229bc8cb0a6d35b61b88bc29ad3129c1e64d3f8ae634fa62fc0470b1e317a6b3c8ff013d3586072802a9aa3034406781a29a67064c0cc80f29a4b183425d4d1f82a613da684c01f08d513ce0c084f299ff03a40944cfd8e460a1267ac2af052a4302678c4f10b9a1022277c4ef0fe533ae19f8226901316ec4044ce7830213e266dc6cd02b5334e047802a82ab0554668c1510055) (ReplayFast.packedGroup 6 0x1b040308253274a2efa059c06304a20edc0f780b31d5201841298c4c81670184129801b0446065438b819b0165088e03183b704a60cb4192825103de018431e85371bf21acc06780d10036018c11193670a261332111c0cf01a2018c31f863d04a6006c26682230a27170c305808d0126144c3068ac30169313654f8367150914de031863f04a60cb41928d010d6e1c4403182512572018412985371816237c8d44c0b858a2df623384728a6f360495f8c4c84472a641628a1d1b0209e45c1881719c9018603080630a6e18fc38b86f5258e100a0e5cd59045633da030c0630a6e031c129832700c2037431f862b0862072c5be8c91181631dc62f8db080c30cb4192828b0d3603741ef83d90862072c201822300c22df497993a9194232246838fb293ff0cf407682888cab0d341b289fe8a6f35c4685806304a2094c00d83df07b249f47548dcf0e1e17ec2fa863f0c7a006c29b88af116e0fb432a935722c6298c1a68a649b9f17ec2fa863f1bb935c60318d0b04a20edc0f78ea904a60f7c1ec8d7101a2033c26783c10a2635d2561c053196a4da438d8ac29ae3018c1ec8d0b04a20edc0f78ea90c7e18f441988ef01a2033c37d82c71ada35c41a3815119fa0d0a6b8cb4122c629aa685c0630c7a094c00d832d064a342c2fa85fb11962f4c5a68ab507b2034406786fb058a48fc5f28bb29a17094c196806304a20edc6858bd311de0f62685c253064a0cb403183b70c7e18f41ef83d9099637e406880cf0df60b14685883107a6007c47a9369029a1fea685c327120a020440c928b1ae2006468546938b1e1a4a6dfc389115a00ac0d180ed05e114de2fd85f50c7e18f400d8537115e22dc19683ed0caa0afa6b8c51711f20b1269bc63f05ae0b6413981a315822d340a986da9a170c9c00d85c517a60b1467f84671a16068c1c38717051213dca084d0b82a633125c5ca9106062e2a674ced721f6081c7ed4cdf80363772626cc3f06b62ec2620c81124c1306e4b28a8b05fe29d25d6c4d9021d2b0e0a791fc935326a46208c4c935330fc4d48c36955b306c6078503146528a65518aaf0a16279a4d4c507188228da477d1c7256e00741e947219ba6133a387c3bf099d1bee46f88f50a291a4e2b98e2b074d179e65b85e706120c444d445e78bce2dda336c6930b3d186e3498e248bcf0c6c18b898281070e1c0d140638c56031c128825300c649f430c80d10cda020c39b91a50c821c4c30d934f0e420754834870f0aae15b435c9187056a0d0c2f38a1d012e46f40b5851122e6411ca24802f18be4604206913a8bcf287404b91bd02d6179c11786fb0a211c8612880830e6e19049a7861b0e26469433680d100c649f4129862b0de61c4c0638ad70e1e1c8404b92bf237a059c0b588ef15861442477c8991d12377c9c18c5e8e431c849d58d748e4322647448ddf040235d2387c8f51cc6063a37dcdcf1b7e080448345e78a22179c548834d150519b638787210c81020e30c825100c649f4129866d065a0cbc04181bf20d200f447790a10aa2014c8b883d3060320d4a22408384a619b4197828b065a0b24041825100c649f431586fb27561d1418088d10b1e31a48bd877f1086340c2d5857120211d168ea8e988df7094c336832d0592020c128806324fa18ac37d87450ade2264100858f232631a244cc2311f491d1637d82530cda0cbc145808304a2018c93e80c7278a4f34a1146fb81063a22336c0830c320944031927d0c56031c33681bf20d200f42a8856d0df6302c3a28a288df74b7417788c700a6020441883d28cdb020c128806324fa094c31580c71d522ab437d887325ba502444c8301099e19b2561d1751fe519b6801866d20a122662678efc8df7337c7ef86fb11312ab6128806324fa3aa430c8253155a006c43992dd05de465402985e7106a19043998a9115860c644b54aad84a2018c93e8ea90106031c66f8899008e4e749e04a29a06a440476d91af21bd23be7538ce88e8b1d14477822f202a46bc83248ef845e41aa3a2c22f1d611bee880866d8aea3eb2041c0d1019e1864128806324fa094c6a789c925ce37d433686fb00a6020c38d832d0e891bee37d82511392156c067807f252a353c068861900c649f412983d31ba623bc041832c91df09446a781c300fe27242ad80cf252a018c1e980d111b218643368df524fa094c3a2cea91ae91bee12889c90c32353c2ad80cf00fe4a546fa80d100c649f412983cf00a6020c1968ea9153118663848d0a885b005400e91c903ad0f562ad83d28107020c099c2ef175a0bc2031c25304a22ab43208713269e04cc03183d51fe207541ec855723190f569a7874480c704cc556864104a24d3c06886190e26380c129862b018e0f540ea83d90aae10b437d91a30e3216bc03146fb818e3ba47de93f51a6e3bba216c1d50aae4d3c39080c71d7e378484c82011c1640821eac133155a190412886191c0618ac06386fb07aa47047f6911708590f569a78ad707aa08ac80646fba69e2b5c8eb83d5818e3f1c75f9179213104ce556864104a2034430c8e0304a618ac06386fb03aa0f642ab83d5026608bc834856d269e1c8475a906f0066317c7059018826708bc1288253155a190437d80d103aa155c1ec87211c1604ca216cdc30fae1fe42284133818e09441298aad0c824d3c37d81d507b2)) (q (ReplayFast.packedGroup 6 0x30726b8c7110e0e1ada460c7190e2619744604a7388ea450a3a8c75114e528863988f96942b285451d835114412aae2aa860491cb2ae44728aaa97d7230421e4a9395262fac2d38be893432684a064d65a25e12448934d598e2204ca609d1ff04c530466098aa10b4e30424f7c2ad052a3d520cec2070339243e14c890e82f714040bd46558caa27ba207cfd3081d19561af86549aaf122c70a4d4b8bea387a663c061198d30ce01b8c329a8315ec6b24d2f892634ba69bc735172934761908d569a2b006c6a549ff8846345229dc65913fd098e0ed853a83770e041314073837601ca685c15123b5340610092c4917b4d4445e450f887649f2284c50f0a12291267bc50f146d322615682af1ed12f6606281a2950b05c42144a4b94963c1a4e5c41b081a439a4c8c5bb150912062408990890b2f6424289ca97b3447c89284911edd2a265448c889323121c7d447518ea22642558c2af05323f3a4e3cbdb178a14245e649a5934a271a3a4c7490bd52a2e23c8e4122392a2620c841d21bd278618c89e092c72ac4544831912c526964d2831506362f624e3ca8b15760c644b248c7a6a2231a189c313179d0c36186830b138d324625e93b2991343f420d90da934703b40d1499193460bf44c84c778e6e1ae253ccc7714f20da41a78a8298ef27aca0e89e08a1f142c2878c3e988309e41a04b4f957a2a2c1b489e695ff30841b48a3295fb30fc5d8835117992b562018ff495930cec1624ac791c6056a53bca771c7a48e45d748b78e1a205a3fec5fb0e6622dc45787fc941738e41f6425195aa094456549ed86ae2b223e7c7cf12e5103e207934715fd25fe5058af884d307bc13481ec92df187c2cb4947990e43da46cc08d012600aa419c4111dc11cb64a389728df7053c37d449d824a3e221e1c31505fa25ba030c06115f9094e184831716ed09461b489ec80d71b341f6406180c22c14129806115f201ac1e1806104a6292c1288b1f158e25ec24e872d03564a641c78b130f92185c05787a3047a076c0ee92dd15b901ae030825300d62be2394d2211d5101ae1e1806100361ca40358a0b0f73373c6e64729862a25ea035c3c310661cdc03082510e5201ac0e58ac716322b7458981dd0f724b42394c3c30e6e072c1e1883304a20184563897b16322c8456e81ab0e520774926838e8787094c03083c315f11f3e4bf835112e10f0e1e188d918ee094c19687cf065e094426a8b4e97a70d445754b4f9b76280493e82b513f923661e187cf11b2094c1968697065e2d3c2ab86c1157d2d3e1e187cf11b2018450548d984a60cb41c4801b035e033c04688d913530f041ec47e58212042c01547cf87860bcc24ec9a904a2018458f8ac712f62c643e7872d035619fc1c787cb0f92204443b87a3093a1f941d88dab1c062c4a4fed4071a3a413c0fc90008f9f2c7c4bd8b190e5a06ac08d87ce928f25fc1b489468df706543f9814d1ec1103e1b1836113f90f0e5a7806104a232445638c8917a60f641ef86b300c225ec58c825315f206ac39b83b118822c841e1941f0de50f0e128927d0036094c31e8b4d0bfe1b042fd8ab5115e2afc1e181af019e103c37d81ea98830bcc1b1872915a60e3c18f87cb18822b72648c4bd00c2340447b4c89871203740ee8adc98ef01849a24bc1a4fa0f625a7c06116092c9e1ef8b0495fb018452b4ac38bee17f46ee4a858af250642f64a4f9fb243d41038ed49497292c57e831512f9292e18b831b12e51e0e3c181d085ff293c4aa82ff14951ee63dc8daa943f076c0f7853b81ba14ea1e5cda324fa4b4c1e54a0ba6622c82500cb27104126a60308bc680c7140458d406180c2488403149a19782268418b89b092d7127c84a4831a0560804767406184a6018c03085ff1062287a477c1db01ba03446a888c51d3920c603180610bfe0944129862b012e109c95c83d924fa35d450e8b871ae626a229bc15309e914567e98a0106ce282a289c8d30a290b7e748822b27a23ada0f5c01b1a8205d2059c35914010186030838900c618fc31e825104a6006c05985f50bf63f2470686c1169a2ad493686cd04ce144c54c8be72776023404988ad1aa235040f582df170d144e05980610712018c2fa801b0bf6383406780d10c7a0944360863f1f92094c1ec927d07862afc207c08d012636fa16fc419081e3f8c1159070816702cc030825104a6467c5a78b9904e634b2114c273068102ce031801b0c7e01841db80b30396094c1ec825124fa3aa496e88ef019e03441c48d75011a024c4568d510e3605ac0a7851104ce2aec1148a8b06320d9c4b542299bb608ac7eb84191fb5072e34686b8833751141e940b387b20f7c030825303360cbc031825124fa033c0688327076e01841c4863f0c7a006c0e58b4d1582182c56180b305e2208416283d30076511445640b3819e03441c482530036018c13980b31a6d072e1c482df05b2088c6a8419b819e0344128927d00c60edc1c4863f0c7a094c00d86b31bf2132c560860b15860f4c418944504ce36fc5c180b381262872030c19b00c602cc2fa80610c7e0944129801b2572034481e81cb1b9e144c754822903da3a7400f88df247e0af48b18b5c8a2740f45388a8512be2a740d5872d071e1f2c3db82d104be4d5c1a68a7a8447237c162419b80c602cc31e85f5003617ec129832d1196) (q (ReplayFast.packedGroup 6 0x127c76a868f155d02ee2058a85007a075463f870b0e661cec12a80bb07b2095c006801b0c5620c44cf84cf286a0f0424f8e0d1daa22c4347899108593836418809108160a2c0ae83d9286a0f0424f8ed5005622c434780d3085a357c5e7c22f1ecd2a1663f870b0e661cec12a80bb07b200340308ea9150a3ecc9c38bce950b1cec12a801b150a133a6bec36d06ce2992542c257286a0f0424f8fad1163024404c82411afa2a1445840bb80c237a49b1879f0176092a6f4cea9169d31fe0068c7f099d34fe10f8d751c1a0cec1754c7fa5ba3ee4439824f00c232fc320934f283e095c07183970276061c1a38c7f1d5225f46f48abc9a270eac6898d3e9f7b4d3c3204fb9a5ba01847dc8e2a9f670dec1258567007a3eca7dcc25700c2093c1cb8cbf030e038ca0f8641269e0d1c63f8fb39d523eb64c98a5698ff41a40ea879f0aaa31fc1604eb5834e24426f4c37106b6277a4bec97d245933568e9802691e323c45514cd186e22772351c6a321dd31ae01980391d192f3e55185ef0f8d264e6688992973715e466a91f693971f1c01e8c6a93573ad44d5835b1331267e76d90350402440208ac57b022a07424b1c96324d2271418d8bce9313194c2314977857e37a4163491980760b1a479c8f317890c3e9ec8bf485eb0c3c17a898891e323c448c44c596ee13144c347c79396435486f41e78f8e2e6c4d5834f133d066e87481e7024e066c45645e194b229742f08a5292432484529805f12ed3ea69b28a9c928f098c4a34f6182e6028277dc0e905093a9639d91a4996f079412a4b278782015a006c00d164d293e7ee931321b92896100903493070254669497d944a19dc4be41f59c1a0bba0eccced269a092a006c983001a0f7c9108a4f153100367d28bd713063ea4834800d0aa2076465b81f51ec23a94104822f1d713a96117908e996f3bec65b8ea49f53260c5278fa587be2a627c9c6271e2d2f5e35e8bd69df707fc0fe8efa996f08240fe904e97af32dc4c190690aa200345eb83df1342018439d824f197e0f8c87b4f61a2a6082477e4bd7996e0f7c4c19069001a488430c89a10e760e5c0c48c01135e0bbc183831b14e1293e5eb8a4e996f260c1ef8f61134a32da7b0c3df03b201844c1828b0e7632fc050840b135e3d84600831b15313d867ec90d9149e2f8217cc2f90462424217cc2f920053c5e061824a8d2b4b740cc91cd0d2a0bba783c24b04a93bbe11f876d04aa0bb49734677863619da76ac03b01c60424048802a906320c486e4eb7a876095275ac367069a267a3b6c23f0ed93a9e1f688db0d3133be00a8cee9cb71df412a4d7784aa097405b824a9a374aec12c4cd1845e08c47dc4b3b8ae615e488049bd806600dc73b49b99372178c4de442da0d63ac4100901483eb48bc68d823f05da10b40fa4a6f84ae038e9a18e5b01c603846a8929e9327404c7ef4671807617cc12b8670931f03a4144498d80fe028a4c1c6bd07be4eda33bc305132519c606880cf2339150633b85410ce1143e28792409303093c93e43f1819e0fc217aca6f05e9172e03f84b58486172a0ecc3df03b10c3e4c6830f13060bf44c0430f862a0c0c59d42f9845e3f0217bccd105f20bdc187898e896746c487484b3096a166c9784cb7949e2a6212bc38504ad2f5e8178203040a3bea52dc63515350c4652d8cb712fa0c444b642f992be0be453849b1816e4cea0ecc6bd13622f5c9ed81d897af2d744d886bd276e2f5a4d8c6bd1aee2a6465b83111361334659e89850606299a5ebcfd9055e43e24abc0e9050d0c263be874d014103b6076830912ad2a969708aa497a3111c494421d86860d1410e8cd09557346c991438fa76a0e3c5eb8c5284af0e2c12ac25704a90d8e1b18c3e890312042424a158ad210ea496c563155510fe4968a15087e2f42748d23f0de935362239396925b353450a48f391e624b2743cf1727bd34e62c78d389c8317fc12e4c4998aa250c2228c3093ab312426089d487d30fa451b4e3d888230925b5c44116d538e641a86409c570954902825c95ef2bdc607425780c2095a712ce25055e0a548594e259fde0a647e54af7983213044db49f59b022c5c57b836913e9387e3139388975f32e421d47e784e61f9c09943d588760f5257dc43b24812b7e0a984fa9517180c2674a25a4760c0c56f49a3806e4942074c0e9134527e64fc8a2515f5186e30d88ae94ef10a421e8b9c92bb29dc5d7849115151ade34686b692b3386c23942f592b20bd44ae4e1594a22c242d38b0694df0c3c5374c45988a30ea277c4ef116d03b6565896d062a2922041c0ed01d2020c1414e0796ee299c2d38b5e92e72e442034309861e0c244b9498d861e0c2417b898c94b7296c93889549aef2ddc535831b130d35969438d771ac901ae39a806a9723172470345cd8b9217346fc446589c61192547cb75235624a24abd27312a9179e2f38957151e0c649ad4a8f97222a3a705ce5d0649380e45d8e5496af0dc41b28b5692631c6401489309bc310ec4724ddb89822dc26dfc3890d1a2b026d8cccf0c1135de9438d77091e45626d5c7311bb9368e39886f49aeb0e247434967a64e34d2230c17919710f0e2ab8ab485ff0f0c17f445f92ce118422f43c387862b6418189729593173c5648226988b27442608c44981344847c9849322a924de49b8c09088a) (ReplayFast.packedGroup 6 0x53c6734249849207b2250c57f09423fbc2b88fea9fc715cc8b64fdd817a10f21c3c387050106060a981809d8b00ac05e8ec49ab31484133494384e635641a143cb90420f2a429c3b908810a0e4298282927b24ec4a185011279144e08585129fb7186c5054fd9976a2d6257dcafb07b106de0db910c9faf00cc01b8e6e9fa70f0c3778cc49fa3119c61482c489ff45c47df832c87d313fc1f44fcb887210dc06093ee99cf486c6cf855d19cd2f6664382db17b124de24f92408883110449b4fc1912a044c45680e505e13e9e16b82d91d5b0cf43f981a29b4336841578db39e1207e482d4da1855e353610381fb1d5927067e58db3053236847d382011fa124fe0fd8e70878b0f146dd49399222270422289d08883353449c8441127d027604e8aa291d33f041f640bd817a23a213fc27f244d3f3e21e80bd0a2d1fee07487fa99871c246614fcd878a19b27e5cdb31bb53f261c4824505b63f1e0b7816903453d1e19084d4995732ac7a34fc184c618a27dcd3d11d653ede761902503f23f2a7d9cea303f63b9a7d6c72b23ba3ed27d4c2c5195a11ca44bc2b7112d3c5e87481f11ae90e8e2c783a29e0f4ab48b78e898cb24afa19ec1a3067a255a731c8ad05e1336e3668bdc8aff12842bf8575225d186e389861a9827304c87b4aad99b62ab26d9c295055e3b3410390d099b736cc66d4e2d840e28fa67acb87147e257c1038cf49c333bd4556820714e530a6329921a92bf50b4614446f94e22a7c4f18fa912bd11b6236846e99b73f947f74c29a23211dc8974aada0163fe47f44a73a2b2449c23d9144947f500c77184771dd511b62368a3f091a336a51fc46d14e644921f4c3e9155926b64d68a9700be24ba1b1c3631799142e8d88d3488e335cc9ca850a88df30a4238912b08de451a285c3430682195c97c44ff955a13fc2858a3e89eb053c27a48ab91560cb270bca450a0228fa6f4d33d1bd133de67b8c0e9c1b1b3c5a04def995a2572277d27d03de3a742cb859b0322064c27784ba9bd74e546b991a09bd307bc74e853b04c533d66d98fe51bb511d614a8cf5055e11d48594ddb9d36403c1008fb69b67123423a8ffc9b433a6c14c8e8a94ff2acc1ae8a7e9afb3c6c158900e83c7466c0f14ab19562402c14a90cc97ef35f414c8bf69afb431c14a9004946b290448a84451469331638887190e3a282a142c5c51989020e04182849a9f4aec8748f9299d73e4c8748c1699b711dc88a4cad995a4c3a5e8cbd116c92dee9ca82c49697169c88c4a0994122dec1ae8b4a98bb317467e8bb499ab2db46ed898697a32f445ba4951862e2542365c16d1acd17b636585ec999307bc13186cf03b603740f781ed1d3a098c00e801f19b5324e1018209200d2eae1ac837117552d865b092371f1611ec7b94c7f810e33aa19dc5cf067633243fd46678032009471681d68303060427d465b8cce196c5bb4c4d8ace09525dbc2351a012e6628689e6944725fc5cc8bdb06e2288a5ccc36706ca29121fcc3f91b4215aa572d30f0db24e52561c8af0de52aa647a81a3031e02f40154a65a4be14fa4e9ca6514da0da44ee49cb8032489248cc8ff253d22c64588cd5129522c61b28dea86a31294753430997322bcc57283511615072e6268a50817702ec39b81cb1162246405d89cb00360bd439b8ac30611272e48c88b101760bd439b8cbf00c20f8c39b8641234a398c17b48b19162246492b88b113a6018420589ca916302ec00d88b11b9e02ec55488b193a6246405d88b108160c224e9c9d31232495c63f49d38176006c4e98dcf01762aa44e9c91913a622c675488b093a702ec00d87b913a52aa66b6900893a702ec39b8cbf1d5210cc4e98a5306da2aa24e9c0bb0e6e1ae42d786870d12345468280ba9233246405d8c930e6e1a34665818904e616bc0cc839713a63c1a48cc257123125de2d78640923331fc03080bb0e6e16bca288d6d0d721a1c3448d1501420dec48c92bf12ee1fec01e82c1013e05b45db49199c46246269fcb2117b60d345de4cd586ce254a668c1790a49104e0978db3045e104a63fc0bb0b5e34124f9c9f306ba2b923a2ce890e892f5e7e68976822b16ec08a4bb79bfa23fa548ccd510d90ea63ea83a8950b38647ad8e171ed1274e6a789d319ad264630e944490eb135400640bb817613545eb46cba3a60eaa0fed059041207f480f4511810a068a219ca4919a229b205dc43301761444030840b06f602841ec83df0c7e18f400d825524423aa44c885fb10ea1b2c78b88f08d9750f469f92b5029a1b2c14248758bf617d400d8a850496482c0c9818b119221d40ba4a858bf6006ca1e8d3f0d8209ec2cc8dee93234884754840b11620184050801b1322092c46482c69323018448cc91915e921d60b986ed058235d46f34511817610cc9108ea910ea1444458cbb71afa2a441af8a6c90eb17fc55145118176488475484330a22294c54383671551144605d92210866095c28883d900360b1c0b6816711ea3b52288c061014217fc9108de8886702ec9108ea90c7e018465f80a10bfe295c216c9e706e22af21eac43308510bbe2888874817731fc1ec873b04aa1c2c38480bb10e6179c96e869505d20bbc125856902460f5466b40bb98fe1cec12a870b00c22a1401e80bb06f6388c64c40bb950a07541ec800d0176133c12b801b0782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c34d801b0c5617fc2fd86c91b464ffc38b86cf115e30a41dd853d19ea23cc58a834d17611b262ff810b063e0f7c35982570c7a2d3436086c9058a0dec144489782160c8c12e810b07be0f6426586b502d24884145869b0c56095c31e8897123630a429ecaaf039f12845568a3f006214f40e7491b8c7a095c7e8895d155d225e085832307be0f6426586b5063e05a4910863d04ae37e435988971852386458a8bcd117f0d9c61f4897a1d218f412a8257058a3f44644853b1c32092c58a818b1aaa36020b4c32302d21bb412e85f50bf6396412a4169863e1ad4359832304ba48840b4416f96c23ca468093be82d318f412a82570036225c51188c902d205bc47a8512912f095c1628c891a9e3fa421383b6911f257441acbb516d9197677d8e1b176a38645b6410b821610da091c71910420bc409188348217042c00d865d0c7a17d42fd8cc50e66095c5a683d91a863f6a334c2571415086e2df821a8a132b446728a4882170f64085832f0e761424127927d0c7a06c41c2832b0cba1a5c1dc8dd3078220841f68723067a01ec062465d899e0f7a2e1cce512362d8c16f840d19ed1426085832f06560f7c1ec84cf077e028439d83851a2a2604410863d0e4509de35d836d13d5042e1ef83d9003619a419683890a1209dc15b810b11560b6c93e80551192234c0b681a284ef223c2848669065a0f7c1ec801b099e1a5c1df83b9093e170c2fe82771a2a472c32e88bf0e0e488456a45c3865a1a5c19383892442241416284f504e618fc5a68fe50db51426716866907be0f6428485c304ef0cb426788ab077e09dc68a45c38cd20cb491093f68a13223c334832d07be0f642e18509099e0ee48508b8711e1170e1c482dd27ee160c30585c31699223e2138669065a0f7c1db852d2442223c16293f704e60f7c1ec84cf0772127c4788ce515f9223e19683890212042c2678897111e29d2334d2210cd239ac15b873b070a0f7c1ec84cf077e345431e8ff49cd74884334838507be0f6400d82c5099e0f0476a4e2d93964d0a686d3bf1a1a2d82334c73b070a0f7c1ec8327072218f412780a1099e0ee46e983c1094a1bec3344d399d0e2d8469c8f2899ef3eac1158fb893bf0dac1a989de9927005400f885297330e641cd910488f311e486b48e9958223a257fcb991579271e29b86da8a1333dc4e3850915fd29ce49d84431849038608992e301c114f63c0918b0a7a257e4af8a72970b4e7c5c2420599263c041028e949a67092c6998c989ac30eec5f54cb596da2de42808b7281e7234c079490f996a084239fc22b0e7d120625e84808c0f0184303435f845e243a1abc35f06ad030606092908493013412446258c4a3f32035c38500d533c60448cf0838b07146b04dad835e39aa6cdc1c11b35198e1cc866283d706bc0f548ef838223ba46ac1c51b59228614f88a08e7f0a5446a471d8e3a1cfa70bc41f20d91ee600d87b897431c745d04b1b9c2e28da21bc43707bd141e5908b1b0a0e27da627c4b5191130b6627893a949f189c4298ec48aff15fc2aa921a93534dd44d44927854245f48b14853877a3f7221bd221086d1c3e3478b6103fe3ca222bcb1d08ae248a21bc25d10a6006c21b86010e6a109c3874437886e09641518927146a0dc462444378036214c21b825905464af44938a3511ca09742058b1d1272169c18d8c2d0c021cd4527870f8dea22bc38783d8949f1cd430085f9070a0a2c25e840b0baa006c37684cf1416293c307831d1f5a1a0456e4c2da57a239449c831b163a169c1458c49149e0c7456e9365162904de18d813693534ffc9aa492784ba06c4267843710a6006c213809901222f944d4802a910b0dac1b78b168d770dbc1b58a5c886f10dc195825d070a214c00d84270d76272c2678697124e18049ff873500d61bd444288af077e319a493c4cf0d76272c8af8853084e0f641dc849f12ba249c624836f146d1aee4298425086e0cac12e83850036026404881b1115a133c34b8c2d02ce3f0435d8ce7048a2f62616c4cf084e38b25d2c355149910de12e925710a610945d289cb22be0a842678437151d2e96429842704ba0e1492b801b0132024412c84cf185a183408986bb01ca09148b18ea914d5283e1b5865506a6283a1afc35f06a60db45d24ead9396457a744c3b907b138b604c81751352234a616cc43013230b40d88cbf125a05d43848149029e234c234939888d705d40a4814f08d510de91183b9031610dc385839681c3038425d428181ca0a0255dd16721c10a0691a8e890501214e1ef885307b129d66e98fc690a7214c2674307957629d418389649c332ab470c8e2d12bd33862e3935724d912c625881a299130cec1f64baf975e3e4a5b7cc89161d298e30684ce850b0a146fe851693bb2774524835914c52da65b08e87040e4efa565d39508c611a441082450e19249e4938b6f088a2da2288c62701863ab2059c655168602cc5654285850a144428b496d80760dec089491b92da29245688ce1123532264918447163913162628b6c854b11ec9f142a3a86a133a150cc8905420a941518f1e991332247f082b11e2533163848cc49deb2f0475441bb814e06ea51fca3f1de93b4e76e8ecf08f63b4a7f8c0e905013fbe2d38fac9fd34734920824a9fcb0e2416c8ac09f974afc9af4ce7887649f47e5457f9b3e) (ReplayFast.packedGroup 6 0x2ddc18c8b5098c31c246304d9f865e4c941964b9b88362e6a1c3d449070e3dc420b8f6a9b033d3420a8f489acf326412c4d5596c6068a24ec01b093934e676586e51d9907dea0b8fb103ed33860438ce0821b0e1401d810c9a4f0cbc35b832485cb0b943fd4ab79f4e020a1cfc39f156d22ee45d8fc2916f05cc8ce44e589ca22da692d43b04b9348e32580d91bc91a1e35c86410d0e1a2468a495b8d8a4a22087c0cf19ee06cc1c2803b021e006c191803b03660e1408488d9011a059c47a88b30c1a133c1eb8a9892ab25144ad835912a9043e08780cf09b1342e0b983f09a134b8c8d8832b096e044a67ec17301c533de01d81b3070a286267ac73904a933a62dd8218978b2f140d589b699a31a2c6924cab8aee1eb43d787ab23a2153c43385e918f716843374aff95fe2aba14fc29f230931be11f8eef2519314e25389b88ffb3a44162466d893e19b2312c6250ff92fc619690c105112a9616e81ee92f308044bc45e1990e3162057cbf1015e2cd22dfcaa50bc1103e207913122223dd4858907b073a16fc19988a0879749f41e54c4f989e0882614c4230051305604b80e297bb173c1124bab8036333c6b88d491b4d1b4e398813b1c1a369a2b1cff1010605343698563068d2e9603f929496d74e3c01549d986ca4dda2cacbbf06ca28aa05ac3c1016902962ca80a49373014c094491b804a09e46fb408785ae021c0d1465580c2276403089b886ab0f641ef84cf16ca0f0471d40b58c1a02d2059c65512360d540594b65899e4e2c26a4b638946386a5abcdf91e9d2d0668483d28b5b48342d648dba56a33421e8c8db07a12b0e00d858515851fce9fd8c52880f09e468540898112101c3f94afd93c628bc2d38a2c9583107460a4195832a064c5604aeb9e5e412c23e9040942b28546a746038c0646fa2b1c9c91b92158c0414ae380fe12d4126839315a3348c3f94ac18e1a2b0253fc251176a2b424efca7f13c927760e0805500551436590850d13ed276e4ee89df174a276a568d22701652b1e6b989cd0a5113c686d8c631ec508161028ce8880f13c42034ac19c364d7478c4a83939a2b1a53ac2471c9d021e04383391a4e255a4f8c0e913e129a69c08a40942312ac207c40f225e15dc896440f8ade15c48984251881e0942507d3bb24324fca141c41f18f50946141825093e727cc5d58a3106b628424f9c9f3161527c677d935d02dd23ee4f788fa84ef09dc219435595c60d544f84a0b9ad6092c7c9937a93d715f4713491b941e02ca0fbc1f7282d225e5b28b6b16e9223e84690c3229e3ffc8a0873f8b761cfa442d14f0dca454241acbb5068a02ca419c41126351b2e5878c6f163907de80381f720a91b260d28eb48d770d4c1b68a828cbb2ac420c8e248b871aec4ed453d97060b640bc453b8b320f4a28ac34d06ce2a0a250d3ab045e227a23ac9f716420d74575446b90663ba21c3c41f082a3dfa1b1c0a102e2359a1a5c573074d0a0e5ab8514839f3a1c9df8031094234e2079c01b005603cc04d416f870e33f20b4c0a100761b2a085c2571f29008e08580230e6205a497683df07b2132c359816f039e0a0c12e41cfa4ae097472085fb169a18f46ec86cf0d9a350c5ee8cf5069505be08580230e6205a497683df0d662b041ec84cb064205bc0888895039e0a0c12c8363189e3c1a1b1d2b511ca089c6a74283803617fc2fd8b4d115e0eec47841cf822223ac6cf889507b243a492b94691a6e33d4956828282df042c1ec83df0d66132c011816925da495c0e7816f14d62ed4233895d156a18f412c862711c9073e08583df0d66132c1ec802302d24bb492b816f16d2119c5da8cdb1bf22d3412c8627151d05be19090e90d661cc4976925702de09645b68c2d0c4e3e4c5da833b1bf105be5a6863d0d9e2d0441a402382d205bc011810b07be1acc26583d9064a006c0e7803b1f81073e381850e82df05a4011810b07be1ad497686b31582132c1ec81cf04ba09543158b4d046a495c250816f155e25742338327976a29aa140c425087505be3688aaf02de143c2748421213d073e976925704ba2d3431e8281064a4bb419381cf19ea194c2339215023e0bc2193d2ed0a1e472c5da8b6d1c32194c276846285031b445b481cf86c62db2011c10b07be1ad40b492ed09960f6492b832121d2008c08881b1064e11ac0e7942904b2473426c8c50839f225408892570d3618ac127863d256e30a414081cf15622abc23a8aac839f073c534446b912a51a2193c111112a51a4235892d243645bc193446b849e18f495b8c2905020c9e67a828393822db2011c10b06420f7c35984cb07b205a4976925708d60a0c1c88023125a50a412c91cd1c363bec44740238c7a2abc011895c85070c8487492ed0d360a0c304825908423782141d257169a1b445578e8716c23ca49df858f084e00c498b83270a4a2ed4274828288d70f64085832121d20f7c0b492ed0d66132c92b83910a7a11ac496942904b2473432e446b969a18f4011895d0a75008e011846b1396485229dcb1516da2704442836d0a7605d451d453da4ae0f64874853d125a50a430482590842473421d8efb13822a3a29ec3d921d2093c5a686d10a7a471c2139257064e149427482831382170a29ec427076e32aa0b4c10b06460974085832307b20f7c26586b502d2225c910831f21d2)) (q (ReplayFast.packedGroup 6 0xb9441a44839d0a3ddc0f08ce31f42073410389b51e8a14cc26383d924fa43a48e581f1049a0b74083860909062ad40bb84191f39041e1ef840b084a2f8457d828b0996041a299c0231009120e22c853283c315d47d184831e8a16ec7bb85791d0a00cc315841b03c1120e2ba8fa31d0a18ac7d087811e3e073422c8f7b0462120a3c0cf771d0a3e842ba8fa30af218ac6378f331a0208d46fa45ab883608bc41b45759d0a15d47d0820724423c7a2bacfa11d0a18ac9108f1f039a15d44da8f450f0216ac4268789045638423c0cfa11d0a488478f81cd0b1a3dec3c0927c900b08ac52847818c563a1411f8f45038e08ac7d0820709063dec87493f714922ed416a82a0898f488478f8fa1098e3a120f0c22f0bd907367998f77006208042c78047100a078411a81cd02ee212431a8fa3257214ce1158f44839b011c100858f100a078411a857508363e8c95c8f45045607342998781088e2502402c047040e15d4018878f22f61d4c3ee884300ca218c22383fe8fa718743bb47cfa15e44bc14f8f728c4b006c31247b5a37e235496e479d9ad63e4c5748a0a8f0f1c4c6db8d9c8eff314c47f42eba4820baa393ce2d03aa0aec00681d505761c9c3bf8ca704b11dfe39382548ecf154487b472782ce075415d803b0e4e006c0b68257021200ac64380bb1a4a1d9a23bc477157643fa23bc47721d611ec86d4477a2ce11dc86b47678036075412b816702da00ec39388c914c6068a3a1c9ab0f9d1c9e03f801b03aa05b412b81671192068c15c82bb0e4e092c834855125e246fc173874304ba50ec267474398ee133a393c07f003607544648109057600ec123864c8e4b05cc37c470393c227a2326c639197e329c3858d668c73097412a861f0495018e0318b208bc3058c1d7c48f006e041490183ae86af0d5c40286dd13da0d6c1b38b4288872c3c4918443162516f688d913108fe3dd2258c4b107d914e606780d10e2a0f6446f88f48a6315f433a4515a10235da289c5571fe9105e3868cd28803144c5d643178e462ada172c1a3068e0b941f64217842e0c5418d8ba2842f267418b899881c30dfc20040738a2a4712020c04118de08bc8454041a23a452c020879d0fba370c77b404198de422c2dd9069223a452c2a8804100e63bda020c00b0082085c11a90f680e715bc7198e37073200cc45193731b8608243ea87d921e21eac8e890690aa6077c0ea91870fa603841458f8f211606f406c812d025608bc2dd8073001e0fec39e82150c9a193c393806f0c5a20f2131c7110e12098c55242d98e120b640b744018d8e14c465e43a3858e0afc01d8173275d0b464978be308862fba146cfcf0801077e15a81d4825f124c6364001840e16f40978000832f192406d876710824f8c08186730e4a04bc40740018e86000207ac1df1faa4344070902903f6163c766857501ea18ac2d58d01109a08d43c48e11046208ac20b90d281eb434476681df1faa0384814857501ea340411a819681eb434476680f51eb2077c7ea80e1205207ec01880470a7215d431a90d30e06065c11a843b1ab60e8c3c7917b04561d4c3bf906300ca340ca1e855f088a0db495a8c30832f14e412c40f583be3f5486880e120523b3407a8bb5008e15d4146858f03f6340c0cb819d0efe1e04098917b23164ac42d582d10d0218e43da4539a166031c070902921a2077c7ea85751b2a3b3429c93a922ee0a2c20c8d0b219914e60ef8fd5018e038481490d10aea3b345da93a8882f4ae483140e1a1a2105c0ef8fd51d9a081c070823f20c6077c7ea82bf22c608ac524441781c208fc83181df1faa08ac0ef8fd51d9a081c01885751c221dfc3c387810fc21d4c8c5841703be3f54766820701c208fc83182351c221dfc8c88861217629443c387dd0062167492d853921a647dc85945399b2a099c21290b30046294c6a8841909d64332241c575040e14e470840e19d9a43440ef8fd51b2a038440b83f185162ed41f88eac81c343440ef8fd51d9a081c6ca89210516458c5da927d007605b40b38255021e3a742f08dc9171e418c115882901c2120a641c68d19b1248676690d103be3f5440bcd030f02462c3c387530efe1f8410380310aea49f420bcc83216d07fe190825483bf07540ff841700c2248486981df214631bc8688ecd20c6082431a822f14b107fe20b80c71242434c0ef90a3205242cc86881ff26fe3b3220bcdd9082e248486981df20d209742a990b3197e459466b90631d9a08bc40b4dd983be428c8688dd904123b326ecc417007a096404d80811bc1105e0ef82c1007a248486981df1bb2027c0508f611c46020465386f9219a322c85d841705dd376601e81df037e36546ec816702da0424048802b190e02ea6ecc92121a6157c831822f1d9a42cc40bc033102d2d4624f850e9243077c6f682c083bf48840ef81d4905b04c4244882c83bf3b3415d8f59005e434c83490d10ada42cc0ef80c70c6a106c8fb8c5f0fb240a48e88c6f20c62426117821483bf42cc868803d1d9a0aec7ac802f21a6205c11790631bea31bc57a82352052102c0ef4817a1a242cc834856d007a242420588171b8616ec3ea906322f637d463782351c4240a2484c09f010242ec20a8920902f102c41b480792e6009440b43198af218d44844313a5ba49f4403430d938a0c6418683128633) (q (ReplayFast.packedGroup 6 0x23c9ea41538c3606cc1c281d5063a0f641ef8153004a1dfa0a9c3550726093430d81d5063a09a4030906926ea15541ef8323007a077c087801b070a0d440a984ce86ab0e4c30d90690aaa15441ef83d90106043c030846f11c614042638aaf16c218d455c4153816a374c1aa815302aa47f230dca57102e025c30d842c8cf308c47dd461b8106006c1c981b3070a1bcc09d86f9019e139430d9067011a024c6c38fa50c1a19e230dc24d01060e4c3798a9918c2006c04780951f4a19e430684bb24fa161430d4679821e020c1c284cf06460c8436983268a030184280808f11ad14061c980830df204ec379810f049a06cc0638385019e075401e80a3063a28442058aaf199213942de93bf25b23ca2237c061067b025c46b41f580c245820cac46f152d020e0418097019e06cc0fa810d0726109c04a808f2442038c00d82f3049a01841c2833d0ffa0f7c1ec89a9062e2ed453585010e22398c19584cb16da38640ca871e8a0312f42ea86f507da14041a1867916ee28247f786130c2a2caa3feca2b16ba0dac582433da442033c030927d04c623bc1ec88e903222d7419e8bb483eb0c7419183930106109c04a8097011e4884067801b049a06cc1c281f5056e03a46f487fd005620145158b05103f0dc4601480580360f7c05a84ce83eb48841628083070a3052041d221019e09340d980611c26201418e81ef102e018444381f50105205e03088d6900b01840d98393019e0e141269405062e48840308805112d0d461f683df06a20f62402ccf717691d7e0468167115a354211ec61504791d7608c81dd014e017c441875f0eba1edc3d182d30e0208f239fc84111111b2e2bd873e880b1b2c0308442810b021405e840480a3014401547f5856203643258c8c8e2f05c45b18d8687fb0ff46fd469184ae33f20b4c25702d114ce348939080430084299433d8e2e0cf219dc70706751c5612b871485b31c6416c404d809a1fd23c0c15118811d061ce8b9881c70184071472d8076026c0b6825717a918a61458c5c833707040cd4621832629da2f6c1c11b590e261c48bd88b8315bc68945ab897a259a2bac389159515b60e08f168acb15e42f64539835e3e22299c01510a50cf632c833c8907095c48c433b8e260cea10ec01b0439100e458872c83c7078c4e142239c7a30ea0fac0610c12241492493691c2645841ef83d907a6129424f936719e6084c20183c3112e255c1f8408384ce020c12b8061110e384c06880cf01c6227c11582df1f5610340fa916107be0f642638c0f1d0e22dc55641f581060184071826705be227c1158fab081a095c443860901a2033c00d842b08721e4498d862127fe2a9c8cb8be719fa15b43ea83b915da3a1c1d3408380c2221c06880cf1d52038c58286cb07be0f647c983b904aa133c19183210106270456941c394560d645d440e38446038c0e186010a65070e0fa85c70446038c0e18da5198e14e45d585650dda1bbc6ba8483065915961118da51986023c0718da504462eac29c81f5256e37dc1268aab065914e6071800c83eb4ae412681f501c60c9400641f58a724c142e3923303ea50040d9824d19c107d611181c30a7218042b288c504aa4c142e381c3048608fc0fa82f1065e1cc472e86cf1bee00944a445398446038c299c3df012e4fcc241c24d25710e2e0149160844733b42c1860901c64ae4a1e824d001a0e2c19782231b3d0e2e676858301c60034304943d257209341ef87311b62349c345822324320adc5be8bf484470ce411140e381c64ae412684831519038e95c824d09062afc95c80e30d9e08fc12682430716070c91085010a66354419c8729065a0cbc1788565044514ce95c823f049a1c8426987290a1b049c19645019bf21ca2071d32909064ae4126892d1b8a08fc121838b01c614045c382510a1a29e2280c48315fe120c95c943d01c624b46e2823f049a090c1c58ea90a020942071d2b90716120c071450d858e1406162891b04e62fc2263c49f1681120e95c8483260a131c28086ed04862ad472e90e4898f131c280c0b709064c140d781c3012e50f403f80930d9e23b438d860d1b4614e426944c78906148c6768583110e093405b9305287a024c6c38da9243246ec48d83a30aae2fc2241c0970c110c2e2e0862885cb143458a420393fa2a620f0c7371c7107366168c490a0224f461584451895041e7d08e85039a3c7c0838fa31eee081c118841b02ed07360e681071f46078474282031e663e8410083df14b5080e0838fa318de3d142dd830b1eee15e42d58fa0839b3e8417281071f463ddc20d84bd1d0a073479984831e3e31bc1014483820e3e8c11882e5820e3e8c1728f850b723ddc20d830b0af220dc7d0430b9eee00cc74242e59f42041c7d18f77083615e474288630fb2474425e8635039a3ccc64789091e89080e1178f44839b011c01985791b8608042c787d5109247bc3a0881f22f618cc0d48d8b18d1041e9108f771e3e3a142418f690406041c0e68f7703c2102c20684190c123e147ce8d59014107361508be0820f131c7d08e851e3e120c7b482031eee338c0e683d924fa43a40f8859d08b20154122824d01a20b940478095020e03a44ee42e59ed23ddc78f82e512c22f841858a8685cb078430481c11eee338c20684191f0a3e740408267058e20643778dad09d6) (ReplayFast.packedGroup 6 0x15dc145841b1ed63ce48c78333001e130c427886718f65152002c007070a13f403182bb020e1b9406f8577056a0a2c18c846f000a0fec280400599623cd479d80051e710c6601e82b520d236a458885532432335a003c0630576041c37280df0aee102c0038f811ee62b8442b87dd10c63a02003c28b0576041c06f840b00c6140432581bd0baa0d2c09d88c30dca15dc0038f6b073a16e464d8635108a215452c88410b4a19ba003c28b0576041c06f840b00c60e1428083fb0baa0d2c09d88c3007e13f43728005090e3cec18c86350b6611ec66b8b0707be3df43678da716c900161cc864b037a1b942bb85b915c232ac422884f10aa16242c59197108219d4337847b0d3e16942d085c10006001400383ef10960e0419b882309bd140615d810701be15dc15a8f4d1eaa3d242dc8837006639d21fdc6e50aee16ec1fd884f001f46443d5800e88df3d547c08f4106ab0ccc404434b8816018c15d81070dca037c2bb82b508de17c442b87dd06aa3dcc431834a86ab037c15d81070aee1b942f8885123160ad414585010a8a192c1aa86350cc216a2280c5770be2215442088cf119a211433785a514b9121e2bb85f110ae1f747c08f6b1b8639ea237c5d50b6616e42dd8f811e7618d403f89c919ae2c8c030920522ca1e7a007c64b001d0e161c280630baa10a21c2c0630576037c2ea86f9020e1b941c38b1080c7018c1c28461810200f415d9069013e028c2a991690fe10e161c28df310e10f2e01e91e4870b0ad40318269010220641a18385007a0aec08386e501be0f2c199906901462bc42a98521213d0f2e0838f391e7a106c23d8b0c870b0aec15a806301be041c37282691e6a3d24040803d020e15dc0df841b07f6213c3f08385074a12342438f531ea221c4271844f0ab617248e18f4b1fba10ac95d801f138643dc79143859e92106c58640638576041c37280df0baa0ad421186f900c63d4c7a4848d162d018e21182bb070a35941c282bb020e192c2ea84230df2102c37280df056a0a2c1e58f710c6a14fc42791910f56018c79c85bb001d018e2e88cd702f2018a1e5c2bb08460e1420581070dca037c24686350a7e215c3ee8dc31cfd0e162ea84230df20aec08386e501be2c5a1aac3191e910d462bb87490ce909a62e8846119ad08ee0bc8cd683eb18d468040df83ea0aec08382b5051631bc06f8f271e9237d4834864b046a3dcc2a9855519ae0cc40bc8e791c421e343d782711c7e034c2348f6c81bf07d463782bb020e15dc15a80df0c963c8c6fa82351eaa39d4710878f1a021f742f28dc281bf07d463782bb020e1b942bb82b50516037c7918df5037208d47aa8e7504d2340206fc1f50576041c3728577056a0a2c0de80df006623f411d8269059e31bc12b8107037e37d401e906900fe08d412085530aaa340466b8f2d02f23ca479592f908c61c5c3068d510be50b3e33a921d10f108ee15d81070516037c01988fd03ea31bc3728577056a0bcc8348f2f1f32154c2aa8cd7066205e411d85931ef20b3c33a886710de1eac3ee8e3f25f63e2c4388f80859f2d840a088688477335c198807f020e15dc11d8b6110e20b3c2dc8f8081bf037c1a5c2bb1d0108ee0de83990aee19d4433886f0ef61a9c3ee85dd000a21b206fc39903ea31bc15d81070dca15dc15a828b20d201fc2a98555044e0cc40bc8e710b1e037c16785b90bba39ec4388e7f091a08ec90e834a859f0e64400877881bf041c9df8e7d0cea037c353886683eb08bc0fa423b8aee1234371867483eb0aec0fa8e728443285412c41f58576041c15a8f350c9606f43728f3920d215440fa803d0aee0a2c019822111fa08d479f823b04d30e642bb85e50bb2370c3ea87db0ef6210463d423b806632bc6808f2124b601346c391e51e7616e45cd422185763ce401981f50732041c15a8f350c9606f42bb82210402163c11d80c704b218ac42483ff0bba4a7211dc047040200cc62f85e523dd088615d8f2104aa0c7413441f5845e3d020eec22f1d65070e7418ecb1e1630cc77440af909609c4328914a80af2c1402b81530106070c05783211e8e063e9db89fc815f020c02b8b050386054c1c9824d070a02bc4fe8ca5094201fc5718c4e815f020c02b8b05038601845fa89af02a609349c98323015e2e3459a8bff16ba077408c818f039203ec0c98cf71e19070e1c9824d03660e140e1876d09de133418782f883870934131927d06423d1c16a8e5705f201fc5718220831f2c140fa815305e609340ee8e310f4a1edc167825f1b920d0404b81c280af2c148c381f5003606cc1c2823b019e00f404790690aaa015c0d1860d09a225645fa4057831e07d4047803d019e09341c281b303aa0c74134918702a6006c0c8805700561c346868bf4831f41a42a881f5012e023c1c281b30726020c0c783cf003e2a0c40f8a2a84770c8c0ea41df85b63a720cac03d0145054e0308153152a2a6c9e981530476186c8348551079e007c0d98385031e0754191824d03be0f2c1a880830726025c541819484770d440a9861b00360e4c12681b300c20e1406781df03aa41a401e8323063a15442aa937514a22a5454d8a9d04d21cac11d80570346234c0aa89e306b229ea11dca9d14e21a0429a8a5f0c2e0e0c528801b03221834696869914f60fb410786c30f5208ea1a8c15300c2)))) (q (q (ReplayFast.packedGroup 6 0x462c01f82f30b52102c02292210956001415a80f501b20a2c4d1848910fe1f548c887e10f561724117840b244212ac002887f0faa1f8415a80f501b20a2c02289a308fa12241d782bb0c6a16dc9df8f051dfe0d2c21180dd1de237d471a843b12d63bb22dbc40b244212ac002887f0faa1f8415a80f501b20a2c02289a308fa12241d780370b82037472490230846239c8438c712105037606e906918de37d42a9855520ae4134829824119ae4be438b90e3240228b22d4c635106e14fc2a185490b6a16dc37085a904e209bc34086ab06fe35fa2e4c2bb1aca30245b0922122ba001415a80f501b20a2c211913d07660d3c84d43b3845e0ccc03b8ce8869f44f407a8df520d210ec2a885530aaa335c198817904e2118c2638545092a0ecc89940458816488400282b5051605745088045069e172407a915d01b221fc0b187d50fb245648c887ab23a2108c89e832921364d8c8348df50aa615541268cd7141e0cc40bc815108d202ba2e4c34f05160ad40029221008a05742058493236e1f6c3ec884123a2172486784c306ca08bc83093631bea09345df45c9a36e16263ed88410fbe1dac3ea87ab08f50d3e14582b5000a48840228a1108160d3c0ddc87f0faa1f7c3ed87ab0ed621040dd8f0b08f63b2a0ddc87f0fb247443ed88410faa1eac01b8635037603d406c8588837718d401b8493015a34e41ae829e80cb370c3ef87550faa45ec2c78201008e38846348fe325ae06ec032434f800a01141a7849317e90d3e0028163069d17061008848869f001415a80f501b201142058dc30faa1f848c8828b244200dc508815d0b16456c211913f18e244d41a785c106d20dc48fc909d26c62bcc1268df48b83488415a80f5000a036414580450816370c3ea87ab069e09ac164917b20d243a42a9905d0402388454f8a7b046a4d5a1a7c15d06620d641a78333213a4d8c973824d15e5162e6e187d923a21f543d586350b1316245cd853f0a920d64138458986e20d7448588368ab718d437280ad815a2e6a23dc49308f5151e372864b0cea219c2ad886a8a0b06f432480db0ae2219c43587ab10061dec8e88c39053e116c1e3858f0b1217a436386df0a090b4e06c888c808b05742059221000a0ad45088163008a44ac89791311dd6108c31a802f22260b4c8228ce711ce442c5f9941f18de40241a189f285a718d40ae8c5f0b1e08040638e6526c6210c423907d232247441944045800a05740b192211422102c15a8045215a42bc76190b1084618d437290a70b7217a4427885710a21f848cb87ff231631c485282d308565134226d02504020ffa169c833089a417c0639362808b00140b19221056a0aec2c98045225244b4821842311ce44242c68c6f081d01162c9800502c64884508840b0dca011489390410846443c1aa8c6f20f10116372800502c606f432585930b4600bc01f92211422102c14582f30b82150c2a3858b0b1232ac61c829f07020d6419b91f510ae21543a98841166619bc07c869f0b4a20ec03387b7008a0b4a2e0c6e50c96164c0ae92211422102c2e0808108461be431a8c0700c21e7a2e0c00501b20a2c2e485c1073a1d0447390388b9316e48c78c6f207117060de85c08b474884508840b1dca3ba47738ea3084618d437288e71dc23b7c3a085b90b1a168a2c9c64b037a00140b192211422102c2c98ee51dd23b9c21186350dca163c770839d0b72168e3bd884f0bd1164e325800501b2058c9108a1102ba0ad415d828b005e011c2c99129225a108c2c782012222103c1ce807f26c61a9c063874e8b2700140b192211422102c15a82bb0dca168c8938423221e0e742dc835520f201fc8348df50aa2154c2aa843b044e0cc40bc87cf1142224c3d585932242219c8838265098e44622d1c40b0b1e08042d145c18ef20d6442245a38dca18d47328843108e156e3d591d1053e0d6429f4535853e0cc40034501a08a46e46fa44df837a34bc691864b001200bc33a8ee91dc23b9c420835f0b723acc2a7858f18de3a8a242ce471abe44a221fceff0dca3bf20f3c1e701f210fa240c4851aae1204247915089871b942bb8d5c890f0d7c3fa911088f715f406c864b167111be8559125221a1fd483a438587de122c1c2912287df41f41179130870b08bc83a434b9d663b046198eae84db0c8c268421b93d6370206fc94d1225001691082bb020e001415a8f570c96086c7418f9f0d360a2c7ba806327ce3e6c23d8f8d1eea3e7c7418f5720d215442a9887101be3e0a10dc0050576041c15a828b24423d5c66e8f9f1d06192c01e8f7520d215442a9855500c63e6c06f8f83084609b418c820124b63cc206fc0330ae210341d587d50fbe46448bd80df0eaa0b2410d8f310402011c4248e21239e0192031c57100c50c666d48d5106c509b67418f7500663e7c2b88f5704da0c641988179213e3e0c20683ab15261f541ec83df0f5638fc4258f8d01a63fda18cccd71e860ccc540426d807a3d5c030941f1c46027c1a18f4301020ccc7c1840d14f9086e63781ef1e8608d419980770435037e3d5917b18d209b47988c6f1e85018e373848d059d001e7029068800b018c01e82bb020e1b9406f8577056a0a2c0038005120e36040de864b063201fc7119069014601842a9815d19ae0cc495a837714ba233c59187bf0bae168a18cc64b0dca) (ReplayFast.packedGroup 6 0x241ec83df2442284401382b501ea46448bd800b225e44ac2119113073a16e41d9907d00b6447424f850f0a01016e3d582b501ea06f414586510a5e1dec164858f21d24112005c7ab00120f641ef803d000a009c01782b501ea03640de828b0732002c39e806d00f201cc93e90e913ba0b24137826b0a5e190c198866700b60ccc84540798f561f848c8804500120f7c9108a11000a0ad407a80d908160aec1459159084644f42dc83b321360d3c43f87d923a203645b080af13460d741ac85f080e7011400483d907be48845088005004e00bc15a80f508160aec1458071008200bc06c86350b823ca42c589a28083127c0204071a0ae18d42e04041a0d2095c2aa8463242a147c27380eb1aa2272a005d1970f56011400483d907be48845088005004e00bc15a80f501b2102c15d828b0016011c020905720b6108c2c590491abe515c794906909ae127c714404180120f641ef8005056a03d406c828b21d20b24137852f008245648a5842316a10106321800907b249f4013840b24422844002887f0fae462c02283df0082016e24f89372462118a020c5450082016c732404580120f641ef803f244228440138005056a03d406c840b05164574898887f0bc21f548ad880308460114023905d19ce24dc920914d092a19444864045881603642f0915b084644fc43f87df0ed61f541cc802f037a071c39e807500ee01c484e804502ba4d8c06391ef040231bc82e40459cce0ec425e802f01b2102c6af80ff08fa04ac096914d0eae1d6c24f87a1102a08cc24c8b18804f3c249108f0b0ade328c00282b501ea0364004840b05760a2c17983df1dd60f6425e803710fe1f543eb87d90f56462c8e881bb1abe0ebc9df85a91e0a08bc211834b1bea41a421d85510aa6155411d84c68013009c0048eeb008a009c004912e808b48840228027001201e403991310dd218d489580ab012e02c496f842323d902c6910941f0012009c15a80f502d641a4871855319ae41f41f7930c815728b403080de80f304ec37f8069145a18d489840738012009c9108b0b153e0fbc1008c6f2089010e09889b2801302c43728027007e00240218571008a102c00282b5051618d402c80730a7e17a411785b320be272463782351a024092039c28b000a011401380430162002401f80590c6a1b942b8840b24420ad4428918b00f242b403984230662429c404905f18de113203cc8512316215442088570ed213f4248888b0df204042a28a311cca025c02f893480e7215442088570ed2213c3f08027056a0014004802f008a010c2b8828b01621b94352803f00b242a48568423214e31c4852807302021504098869b2156127c2684073856a009c1458005008a010c0588009007e016401785710dca1a948549221091642ac055849f1a7a09b48128bc3040201ca02cc635005e102c02c85710dca348c24880790f560a7c19883330192215c3ff84508193102c2f485b30b72335c838842320ed01e631a87f708a1016606c86350dca00bc2b880c9019601e407f812b00be016406e8843109e351473240dd8c9603640de86e50ae21eac14f8c3906fe0ccc19a81850eea1eec06e85e910aa2144420918b0cde0ffc96540dd8a9616e43a5873c80f3032432580d9037a18d4372802f0ae21d843b287630ed21eac8e8918b10de0a7c2f4866f06fe0cdc19983350a86152c2dc85b50d3a1a7c732883f00b601e439e4009804e010c2b880b10dca18d414582b5000a4884022800901ba213c27e8ec30c9606f421185a31dc2163c1ce8b9681bb102c2f485b908463b8206bc86710d6474429f85e903ba150c2a580d580fe1a9a004cec30c960364372840b08523b9404084911116348c1af886710d600241a591d11a8a1a9a058c005056a009c91090b101b23ba401780b1008a0a2c06a81050ec21eac14f835b1605035602180b10dba0114002848b0cca0354517832327e5035691080271dd2025c06a825d224610c4a0f8c01063e37e44b78a990402410a06ac323126502c60229221180602ae37f8a2a8087009c910912d004e3b9c2bb803f004e01142058005056a0aec145802f01aa12448938dd5215e1b940de80d90c96108c887839d0b720d5483c80d70cde219c437886b0f561dec3b491d10f9e30e434180ff0bd20cc419b8335025604b4317863725ce20f411a80c90156010c03880b081af03540138005091611fc88c91210d362d9206ac005005e15dc0138045056a0a2c85786e51a45009e022840b2442001415a828b05e600dc25580dd092646dc3ef87db0ed621043c5803f004e3b248678d89105a1b9433a8541015a191c322872b0d5e18bc6bf4027856a001406e8045081646dc3ef876b0f1600fc249828b006e041406b80d5020246d43ed88410faa1f8491084ab004e3b2c6c790bf105a04b48628065204e34f485a92fd192e10bc3ac8811259e126c3228672804f001406e840b236e1f648e887db1082124c91084ab05161b9433a85490c6a009a06ec005056a03d406c8037051601142059221095621fc3ea87ab0fc246444d1847d09120ebc0de83990576172406e81c31cd212144cb914d1ac644d40248c7125fa325c39e913f092a10ac03684e309a2173420440dd800a0ad407a80d905164884255804513461224205887f0faa46443f087ab0b9200dc3ec91d10fae)) (q (ReplayFast.packedGroup 6 0x36a41a2817122ca26c438984e480e71b942bb800b0012488400282b505163b94248835f1d6609a426f406580b600140058009056a01e4775857900ca05740b18f0500de3b0420d887f0faa1f648c891d1065201ca037c03d131901967758579007a328406c828b1346123c2448f051dfe106c43f87d50f5609c43218065045e36a47608dc9063209040c48b6280cb21fc3ef87c505162b9c1bb8179139d016e15a82bb1a0e019425e93bf00b63bdc64f8ca3000a002c06c8009056a0a2c179807904e21ecc3ef880d25d601bc76082691de236e4775406f81b209c43d6879b0f621da411785bb198233a4081810502be01bc0d2819e80f3002c1988333000e3b0202dc2bb277e1b942bb82b51a0e002c002828b06be19d4433886f0f561f7414f812f0662016a032c00b000a019477f8ef308fe09941af88671d721eac29a407387963bc2032c2b51a0e001400580d924420aec1458a11277e01943728eeb006e0eb44d187d506ba46b2032c2bb277e0ad4683800500160364004828b00ca3bac77b8037075a268c3ea87d90f56200c8e8827115de0ccc1ac84d71d822b8465c8ef080cb0aec9df82b51a0e002c002828b06be19d4449886f06621f74097805b800e3aca02cc4e31971010e4d1815d20ce1ad4267400b856a03d40049221000a0a2c00586f90086016407a90ad09221b9c56040598aee016c02c90c880b7124c01b8577075a1f6c420855a80b3107c0324043a19e3b2c8658571005e058c1ed90bf2162106402c400b856a488400590b100160ad407a8009000a15dc0218431215e18d4372805b07b201cc85384110b7217a442a803d20d2210418c855504ca06240cc84a71c3642a2039c26920be08bc2dd945510aa210413290a900c70204227405b856a03d400580090dca42bc31a922100b610448538269010200f4834905f0aa608bc84f80a30a422c2a02dcbed17d2011609d80688087002c02182b52155010e15a800b1d860ad407a86e5000a002c91080f5215e0f7c31a86a1008604ec6308069199e3012005c2b501ea002491080050016016c03180f509260112031c12f0fb6207424990cf1d96431435081310991016e00282b501ea002c2499221095600dc004828b00b6036c32489a30436018c0ae8371079642e42068b0080c703d43248493006e1b9410d405b80160ad407a8005092600249108045219e3b2c85f887917c61f5420687e1217201cc83485550ba5011620d8be280170ad407a800509264884255803700120a2c09787d50fbe1f6c401876b1082002c06d93e3078e14ac8da400b800a0ad407a812f0faa1f841ec83df09260024910800b219e3b2c85f8073008a42e4287840d204e0804550404588ca0094227400b800a0ad407a83df07b2002415d812f0fb247443ed8841092600dc14586e524961a6c20d828b0dca14c4321854909862a44117862b001618d485e400b893e304490a906101d6101c333400985160ad4002840b0012002c02292210956016c0318065006e1b94249887f0fb6210429885491522099431a83df07b2432402090bc80cb1b94249887f0fb620bc0b1851a80c7102c2c4887e80b7102c0049221008a12ac002887f0fb621043ef876b0faa200c3d5800b092600dc15a828b08f6057c8678ecb1b26016c0b1816121960194211902707be0f642878495093e31cc85f405b881621fc3ed88410fbe1dac3ea87ab08f61f8424980371abe20b48da80d3218a42fc02c90cb00b6018c9e4869b099e01ce24a849f25fa42d2031c6430cbe364490a84cb1471016e16786431b2211a428e8a3a80b3124c6af80d30dce018c02c8518808b002c9108005056a0a2c022849100b6284477490b10dce058c0178d2280b7002c02286e30aee0014248840b0516058c02d80d90c96348c445802f1dce18d406b405b85160ad400280090016011491084fd00b610a404086e30aee102c8578635114e17a411785b320be0894637823500e5016e1ef86e309222154420826511161504325869b16ca42a202cc4d70c8611a2022c05b1ba2488489482b5215a3b9437c800b008a15c401e80090816001415d828b07be0f6421480810c6a01640ae85930a8e40fc4ae859d24b643a44ee849f063a101c0f3405b801601142b880092442001415a82bb0516108c1ef83d900b6444477490b1073a00bc06c864b008216f488d80792086164c2c78105081e03543b040798a1e43a424a82c91901016e00586e500120f641ef8423008a102c00282b505160bcc020805b231e01e404590a920be18d423f8649045e0d42045c39d0dca15c41aa90730c6a11fc282826480f341c4853822f07f5016e83485530ae231bc6fa8cd7046a0cc4039805b1dc207d481c40739d8607d4812405b8b720e740de864b19560a7a022c00b0012102c9108005056a0aec1458a11224e44b485784230dca0f7c1ec910f06aa41e4637804120822d842c984de804f1ef414f400b807a48845088005056a03d406c800908160a2c1ec8045001613f42148081004e27742f084fd0df21ba4637907d07de1e049814027801601149108a11000a009c15a80f501b2102c14585e109fa10a437c8a11225e411437486350402340411a808b07de2972005c04524422844013840b00161f544278863225e44ac31a84232226326c1f78c6f1bea2edc822400b808a) (q (ReplayFast.packedGroup 6 0x23d2057c52908462b7a055cb1b259a33ec61b40a984ae4d74329407984ae0f940628a1880ef0a5c14c810680eb4584030887c80e7069498f407189263a02001c333052a15ec37485bb06ee1efc3e091910f0a086400181d080db038c0504067858a00141604065883618d474f4063845a085202ec28b24ae0a8202dc00524ad016645283f31a4101261118c0e808f00140ea404383620c92013c047006615cc2c785ac80230044118822b1e85004678e822f1e1d003e0ff81ec80171cdc90240098cf24f2a003c0bd0871001600580430c96001402d802f00120a2c02485770dca019c02c808b001e001c691867502ba219c03787ab100641dc14f83590c6a0d442d9918f213e02046de84d707d641ca007c6e50aee192c11783330b760a7c00787ad109e219c3cd85eb0cde33a42d080111141001e0038005008611fc145805b0016192c02486e500b2022c8398471005e019c83b802701f20574218803d001236a4050895520d208042a8901724b63542013c007000a010c23f805d0516016c005864b00921b940458431005e019c01e8009004e41cc83b80631b520284051807b20d215546a880d116c5018e0038005008611fc145800b0c960124372808b20e610c401e800900c6066418c406380ba0a2c00280430016192c02486e5011610c401e87170aaa075a013c6e5045e009a003c005008611fc02e828b00b6002c32580490dca0164045843100120ad415d806f1c46001c8348061035e053495a827b1a5a15442df92a7016e08046c3871724b640ea02ec28b000a016c021800b0c960124372805901160b4c01780670012488415a911f00ba018c0ae806511b6001a032d075070a009a031c06f07960e14237405d8dca15dc1af8d2300ca41d202cc06305160014005805b005e010c02480670dca15dc02c805d11264482033c6e50aee12440b18d2280c7010c02486e50016192c002828b011501760218049007a002c00480050862449c02c829f0f56219c132911920d20c642aa818903322d8a02cc00b06620ccc00390788093010c0058005009201cc00580430c960014145808b06ba30ca024d2211422002c021864b00b606f4004800505760a2c89682d32246019c14f87b10f5e01646ff85bd00ba012404080631b7a44242d9858d0736153a024c00500b600bc00580d9037a4884888839d0e8e011c024904316a2442202ec2bb244216f402180051bfe002c033829f0f621fa4145805b05a6448c004801100da06540b5805d2212163464b88a10b660f9c438911080bb002491082b500c6127c88886d100ee0d1402e4059800a010c0058067053e1eac9108a1100b60024145805880cf002c910833106660176003907a80b300f4325802f01b21d8443381050cea05740b1837100de44a483d91e5090d010e01e922100ce016c002800b01b206f400482b5008644fc1ce80712262103402c815d00de4274199807700ba36a41a0405d805e29f44cd805d01f21cf41d44059a442019c8988043227e1034002800b01b20a2c6af8075000e0164199909c80eb019c91080712262001423e914d1cd201e4238405980ce4884004805900e244c4002800b01b2010c89f840d0516357c23e914d007a39a450990690aaa0c640cc871680e34884033800500160364145915b02c644c420c8db48087020401e922100ce39a402c800500160364004828b037e41a423091311422154c18c8dbd0c1a453423e804280cf019c02c805b000a002c06c800924420ad4145803d1c4641a4508855504ae027c050807b02ba322c038907d00ea268c84b847d0e2e422a038c22f066624744b8805f1499019e9108a11018e001402d802f001202a401e8067086244bc83480d10aa218d462f904524b601547af922b1aa1019e01e80a92442284402d80050016036415d828b037e01d4033815d011a06bc834855100e205ac06380cf04ae354438f925b13463ca4686937e80e306bc046803d000a016c017915917ca277420d807080cf0a2c002800b01b24884508807500b6002403780ab08c2425c0339138815702a402c803d001241a4068855104ae2ecc9b48f5f23ca129c4dc83d3063a2e0401440a9a0d2074c2a8922100c2002415a825707b22e2409d86f903060c646d4805724b648640038d7680eb107c2f0406798ca1e641d9405980b244941ef8059000a016c09880670012488415a897507de01bc7118007256a1952033c059244244c202cc00500b6002c06c922105760a2c02c9157132e04c45088a1a80b30bcc15d80050012002c02d8579073200bc06c81bd051602ac24488690902390c7228059226e10542dc8c650faa1f7c8c8917b0eaa0ecc8498c6f20a6163c02385c104023884166877b0e7a18cc31680a90c9e01d4033812d025620f202cc47300b2424c238833307be106c5d340ab8af200bc06c89a314360eb40ae816302621f548a89191007a01bc84983b323ca44da039c29f0f621f74097405b80164884002805b1e1601cc75f8333053e1ec43ee812f1dd101ce910805b00120ad415d81c300cb0574037405b85160014032800b0c961b94045800900b605740b180731dc9022e01b8493043501ce0378eb303ba1fd41e58ee080b70194372805b001600141458c33086201cc03c8eb303ba009e199802680f300f400482b520d2388c003806f0aa6) (ReplayFast.packedGroup 6 0x18439382c103a90bae8df83d30b320baa1fdc4cf00190fc65c28c1a87cf0bcc1f387b9023d0bd664182f487df046c8f9411f87ce0bcc6418c4304ba047c60d43ed803636aa1f5c16b01260234456817887cf0bcc62189a487b7005400e8cb7118d0d3e276834e87a3232c0b0416f82de1ce4717426b99ce13a4275826a806300c49e343cb893e13ca1e4c73124790f1e5348a328787474c6a043b3802208ac23e9088875f226446843ad897a142a1b0c4bd282a4eda19bc2e30b3607cc00f8de6844b033c11242d993fa295a01fc03f23bd0b4601f92a0850f00fc41d4185807e06120f4c03f0eb5079e01f8838839706940f9416f886e1352064c0cf0e4d02fe6b681e680870d9c5df400f8e6e018400d863d244202fc21385f70d0e17f401188cb02c6003c68a8657153238645fa400f801e018400d80bf0bee17f446581630c7a1cdc34380231f2e1094021855d0b3e032412a843b02de0f8c1e684a7104206d42418067064905be2cf922101320244731832501622b24699866d0f390326030863d0e6e02fc34380230bee006c2fe88cb02c60bcc2ff8425084e010c9108b8f07220c8c12792b90192026437d8c8b02ea1b6c97184f481930d545338b3d124a280c4c2875d1651003e030863d0e6e02fc34385f7003617f446585ff008603245c78391049e07bc0dd800f01e3157437d83e28193018401185f700361cdc2fe88cb02c6109c910863d04aa09140788d1524b6195c0b783e3019204441aa895d16b105be030809115321cb470c8ad51fb103c612a89b5003617dc2fe88cb02c647ec0f483250193006c0338a6f01221f9205fc0610036084405f802301e2003c12280c90aa215742ce8beb10f9032605f8061042203c40118043244207cc92d831f02d20322078c0bf00c20dec021863d01e20c8c12a806700762bd464c40f1817e01840118043244225b4064cbb516b902fe03082110c7a1cdc06440438c7a1cdc0308043042202fc064cd6d03ce02ea05fc06100860dec108863d0e6e03fc9108023017e05bc14382d906421b0456640bf8c7a1cdc07f806106460c7c12a8289017e1b043448d4a817f03fc18f82890646095415b8023076e31e405f87110d161acc19b8c0b019102fe12a82c517063e4c0e582d1272a3392021c63d0e6e03fc91080610036109c21285ff0bee1a1c2fe8d151196058c0218323063e095416280bf06c20264048802b04f203c44e34361856e0c7c19180ff139623e45bd895d13e9010e030863d0e6e1a1c2ff8043139605bc19082508087018400d85f70bfa232c0b187371f2e18f4343802301fe34542ff8425084e026404886fb00860b542cf84cd093e0f2429b802b04fa47fa021c3fd008605d217fc31717690bf62e28c9d084a181a05ec4e701790bde03382c7063e0e720ebc95d0355047e00d806105e6025c049808d023e075c45688c719961c2438c8cbf1aee117c4dd8a4b01c6179475541d7823e025c17981d724423aac17b877d049a25f40fecdf5045e07f217bc2fd05fe17943a841d7999a047e00d81d706c2023404980cf11a623640bc83a9023e0bda1b0c097035e069402a814f0ac201d20ebc0cf06c202340eb859d07b10d8602a83d885fb01844d38061062a0bf44ca42b3989a035a111c71310321e4207bc9c501ee28da0d5caaf162a0acc45f803f044606ac15983ad0e5e0df41d78b37138a28dc61a80b7062a32ec3e587c90f6e0d842ab8e5f17264b4434281db0496038c1d98c250c2620e43618da686c30d845b643b39a9e28540718dca875f06ac5fa84cb0d16333a111c1ab0e622fd404b8c0f011a025c0d7806108ba088c59b80b90c4e4aec64994350776034c0eb8df1175d06ae36e82b3162a2fd41d681ab00c20e344b1838f0f961f3443b885b075e025c61e83b3181e088ca1a8b368767169c1c6896303561cbc25f84cf158a3ed400687010cfe19ec33e832f0c762404481828b0bbe17648d343af85662c541b28a36875b018461d41ab835627121d4c1af0fca024c03380e900550ace5e6824d166d0a76736880b053a0aca12bc2570ebd077e12b81de8633095c18c439d84ae263a1cdc2571a8d0e6612b84b0870b095c3e9437f84ae10021bbc257082d0d8e12b851286bf095c312435d84ae13921aac25707e10d4612b8c14869f095c403434b84ae127219dc2570da50cde12b83d0810f095c043431784ae0c5a19ac25723390cce12b85628653095c4f842d384ae2d5a167c25714e90b3612b83628593095c288428584ae0a12162c25719110aee12b8fd2856b095c277429f84ae18a214cc2570ff509ee12b898884e3095c6c3426f84ae2aa2136c257067509ae12b894684cb095c753423b84ae255a119c25712e503a612b80e8844b095c29c421b84ae386a10cc257172107fe12b83c283cf095c70141dd84ae35a20ebc2570bd9070e12b8e0e837f095c72a41bd84ae37e20ddc2571d39069612b8c868347095c487419f84ae366a0bcc2571aa105c612b88f482c7095c5a6416184ae2ad20afc257143104c612b84b8825f095c4df410584ae23fa081c2571165040612b877681ff095c39140eb84ae1c7a06fc2570e19037612b84d881b3095c1f640d784ae068a06acbb50a11034e12b8e1c8197095c72840c9a5760b42062cd430ad902f612b8d548163095c0b387e502da))))) (q (q (q (ReplayFast.packedGroup 6 0x43fc07a82cb20ad026e03081d5000a026c653828904ea488401e809f00f62bd4108872720d218e437c80670aa207cc17082cc84eb4884030803d0512027c03d808115ea08440ea80050136329ca0f92bf20d218e42a881f304ea1f1c17744518e6e003c4bb444f8bfe1bfa144d0690aaa1544030872703aa019c910809b01220014653803d0c32507c05d8eef257e0f6c68c828887b70f6c45e42c1829e18820cfc245034a067a04dc1d5000a01841f1809b049e41a43b380ba813700f4030809b00f60f8c6e385f303aa0014160906904aa18e42a8861f03e606d4378444d8132159a225ce170a9223f21f7c4c107dd0cde3848336885f049459340278402009a1aec0330b81077e0c881de86a31c1c1ae434b83120d2a044c219011100e62a8842e802f005c1a84031807200c2010c01f004104ae030812a88874afc0a686590681065e23f819686ff0dfc0af429f8d6e0a7a21cc7351505066e176894280a7014c0cd40b5802a02d2218c20712f10b4e38c82d2871f0e341c742999f0e0a621aec71306b90d2e0cc834a885f15746b0442b9aa6293a155c24504b10a4e14982ab1e210a4608380f505220a72206c39d00cd05260a4842302e90e8e03a818302690d46012807f19310bf67c891511ffe34a488f42df8e62352406c42dd822206bc0af426b801e135211cd3ef0c8108de265832e84570f3c26583d284171a3446340a9815211a20c2ca73181d04f609a8c2310f904ae30f861d265d015e0238056821b098c673826b084608ca02bcb05021a093402b80b917490436126805701720434095842b018e2a64250889f04563eac09e818505be103498d87ef0ff2112a0c2c1b300c2099c2128d730c12221c1ce855713822d7209ec05701720e4c0d98061087a00a413384250c1201ac36686f509d62e82095d27d0b2e10f2086c05701720934030831d06420b74086812b1c0e04b41b58afc825b006c0308097011a0fac3f8814f0c12145c9ff8028821b0c7400d81b30076095c086412b8baa04ac17e8d7c825701841798b77165226145af8a670c2a1cac31d885f10ca21743c988770f4650e45ad812702f204f411c83831d2e3f1478d820b025604b411b8184847308ac75e81f904710bf611582ad1e810b7612682dd09422a6216ec32105b60b7493e8c911e8e0be20ffc01b0abe01fc0b3816d038a00ac6e4824101b9076657a82f882b728d407c8938813b10dc12c80ff0e6a02742e385c51b7e33aa04ec0ff04b21cd400d8ddd171e18042c1842f1d52027207fc30b01fe180422040ff82b603fc90b830b031609640ec85f90e6a006c0ff415b86164b7a07fc30b02b603fc2fc844082b70bf412c40ff88820964123823f03821cd4300856b115e03fc065801d003e0d441c886f5244e056c0d243518e6a047c37a430b8106500217ec24d0b3a30ba0adc51d0a46056a17acf9325bd0aee0de84ce850b008c03083510c11047e2ff806d023e0a140b7800c850b17fc30085f900da006c37781ff9bba10da08fc5ff04ba01b6377805d1c5e003202ec00d280201b400d805d0bf218046d584cf05760bd202ec3d900c201b408f936700ba0a142528e8903fe225a142c06100da047c5d993690dda1bbc26785af19b224c445d85c51a5605e2036c43100361bbc03685f90c0237741428437050a1bbc03685f9003618046ee852308621bb41ef83d9099e0efc1dc82bb0cd20c2c0888235087206aa142c6ef00da17e400d86011bba21d2036c00d0dde38bc17e801b07460a142678093011a01b2142c2fd074606bc29086ef0b5e33646419451050a00a40b5871d07b10e8e17e8c430862097217ec431110e1bbc5d982fd242a51445b242fd97664d0c2188e130d1e2ecc9a1805d26d2006c2938b6d0746160c01e82fd030110e65b2868e886300342fa85fb00361bb40b18cc51b9e133a217c23f1a9d107637e811100c5083e1078b468833110c4c88b6e85fb00f417e441789e2318c23c403780723f5a01ac037006a491217ac2f50bcd03be077933e882723c45c38c4727561074610441186ce34fa17fc28b05fe0a82207d27d170d08b615682af020d04561168114880f382c1974401995a019a18cd14f22a215dc4474177939617cc64c406d8c1a0c62031cf5b00c63d9c91080631ece01b420684191eba3d8c2e28871058e01743478b6c80db018c7b38f651e2605dc6f187d522f601b41158f3680db39dc95c89b5046a3884792406380c618d47b24063880e3cdc03680631ec901b62038f37136a02ec200840b081a106403686091eba34c47b14401880e3cdc4da8f2508023d92203c4071e2608ac2038f13007216040bb8f67083616ec41b8f6482ef3c4c73b840f02ee081c7b2440f9e26103420c8f5d1ec61714438868f05422fe2203ce77080e48845e74407807a101c20d840d1ece3d742c182fc880f3d942b98dc30fb2474410a92211ecd018e7b380631eb6106c31a8c6f1e4a100673b89bd0b81018e7ad841b0c6a15bc78980651bc63c943ec91d100c63cdc6478f5d0462326a1ffc1b1254d0f9e3358106870f167402a819e857300ec06e89dc84eb0ffc1798ca704ea02ec1718c770bcd09d61ff827505720bcc65383e7007a41a412a92110aa6187c2b38cd704960b8c17081e5117a31dc13880910102292c4dd838708261d0a1ffc2f30583) (ReplayFast.packedGroup 6 0x109c02c80b30bf2180400d80e300c24ffc1ef83d9025a0b7c203832d16ca133c29983bf0ad504b66a18d768167016409680e30106057c0598e5f00b604f4041936681670cbc6d18fcb0165057e04180590d9e02cc02c812d1cbe020c02d80e326ce04f2096c05901c60c942ab806107b243a46bb408380b2020c12a80b700c2025c44380e3241606bc02d812d000604f417b823b064d04f6030813c825b000c041805900b6038c030812d027b35ec28a412d80b2020c12a8235035602dc0308097110e038c90581af00b60bdc1e483250aea2da2041c06100b2025c44380e3241606bc02d88eb0616006c001808d025a099c0678e8919ce0304231839d07522ed406a8a6b19ca227c10781aa80b30184304809700c224b402d8059027a057c14283d901062e1c20780d121d208d42ba81d681070184304808f084a057c1428095027a15640718175046a095406780d102a6020c01480c116d5067e4f28ab306e229520bac061050a24b41ef83d90282075a0afc529027b0184304842700c218241ec805900b6038c142842524524e34126840f0107276c4ef8067063a37ba02cc0ab00c2182427e80950ab2038c09e81b3084a020c06780c106ee016209ecd73271904c620289d9078d04ae537895c80db330c0368c608243025c3b983b918fa0e6a089cb611d0e4fac794410b853a0a44154829281df36cc6ed40e78b06042a028c06109fa4ffc4438e13003609540688d77046a039c049808d00a2067c07781d681cf0fa46b98abe8193095411a80610aae35dc9fb840103ad014612a816d0076059c12e80b701c602340bc80dd00a235da042c1b1029e000c0ba407990ee0a1a003c32d0019000e0b6803b000e0214a1d815f019e01e49718113096e0324659800302e611b45b68bf70cba0c3c6168af700460f541eb408580f2001c001816702da00ec042868b04ba006c1a58130810b059c01d8cb3000e01e46b8834502da006c042809704aa02dc06e80d704ae26e450a83dd00e90216001825c800f000c01d801b02e605b404280e7024202340488081020a15fc25680070881048601d808525c6001403c801b02ce05b43f280b1034a0f749db8202810b021419780850036059c01d81090242025c04688d922e2068a090c00304ba0216042812102da059c002800300f2006c09593b7027a1f940d28202827b024409a412b810a04840b68167063a000c01d807900360f74058817100f60244040837f24461102090c0790036023402b80b107b902160b6803b02be0484067807906560eb40b6803b02be032444a80031966006c0b98167010a330c1558e62824301e419583ad02da059c01d815f01922254659801b02e64abc7318bf7048a49f41ee8b5c810b2fdc65a8b5d039a008c0618dc90631000e03c803b010a342403c80850242000c44d4121803605b46dd8127020a02c2001c1210e4a02140308727007632cc03c801b02e6059c0b6815d049e50ec18e8dc90376000c1ee80b1077202442094003a76e0be44148efd1d263be476380031d710486084808500c21c9c01d8cb300f2006c0b3816d001e008c9db81210256093c0dd8202825700ec0b68167003601e46598085021201840118121001e0cb2090cdbb024e25a41e2826e810b0184042896d02da00ec042815f022604ac0cc889502ce32cc0908d0502da059c01d8cb3010a22540af81990242044c09583a1065d0486030801b001e17dc2fe8425065e0cac7df8ce7049e0e22042c06102ce05b403c801b021204840d08023010a02c40b8830107990216030801b007604f42e28905010a46ca0d0c1a11a2234d20d0c72500c21c9c00d803b03b2068420c80b0834301840ff4121821201840b3816d0e4e00ec6598079003602443f280b1034a0484127943b1b9234d40d0872505f207fe1ee8b0b105210fa0d0c0610046080a090c01b0242003c2fb85fd09fd048600d8d1122e20aca03cc16d007604840d0827500c2133c35a8d0f240a07fc04880790646095213ac2750242133a13ac275019e09d400d808d024200ec16e80b1102507360e68ab1151d09d613a872703421c9401d8cb302e605b412e825907b250ec68e90e902be030c6248c4711c909d609084cc83ff00ec4b6809f02d20c7c6fe41a18242068426781ff004613320ffc01b02e6059c01d809701c618247098257019e05e49ff92f105ba0c8c6bb41a180c2003c01184d0824307fc1a5812118a209d40d084d50d6a50ec12e800f2409068600d803b03fe183404084a704ea305c048834b024e132c0d0844084eb00ec0b981ff069632cc00d860d00fe322c251808109ea02440908c51024a06648c382cd0996008c392850d0726304c12c817d059610144788aad147e07e41d741ff82ce05b401d80d703fe039c971856704ea0b3675b84d484eb4e2c0ffc03b02ce05e40b6810501ae006c0ff8cd10976135401182751192186412c42cb962a27143a28c27127a017c557427583fe275c25d41ff82ce05e40b4816d020a461c00d8173094a0b2c1c981ff09aa008c21483b9077e0864204858507f107fe165803b02ce05e40b6817103fe041406b84cb04ea0b3412782f4859b006c058816d007601e412c843505110b2e01d8167196605b4082801b0162035c13a882106490a260078d0484eb091493e41f7a2c632d40fb865b14c2)) (q (ReplayFast.packedGroup 6 0x1c31f80f50b3a35ac87492ab0f6a17f40b48d6b0b3a001c31f90e90f6a160c2fe88e702c611644c093f702f907de00380bb1302059407e81630b8a182c2c18023000e02ec22c90e9130205f415f827327ee00ac9c6417d8b8a0d5c6b9909e82c7006c00385fb0e6617d40b1861d017601546a180ca82c7001c05d80230bf638246a181628087010c58240fd8c7e18f42fe800707b203d42ce805521d2013446a82eb084a05f207ac007017501de1168e8680e301dc1d280f480bb017403880fc83af08c437281d681fb07ec0fc8ee680e301740fd81f903b601c4077405d80ba08047f5805d0402076c077805d0402393202ec05d1d1d03de07e80f6838b134c006416d9a7e0d9c5e940dd93aa30fa05ec0bd08d100ae06e816d04aa02dc015416d81ba033c11d40dd8036000c0b9816d02ce00ec39380dd02e201ec05881c525c6095c12e825918861d3465f82450e0e1a5468f81f684af329c12a82450175037611d8255005708d422e816d02ce00ec06e817101ae00ac46c8715094e020431c8afb0f3908ee0d8800302ce1d3406b84a7099d08a62ff8051000e0274720422780fe172c12a8bdd07260362110c2d507220e4c6f4415f8e76057a10dc051086d083e0308b1d148e0d945ef4203913a3f7a0ffc2a7051e3d5a07dc0fb07cd03d603b80f505623d220e8c03103a107b612182c4820f07b408382af1cdd07b615682b11d3507662e886228297052c47240fd81fa03e407d8a0683af15ec3c141bb88363acc7db8e8f0d963b8a0d0c005065d063e5478a3506de31220b0c0810f3d055620b8062806b00d478a414b92720c6c95e4149a7ea11aa078c31d0819038e12e80c9962a2fd40648a3701c603c41b88c3e81e30c8c0d040e3819228dc5b6836b16290326a1d8b6d0e722c540648c43000e31d41a98bb0819350ec5b68b1506da30fa062c6152881022604c80c30c4e10ac0a487908047001c006401da5be0a0409a4007800e0074011405b8722035a007c0030221001e00780070bfe2c146018043003a001c00785ff0c7e18f4601805b01120e44127831d0376098c0f680f103dd016e0628a9900b613540c740c5800e003c2ff8c03160a03141918042818b001c00785ff18060226582836d16b9003e00e92df23da1094003c01d026a18fc02d801d026a01d454c8007076e2fd404480c500b627f400793b6818b007413581348113187400e8ce724b6013421e805521d2260493e8c59059e022406b834f1c322da47e481b4800f007409a801b0bea17ec00384bd14424eda003c01d026a01d430e87330bf617d454c805b000e03141af84cd13f9031667380c50519001e2fd85f50e66006c36681631aea0404465800713fa23ac1c8824f19910076064806103ae00740b09328803b0184071805100ae075c6bb80c90296316400a801d1909032603080e300a2015c0eb8d7701920cb412a814b03b2079455f82d50036038c03083412816055404a86088193052c02880570192368c9f940c980c2075c071805100ae35dc0ec831f0296016c0308255046a06ac0ff942901c629bc06441ff83e633bc0338ae512b907660ec805100ae016c03080e303ae35dc19282d5029629fa0ecc1110297025c0d7805100ae095405b806101c6075c6bb8e1324b6035c0a5814f0a2e0e2a0ebc05100ae006c03081d7012e18249ff855707d60c920ebc05100ae07365df8a2b06ca2c120d1c62f1c9506863be809d1b9905be12e816f0d79067e6b88da680d31cc40348c430642067c007804480d309742278069001e1bda034c0750c3a006c03485fb0bea0f420cfd2df026a148c5ca822082430234049860d024105d6a1a825482cb10ec12a415f896a19020a0c36d148904f611883b2825b08c49d5412b929625444a2411987220c5a089c43304ee170a073c11905a1035600183fe8167173c63f40a5844e326202ece6f09263a6a02cd38d04520942028c051084e018402e80d50e221c1c0738059001a02940288b6501650356030805d0ab224b402883d902260354212809526420f0427c40d58226014406a83d90b060164006805d00c224b40a080b281ab0164006806100ba156449694290c0a1714095922101a904ae1ec811307964c82089c42700a1035602883d900c201749aa86050b8a00a402c800d125a50a426384270167025c09581ab046a3bd40cf40a5a442014402c877d012e0f6400684cb00ba109404a850f27f2249c75489d280bb017400d80510bf2180402c8daa80bb029402c805100ba0c2c00684cf084a1dca052c09700a1017602c800d00b2017426780510bf2180400d80a516ca0f641df856b115e21cc299811112ba0c32052c0a50036016402e84cf00a217e430080e325ba2d941ec83bf1a8611dc2b581ab04fe14cc11a8312814b2d9402c805d27fe038c1ec8477035608d469d80611aed020e26586bc80d7082c267405180b2003402c80610c120174028873119861ae2028c061099e3a2446b80610c120164a00805d01c64884028820480b3018402d8059010602cc0d9812d1c26221c1858e89017209349b483df07b243dc9b3806b0dda029401485570a4e086c00d816515be133c11d802d0d360d5406a8113168e0d6450240a580c2029415d406b80b202cc18593ff198600a40358266825b02cc2128059061647ac01440b38166) (q (ReplayFast.packedGroup 6 0x1c39a88e30002001c29386f8817b13f405e84fd049a0b9406380cd148a02ac730835b142d0336063800105ca011c05b80ab0002001c27e824d1cc20334623927d014503361ac8bbc818f02dc0008007008e015c126806123c62f049d540bd8002001c37c40b7817a28a403080bd11ae02e40008007008e295c546824d174a0e4c6138001021e02f454c806111ae02dc4f38abd06d629ac2ab881b0002155c18e832306c600a4a2281831032099205ec0b700022a340d9824d019a0e4c06e80ed14ba02e45d28001008e023c2058007018e1d14613810d017903b654680cd15fe03760008007027630a437c40cd82a6000205ecad700124b641d740b793ce0dc452b40b58002001c03080dd076a311462d88f681630f7c02c40a387b20162037c001000e4eac0638aeb00de4ea477381bb262501be7fd8faa80b301845ff8b050002015c02c8075012e1652036c4bd14022d5202cc01b00b2000402b8be7012e073202cc00100ae01b402c8093039901b60008057011a073202cc00100ae2efc2058b05014601b4306805880db02e40d7871b274901665fd840b160a000402b8bbf05e626bc65d87cb0f6e1f2405c8191115a2e3434292a504be016495d843b04d21e7202cc72f06fa2e9459a8615069a079c1a48ba880a3023405a8224807f0f041124027899a0032000c03f0002295c02c940108590006000808f012a016401f80cf01a2009c4f38aaf12ca03e419a8062804f095411a845d1836269409c8bc904150006068803f00c2235c000806d2889000601f806111ae2a641ec83b900a201645d98ab9032a028c56b803b00de00041248a570bca096c1014001807e2a64551805900c200fc55c800d14ae279c2f28001099e259402880c70d362abc07c8f311d06009c7cf406f80b200fc54c83d900c2235c1dc83bb26d2003487b81f3049a01bc05882e3016d02c600680b105ce02de66c84ce816309ac006406f807e2d3c02cc059007e018405c833c80d7459465f4059835e018401f8ab9001a025c54c88d700a20f641de802b11722364074806b14ae2a8c2f2805880d702341d481d480b307fc15e8a6a807f003401f805900de4b74049808d00d501be01f806f017202dc93e808a80df00fc0d78093011a0e1c037408b812e0a1202cc059007e01be1ec81af00c2025c14283a300db1c2c1cb8b8080b300fc0d7800d21d23aa401581d5019e41a4033855501d20e74629871a807f00fc02c806d12f60c0c56e406d80de016401f806d049a03b472f8a2280db396c037405980da00fc037877d07e21a3402c8cd904a1016672f8a1d0f2a06440c4825700b101be036803f134a093493e83d9051901b601f806d00de500452585e710e604ac1748359042d01be036803f134a06cc1cb87090e0e01bc4be831126d611d2037c03f1d5201b44d2824d03fa1ca4755406d807e01b43be825108064e3418a830305d22e2c5068ad8807f00fc036877d144500fe058872900de0a4401f8635144900fe0588ea910621ca4037829100662cec006910123ee18dc31787db108236bc25e803d03aa0a2c88186e5054a43b427080632496022c3228647007d01be0588ea910621ca459d806f0066033488091f70fb6075406880cf20d2210414591030aaa1b9422580ad017a43ea037c0b11d5201845ff83d9163a1ca40068edb045e3ac40378df51dba08d412686e5041e1be434880410e1e06aa066cea910622cec063803318be40d48fb87db1082075406880cf20d20a2c81b85550dca112c0569031017b1a4405e40b1801a02c402884d4816302c40e080cd03e218d41178c6f20d507c60308bff07b249f412690e903e200f40ea80d104de014c033810504e60cdc1ed40cd816201840ea80cd17fe0f64874927d04de0934033827313f1033605881d5220200342d380cd21d249f4137824d00ce09cc4fd41c18162018458e81c12202169c58f41c180c22c74148863521ba31bc019841b23ee41ac3ec85bb23a247d488140b190ea2f0443a8051038208fc4c989f7052e02c4147806284ef1fcc60f426381260fac6cb400180a2031c8968f751dd200047f6425b8f8e2a242f2869108ca1a8a124c051018e09dc31a8ed920664b6486e40bd801a2a1434780df0179080e063828083ff0a6c0ff820281fb08fc131825b063a0e441c982490b2e03f214ec0f5283d0a5e188841c836b02440da810485270ab414b8e8a85233b6c31a8ed8851f25ec07c8b1481cf0e04073428d960a28ac1b88365180650045df4287815614a45c3428587b201d2140d0df220240d43088eda84ef437c88090351db6080413b427f894a14ea13bc0c71db64b6481a4275849a2f0402b426fa4fa02dc0f880d100760ae4029810484d71124267406d80da3362058ca6f011a02c41ec42678c6a1a4a12bc1a50fd908ee11f8263044d08261e1886c83f71cdc0c241f781ea01120efcb3b10fd075e07a8618830b018407a8e2a82fb000c537400b81ea002a095c12b144e1c0a0b1c54d03ae1e142a4873e81fb077c56880d681eb03f407a83d881fb09ac01140f581ea05f407e81630046001c05d840500c206142968ca711e6382431e863f1b0610420c2c17d01fa001c01180f5017624dc0308185147e257c23b820911e105f600380f5289a02ea021c043180505a6015811081eb07dc30e802300c2) (ReplayFast.packedGroup 6 0x24b40ba8015099e50ec5378104802b005400386bd0305005600a8463099a007c00381c4803f05d400c801501ea50ec064852908d9006600c84cf0045006604e86010bf2001c1f64015813a03d4003806100de005491880fe802b001c0138019013a109491480f500c248c4a1480f500c2001c1ec943d15f60f4c8e68015003e04bc069401981f60064908809d0a3a03d449680fb004a486c23380070586038a07dc023013a147428f80f5125a03ec90a94290842001c26784cd0b5e35b427d82fb030e055c6fb83d91fd201bc67a8396820b001c1634025813a1084109851d01ea50a40038019004a007c082810f0b061c4407188bd17ad03ee36c8159242a043427b40e3803a008c07d80f502720ee4267801d01f603d4304813902d20ee44968061246210ec231842112ba038a0b4c02301f603d40b4813882f32e3c037401d81ea007403040fb81ea025c0bc80f5030250a4011818301a2030407680fb07ca08ac1ec418381ea086a0c0c0f5019905e607a809d0452025a0a3c0f5000e051a08fc007023e34da0bbcd4f012d043604e842125ed027607a810d01ea182407a8007013a01ba0bac0f500dd05c60c2806e82df0e0c05381e8809b03d40b080bb07be0f646e989370b3a1164026802b013609c44c98155162905861ef80f51d4a343c0ba84ce806f09041384035859e06fa018c037006200d20a4cb2f0292081c48340fda24a41d47f381b71edd000600080fc82b700040da41538002056a0a8c00102c1053e000818e829700040a5401d80020072071c00101c5051e000816e80d30004034409d8002027209dc00102ed04e60008d1a826b000471540cb800226b200dc01b019502be00d80ae8267006c3f2413180021c9a097c0010c9904ae00086c881e70004079412180022dba087c01b15bd04360008134820b006c0c0410380022f42076c001127103ae00089ca81d3000424140df8002084206ec00111e1034e00083e281a3000462440cf80021102066c001151d031e0008a348183000461640bd800223ca05cc01b0cd102de000879e816b00049b140b38002371a058c001233102a600089fe8147000422b40a1800220a204fc00106f5025e00092de812b000495e4093803622b2047c01b0c190236000809e81170004050406f80020972030c00104b10166000892a80af000449440518002248a024c001123d00fe000893a80730004488402980022452010c9170003016402b840b00c200fc01088d7009200a40d780cf0002011c04680930036001c1ec819f070e01440474021809200fc02b840b019e0004023801b000e0084045803900de093419081ef033e02d2024c03f00ae102c01481af019e0004023808d0006024c00d80070b0a028c0248021077a0934a1d832111a607ac19980eb044623040de404980520234049803f00ae102c0d780cf0002028c1c386b50996011c001800700c2012420288d716d212842e580d2807f006c01483d9016200fc267405780b200a404b8056811f02d44fe4057811e018446b8057181e00a40d780010126000c0468047019e006c04a84cb07b22da4097814f01d5025601481af0036000404780cf008e0234049806111ae0f641c3805115ee27f2047c01b017200e40008029035e011c0018057000e0084126943b06421ce45d2833319162ed45618b45159e0d6c5b34021805206bc0468093017209545c0843b257600841c388d91f2603a4134406f8002011c05c8007049a0c845d2925505f20b6202bc001000e4ee402b824d00de02e45d280470036022c26782f9161d022e090802880df015c12689b700520004179806104ee023c0a3872b0726054c03785a71832203c1d8808a811f018460e406f8052023404981af00c208943068051003e040c1e082b5029e02a4633405780c201bc02b8c1c80df00040148003065a2e0400d802104c5015e5e293b9181e00a4000800700c209dc9bb814711ae0cb4562866518420fac37c4029811e05e402b8255019e034400d800100de0cb4197806100522afc09882730dae05640a88b9d130607949bc819b261640749698b3111560f7a014c0d1011e04140bc805704aa033c000806f03420cb41978b81257600a405880b7012a0fd405e8f930166335c19c8133043a0ef416940bd85724fda05bc057170200a412a80cf000201bc0d088df1af63e4c0ec8cd7067209a2047c05704aa006c000806f065a018446282db05ae023c7c98130811f015c0308269087604c2037c001000e01bc6e58057144501be55f80578002011c05e80b700ae09d45c34057800206cc06380c1011e001c0518057003e10e40b84057816e000400380c7008e0934051927d2756015c1ef80c101ba018413f8227094201bc31a8b1c8183000402380bd049a02dc060840f01450306000804700ae093405b800700c20f7c051927d01822c7406684a081830934000805701460f7c06080cd844e1acc75d40c1816e000400380c7008e0934051927d275618dc31a81b300ae03043488393019e0ec41798061094225ec037842f1632203c58f832306420ca447d8ad280df000400380b7049a031c051927d008e128434880cf15ae006c0d9898301be03a447d806f1629030606784230036025401480c10e26260c06f80ae818f031c05e800100ae093405b804717822e1a063c52d0002)))) (q (q (ReplayFast.packedGroup 6 0x15203cc0b116ba02b4a1a8b2d0c2a0e0c5b980cf002a1cac34d8b6d130e131405386ff16f21b140638f03167e1a0403c86aa818f2db434d8015019e2d7405386ff16f24cdc05684c5130e02c41dc94150d2e049c3018a8b05e60bc453581db00be1ab43cb820c814f1a6c05684c5130e02c45ae9435165a029c1dc8b73140e069c09f80f7018e505434b81270c062a2c17982f114d6076c02f81370ede0832063cf0301ce2cfa056cb730162111434d8b71015a0e340d688a916da031c569825508760f8426e8a0701c304441b38b78818f115433f869b104a209c41588110f4e1f4424d811d092e031c0bf83b104a64aec0f1823d165902b65a98b7116e6033c00a872b0d362db422a80ad266e2de439a86ff139a281c5a4850301c2183c317863104f64522056cb6d0d3622a45b8867f16e6033c00a872b015a1bfc5bc817b0dd6178c56940ad96da1a6c4548b710cfe2dcc3958a070a06047c5bc80ad1102038441286310d5102b65a980cf015a2d2208fc5030cfe1cac36e817b0a521bac72981a280230044004848f184d045634d8677060d044600a804f0e6a23ac0418c61010208ca087c0d31c3e04ea081c1030145043695d805481eb03d4051410588760152081c0f101ea018a054ce970c6a3a62005c00b01510406005817881ff002c0bb40018016000207dc00b17fd03d6005815281e7002c0a740f18016052a064c00b019103be0058c3a81db002c55c40e380162c7206ec00b1c2903460058120819f002c08140cd801603b2063c00b071d030600580d0817b002c06740b180160332057c00b018d028e00580c0813b002c058409b8016028a04bc00b012d0256005809480ef002c520407180162742037c00b16e901b60058bb880c3002c52340598016315202ac00b00c1013e005806e809b001c055852922a20bf47c88ef9229e1b9400282b100b1010e9d586e5006b376c6a680ee80672b540784019806a092a005c04d0032010c0058737053a287c190818480330134023801907be03d4019804305aa08ec027824f00da0be4582404f853a0134021823b00660b5400c83df068607dc184404380320f7c0214033809a011c14e801907be03d4196873b049e3ef450f8a99003b12845824019803200cc1ec829d003900ce00c829d0066007600e80748067013400c808b053a07dc0b0807101ba00cc11d8981257e104405e4033809a011c14e81d703ee03d425093ab0b96089c2f78289049e0524196832f0fce0bba00cc04d003208ec14e81f7006605841ec90e91302015449b91cb05b605f40ad80f301320d0c9c6403380320a7402680330e76093c1108981143e347467c4033853a095430f81008033102c0268019006601dc027828b03f60cba03bc40b003200cc026829d03ae07dc2e5809b05120cbc3f3807715f22f6c1ad8b9e80ef1f9c0b6404f8816010c00c8033009a011c07a93ab07b218ac44f82550c3e002c125832f009e027425080310b76159408a8faa8067013402380f527562b5c0eb81f70c56093c113889f09420854057885710b21a443ee878900620eaca078fab055a074200cc40b01ea01340238ad703ae07dc3158019049e089c52b80090e8a0ebc01983ab10921f7c6ef8abd0f120db464a900c8033010c1ec804d008e075c04d80e3065e29ac11b800b051200641138123155e37ac1f2807681c7010c0268047063e133c14583d90c56208424f8aaf056e073a021ca99009a011c0fb80f5160a010c03f84a080872c1407a84a102be010a05dc4a101b902be07a8a57188e2c8204dc1fb0659013622880e304aa02ec11f80af01360fec02689a101ea00bc4c980a0809b269402640e3994e02be07d80af03ee038c4bf40fb81a61fb405d40e38136038c07a8992815f034c07a80ae81c7034c07a89a5015f1cec1278239017501664c5805900be29b2054c3df012d02765378091026501c60b0840480cb15bc86e402f9d9e00bc00a8eda805f019476b841f005e04c47468c6b04621ba4038828304122994758862b01623aa2032c02f00e20194768841502623a346358edd19521f7c3c4854c80cb02a4017c41b005e01940318ecf1dba124c8db87db0fb221048e882b1098608bc6378eb080cb3a3411880631d1a3b3c0328edc80e33b3c76e8ed30926123403187051dad019620d8d28805f3a847678ed9005e01c40328e8c80e304c403184931db900be7508ed90b1e02ec0dc8ecf0af2106c31a806504ce0e9c74687db026207544208063137a2c741458edd005e176c3314069840e4102022cb6d167e2dcc08e8b70805702bc003802b0e620c8c09a402b808a00546d3943719b6038c0fb80c9005601a408893be80d302749df402b8056038c0fb8045019200546d3943719b61cc40ea8ac30b0e01a404e811080d31a6c5b0819d1d0d00ae022801501c62e3c19d81f70192369ca1b8cdb18c2333c038811100560f62022c147008a2e3c19d806916ba07541aa404580de051c02240e38e6205c2057c0151b9902b608f89cc813b00543924083802a1bfa029c0f5285100be2be80ac804f02bc2964025805e065a011c05324f9007e1b08d34803b05841c2401981ea078200ac01d002a001c0418182802b005400c80e2802b005407a80191b8a160c9aa94290c0a171400f806108763fa200fc3d9099a008a00ac01901ea) (ReplayFast.packedGroup 6 0x4404b8f930876002c2b44023848641a403f800b0cce00442a981d30149007e00a80111d56267a00ec2bd0216004a008c011009e0154001800b048e091400dc07107260e440194011802204c4023804f00aa091c122801b03620e5406980bf0f22040a00dc047001a41a42a8922100aa013c01e81310022006c00e816b01650076122824701ae072c0118127171e35e200dc429011a022c03e8bca8023006c008804f00aa091c12280150102108c098803d20d2054400e855303620e1c1604011802a0044647874480230154122804f0036108c0168c8f007200444c98393072200ec19082db059e035c678801f006e0be201dd0e907b203fa019c2ff0066004a01cc2f3001a015400d8423009e00b46478011006f028c06580c9054500b6001804e8037006c010c081007a023200dc0150102022c06f85850042013c1c98c5900aa086411982470036206404240218102023401d8070803b05445e5804e8033000c0ea80708007000c007801302620064072916280333144001ca6f00061d34084805502ce000c0d8803b0ace035c006872109a9002e005800114de00ec0d880030e9a01ac0b984cf00aa03947008c0d0ace01fc047871a80030004834803d03aa1544176801901a602d405b80b303e60d1c03d87130496015200cc00103aa019c13c804705da41a42aa8553007a002c1ff943b197e1c1c02a92b3116a09c409284ce800300b40388007003a0ffc0d88019006e0c8c064801300aa00845da840b0a3e02246cc8001013500de01684cf001500b6038801d07fe053400c800b099600dc009832b176a00b413e8055089a008201bc071003a0ffc0d8805500420264048808f0e3600dc3c0856680430154037800b013e037c010852480033a1c118822d0b7a004c5f08ce5000204f200ec05501a603ac005801d00e200861c8839300ad007602a808b003201bc1ec801d013610ec2118a570a0e2e1c10290e923960bb41908013009a23ea00ec01900160154037808b002a0074a1a843b07ea008426787390646161466f40218026044c1b5836d039201844a9802100be02a200ec0af06e2030200cc055001600641ff801d01864aec13884a70999007600c83ff00ea108c21d809680332a640458019246201bc21d801508462ff45828b87013a309a00cca990016006406983cf289a01bc0298ea907220e4c0e1801d015a0cfc0ee4019a576025a005c019001605640a6806f00fa02dc1ef805a8033002c0a6801901a61fb200cc06f0016053403e800d016e064c00a805500321c4c125803900f210f487482ed00260f7c54c8c0101f6509c58240798016064c0a6806f00321c4c02a824b012e495417680f2809b004c07189f702260dbc2d38b2480730c8492a90e9087a025a00cc00b02b201f401c805503260534069800d0032189c6ce808b002a14a4214403987260032005c00d009a02b4005818b033203a4023808b081601e40378d73002a2b1c0558c2700710136023800b009a19c462b834080b70a1c54c404d80f200b400987e3063a002c06980eb00aa0e4406b8129009a35cc1a387110e26092c8749326809b002c07580d300f200b4009831d0722035c094839300aa019c045840b00de005413685cb03da087c1cc84af087a3ebc23985b10a5202ac01c804d110a30fa026c03f1a2e098402f82311d2900e6358804c805b0a2c5da832b05ae016a005c00b03aa004c016807f000603540d88079065602b4138808705b6049c0498d8501322f1c98c9409014e00e2056c24100a9002e01680550482035401685cb015a108c3c8800a815b00b402a821f01aa09c40018067013e0c7406f81290b960e4c002801504da161405c402d800603540d8801506620e3464592bf24de1c4c02a8047015a0c743c080b1005a092c0d28351018900b617c828b046a0574061856723d200b456b8fa901fa0dcc99a87c2816302b418e80551ae601e405840c584e2092c2598cfe81631e0495f87130e22110c058824b21d216aa058c0c30ace026405e40ada57e1c1c0d8871319160c5c03780550186004c04d836d018101e639c800d06420c8c03c81b101aa01540568c8b257e110c38891bb0592002a056c055001e0754009807f0b96090414c82711b0a236c04c808f07be0c3a03cc00d0646003c0ea80eb00f1029e47d843103920a4c73740798646004c39c829e80e30a84163801280df1b3c39a80150de5015e6b986d902b2172c12080d90a7a12a406b403980e2111c01c404b9d12133a022c681060a169c7da401380de02c4082807916ee029c05880cf00ae11141fb83f3018e2094413882b10221e9c009804500f22ddc02b8445014e033c05883f707e6031c41588251022209c3d3801316ba50d4a0a8b2d14d6031459f404599aa1afc022401396e6237447080b116ba12f4265804516e2261c064832102360fbc0d484550e0202b41d892bb165a16440b781db1386012c0a2814304161fac0168012818f02c406783f316e60f840538b5d00f22ddc063802b09962de45b880c9196a256a063c07916ee02c406783f3005632d405880cf07e62dcc1f0807916ee2d740158b790d8a136c0638b6c814f029c5038b5300f22ddc1b4802b16f1029e05880a702c9031e2298455031a2dc2056cb71130e33549de40a796a60384569407980ae01e406780b12462)) (q (ReplayFast.packedGroup 5 0x8607180dd00922c24050897515b61cac0d49345022d00566b780288023000415682951ce900060008023001f005400881c70259000602a80250002004c02783930046003c01083fd048e3682010c22d0025003e000801300460ab401282d5001e071c0104001838e0094003805505160adc027838d07220e4c18e8023004e0914123800100650096016802480533ecc0fc806880430084103893e804f071c56b81d10f0a1f0442080312756010c01a837506624c3c5b48bf902c615049f18b4a804b071c038402394ae005c00583de80433c6c79781f91d01007e086809a803708b46be400b8016013a00cc3930231002e00d83710032006c0058359177600ac5de40198d360064267401b8012253c004802900ee006451e89e700be2244521801b005e0c8c01581410025006e004807713ce0bcc0158a450bc6007a00cc00900323a24057401980320154a1a80cc8033132c25e801901f20d6400d800b1775006e008836b00261b541b88359002a045400d80730ee221ec010806d139a0162010c045157a2734540401b80162dfa00cc12b002203bc61e803f0e562abc1b5805f0b4e004c08b86d51725005e01b80548013002400c801300aa005c00181b10036090412182fe8037015400a801700220024009800b0046128435d40098516000c02a8017006208d400a801115ae006c2508009075e1d14010840b07562f843ea917b1c42509200dc055002e002c00182410486006a010c0550016008400b8015002202ea00cc3930031008e02a81110876020c05e4021802245aa00bc03d0022005c09d87130116034c01b8039004200541ec84290076127c8f58026802f008421d8017009a03c2010c0170262054401080230d3600dc02781b1011203c2011c0210846054409880110046014c7c9402382a2013404a4017802e008c2118020804710ec01280230129009601b803907b200f4265804d0075008e01b8039002e0f6421d8235008e00bc05e80150f8e04c4031805703be2cec01187d510061f6c1d880470262018c01e917f00820a2c9eb910321da192406d802508b5008e01b8039002e0f6421d8235008e00bc05e80150f8e04c4031805703be1f548bd803d0022388481a805b0b4a013c8bf8041004640dc816839f2029016e00a81df002200bc11a87d522f6388481a863501d9015e00a801121ba40ac86f806503e90136023874d009d005e01c8047002e1c6438586270d722d9400a8047151204c40aa8c0f085202043c38150802f04c401e80150022005c09d808d08520134029c56907fe013a026c03d002204ec0988d8d049500ee008810e8073011c0064037809e) (q (ReplayFast.packedGroup 3 0xb401180010036041c01a820105623c32002c003051600b40278bb50442091412380188007013c001800902ba004c011838d000a00b4007800100623eac021803506f21f0c3ee8dc100ba375a007c04f0006004c18e90e90012007a001c013009e0c8c002800f002e000a007c0010026003c027832300460c74002802d07b243a49d58fab0836012c04a80f50022169c737835d1e1900460008f1b274603d2007c013009e0c8c18e83df002e0082001c00101ba028474b40018046000400780d0800300040e3804f0022000c00e4011809e102c00180230022004c191831d001e0084989801480230004008820713dd) (ReplayFast.packedGroup 1 0x180070001000e001801700160032001c97b00a2295c02f802f06060c6c56e8101163d00060238003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34210 : (runProg 6 (evenMask 217) (s34210,get4 s34210 0) p34210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h36 h40 h48 h68 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R Z7284 u116 116),(R u1 Z3 1)⟩,⟨Z980,Z5104,Z980,Z980⟩,⟨Z1918,(R (R (R Z5784 u36 36) u48 48) u112 112),Z1918,Z1918⟩,⟨Z2796,(R Z6598 u122 122),Z2796,Z2796⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3868,Z7459,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1282,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1282,Z1282⟩,⟨Z2147,(R Z5996 u68 68),Z2147,Z2147⟩,⟨(R u63 Z3025 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z482,(R Z4649 u106 106),(R Z7685 u116 116),Z482⟩,⟨Z1401,(R (R Z5373 u36 36) u86 86),Z1401,Z1401⟩,⟨Z2354,Z6199,Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4966 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5598 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z6416,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R Z7149 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,Z7305,(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),(R Z5141 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1958,(R (R Z5813 u48 48) u112 112),Z1958,Z1958⟩,⟨(R u127 Z2846 127),Z6658,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4058 u76 76) u86 86),Z7576,(R (R u70 Z297 70) u86 86)⟩,⟨(R u30 Z1299 30),(R (R Z5278 u84 84) u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2218,(R (R Z6026 u68 68) u122 122),Z2218,Z2218⟩,⟨Z3085,(R Z6767 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),(R Z4790 u86 86),(R (R Z7760 u98 98) u116 116),(R u79 Z551 79)⟩,⟨Z1427,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1427,Z1427⟩,⟨Z2384,(R Z6230 u122 122),Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z7053,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5002 u36 36) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5660,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z6460,Z2652,Z2652⟩,⟨Z3527,(R (R Z7171 u116 116) u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R (R Z7359 u98 98) u116 116),Z88⟩,⟨(R u88 Z1158 88),(R (R Z5187 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2033 40),(R Z5852 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6683,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4266 u86 86),(R Z7622 u122 122),(R u79 Z344 79)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5311 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2246,Z6134,Z2246,Z2246⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z6792 u68 68) u122 122),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4899 u48 48) u112 112),Z7833,(R u15 Z630 15)⟩,⟨(R Z1494 u94 94),Z5519,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2511 49),Z6271,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7079 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1800,(R Z5715 u36 36),Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R Z6536 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3602,Z7197,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z162,Z3829,(R Z7420 u116 116),Z162⟩,⟨Z1236,(R Z5222 u84 84),Z1236,Z1236⟩,⟨Z2121,Z5923,Z2121,Z2121⟩,⟨Z2968,(R (R Z6706 u116 116) u122 122),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4407 u48 48) u112 112),(R (R Z7651 u98 98) u122 122),(R u65 Z434 65)⟩,⟨Z1381,(R Z5351 u86 86),Z1381,Z1381⟩,⟨Z2319,Z6164,Z2319,Z2319⟩,⟨(R u30 Z3192 30),(R (R Z6840 u68 68) u98 98),(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4928 u76 76) u84 84),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1512 30),(R Z5550 u36 36),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2533 113),Z6314,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z7113,Z3412,Z3412⟩⟩,⟨⟨Z940,(R Z5062 u84 84),Z940,Z940⟩,⟨Z1871,(R Z5753 u36 36),Z1871,Z1871⟩,⟨Z2767,(R Z6564 u98 98),Z2767,Z2767⟩,⟨Z3642,(R Z7237 u122 122),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3703,Z7288,(R u1 Z7 1)⟩,⟨Z990,Z5112,Z990,Z990⟩,⟨Z1923,(R (R Z5792 u48 48) u112 112),Z1923,Z1923⟩,⟨(R Z2803 u86 86),Z6615,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,Z7477,(R u65 Z238 65)⟩,⟨Z1287,(R (R Z5261 u84 84) u106 106),Z1287,Z1287⟩,⟨Z2151,(R Z6006 u68 68),Z2151,Z2151⟩,⟨(R u127 Z3049 127),(R Z6749 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z491,(R (R Z4678 u48 48) u112 112),(R Z7739 u98 98),Z491⟩,⟨Z1405,(R (R Z5380 u36 36) u86 86),Z1405,Z1405⟩,⟨Z2365,Z6204,Z2365,Z2365⟩,⟨(R u127 Z3249 127),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4977 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5606,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6437 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,Z7159,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7331 u122 122),(R u65 Z31 65)⟩,⟨Z1075,Z5147,Z1075,Z1075⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5824 u48 48) u112 112),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2855,(R Z6663 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z314 15),(R Z4126 u86 86),(R Z7591 u98 98),(R u15 Z314 15)⟩,⟨Z1303,(R Z5284 u84 84),Z1303,Z1303⟩,⟨Z2225,Z6104,Z2225,Z2225⟩,⟨Z3092,(R (R Z6776 u68 68) u116 116),Z3092,Z3092⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4822 u48 48) u112 112),(R Z7764 u98 98),(R Z562 u76 76)⟩,⟨(R Z1443 u76 76),(R Z5421 u36 36),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6242,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),Z7062,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z5010 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1734 u36 36),(R (R (R Z5668 u36 36) u48 48) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2668 u36 36),Z6474,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3543,Z7176,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z7376 u122 122),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5194 u84 84) u86 86),Z1167,Z1167⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R Z5859 u48 48) u112 112),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u49 Z2920 49),(R Z6691 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u40 Z360 40),(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z7627 u116 116),(R u40 Z360 40)⟩,⟨Z1341,(R Z5328 u86 86),Z1341,Z1341⟩,⟨(R (R Z2268 u36 36) u48 48),Z6140,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R u127 Z3151 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4909 u76 76),(R Z7840 u116 116),(R u79 Z645 79)⟩,⟨Z1499,(R (R Z5528 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6278,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7097 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z875,(R (R Z5041 u76 76) u106 106),Z875,Z875⟩,⟨Z1811,Z5724,Z1811,Z1811⟩,⟨(R u113 Z2738 113),(R Z6546 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7215,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3843,Z7429,(R Z166 u36 36)⟩,⟨Z1254,(R (R Z5228 u84 84) u106 106),Z1254,Z1254⟩,⟨(R Z2134 u106 106),(R Z5962 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2981,(R Z6710 u122 122),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4498 u48 48) u112 112),Z7673,(R u65 Z446 65)⟩,⟨Z1388,(R (R Z5356 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2329,Z6170,Z2329,Z2329⟩,⟨(R u30 Z3197 30),(R (R Z6846 u68 68) u98 98),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z704,(R (R Z4935 u76 76) u84 84),Z704,Z704⟩,⟨(R u30 Z1516 30),(R Z5559 u106 106),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2539 113),Z6331,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,(R Z7117 u122 122),Z3418,Z3418⟩⟩,⟨⟨Z962,(R Z5071 u84 84),Z962,Z962⟩,⟨Z1892,(R Z5758 u36 36),Z1892,Z1892⟩,⟨Z2774,Z6570,Z2774,Z2774⟩,⟨Z3649,(R Z7253 u98 98),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R Z7292 u122 122),(R u1 Z14 1)⟩,⟨Z1027,(R Z5128 u36 36),Z1027,Z1027⟩,⟨(R u40 Z1927 40),(R Z5799 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z2808 63),(R Z6620 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u70 Z282 70),Z3885,Z7481,(R u70 Z282 70)⟩,⟨Z1291,(R Z5267 u84 84),Z1291,Z1291⟩,⟨Z2155,(R Z6014 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R Z6756 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7746 u98 98),(R (R Z508 u76 76) u106 106)⟩,⟨Z1409,(R Z5389 u86 86),Z1409,Z1409⟩,⟨(R Z2369 u48 48),Z6218,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3253 127),Z7040,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4982 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1649 88),(R (R Z5628 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2609 49),Z6442,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3506,Z7163,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3747,Z7339,(R u1 Z38 1)⟩,⟨(R u30 Z1094 30),(R Z5156 u36 36),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2015,(R (R Z5834 u48 48) u112 112),Z2015,Z2015⟩,⟨(R u40 Z2865 40),Z6668,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z323,Z4146,(R Z7595 u98 98),Z323⟩,⟨(R u30 Z1307 30),(R (R Z5296 u84 84) u106 106),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2235,Z6111,Z2235,Z2235⟩,⟨Z3097,(R Z6781 u68 68),Z3097,Z3097⟩⟩,⟨⟨Z580,(R (R (R Z4864 u36 36) u48 48) u112 112),(R (R Z7768 u98 98) u122 122),Z580⟩,⟨Z1447,(R Z5447 u106 106),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6254 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),Z7066,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5019 u36 36) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1765,Z1765⟩,⟨(R Z2673 u36 36),(R Z6482 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3560,Z7184,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,Z7390,(R u65 Z128 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),Z5868,(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨(R u49 Z2932 49),Z6696,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z4354 u48 48) u112 112),(R (R Z7631 u116 116) u122 122),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1364,(R (R Z5333 u86 86) u106 106),Z1364,Z1364⟩,⟨(R (R Z2292 u76 76) u106 106),Z6152,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R Z6821 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4919 u76 76),(R Z7845 u122 122),(R u79 Z656 79)⟩,⟨(R u30 Z1504 30),(R Z5535 u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2525 113),Z6288,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩,⟨⟨Z889,(R (R (R Z5051 u48 48) u76 76) u112 112),Z889,Z889⟩,⟨Z1815,(R Z5737 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2745 113),(R Z6555 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7224 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3849,(R Z7445 u98 98),(R u1 Z207 1)⟩,⟨Z1260,(R (R Z5237 u36 36) u84 84),Z1260,Z1260⟩,⟨Z2139,(R Z5970 u68 68),Z2139,Z2139⟩,⟨Z2988,(R Z6732 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),(R Z4558 u36 36),(R Z7677 u122 122),(R u65 Z452 65)⟩,⟨Z1393,(R Z5362 u86 86),Z1393,Z1393⟩,⟨Z2341,Z6176,Z2341,Z2341⟩,⟨(R Z3224 u122 122),(R (R Z6862 u68 68) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4940 u76 76) u86 86),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u30 Z1520 30),(R (R Z5573 u48 48) u112 112),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2543 49),(R Z6338 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z7133 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R Z966 u84 84),(R Z5077 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1897,Z1897⟩,⟨Z2778,Z6580,Z2778,Z2778⟩,⟨Z3665,Z7263,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,Z7298,(R u65 Z21 65)⟩,⟨Z1048,Z5135,Z1048,Z1048⟩,⟨(R u40 Z1935 40),(R (R Z5803 u48 48) u112 112),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2834 127),(R Z6627 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z291 70),Z3994,(R Z7486 u116 116),(R u70 Z291 70)⟩,⟨(R u30 Z1295 30),(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2211,(R (R Z6019 u68 68) u116 116),Z2211,Z2211⟩,⟨Z3068,(R Z6762 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4780 u48 48) u84 84) u112 112),(R (R Z7756 u98 98) u116 116),(R u15 Z518 15)⟩,⟨Z1413,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1413,Z1413⟩,⟨Z2373,(R Z6224 u116 116),Z2373,Z2373⟩,⟨(R u127 Z3257 127),Z7048,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4991 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5653 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6454 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7167 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R Z7354 u98 98),(R u1 Z45 1)⟩,⟨(R Z1151 u24 24),(R Z5176 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5846 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2876 40),(R Z6672 u122 122),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4238 u48 48) u84 84) u112 112),Z7610,(R u79 Z335 79)⟩,⟨Z1322,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1322,Z1322⟩,⟨Z2240,Z6122,Z2240,Z2240⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6788 u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z590,(R (R Z4879 u48 48) u112 112),(R Z7814 u122 122),Z590⟩,⟨Z1490,Z5509,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6260,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7072 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5026 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,(R (R Z5702 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R Z6490 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3577,Z7190,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z146,Z3817,(R Z7395 u116 116),Z146⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5205 u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2105,Z5895,Z2105,Z2105⟩,⟨(R u113 Z2956 113),(R Z6700 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4398,(R Z7647 u98 98),(R u1 Z414 1)⟩,⟨Z1371,(R Z5341 u86 86),Z1371,Z1371⟩,⟨Z2300,(R Z6159 u116 116),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4924 u76 76) u84 84),(R (R Z7850 u116 116) u122 122),(R u79 Z660 79)⟩,⟨(R u30 Z1508 30),(R (R Z5544 u36 36) u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2529 113),Z6302,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3366,(R Z7106 u122 122),Z3366,Z3366⟩⟩,⟨⟨(R Z915 u86 86),(R Z5055 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R (R Z5748 u48 48) u112 112),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116)⟩,⟨Z2757,(R (R Z6559 u98 98) u116 116),Z2757,Z2757⟩,⟨Z3635,Z7233,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3861,(R (R Z7450 u98 98) u116 116),(R Z218 u6 6)⟩,⟨Z1267,(R Z5247 u84 84),Z1267,Z1267⟩,⟨Z2143,(R (R Z5990 u68 68) u98 98),Z2143,Z2143⟩,⟨Z3018,(R (R Z6738 u68 68) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z472,Z4609,(R Z7681 u122 122),Z472⟩,⟨Z1397,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1397,Z1397⟩,⟨Z2345,(R Z6194 u98 98),Z2345,Z2345⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6874 u68 68),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u30 Z1526 30),(R (R Z5583 u48 48) u112 112),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u49 Z2547 49),Z6402,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,(R Z7142 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z973,(R Z5085 u86 86),Z973,Z973⟩,⟨Z1905,(R (R Z5773 u36 36) u106 106),Z1905,Z1905⟩,⟨Z2787,(R Z6590 u116 116),Z2787,Z2787⟩,⟨Z3690,Z7279,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,Z7285,(R u1 Z4 1)⟩,⟨Z984,(R Z5105 u36 36),Z984,Z984⟩,⟨Z1919,(R (R (R Z5785 u36 36) u48 48) u112 112),Z1919,Z1919⟩,⟨Z2800,(R Z6600 u122 122),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7460 u122 122),(R u65 Z232 65)⟩,⟨Z1283,(R Z5257 u84 84),Z1283,Z1283⟩,⟨Z2148,(R Z5998 u68 68),Z2148,Z2148⟩,⟨(R u63 Z3036 63),(R Z6746 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z483,(R Z4651 u106 106),(R (R Z7686 u116 116) u122 122),Z483⟩,⟨Z1402,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1402,Z1402⟩,⟨Z2355,Z6200,Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R Z6879 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4968 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5599,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),Z6419,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3491,Z7150,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7306 u122 122),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),(R (R Z5144 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u70 Z1959 70),(R Z5817 u106 106),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4066 u76 76),(R Z7577 u122 122),(R (R u70 Z298 70) u86 86)⟩,⟨(R u30 Z1300 30),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2219,(R (R Z6027 u68 68) u122 122),Z2219,Z2219⟩,⟨Z3086,(R (R Z6769 u68 68) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z7761 u98 98),(R u79 Z555 79)⟩,⟨Z1433,(R Z5416 u86 86),Z1433,Z1433⟩,⟨Z2394,(R Z6231 u122 122),Z2394,Z2394⟩,⟨(R u127 Z3263 127),Z7055,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5003 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5661,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,Z6464,Z2654,Z2654⟩,⟨Z3536,(R Z7172 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R Z7360 u98 98),(R u1 Z89 1)⟩,⟨(R u88 Z1159 88),(R (R Z5188 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2034 40),(R (R Z5853 u48 48) u112 112),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2912,(R Z6685 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R Z4270 u86 86),Z7623,(R u79 Z346 79)⟩,⟨(R Z1338 u122 122),(R Z5312 u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2252,Z6135,Z2252,Z2252⟩,⟨Z3124,(R (R Z6808 u68 68) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4900 u48 48) u112 112),(R Z7836 u122 122),(R u15 Z631 15)⟩,⟨(R Z1495 u94 94),Z5521,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2514 49),Z6272,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,Z7080,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5037 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1801,(R Z5716 u36 36),Z1801,Z1801⟩,⟨(R u113 Z2731 113),(R Z6538 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3603,Z7198,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,(R Z7422 u122 122),(R Z163 u36 36)⟩,⟨Z1239,(R Z5223 u84 84),Z1239,Z1239⟩,⟨(R Z2130 u106 106),(R Z5943 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2976,(R (R Z6707 u116 116) u122 122),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z4410,Z7655,(R u65 Z437 65)⟩,⟨Z1382,(R Z5352 u86 86),Z1382,Z1382⟩,⟨Z2326,(R Z6166 u122 122),Z2326,Z2326⟩,⟨Z3194,(R (R Z6842 u68 68) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u30 Z690 30),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1513 30),(R Z5552 u106 106),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2534 113),Z6315,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z7114,Z3413,Z3413⟩⟩,⟨⟨Z941,(R (R Z5063 u36 36) u84 84),Z941,Z941⟩,⟨Z1873,(R (R Z5754 u36 36) u106 106),Z1873,Z1873⟩,⟨Z2768,(R (R Z6566 u98 98) u122 122),Z2768,Z2768⟩,⟨Z3644,(R Z7249 u98 98),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R Z7289 u122 122),(R u1 Z8 1)⟩,⟨(R Z992 u24 24),Z5114,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1924,(R Z5796 u106 106),Z1924,Z1924⟩,⟨(R Z2804 u86 86),Z6616,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R Z7478 u122 122),(R u65 Z239 65)⟩,⟨Z1288,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1288,Z1288⟩,⟨Z2152,(R Z6007 u68 68),Z2152,Z2152⟩,⟨(R u127 Z3050 127),(R Z6751 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z502,(R (R Z4694 u48 48) u112 112),(R (R Z7740 u98 98) u122 122),Z502⟩,⟨Z1406,(R (R Z5381 u36 36) u86 86),Z1406,Z1406⟩,⟨Z2366,Z6210,Z2366,Z2366⟩,⟨(R u127 Z3250 127),(R (R Z6883 u68 68) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4978 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5607,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6438 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,(R Z7160 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R Z7333 u98 98),(R u65 Z34 65)⟩,⟨(R u30 Z1081 30),(R (R (R Z5153 u36 36) u48 48) u112 112),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1977,(R (R Z5828 u48 48) u112 112),Z1977,Z1977⟩,⟨Z2859,(R Z6664 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),Z4134,(R Z7592 u98 98),(R u15 Z315 15)⟩,⟨Z1304,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1304,Z1304⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨Z3094,(R Z6777 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z567,Z4825,(R (R Z7765 u98 98) u122 122),Z567⟩,⟨(R (R Z1444 u76 76) u84 84),Z5423,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2399 u106 106),Z6244,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3269 63),Z7063,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z5011 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1735 u36 36),(R Z5671 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2670 u36 36),Z6476,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3553,(R Z7178 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R Z7385 u116 116),(R u1 Z104 1)⟩,⟨Z1181,(R (R Z5195 u84 84) u86 86),Z1181,Z1181⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R Z5863 u48 48) u112 112),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u49 Z2921 49),(R Z6692 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4306 u86 86),Z7628,(R u40 Z371 40)⟩,⟨Z1343,(R Z5329 u86 86),Z1343,Z1343⟩,⟨Z2276,Z6146,Z2276,Z2276⟩,⟨(R u127 Z3152 127),(R Z6816 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4910 u76 76),(R (R Z7841 u116 116) u122 122),(R u79 Z646 79)⟩,⟨(R u30 Z1501 30),Z5529,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2519 49),Z6280,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3327,Z7098,Z3327,Z3327⟩⟩,⟨⟨Z886,(R (R (R Z5043 u48 48) u76 76) u112 112),Z886,Z886⟩,⟨Z1812,(R (R Z5728 u48 48) u112 112),Z1812,Z1812⟩,⟨(R u113 Z2739 113),(R Z6547 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7217 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3845,(R Z7431 u116 116),(R Z167 u36 36)⟩,⟨Z1256,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1256,Z1256⟩,⟨Z2135,(R Z5963 u68 68),Z2135,Z2135⟩,⟨Z2984,(R Z6711 u122 122),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),Z4502,Z7674,(R u65 Z447 65)⟩,⟨Z1389,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1389,Z1389⟩,⟨Z2330,Z6172,Z2330,Z2330⟩,⟨Z3198,(R (R (R Z6847 u68 68) u98 98) u122 122),Z3198,Z3198⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4936 u76 76) u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u30 Z1517 30),(R (R Z5562 u48 48) u112 112),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2540 113),Z6334,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7129 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z963,(R Z5072 u84 84),Z963,Z963⟩,⟨Z1893,(R Z5759 u36 36),Z1893,Z1893⟩,⟨Z2775,Z6571,Z2775,Z2775⟩,⟨Z3651,(R (R Z7254 u98 98) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7294,(R u1 Z18 1)⟩,⟨Z1032,Z5129,Z1032,Z1032⟩,⟨Z1929,(R Z5800 u106 106),Z1929,Z1929⟩,⟨(R u63 Z2814 63),Z6622,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z284 70),Z3886,(R Z7482 u122 122),(R u70 Z284 70)⟩,⟨Z1292,(R (R Z5268 u36 36) u84 84),Z1292,Z1292⟩,⟨Z2156,(R Z6015 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z6759 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4758 u36 36),(R (R Z7747 u98 98) u122 122),(R (R Z509 u76 76) u106 106)⟩,⟨Z1410,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1410,Z1410⟩,⟨(R Z2370 u48 48),Z6219,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3254 127),Z7041,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2610 49),Z6443,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R Z7164 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7340 u116 116),(R u1 Z39 1)⟩,⟨(R (R Z1099 u6 6) u24 24),(R (R Z5161 u48 48) u112 112),(R (R Z1099 u6 6) u24 24),(R (R Z1099 u6 6) u24 24)⟩,⟨Z2016,Z5836,Z2016,Z2016⟩,⟨Z2870,(R Z6669 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4174 u48 48) u112 112),(R (R Z7596 u98 98) u122 122),(R u79 Z328 79)⟩,⟨Z1308,(R (R Z5297 u84 84) u106 106),Z1308,Z1308⟩,⟨Z2236,Z6112,Z2236,Z2236⟩,⟨Z3107,(R (R Z6783 u68 68) u98 98),Z3107,Z3107⟩⟩,⟨⟨Z581,(R Z4866 u36 36),(R (R Z7795 u116 116) u122 122),Z581⟩,⟨(R u30 Z1452 30),Z5463,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6255 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7067 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5020 u36 36) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1786 u36 36),(R Z5692 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R Z6484 u116 116),Z2700,Z2700⟩,⟨Z3561,(R Z7185 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7391 u122 122),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R (R Z5199 u84 84) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2083,(R (R Z5869 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6697 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4370,(R Z7632 u122 122),Z406⟩,⟨Z1366,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1366,Z1366⟩,⟨(R (R Z2293 u76 76) u112 112),Z6155,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3163 127),(R Z6823 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4920 u76 76),(R Z7846 u116 116),(R u79 Z657 79)⟩,⟨(R u30 Z1505 30),(R (R Z5538 u48 48) u112 112),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2526 113),(R Z6290 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7103,Z3357,Z3357⟩⟩,⟨⟨Z910,(R (R (R Z5052 u48 48) u76 76) u112 112),Z910,Z910⟩,⟨Z1817,(R (R Z5743 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2750,(R Z6556 u98 98),Z2750,Z2750⟩,⟨Z3620,Z7225,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3854,(R Z7447 u98 98),(R u1 Z211 1)⟩,⟨Z1262,(R Z5238 u84 84),Z1262,Z1262⟩,⟨Z2140,(R Z5972 u68 68),Z2140,Z2140⟩,⟨Z2989,(R Z6733 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z455,(R (R (R Z4574 u36 36) u48 48) u112 112),Z7678,Z455⟩,⟨Z1394,(R (R Z5363 u36 36) u86 86),Z1394,Z1394⟩,⟨Z2342,Z6182,Z2342,Z2342⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6869 u68 68),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4941 u76 76) u86 86),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u30 Z1521 30),(R (R Z5577 u48 48) u112 112),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u49 Z2544 49),(R Z6346 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,(R (R Z7134 u98 98) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5078 u36 36) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z5765 u36 36),Z1899,Z1899⟩,⟨Z2779,Z6584,Z2779,Z2779⟩,⟨Z3666,Z7268,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,Z7299,(R u65 Z22 65)⟩,⟨Z1049,Z5136,Z1049,Z1049⟩,⟨(R u40 Z1936 40),(R (R Z5807 u48 48) u112 112),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2837 127),(R Z6628 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3998,(R (R Z7487 u116 116) u122 122),(R (R u70 Z294 70) u86 86)⟩,⟨Z1296,(R (R Z5274 u36 36) u84 84),Z1296,Z1296⟩,⟨Z2212,(R Z6022 u68 68),Z2212,Z2212⟩,⟨Z3071,(R (R Z6763 u68 68) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),(R Z4785 u86 86),(R Z7757 u98 98),(R u15 Z519 15)⟩,⟨Z1414,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1414,Z1414⟩,⟨(R Z2374 u48 48),Z6226,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3258 127),(R Z7050 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4993 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5654,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6455 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z7168,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3769,(R Z7356 u98 98),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1153 u24 24),(R Z5177 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),Z6675,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4242 u84 84),(R Z7611 u122 122),(R u79 Z340 79)⟩,⟨Z1328,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1328,Z1328⟩,⟨Z2241,(R Z6130 u98 98),Z2241,Z2241⟩,⟨(R Z3120 u122 122),(R Z6789 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z591,(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z7815 u116 116),Z591⟩,⟨Z1491,Z5510,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6262,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),Z7074,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5027 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1797,(R (R Z5703 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u49 Z2707 49),(R Z6492 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R Z7192 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z147,Z3823,(R (R Z7396 u116 116) u122 122),Z147⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5206 u84 84) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2107,Z5903,Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R Z6702 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4402,(R Z7648 u98 98),(R u1 Z415 1)⟩,⟨Z1375,(R (R Z5342 u36 36) u86 86),Z1375,Z1375⟩,⟨Z2316,(R Z6160 u116 116),Z2316,Z2316⟩,⟨Z3175,(R Z6827 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z669,(R (R Z4925 u76 76) u84 84),(R Z7851 u122 122),Z669⟩,⟨(R u30 Z1509 30),(R Z5545 u36 36),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2530 113),Z6304,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3385,(R Z7108 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z917,(R (R Z5057 u84 84) u86 86),Z917,Z917⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R Z5749 u48 48) u112 112),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨Z2762,(R (R Z6560 u98 98) u116 116),Z2762,Z2762⟩,⟨Z3637,Z7234,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3863,(R Z7451 u98 98),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1268,(R (R Z5248 u36 36) u84 84),Z1268,Z1268⟩,⟨Z2144,(R (R Z5991 u68 68) u98 98),Z2144,Z2144⟩,⟨(R u63 Z3019 63),(R Z6740 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z475,Z4617,(R Z7682 u116 116),Z475⟩,⟨Z1398,(R Z5370 u86 86),Z1398,Z1398⟩,⟨Z2347,(R Z6195 u98 98),Z2347,Z2347⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6875 u68 68) u116 116),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1553,Z5585,Z1553,Z1553⟩,⟨(R u49 Z2548 49),(R Z6410 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z7144 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z974,(R Z5086 u86 86),Z974,Z974⟩,⟨Z1906,(R (R (R Z5775 u36 36) u48 48) u112 112),Z1906,Z1906⟩,⟨Z2790,Z6594,Z2790,Z2790⟩,⟨Z3691,(R Z7280 u116 116),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,(R Z7286 u122 122),(R u1 Z5 1)⟩,⟨Z985,(R Z5108 u106 106),Z985,Z985⟩,⟨Z1920,(R Z5786 u36 36),Z1920,Z1920⟩,⟨(R Z2801 u86 86),Z6607,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R Z7465 u116 116),(R u65 Z233 65)⟩,⟨Z1285,(R (R Z5258 u36 36) u84 84),Z1285,Z1285⟩,⟨Z2149,(R Z5999 u68 68),Z2149,Z2149⟩,⟨(R u63 Z3037 63),(R (R Z6747 u68 68) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z484,(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z7733 u98 98),Z484⟩,⟨Z1403,(R (R (R (R Z5378 u36 36) u48 48) u86 86) u112 112),Z1403,Z1403⟩,⟨Z2357,Z6202,Z2357,Z2357⟩,⟨(R u63 Z3247 63),(R (R Z6880 u68 68) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4969 u36 36) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5604 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),Z6428,(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3493,(R Z7151 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7322 u98 98),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),Z5145,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u70 Z1960 70),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4070 u76 76),(R Z7588 u98 98),(R (R u70 Z299 70) u86 86)⟩,⟨(R u30 Z1301 30),(R Z5282 u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2223,Z6102,Z2223,Z2223⟩,⟨Z3087,(R Z6774 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),(R Z4816 u36 36),(R (R Z7762 u98 98) u122 122),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5417 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6232 u122 122),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),Z7056,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5662,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,Z6470,Z2656,Z2656⟩,⟨Z3539,Z7173,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R (R Z7361 u98 98) u122 122),(R u1 Z90 1)⟩,⟨(R u88 Z1161 88),(R (R Z5189 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2040 40),(R (R Z5857 u48 48) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2914 49),(R Z6687 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z349,(R Z4290 u86 86),Z7625,Z349⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5315 u86 86),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2258,Z6136,Z2258,Z2258⟩,⟨(R u63 Z3127 63),(R Z6812 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4904 u76 76) u84 84),(R Z7837 u116 116),(R u15 Z633 15)⟩,⟨(R Z1496 u94 94),Z5523,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2515 49),Z6275,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z7081 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R (R Z5721 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R Z6539 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3604,(R Z7199 u116 116),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3831,(R Z7424 u98 98),(R Z164 u36 36)⟩,⟨Z1242,(R Z5224 u84 84),Z1242,Z1242⟩,⟨(R Z2131 u106 106),Z5947,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2977,(R (R Z6708 u116 116) u122 122),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z4458,Z7662,(R u65 Z440 65)⟩,⟨Z1383,(R (R Z5353 u36 36) u86 86),Z1383,Z1383⟩,⟨Z2327,(R Z6167 u122 122),Z2327,Z2327⟩,⟨(R u30 Z3195 30),(R (R Z6844 u68 68) u98 98),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u30 Z1514 30),(R (R Z5555 u48 48) u112 112),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2536 113),Z6319,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3415,(R Z7115 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z960,(R (R Z5066 u84 84) u106 106),Z960,Z960⟩,⟨Z1874,(R Z5755 u36 36),Z1874,Z1874⟩,⟨Z2769,(R (R Z6567 u98 98) u122 122),Z2769,Z2769⟩,⟨Z3645,(R Z7251 u98 98),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R Z7290 u116 116),(R u1 Z9 1)⟩,⟨(R Z995 u24 24),Z5116,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1925 40),(R Z5797 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2805 u86 86),(R Z6618 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u70 Z275 70),Z3882,Z7479,(R u70 Z275 70)⟩,⟨(R u30 Z1289 30),(R Z5265 u84 84),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2153,(R Z6011 u68 68),Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z6752 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4710 u48 48) u112 112),(R Z7743 u98 98),(R Z506 u76 76)⟩,⟨Z1407,(R (R Z5383 u86 86) u106 106),Z1407,Z1407⟩,⟨Z2367,Z6211,Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z7037,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4980 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,(R (R (R Z5613 u36 36) u48 48) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z6440 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3503,Z7161,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3745,Z7337,Z35⟩,⟨Z1083,(R Z5154 u36 36),Z1083,Z1083⟩,⟨(R u40 Z1978 40),(R (R Z5832 u48 48) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2860,Z6666,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z318 15),Z4138,(R Z7593 u98 98),(R u15 Z318 15)⟩,⟨(R u30 Z1305 30),(R (R Z5292 u84 84) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2230,Z6108,Z2230,Z2230⟩,⟨Z3095,(R (R Z6778 u68 68) u122 122),Z3095,Z3095⟩⟩,⟨⟨Z576,(R (R Z4855 u48 48) u112 112),(R (R Z7766 u98 98) u116 116),Z576⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5427 u48 48) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6246,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3271 63),Z7064,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1736 u36 36),Z5679,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),Z6480,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3557,Z7180,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R Z7387 u122 122),(R u65 Z126 65)⟩,⟨(R u88 Z1216 88),(R (R Z5196 u84 84) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z5864 u48 48) u112 112),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u49 Z2927 49),Z6694,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4309 u86 86),(R Z7629 u122 122),(R (R Z374 u6 6) u24 24)⟩,⟨Z1356,(R (R Z5330 u36 36) u86 86),Z1356,Z1356⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6147,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3153 127),(R (R Z6817 u68 68) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4911 u36 36) u76 76),(R Z7842 u122 122),(R u79 Z647 79)⟩,⟨(R u30 Z1502 30),Z5531,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2522 49),(R Z6282 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3328,Z7099,Z3328,Z3328⟩⟩,⟨⟨Z887,(R (R (R Z5047 u48 48) u76 76) u112 112),Z887,Z887⟩,⟨Z1813,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1813,Z1813⟩,⟨(R u113 Z2743 113),(R Z6548 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,Z7222,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3847,Z7432,Z194⟩,⟨Z1257,(R Z5234 u84 84),Z1257,Z1257⟩,⟨Z2137,(R Z5964 u68 68),Z2137,Z2137⟩,⟨Z2986,(R Z6712 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4538 u48 48) u112 112),(R Z7675 u116 116),(R u65 Z449 65)⟩,⟨Z1390,(R Z5360 u86 86),Z1390,Z1390⟩,⟨Z2338,Z6174,Z2338,Z2338⟩,⟨Z3211,(R (R Z6855 u68 68) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4938 u76 76) u86 86),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u30 Z1518 30),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2541,Z6335,Z2541,Z2541⟩,⟨Z3434,(R Z7131 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R Z964 u84 84),(R Z5074 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z5760 u36 36),Z1894,Z1894⟩,⟨Z2776,Z6578,Z2776,Z2776⟩,⟨Z3661,(R Z7255 u98 98),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,Z7295,(R u65 Z19 65)⟩,⟨Z1038,(R Z5131 u106 106),Z1038,Z1038⟩,⟨Z1930,(R Z5801 u106 106),Z1930,Z1930⟩,⟨(R u63 Z2815 63),Z6623,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z286 70),(R Z3982 u84 84),Z7484,(R u70 Z286 70)⟩,⟨(R u30 Z1293 30),(R (R Z5269 u36 36) u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2189,(R Z6016 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6760 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4764 u48 48) u112 112),(R Z7754 u98 98),(R Z510 u106 106)⟩,⟨Z1411,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1411,Z1411⟩,⟨(R Z2371 u48 48),Z6220,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3255 127),(R Z7043 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4988 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1652 88),(R (R Z5643 u48 48) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2632 113),(R Z6446 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3512,Z7165,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7341,(R u1 Z43 1)⟩,⟨Z1129,(R (R Z5168 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2022,(R (R (R Z5839 u48 48) u106 106) u112 112),Z2022,Z2022⟩,⟨(R u40 Z2871 40),(R Z6670 u122 122),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z331 79),Z4178,Z7603,(R u79 Z331 79)⟩,⟨Z1316,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1316,Z1316⟩,⟨Z2237,Z6118,Z2237,Z2237⟩,⟨Z3116,(R Z6784 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z588,(R Z4867 u36 36),(R Z7796 u122 122),Z588⟩,⟨(R u30 Z1453 30),(R (R (R Z5469 u36 36) u48 48) u112 112),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6256 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),Z7069,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5022 u76 76) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1788 u36 36),(R (R Z5694 u48 48) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),Z6486,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,Z7186,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R Z7392 u116 116),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2084,(R (R Z5870 u48 48) u112 112),Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z6698 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R Z7644 u98 98),(R u1 Z408 1)⟩,⟨Z1369,(R Z5339 u86 86),Z1369,Z1369⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6156,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z6824 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4921 u76 76) u84 84) u86 86),(R (R Z7847 u116 116) u122 122),(R u79 Z658 79)⟩,⟨(R u30 Z1506 30),Z5540,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2527 113),(R Z6292 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7104 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5053 u48 48) u76 76) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5746,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2753,(R (R Z6557 u98 98) u116 116),Z2753,Z2753⟩,⟨Z3632,(R Z7226 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3858,(R Z7448 u98 98),(R u1 Z212 1)⟩,⟨Z1264,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1264,Z1264⟩,⟨Z2141,(R Z5978 u68 68),Z2141,Z2141⟩,⟨Z2990,(R Z6735 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z459,(R (R (R Z4576 u36 36) u48 48) u112 112),(R Z7679 u116 116),Z459⟩,⟨Z1395,(R Z5364 u86 86),Z1395,Z1395⟩,⟨Z2343,Z6184,Z2343,Z2343⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6870 u68 68),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1522 30),(R (R Z5581 u48 48) u112 112),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u49 Z2545 49),(R Z6347 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7135 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z969,(R (R Z5081 u86 86) u106 106),Z969,Z969⟩,⟨Z1900,(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),Z1900,Z1900⟩,⟨Z2781,Z6587,Z2781,Z2781⟩,⟨Z3670,(R Z7269 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,Z7303,(R u65 Z24 65)⟩,⟨Z1063,Z5137,Z1063,Z1063⟩,⟨(R u40 Z1938 40),(R (R Z5811 u48 48) u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2840 127),Z6655,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z295 70),(R (R Z4034 u48 48) u112 112),(R Z7488 u122 122),(R u70 Z295 70)⟩,⟨Z1297,(R (R Z5275 u36 36) u84 84),Z1297,Z1297⟩,⟨Z2214,(R Z6023 u68 68),Z2214,Z2214⟩,⟨Z3073,(R Z6764 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),(R Z4787 u86 86),(R (R Z7758 u98 98) u122 122),(R u15 Z531 15)⟩,⟨Z1421,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1421,Z1421⟩,⟨Z2382,Z6227,Z2382,Z2382⟩,⟨(R u127 Z3259 127),Z7051,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5000 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6456 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R Z7169 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3771,(R Z7357 u98 98),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1154 u24 24),(R (R Z5179 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),(R (R (R Z5848 u48 48) u106 106) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2889 88),(R Z6679 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4258 u86 86),(R Z7620 u116 116),(R u79 Z341 79)⟩,⟨(R Z1335 u94 94),(R (R (R Z5309 u48 48) u84 84) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2242,(R Z6131 u98 98),Z2242,Z2242⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6790 u68 68) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z618,(R (R Z4894 u48 48) u112 112),(R (R Z7816 u116 116) u122 122),Z618⟩,⟨Z1492,(R Z5511 u36 36),Z1492,Z1492⟩,⟨(R u49 Z2509 49),Z6264,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z7076,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5028 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1798,(R (R Z5704 u48 48) u112 112),Z1798,Z1798⟩,⟨(R u49 Z2718 49),(R Z6534 u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3579,Z7193,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z149,Z3826,(R Z7397 u122 122),Z149⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5207 u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2108,(R Z5915 u98 98),Z2108,Z2108⟩,⟨(R Z2961 u122 122),(R Z6703 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4405 u48 48) u112 112),(R (R Z7649 u98 98) u116 116),(R u1 Z420 1)⟩,⟨Z1376,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1376,Z1376⟩,⟨Z2317,Z6162,Z2317,Z2317⟩,⟨Z3177,(R (R Z6828 u68 68) u122 122),Z3177,Z3177⟩⟩,⟨⟨Z671,(R (R Z4926 u76 76) u84 84),(R (R Z7852 u116 116) u122 122),Z671⟩,⟨(R u30 Z1510 30),(R (R (R Z5547 u36 36) u48 48) u112 112),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2531 113),(R Z6310 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z7110,Z3392,Z3392⟩⟩,⟨⟨Z922,(R Z5059 u84 84),Z922,Z922⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5750,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2763,(R Z6562 u98 98),Z2763,Z2763⟩,⟨Z3639,(R Z7235 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3864,(R (R Z7452 u98 98) u122 122),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1273,(R Z5249 u84 84),Z1273,Z1273⟩,⟨Z2145,(R (R Z5992 u68 68) u98 98),Z2145,Z2145⟩,⟨(R u63 Z3023 63),(R Z6742 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z478,(R (R Z4634 u48 48) u112 112),Z7683,Z478⟩,⟨Z1399,(R Z5371 u86 86),Z1399,Z1399⟩,⟨Z2348,(R Z6196 u98 98),Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z6876 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4950 u76 76) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5589,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6411 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,Z7146,Z3467,Z3467⟩⟩,⟨⟨Z978,(R Z5087 u86 86),Z978,Z978⟩,⟨Z1911,(R (R (R Z5779 u36 36) u48 48) u112 112),Z1911,Z1911⟩,⟨Z2791,Z6595,Z2791,Z2791⟩,⟨Z3692,(R Z7282 u122 122),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3701,(R Z7287 u116 116),(R u1 Z6 1)⟩,⟨Z986,(R (R Z5111 u48 48) u112 112),Z986,Z986⟩,⟨Z1922,(R Z5787 u36 36),Z1922,Z1922⟩,⟨(R Z2802 u86 86),Z6611,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R Z7467 u122 122),(R u65 Z237 65)⟩,⟨Z1286,(R Z5259 u84 84),Z1286,Z1286⟩,⟨Z2150,(R Z6000 u68 68),Z2150,Z2150⟩,⟨(R u127 Z3045 127),(R Z6748 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z485,(R (R (R Z4660 u48 48) u106 106) u112 112),(R (R Z7738 u98 98) u116 116),Z485⟩,⟨Z1404,(R (R Z5379 u36 36) u86 86),Z1404,Z1404⟩,⟨Z2358,Z6203,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5605,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨Z3495,Z7158,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,Z7330,(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),Z5146,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u70 Z1970 70),Z5823,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u127 Z2852 127),(R Z6662 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4122 u84 84),(R Z7589 u98 98),(R u15 Z308 15)⟩,⟨Z1302,(R Z5283 u84 84),Z1302,Z1302⟩,⟨Z2224,Z6103,Z2224,Z2224⟩,⟨Z3091,(R Z6775 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),(R Z4819 u106 106),(R (R Z7763 u98 98) u116 116),(R u79 Z557 79)⟩,⟨(R Z1442 u84 84),Z5419,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6234,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7058 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5009 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1733 u36 36),(R Z5663 u36 36),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2665,Z6472,Z2665,Z2665⟩,⟨Z3540,Z7175,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,Z7375,(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),Z5191,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2046 40),(R (R Z5858 u48 48) u112 112),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u49 Z2917 49),(R Z6688 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z353,(R Z4294 u86 86),(R Z7626 u122 122),Z353⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5323 u48 48) u86 86) u112 112),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6139,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3140 63),(R Z6813 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4905 u76 76) u86 86),(R Z7839 u122 122),(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),(R Z5525 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2516 49),Z6276,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,Z7095,Z3325,Z3325⟩⟩,⟨⟨Z864,(R (R Z5040 u76 76) u106 106),Z864,Z864⟩,⟨Z1809,Z5723,Z1809,Z1809⟩,⟨(R u113 Z2733 113),(R Z6540 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,Z7200,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3842,Z7426,(R Z165 u36 36)⟩,⟨Z1251,(R (R Z5225 u36 36) u84 84),Z1251,Z1251⟩,⟨(R Z2133 u106 106),(R Z5958 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2978,(R Z6709 u122 122),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z4470,Z7665,(R u65 Z441 65)⟩,⟨Z1387,(R Z5354 u86 86),Z1387,Z1387⟩,⟨Z2328,(R Z6168 u122 122),Z2328,Z2328⟩,⟨(R u30 Z3196 30),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4934 u76 76) u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u30 Z1515 30),Z5558,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2538 113),Z6327,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7116,Z3417,Z3417⟩⟩,⟨⟨Z961,(R (R (R Z5069 u48 48) u84 84) u112 112),Z961,Z961⟩,⟨Z1887,(R (R (R Z5757 u36 36) u48 48) u112 112),Z1887,Z1887⟩,⟨Z2773,(R (R Z6568 u98 98) u122 122),Z2773,Z2773⟩,⟨Z3647,(R Z7252 u98 98),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R (R Z7291 u116 116) u122 122),(R u1 Z12 1)⟩,⟨Z1025,Z5127,Z1025,Z1025⟩,⟨(R u40 Z1926 40),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2806,(R Z6619 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z277 70),Z3883,(R Z7480 u116 116),(R u70 Z277 70)⟩,⟨Z1290,(R Z5266 u84 84),Z1290,Z1290⟩,⟨Z2154,(R Z6012 u68 68),Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R (R Z6754 u68 68) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4718 u48 48) u112 112),(R (R Z7745 u98 98) u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1408,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1408,Z1408⟩,⟨Z2368,Z6215,Z2368,Z2368⟩,⟨(R u127 Z3252 127),Z7038,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4981 u36 36) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1631 u24 24),(R Z5615 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z6441,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z7162 u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,Z7338,(R u1 Z37 1)⟩,⟨(R u30 Z1085 30),(R Z5155 u36 36),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u40 Z1984 40),(R (R Z5833 u48 48) u112 112),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u40 Z2862 40),Z6667,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R (R Z7594 u98 98) u116 116),(R u15 Z320 15)⟩,⟨(R u30 Z1306 30),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2231,Z6110,Z2231,Z2231⟩,⟨Z3096,(R Z6780 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z579,(R (R Z4861 u36 36) u106 106),(R (R (R Z7767 u98 98) u116 116) u122 122),Z579⟩,⟨(R (R Z1446 u76 76) u84 84),Z5442,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z7065 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1737,(R (R Z5683 u48 48) u112 112),Z1737,Z1737⟩,⟨(R Z2672 u36 36),(R Z6481 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3559,Z7183,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R Z7389 u116 116),(R u65 Z127 65)⟩,⟨(R u88 Z1217 88),(R (R Z5197 u84 84) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R Z5865 u48 48) u112 112),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u49 Z2930 49),Z6695,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4311 u86 86),(R Z7630 u116 116),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1362,(R Z5331 u86 86),Z1362,Z1362⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6148,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z6819 u68 68) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4917 u48 48) u76 76) u112 112),Z7844,(R u79 Z648 79)⟩,⟨(R u30 Z1503 30),(R Z5532 u36 36),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2524 49),Z6286,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩,⟨⟨Z888,(R Z5050 u76 76),Z888,Z888⟩,⟨Z1814,(R Z5736 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2744 113),(R Z6551 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,Z7223,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3848,(R Z7444 u98 98),(R u1 Z206 1)⟩,⟨Z1259,(R Z5236 u84 84),Z1259,Z1259⟩,⟨Z2138,(R Z5968 u68 68),Z2138,Z2138⟩,⟨Z2987,(R Z6731 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z450 65),(R Z4557 u36 36),Z7676,(R u65 Z450 65)⟩,⟨Z1392,(R Z5361 u86 86),Z1392,Z1392⟩,⟨Z2340,Z6175,Z2340,Z2340⟩,⟨Z3217,(R Z6861 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z710,(R (R Z4939 u76 76) u86 86),Z710,Z710⟩,⟨(R u30 Z1519 30),(R Z5569 u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2542 49),Z6336,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3436,(R Z7132 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R Z965 u84 84),(R Z5076 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1896,(R (R Z5761 u36 36) u106 106),Z1896,Z1896⟩,⟨Z2777,Z6579,Z2777,Z2777⟩,⟨Z3663,(R (R Z7256 u98 98) u122 122),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7297 u98 98),(R u65 Z20 65)⟩,⟨Z1046,(R (R Z5134 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1932,Z5802,Z1932,Z1932⟩,⟨(R u63 Z2826 63),(R Z6626 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z288 70),(R Z3986 u86 86),(R Z7485 u122 122),(R u70 Z288 70)⟩,⟨(R u30 Z1294 30),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2210,(R (R Z6018 u68 68) u116 116),Z2210,Z2210⟩,⟨(R u127 Z3063 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4767,(R Z7755 u98 98),(R (R Z511 u76 76) u106 106)⟩,⟨Z1412,(R (R Z5402 u86 86) u106 106),Z1412,Z1412⟩,⟨(R Z2372 u48 48),(R Z6222 u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3256 127),Z7047,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4989 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1655 u94 94),Z5652,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6448 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3515,(R Z7166 u122 122),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R Z7342 u122 122),(R u1 Z44 1)⟩,⟨Z1141,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1141,Z1141⟩,⟨(R Z2024 u104 104),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2873 40),(R Z6671 u122 122),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u79 Z334 79),Z4182,(R Z7604 u122 122),(R u79 Z334 79)⟩,⟨Z1317,(R Z5306 u84 84),Z1317,Z1317⟩,⟨Z2238,Z6120,Z2238,Z2238⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6785 u68 68),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z589,(R (R Z4872 u48 48) u112 112),(R Z7811 u122 122),Z589⟩,⟨(R u30 Z1454 30),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6259,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),Z7070,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5025 u48 48) u76 76) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),(R (R Z5698 u48 48) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z6488,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,(R Z7187 u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3816,(R Z7394 u122 122),(R Z139 u68 68)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2104,(R (R Z5871 u48 48) u112 112),Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R Z6699 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4396 u106 106),(R Z7646 u98 98),(R u1 Z411 1)⟩,⟨Z1370,(R Z5340 u86 86),Z1370,Z1370⟩,⟨Z2295,(R Z6158 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z6825 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4923 u76 76) u84 84),(R Z7848 u122 122),(R u79 Z659 79)⟩,⟨(R u30 Z1507 30),Z5541,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2528 113),Z6298,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3363,Z7105,Z3363,Z3363⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5054 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R Z5747 u48 48) u112 112),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨Z2756,(R (R Z6558 u98 98) u116 116),Z2756,Z2756⟩,⟨Z3633,(R Z7228 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3860,(R Z7449 u98 98),(R u1 Z213 1)⟩,⟨Z1265,(R Z5245 u84 84),Z1265,Z1265⟩,⟨Z2142,(R Z5982 u68 68),Z2142,Z2142⟩,⟨Z2991,(R Z6736 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z471,(R (R Z4606 u48 48) u112 112),Z7680,Z471⟩,⟨Z1396,(R (R Z5366 u86 86) u106 106),Z1396,Z1396⟩,⟨Z2344,Z6186,Z2344,Z2344⟩,⟨(R Z3227 u94 94),(R (R Z6873 u68 68) u122 122),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4943 u76 76) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u30 Z1525 30),(R (R Z5582 u48 48) u112 112),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2546 49),(R Z6348 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R (R Z7136 u98 98) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z972,(R (R (R Z5084 u48 48) u86 86) u112 112),Z972,Z972⟩,⟨Z1901,(R (R Z5771 u36 36) u106 106),Z1901,Z1901⟩,⟨Z2782,Z6588,Z2782,Z2782⟩,⟨Z3689,Z7270,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3730,(R Z7304 u116 116),(R u65 Z25 65)⟩,⟨Z1064,(R Z5138 u36 36),Z1064,Z1064⟩,⟨Z1941,(R (R Z5812 u48 48) u112 112),Z1941,Z1941⟩,⟨(R u127 Z2841 127),Z6656,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4050 u76 76),Z7573,(R (R u70 Z296 70) u86 86)⟩,⟨Z1298,(R (R Z5276 u36 36) u84 84),Z1298,Z1298⟩,⟨Z2217,(R (R Z6025 u68 68) u122 122),Z2217,Z2217⟩,⟨Z3082,(R Z6766 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4789 u36 36) u86 86),(R Z7759 u98 98),(R u79 Z550 79)⟩,⟨Z1424,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1424,Z1424⟩,⟨Z2383,Z6228,Z2383,Z2383⟩,⟨(R u127 Z3260 127),(R Z7052 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5001 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5659 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),Z6458,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3525,(R Z7170 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R Z7358 u98 98),(R u65 Z69 65)⟩,⟨(R u88 Z1156 88),(R (R Z5183 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,(R (R (R Z5849 u48 48) u106 106) u112 112),Z2029,Z2029⟩,⟨(R u88 Z2900 88),(R Z6680 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4262 u86 86),Z7621,(R u79 Z343 79)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5310 u84 84),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2245,(R Z6132 u98 98),Z2245,Z2245⟩,⟨(R Z3122 u116 116),(R Z6791 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4898 u48 48) u112 112),(R Z7817 u122 122),(R u15 Z622 15)⟩,⟨Z1493,(R (R Z5517 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u49 Z2510 49),Z6270,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z7078,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5029 u76 76) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1799,(R (R (R Z5713 u36 36) u48 48) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z6535 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3598,Z7194,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z158,Z3828,(R Z7413 u98 98),Z158⟩,⟨Z1235,(R (R Z5212 u36 36) u84 84),Z1235,Z1235⟩,⟨Z2109,Z5919,Z2109,Z2109⟩,⟨Z2966,(R Z6704 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4406 u48 48) u112 112),(R Z7650 u98 98),(R u1 Z426 1)⟩,⟨Z1377,(R Z5350 u86 86),Z1377,Z1377⟩,⟨Z2318,Z6163,Z2318,Z2318⟩,⟨Z3188,(R (R Z6839 u68 68) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u30 Z677 30),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1511 30),(R Z5548 u36 36),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u113 Z2532 113),(R Z6311 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,Z7112,Z3394,Z3394⟩⟩,⟨⟨Z935,(R Z5061 u84 84),Z935,Z935⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116),Z5751,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116)⟩,⟨Z2766,(R Z6563 u98 98),Z2766,Z2766⟩,⟨Z3641,Z7236,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3866,(R Z7458 u116 116),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1274,(R (R Z5251 u84 84) u106 106),Z1274,Z1274⟩,⟨Z2146,(R Z5994 u68 68),Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z6744 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z480,Z4637,(R Z7684 u122 122),Z480⟩,⟨Z1400,(R Z5372 u86 86),Z1400,Z1400⟩,⟨Z2353,Z6198,Z2353,Z2353⟩,⟨(R u63 Z3235 63),(R (R Z6877 u68 68) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4951 u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5594 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z6414,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z7148,Z3488,Z3488⟩⟩,⟨⟨Z979,Z5103,Z979,Z979⟩,⟨Z1912,(R (R (R Z5783 u36 36) u48 48) u112 112),Z1912,Z1912⟩,⟨Z2793,Z6596,Z2793,Z2793⟩,⟨Z3694,Z7283,Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34210 ok34210)
