import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s31537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 57349) (lf 57349)) (node (lf 85837127663781805736280076) (lf 138551552344108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908937) (lf 138552290541646) (lf 1908937) (lf 1908937)) (node (lf 8255266891) (lf 1004423677276291154) (lf 8255266891) (lf 8255266891))) (node (node (lf 684626317392527492) (lf 3375433) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427527) (lf 1135026965952036954) (lf 127005338427527) (lf 127005338427527)) (node (lf 14698602707) (lf 9298276008120105762874) (lf 14698602707) (lf 14698602707)) (node (lf 1974509) (lf 7748524298456525225992) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971768328) (lf 3309941) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3557187605) (lf 100065759117336) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029609626) (lf 122604942229516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515496) (lf 8560117993903508357140) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282175639) (lf 878300893853155356) (lf 12282175639) (lf 12282175639)) (node (lf 102816283967642) (lf 8265123215508996046876) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892547) (lf 1004413779524010034) (lf 1892547) (lf 1892547)) (node (lf 1056887) (lf 101159633649720) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 188431) (lf 927848737702264884) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 1135002771930857516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 6272523563778688778248) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3227987) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 7600761199080276983824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184259220) (lf 9150566962934502342742) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880243) (lf 8707610877302113878028) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 3359103) (lf 5570256915) (lf 5570256915)) (node (lf 134702322573461) (lf 7379508360984463310872) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832853149) (lf 801722103908155412) (lf 14832853149) (lf 14832853149)) (node (lf 17249018089) (lf 8560181044298291658772) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428896601853558792) (lf 1597484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11658900734476825231388) (lf 14630469676) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7852564549) (lf 1062950674377728056) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 8707908139066776682552) (lf 2023663) (lf 2023663)))) (node (node (node (lf 565253) (lf 3359023) (lf 565253) (lf 565253)) (node (lf 2214830105) (lf 900827140340645946) (lf 2214830105) (lf 2214830105)) (node (lf 61028197523471) (lf 1080973869248479276) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211051) (lf 747672308961034248) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720907) (lf 3342685) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452175) (lf 138548129792016) (lf 11745452175) (lf 11745452175)) (node (lf 9076798001593970114710) (lf 122608834625599) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662517) (lf 909804095509331980) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004497941) (lf 837759150552727568) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 102265050841116) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1044916484390510612) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 828755793951522858) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805780617) (lf 14631067738) (lf 10805780617) (lf 10805780617)) (node (lf 1459205866317692932) (lf 113261777895476) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257831) (lf 108858027065412) (lf 15638257831) (lf 15638257831)) (node (lf 2105593) (lf 1044950569250865212) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 1117002671837872200) (lf 1466531) (lf 1466531)) (node (lf 16174932113) (lf 9150512897748741242926) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3342697) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158069854226) (lf 9150485859658302554128) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1117015867253129368) (lf 1004411577682149384) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7986798647) (lf 6789167512429386874900) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 878300893584719896) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107974297) (lf 7896017197248293535772) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843361) (lf 1044926379995160614) (lf 1843361) (lf 1843361)) (node (lf 114852675792889672658419804) (lf 9003056036550084984874) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 102265520603180) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 117660227125306) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860028488) (lf 1004418178912763974) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3260681) (lf 1099005860212703300) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 720662262378037388) (lf 900827139535339566) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803498022609030) (lf 3195211) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035923583015338118) (lf 1117024662070427760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 8265123239698251857992) (lf 14698569875) (lf 14698569875)) (node (lf 7852679251) (lf 8560199052099731406856) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187983) (lf 3449251) (lf 1187983) (lf 1187983)) (node (lf 33538930286613) (lf 117657945423896) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 909804096918732812) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259417144) (lf 891794094777925652) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159239) (lf 900827138327379996) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 8855446047466539712540) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925283) (lf 1099000916571226162) (lf 1925283) (lf 1925283)) (node (lf 1007727) (lf 1098979471933276216) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 86441664369572614215221262) (lf 1080971125033140276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906611403) (lf 981883680853491756) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314407980) (lf 7305541231908302716936) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 9150287701274697891856) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104422856248672326) (lf 9150593986731289870426) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9224480056519836713138) (lf 7305676342096147333132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 8264961083723387158552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843421) (lf 81368088805396) (lf 1843421) (lf 1843421)) (node (lf 9445854497302812360888) (lf 9003074038853966594068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094462613) (lf 13087703092) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515681) (lf 16912449580) (lf 1515681) (lf 1515681)) (node (lf 16443580645) (lf 122608834625596) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 111055641018428) (lf 2105473) (lf 2105473)))) (node (node (node (lf 81373256810629) (lf 3522863) (lf 81373256810629) (lf 81373256810629)) (node (lf 6509830169) (lf 981891933633462330) (lf 6509830169) (lf 6509830169)) (node (lf 13893197967) (lf 1008919572671741996) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 765686708007419912) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246853) (lf 3440993) (lf 10537246853) (lf 10537246853)) (node (lf 16040452239) (lf 900799095143497744) (lf 16040452239) (lf 16040452239)) (node (lf 1761433) (lf 630578720997998600) (lf 1761433) (lf 1761433)) (node (lf 16712114405) (lf 1062926485121630220) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836931263069331474) (lf 963877532305375248) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 828762948696850582) (lf 119857237147676) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 93463052255274) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 131953475846196) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 115455096930372) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 1098999263142838332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 160535408967724) (lf 1008919579315667022) (lf 160535408967724) (lf 160535408967724)) (node (lf 1974497) (lf 8043681235024925491252) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323242088) (lf 891787497708158984) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3342701) (lf 13892706443) (lf 13892706443)) (node (lf 102816485367955) (lf 9298140877041540218896) (lf 102816485367955) (lf 102816485367955)) (node (lf 67626206978123) (lf 1004423672310235144) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130775) (lf 8117333085738890510356) (lf 16712130775) (lf 16712130775))) (node (node (lf 6641530511650192507012) (lf 927848735823216664) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 9150422815860589019164) (lf 12416622745) (lf 12416622745)) (node (lf 876647) (lf 1098969576328912934) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 9002839868166017318962) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069845) (lf 113260637044780) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486466157489704943750) (lf 138550948364346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 1062958370959122502) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 8707854103567829532742) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 1008913530592428078) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175256455500754599946) (lf 138553095848026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 1062972122370768988) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3342667) (lf 2885787659) (lf 2885787659)) (node (lf 10994736874783114616842) (lf 83572547584016) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1728661) (lf 9150593976835685220424) (lf 1728661) (lf 1728661)) (node (lf 8255332435) (lf 8707908112678497615880) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187981) (lf 3187075) (lf 1187981) (lf 1187981)) (node (lf 64325255864341) (lf 138548666662936) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567305453124927516) (lf 1004423672578670604) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16712130793) (lf 1044916484390223892) (lf 16712130793) (lf 16712130793))) (node (node (lf 1253401) (lf 1008895937198424092) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 9298275991627431346204) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 891813887665029176) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 1044936275599589432) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 1826977) (lf 900827140072210486) (lf 1826977) (lf 1826977)) (node (lf 1810573) (lf 963870381587218476) (lf 1810573) (lf 1810573)) (node (lf 16175177963) (lf 6567707497755597504520) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 7315365933) (lf 100065222246416) (lf 7315365933) (lf 7315365933)) (node (lf 14430134471) (lf 9150666047623862812768) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867061) (lf 801717703512834060) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9298140881439586730008) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 122605479165972) (lf 15101304989) (lf 15101304989)) (node (lf 8389615675) (lf 828753594928267302) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393367) (lf 13087752250) (lf 12416393367) (lf 12416393367)) (node (lf 565315) (lf 113261375242286) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 120952655151164) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 129749620391996) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 1319069) (lf 1135009371618508858) (lf 1319069) (lf 1319069)) (node (lf 1695945) (lf 1008926169741606956) (lf 1695945) (lf 1695945)) (node (lf 16175194319) (lf 801715504489578504) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973575) (lf 3539297) (lf 1140973575) (lf 1140973575)) (node (lf 1974447) (lf 1134986279256424464) (lf 1974447) (lf 1974447)) (node (lf 1843401) (lf 747672311309844488) (lf 1843401) (lf 1843401)) (node (lf 16980549813) (lf 1062926485121695756) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268876947) (lf 1116999919636250640) (lf 10268876947) (lf 10268876947)) (node (lf 1107986125593821334) (lf 138548935098396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 70925010313249) (lf 122606687060006) (lf 70925010313249) (lf 70925010313249)) (node (lf 68727732084829) (lf 1062942977796046890) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361555) (lf 16644595832) (lf 10537361555) (lf 10537361555)) (node (lf 56630687883271) (lf 117659958689846) (lf 56630687883271) (lf 56630687883271)) (node (lf 66527500755017) (lf 127550328922180) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260675) (lf 909835981346619460) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 981902379597906006) (lf 1368103) (lf 1368103)) (node (lf 1080987069697294480) (lf 8265069185507607035956) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657395039200706664) (lf 1044909887320457224) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 6641530511643681980440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 1098953083654496264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 7305712375291212873748) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 1008913529116033048) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 9298059818845317169180) (lf 1531963) (lf 1531963)) (node (lf 13060808272824844976194) (lf 122606955561002) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 139104664527069) (lf 1062947375842558002) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129505521677) (lf 119857706909740) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259986953) (lf 123158724870216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 945866978798223434) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408145) (lf 8560280157574954451026) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 778273) (lf 878301994975412276) (lf 778273) (lf 778273)) (node (lf 14698537163) (lf 136355548954736) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234301610) (lf 1099005867393450088) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033385995) (lf 3490127) (lf 5033385995) (lf 5033385995)) (node (lf 837765199679471754) (lf 85771570872336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2007261) (lf 8265105228598277226574) (lf 2007261) (lf 2007261)) (node (lf 16846332147) (lf 666609714691473420) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 7852171285) (lf 1008889885857513496) (lf 7852171285) (lf 7852171285)) (node (lf 139103322218715) (lf 1098955282677751820) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283577) (lf 909808493555908628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31338296188949) (lf 1116999920441557020) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570810925) (lf 12482723884) (lf 68723570810925) (lf 68723570810925)) (node (lf 860261) (lf 1004418177973239864) (lf 860261) (lf 860261)) (node (lf 2105567) (lf 8560181064089500958776) (lf 2105567) (lf 2105567)))) (node (node (node (lf 106501) (lf 3162411) (lf 106501) (lf 106501)) (node (lf 1237135) (lf 1008913531129298998) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 1008908577555300396) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 7305577260705321746440) (lf 16980517101) (lf 16980517101))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 117657408552976) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650839) (lf 122604673818632) (lf 16577650839) (lf 16577650839)) (node (lf 13724936101522781798452) (lf 8117396131735627300876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 89619861700624) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 10469343260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 1004413777510744084) (lf 16980353181) (lf 16980353181)) (node (lf 16980599027) (lf 1062940778772791334) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715094446217) (lf 13826023502) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 129749620613180) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 990902974870536252) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764917767) (lf 3326265) (lf 4764917767) (lf 4764917767)) (node (lf 1319057) (lf 981894683016511560) (lf 1319057) (lf 1319057)) (node (lf 16174932169) (lf 1117024657037197356) (lf 16174932169) (lf 16174932169)) (node (lf 16040911055) (lf 828737102790721544) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 3178857) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 7896017190651223769104) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 1004403881100640264) (lf 1646745) (lf 1646745)) (node (lf 8121147507) (lf 9003056020057410568204) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537345173) (lf 13087473688) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 1008892084880769052) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 1004413778718703654) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 1062942977796112426) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 98966985670700) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 136351656640566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 134148203995204) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326211) (lf 1098987168514752580) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1324114369164140550) (lf 1135024766928781398) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12470512453668972421186) (lf 9150485882748046737466) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1974511) (lf 1044909887320522760) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3825639475) (lf 9297861658262689251352) (lf 3825639475) (lf 3825639475)) (node (lf 138003407790235) (lf 1004393985764278284) (lf 138003407790235) (lf 138003407790235)) (node (lf 2039929) (lf 828743699860488212) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 10940022812) (lf 5838659591) (lf 5838659591)) (node (lf 102816351084699) (lf 9298086840443081441308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1099000916034355242) (lf 1876163) (lf 1876163)) (node (lf 1153060609606910172) (lf 8560235103986494619698) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569869) (lf 131954482479148) (lf 51131384569869) (lf 51131384569869)) (node (lf 15638012103) (lf 119860592590926) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 1044957722653294666) (lf 1925227) (lf 1925227)) (lf 3522833))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 90117) (lf 90117)) (node (lf 86322065875085) (lf 878300895061114926) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646729) (lf 123159664394326) (lf 1646729) (lf 1646729)) (node (lf 7181262891) (lf 1044950569250971730) (lf 7181262891) (lf 7181262891))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298439) (lf 1080987068958376032) (lf 127005875298439) (lf 127005875298439)) (node (lf 16309215443) (lf 8043708267617806041160) (lf 16309215443) (lf 16309215443)) (node (lf 1974505) (lf 8117459179931387346952) (lf 1974505) (lf 1974505))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 7852171315) (lf 102264782405656) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956382669815962) (lf 76972189843468) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943288) (lf 8707691946493453205524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429659287) (lf 878301993364799516) (lf 14429659287) (lf 14429659287)) (node (lf 137451504287914) (lf 8855419025868775440412) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892515) (lf 1004418177570586674) (lf 1892515) (lf 1892515)) (node (lf 1056879) (lf 990893079265771576) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 516119) (lf 963877534721294388) (lf 516119) (lf 516119)) (node (lf 1810635) (lf 819754091852234796) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314408036) (lf 6789032397843495747592) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624254603) (lf 3277139) (lf 13624254603) (lf 13624254603)) (node (lf 4094009387) (lf 7895909104260166680592) (lf 4094009387) (lf 4094009387)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 6789167508031340363788) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 3383707) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025301) (lf 8043591147639215128600) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353243) (lf 1004400583371014164) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185273) (lf 9002902902068126203924) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345598984) (lf 11678277678) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516155) (lf 15033172012) (lf 516155) (lf 516155)) (node (lf 958565) (lf 1099000916973879352) (lf 958565) (lf 958565)) (node (lf 2023647) (lf 9003056044246666379320) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 9463472261) (lf 9463472261)) (node (lf 2214830097) (lf 927843788759089210) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 1117002666804314156) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 8117315064743311228936) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3318163) (lf 10537246859) (lf 10537246859)) (node (lf 16040452267) (lf 810727101253910544) (lf 16040452267) (lf 16040452267)) (node (lf 1843415) (lf 122609103093823) (lf 1843415) (lf 1843415)) (node (lf 139104933028069) (lf 945832893065166860) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004465157) (lf 900809545336029200) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 109961632350236) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1044957719029415956) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 828755794488393770) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458905) (lf 14631329882) (lf 12416458905) (lf 12416458905)) (node (lf 11953940559313576148996) (lf 117659824472116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 122608834625604) (lf 16040911047) (lf 16040911047)) (node (lf 2105585) (lf 1098993765584617532) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 13355786375) (lf 13355786375)) (node (lf 3557138437) (lf 1135017070347386952) (lf 3557138437) (lf 3557138437)) (node (lf 1843401) (lf 8265105211006091182126) (lf 1843401) (lf 1843401)) (node (lf 62129856946281) (lf 8707691939896383438856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3506539) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357093109778) (lf 8265069165716397735952) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1794139) (lf 1004413776705437704) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 765693304540315668) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 878301993096364056) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 8264952078723155656732) (lf 136901614297269) (lf 136901614297269)) (node (lf 843877) (lf 1044957720237375526) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419772) (lf 9003074050948594499626) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 107214866432044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 123157785346106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 1004423676470984774) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293449) (lf 8560199086184591867974) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3473689) (lf 155659) (lf 155659)) (node (lf 8117288054694580748428) (lf 927848737299611694) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979639883) (lf 123159932829786) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 1099000918718709842) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803498022609028) (lf 3244363) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1035927981061849222) (lf 1135039060579942512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 9150566955237920948296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 8560235080896750436360) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 3473785) (lf 9731940489) (lf 9731940489)) (node (lf 64325524332597) (lf 123155503644696) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 945832893937762316) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710125199416) (lf 909808493555843092) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 9150593952646429409308) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990851) (lf 122607895019576) (lf 1990851) (lf 1990851)) (node (lf 1007711) (lf 891813885987291192) (lf 1007711) (lf 1007711)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319067) (lf 1135006073083625524) (lf 1319067) (lf 1319067)) (node (lf 14832722061) (lf 1008905279020367916) (lf 14832722061) (lf 14832722061)) (node (lf 13429788191944845590572) (lf 8117197971152999383048) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624369291) (lf 3473751) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723179) (lf 9297861653864642740240) (lf 59927477723179) (lf 59927477723179)) (node (lf 12617996332616565440534) (lf 9298167939321234718810) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2007157) (lf 8117333081340843999244) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 9150485864056349065240) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980386013) (lf 81370236289044) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 6789167522324991524902) (lf 2056315) (lf 2056315))) (node (node (lf 10268893333) (lf 12215148598) (lf 10268893333) (lf 10268893333)) (node (lf 2105529) (lf 98967723868206) (lf 2105529) (lf 2105529)) (node (lf 16443613413) (lf 122609103093820) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 115454224400444) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3162419) (lf 1105927) (lf 1105927)) (node (lf 6509830161) (lf 1008908582051905594) (lf 6509830161) (lf 6509830161)) (node (lf 16040714439) (lf 1135020364117164076) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 7305676339897124077576) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3473761) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 963849490866208784) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950551) (lf 1004379691844468744) (lf 16711950551) (lf 16711950551)) (node (lf 136905641205941) (lf 1098955282677465100) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182836929063844724740) (lf 981891930814890000) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675685277862) (lf 123155772080156) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827031) (lf 1004396186532397094) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 891806189405831210) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 16107044931) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 136351522422836) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 122609640030276) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 1062977062656868412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (node (lf 160535408902148) (lf 1080977173353726030) (lf 160535408902148) (lf 160535408902148)) (node (lf 1843345) (lf 8265042163909842763828) (lf 1843345) (lf 1843345)) (node (lf 1657386792662171752) (lf 909801896486076424) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (node (lf 133603213615283) (lf 8855446040869469945872) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398212635) (lf 1044909887320743944) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130743) (lf 8707628896098669903892) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 963859940656201752) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8043681221830785957916) (lf 16711622837) (lf 16711622837)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 97861098766386) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069837) (lf 113262784528428) (lf 51129237069837) (lf 51129237069837)) (node (lf 1646665) (lf 113263120072776) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 1062972120894373958) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293453) (lf 8707908146763358076998) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 990879889489035404) (lf 1080971124630487086) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175328513094792527882) (lf 131956428636256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 1099000919389798492) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3359055) (lf 5033271307) (lf 5033271307)) (node (lf 10994736881380184383498) (lf 6641512492847125954576) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16443482323) (lf 9298167929425630068808) (lf 16443482323) (lf 16443482323)) (node (lf 8255332403) (lf 9003056017858387312648) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 4094074901) (lf 810731499300421656) (lf 4094074901) (lf 4094074901)) (node (lf 1567320846287716380) (lf 1044912086343999500) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 136905775456441) (lf 1062930883168141332) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860077) (lf 11677319212) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 1004411580903374904) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 1062950674377506872) (lf 2105595) (lf 2105595)))) (node (node (node (lf 73733) (lf 3260711) (lf 73733) (lf 73733)) (node (lf 1269911) (lf 927848737836482614) (lf 1269911) (lf 1269911)) (node (lf 1941645) (lf 1008906378532012076) (lf 1941645) (lf 1941645)) (node (lf 16980484331) (lf 6789068426640514777096) (lf 16980484331) (lf 16980484331))) (node (node (lf 15944059559947) (lf 3391835) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315234829) (lf 102264245534736) (lf 7315234829) (lf 7315234829)) (node (lf 16577650899) (lf 9298240000213807661152) (lf 16577650899) (lf 16577650899)) (node (lf 66528306044981) (lf 9002812825677532119052) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 9150593950447406153752) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218653) (lf 891794096455729172) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255332443) (lf 828753595465138214) (lf 8255332443) (lf 8255332443))) (node (node (lf 88520954912905) (lf 13423108168) (lf 88520954912905) (lf 88520954912905)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 122610311200828) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 134148203774012) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 15100813469) (lf 1135014320964337722) (lf 15100813469) (lf 15100813469)) (node (lf 1843407) (lf 1135026961187029036) (lf 1843407) (lf 1843407)) (node (lf 16175194287) (lf 8560090965708674318344) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3162467) (lf 3154255887) (lf 3154255887)) (node (lf 16174669969) (lf 7895990169053459496976) (lf 16174669969) (lf 16174669969)) (node (lf 2040033) (lf 1004393985495842824) (lf 2040033) (lf 2040033)) (node (lf 16443547829) (lf 8560181039900245147660) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 1135014318145765392) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 810733698323677212) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922204) (lf 91265841004582) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889558125) (lf 1098971775351881770) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361547) (lf 16912769148) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 119858981978166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642341) (lf 127558314950724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 945864778902454340) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338247) (lf 3342661) (lf 40133315338247) (lf 40133315338247)) (node (lf 30239724199943) (lf 1008923977362178134) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728595) (lf 8265123228703135580212) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1062924286098374664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 7379400274593406222360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139035) (lf 1099000913752653832) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781943) (lf 8560090972305744085012) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 1080971123154092056) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 7896134290838605381660) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1004411579963850794) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 1098976173398392882) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537050976269) (lf 119859854393388) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1004418179181199434) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440913) (lf 9003056064037875679324) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1204359) (lf 1204359)) (node (lf 221207) (lf 837768497676632116) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 138554572243056) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1099008059235991647) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3539279) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 6420169578360718196752) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1810581) (lf 8265123242996786741326) (lf 1810581) (lf 1810581)) (node (lf 16443662547) (lf 9002677717688710758412) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 1134990677302935576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890977949) (lf 1099000914021089292) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712114409) (lf 990873288056537108) (lf 16712114409) (lf 16712114409))) (node (node (lf 31337759285257) (lf 1135014318951071772) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 13422362668) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 1004423675531460664) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 8560280143281303289912) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 1826967) (lf 1080971125167358006) (lf 1826967) (lf 1826967)) (node (lf 61028197556295) (lf 927851479636181036) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 8117233999950018412552) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3178845) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 123154966773776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164807) (lf 122605479125012) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 8560117989505461846028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944596496403) (lf 107212047745040) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 1004418175557320724) (lf 16980353181) (lf 16980353181)) (node (lf 16980599019) (lf 990883183661187110) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268876937) (lf 14362632278) (lf 10268876937) (lf 10268876937)) (node (lf 1663171) (lf 100067638165556) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 129757338239036) (lf 16040927463) (lf 16040927463)) (node (lf 17249050849) (lf 1044946171204288572) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 1843361) (lf 1008916278633300040) (lf 1843361) (lf 1843361)) (node (lf 13893181585) (lf 1135039055815114796) (lf 13893181585) (lf 13893181585)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239495) (lf 3211625) (lf 3154239495) (lf 3154239495)) (node (lf 32439284441139) (lf 8264952072126085890064) (lf 32439284441139) (lf 32439284441139)) (node (lf 2039961) (lf 122604673794056) (lf 2039961) (lf 2039961)) (node (lf 8121147495) (lf 9003074034455920082956) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190661) (lf 89620398571544) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279119897) (lf 1134992876326191132) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585337444088922144) (lf 945847187588923430) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727329366077) (lf 8560181056392919564330) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 107214463729708) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 138550679928886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 134155384815684) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 1044956066809086020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3260743) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 1008926176385433690) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12470404365078690807826) (lf 9298059835337991585850) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175177961) (lf 1062924286098440200) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 3178869) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 10200907800) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 765688908842614796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393833) (lf 7305739396888977145876) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 13087506460) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 8265105201110486532124) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 122607492366386) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703836) (lf 9003001997752602951730) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85835946946058649289785356) (lf 136350381572140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13490512009) (lf 123159127523406) (lf 13490512009) (lf 13490512009)) (node (lf 7315742795) (lf 1098989367538212938) (lf 7315742795) (lf 7315742795)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 88521223348365) (lf 878301994572759086) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012041) (lf 131955757547606) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176133265261412394) (lf 1044957723190165586) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 900799099506311300) (lf 3490121) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 1117015865977405536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430134419) (lf 8043744296414825070664) (lf 14430134419) (lf 14430134419)) (node (lf 2105585) (lf 8707754990291166740488) (lf 2105585) (lf 2105585))) (node (node (lf 9731956877) (lf 3375481) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412501) (lf 109961363914776) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 122604942295052) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515448) (lf 9002839851673342902292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 837759151358033948) (lf 12282159251) (lf 12282159251)) (node (lf 137451504287898) (lf 9150566931048665137180) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990891) (lf 1044957721042681906) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 1044936275599523896) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 516111) (lf 981891933230809140) (lf 516111) (lf 516111)) (node (lf 1941707) (lf 900818886352863276) (lf 1941707) (lf 1941707)) (node (lf 110016824881924623630630956) (lf 630578718649188360) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 3342675) (lf 11476787339) (lf 11476787339)) (node (lf 3020251149) (lf 8043483056850111528976) (lf 3020251149) (lf 3020251149)) (node (lf 65426781003847) (lf 9298167937122211463254) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315699) (lf 765688906493804556) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 101167217918100) (lf 8264952076524132401176) (lf 101167217918100) (lf 101167217918100)) (node (lf 14832853149) (lf 828743701672427540) (lf 14832853149) (lf 14832853149)) (node (lf 17249018041) (lf 9003001981259928535060) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345582600) (lf 13087653934) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516151) (lf 16107044908) (lf 516151) (lf 516151)) (node (lf 827461) (lf 6375899196) (lf 827461) (lf 827461)) (node (lf 1958111) (lf 9003074058645175894072) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 10000343173) (lf 10000343173)) (node (lf 6509830173) (lf 927848738104918074) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 1135017065582231596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 6789167505832317108232) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 3375457) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745419407) (lf 819734300642869264) (lf 11745419407) (lf 11745419407)) (node (lf 1761481) (lf 122609640030271) (lf 1761481) (lf 1761481)) (node (lf 16980582645) (lf 990868890009960460) (lf 16980582645) (lf 16980582645))) (node (node (lf 83417800140907063963435012) (lf 900827137522073616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 113260167282716) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 1062930883168428052) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 8560118005998136262698) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416393353) (lf 15033720928) (lf 12416393353) (lf 12416393353)) (node (lf 11953940559313576148996) (lf 119858847760436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 111057050353732) (lf 16040911015) (lf 16040911015)) (node (lf 2105569) (lf 1044956066809086012) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 6778429485) (lf 963883583041880142) (lf 6778429485) (lf 6778429485)) (node (lf 1974473) (lf 6863008549512073887796) (lf 1974473) (lf 1974473)) (node (lf 70926084186217) (lf 9002839845076273135624) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3178861) (lf 13892722831) (lf 13892722831)) (node (lf 102816619602099) (lf 8265105194513416765456) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 945830694914506760) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130803) (lf 765693305077186580) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990677) (lf 878304192119652376) (lf 12147990677) (lf 12147990677)) (node (lf 12416639129) (lf 7896026204447548293148) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 1062940778773078054) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 828760191998033970) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 109962102112300) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 131953878499386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 1044943972181205062) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326217) (lf 8560235114981610897478) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490073) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 990879889489084564) (lf 963877534318641198) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829174300683) (lf 131956025983066) (lf 58829174300683) (lf 58829174300683)) (node (lf 15906726059) (lf 1044957723861254236) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3260747) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1135043458626453624) (lf 1400875) (lf 1400875)) (node (lf 1810643) (lf 9298140907827865796680) (lf 1810643) (lf 1810643)) (node (lf 7986896979) (lf 8560280116893024223240) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940489) (lf 3506553) (lf 9731940489) (lf 9731940489)) (node (lf 3825639445) (lf 131951596797976) (lf 3825639445) (lf 3825639445)) (node (lf 68725987057693) (lf 1004418175020449804) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130805) (lf 945837291111677972) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 9298167905236374257692) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 101161445654584) (lf 1990819) (lf 1990819)) (node (lf 974959) (lf 909828284765208632) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 1319063) (lf 1135014320561684532) (lf 1319063) (lf 1319063)) (node (lf 15906463885) (lf 1080962874132037676) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314358828) (lf 8559919828922833928200) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 9664036880) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248672278) (lf 9298239996915272777818) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867123) (lf 8560054939110678544396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751380) (lf 8043708241229526974488) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101304989) (lf 122605479100436) (lf 15101304989) (lf 15101304989)) (node (lf 8389615731) (lf 765703200144965670) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094462601) (lf 13087719478) (lf 101715094462601) (lf 101715094462601)) (node (lf 17181376672) (lf 102266258800686) (lf 17181376672) (lf 17181376672)) (node (lf 134156258181349) (lf 115455096930364) (lf 134156258181349) (lf 134156258181349)) (node (lf 8658067569) (lf 120952453627964) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 1006706695) (lf 1006706695)) (node (lf 10805813401) (lf 1080971125435793466) (lf 10805813401) (lf 10805813401)) (node (lf 13893165199) (lf 1008923970718318636) (lf 13893165199) (lf 13893165199)) (node (lf 16175194347) (lf 8560054936911655288840) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 981863889644126224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430052505) (lf 666607518017028104) (lf 14430052505) (lf 14430052505)) (node (lf 16712114357) (lf 891789696731480076) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182836931262867980292) (lf 1008913528579162128) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986675685277846) (lf 131951865233436) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827023) (lf 1004400584578973734) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 990885382684377130) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 16107724912) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 138550545711156) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 120952655151172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 1099005860212703292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 160535408967684) (lf 1117005970372755534) (lf 160535408967684) (lf 160535408967684)) (node (lf 1974417) (lf 9298059832039456702516) (lf 1974417) (lf 1974417)) (node (lf 1657395039200723052) (lf 945830694041911304) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3375473) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 9298167898639304491024) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033349713947) (lf 1044957718224109576) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880279) (lf 801722101559345172) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 963877532842246168) (lf 1677910035) (lf 1677910035)) (node (lf 16711622809) (lf 8265042150715703230492) (lf 16711622809) (lf 16711622809)) (node (lf 843843) (lf 1004400584847409194) (lf 843843) (lf 843843)) (node (lf 139105067245789) (lf 990889780730888242) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143888187405) (lf 117658683621420) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 117661166649416) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 1098987168514957382) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326221) (lf 9003056051943247773766) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 270359) (lf 1116999921649516590) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 136354475212896) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1062977062656868447) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3440975) (lf 2885804043) (lf 2885804043)) (node (lf 102816082649227) (lf 8043465042451602014224) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832787605) (lf 9150666034429723279432) (lf 14832787605) (lf 14832787605)) (node (lf 7718199347) (lf 6272559594774731063308) (lf 7718199347) (lf 7718199347))) (node (node (lf 1319057) (lf 3375485) (lf 1319057) (lf 1319057)) (node (lf 7852236853) (lf 900803493190008856) (lf 7852236853) (lf 7852236853)) (node (lf 1567320846489067548) (lf 1044957718492545036) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16712130745) (lf 1098959680723976212) (lf 16712130745) (lf 16712130745))) (node (node (lf 31337759301653) (lf 1080953531236483100) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723570860061) (lf 12080021548) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 909828286174543928) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 1098979471933341752) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 1269903) (lf 963877534855512118) (lf 1269903) (lf 1269903)) (node (lf 15906611341) (lf 1135007169977434156) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091621) (lf 666607515668217864) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559941) (lf 3440987) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723149) (lf 109960827043856) (lf 59927477723149) (lf 59927477723149)) (node (lf 16577650887) (lf 9298276029010826690656) (lf 16577650887) (lf 16577650887)) (node (lf 13724936103172250681444) (lf 828739301277106188) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 10939924496) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 9298167903037351002136) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072797) (lf 1004411578487455764) (lf 2072797) (lf 2072797)) (node (lf 8255266907) (lf 8707691956389057855526) (lf 8255266907) (lf 8255266907))) (node (node (lf 101715631349909) (lf 13423370312) (lf 101715631349909) (lf 101715631349909)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 127550328660028) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 1044943972181000252) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617368583) (lf 3473719) (lf 2617368583) (lf 2617368583)) (node (lf 10805780625) (lf 927851485340483656) (lf 10805780625) (lf 10805780625)) (node (lf 1974479) (lf 1117015860944044076) (lf 1974479) (lf 1974479)) (node (lf 16040943823) (lf 9002812823478508863496) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3309923) (lf 5301739535) (lf 5301739535)) (node (lf 1974417) (lf 7379508356586416799760) (lf 1974417) (lf 1974417)) (node (lf 1843353) (lf 1004400582565707784) (lf 1843353) (lf 1843353)) (node (lf 9298276040563618513076) (lf 8707854071681992327180) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 878287699444989976) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813337) (lf 900805692213264412) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457348640) (lf 122606687125542) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 70926889558109) (lf 891806189405896746) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550643867) (lf 16913031292) (lf 12550643867) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 123157516910646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 129749620613188) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293443) (lf 990900775847247940) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 13745036271621) (lf 13745036271621)) (node (lf 1324114369164197927) (lf 1080981571400237142) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 63228026216531) (lf 9298167918430513791028) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194349) (lf 1098953083654209544) (lf 16175194349) (lf 16175194349))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 8043483061248158040088) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 666609717040283660) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 9002812830075578630164) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 1116999920173121560) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 8043708243428550230044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 1044957720505810986) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975724) (lf 1098976173398458418) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129237020685) (lf 123156241842220) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477237857281687560) (lf 136352864600136) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117024664621465800) (lf 990902975072010314) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457297)))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 1335431) (lf 1335431)) (node (lf 221199) (lf 878304193998700596) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 138555109113976) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712109) (lf 1099008066416705644) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9597722763) (lf 3162451) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 6641530507245635469328) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2007189) (lf 9150566958536455831630) (lf 2007189) (lf 2007189)) (node (lf 16443662515) (lf 6272640659568023879692) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570224147) (lf 3473789) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740181) (lf 7379481339386699038744) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810651) (lf 747678908379611156) (lf 1810651) (lf 1810651)) (node (lf 136905641238713) (lf 1044916484390289428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330320810210796666888) (lf 1335340) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570745373) (lf 13825065004) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 1044936275599810616) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 8707854095871248138296) (lf 2056431) (lf 2056431)))) (node (node (node (lf 172037) (lf 3309867) (lf 172037) (lf 172037)) (node (lf 999887088542466190) (lf 1135007172595253302) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 43435743043599) (lf 981894675969933356) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416036) (lf 8559955857719852957704) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887652990688889487364) (lf 3244381) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594819598) (lf 131951059927056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 122606687084582) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 8707691942095406694412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29138736029715) (lf 878300893047848976) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 98966515908636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 990873288258060308) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 8560280133385698639910) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416393365) (lf 14362001475) (lf 12416393365) (lf 12416393365)) (node (lf 1728707) (lf 102266661453876) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 134148203995196) (lf 16577798375) (lf 16577798375)) (node (lf 2105597) (lf 1098989367538040892) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 16175079631) (lf 1135043453861691436) (lf 16175079631) (lf 16175079631)) (node (lf 16040714415) (lf 7453313342881852227592) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3228009) (lf 5301723143) (lf 5301723143)) (node (lf 63225610018867) (lf 9297969740255699828752) (lf 63225610018867) (lf 63225610018867)) (node (lf 16711950537) (lf 74773166587912) (lf 16711950537) (lf 16711950537)) (node (lf 8121147479) (lf 6789149498030877360148) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876933) (lf 107212584615960) (lf 10268876933) (lf 10268876933)) (node (lf 1405154423445291032) (lf 7895990175650529263644) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1843421) (lf 1004418176765280294) (lf 1843421) (lf 1843421)) (node (lf 68727329235005) (lf 8707854088174666743850) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 100066497314860) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 109963645616186) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 1004413780866187334) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211529) (lf 1062970465587003460) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143286557491204) (lf 3293511) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 1080983770423492698) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469747699730) (lf 8265105217603160948794) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175177961) (lf 1098953083654275080) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3195253) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 95667712540696) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 1004400582834143244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926621122665) (lf 7453313349478921994260) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893331) (lf 107212853051420) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109979) (lf 8855401011470265925660) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 122607492431922) (lf 1925351) (lf 1925351)) (node (lf 1153060609204256988) (lf 9003056040948131495986) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127537679366701088780) (lf 136352529055788) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15638012103) (lf 131955220676686) (lf 15638012103) (lf 15638012103)) (node (lf 7315742763) (lf 1099000918181838922) (lf 7315742763) (lf 7315742763)) (lf 3227925))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 90119) (lf 90119)) (node (lf 121506572181645) (lf 878304193596047406) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638012041) (lf 136353804124246) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 1062964968028889170) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 3162443) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1035927981531652258) (lf 1135030264486920288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309248211) (lf 8265105225299742343240) (lf 16309248211) (lf 16309248211)) (node (lf 1990771) (lf 9002902895471056437256) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 3424633) (lf 9731956873) (lf 9731956873)) (node (lf 4094107701) (lf 113259898847256) (lf 4094107701) (lf 4094107701)) (node (lf 68725987057755) (lf 1004411577950584844) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 81368424349716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 14429642899) (lf 14429642899)) (node (lf 137451504222362) (lf 9298140883638609985564) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925315) (lf 1062972119552196658) (lf 1925315) (lf 1925315)) (node (lf 1007735) (lf 1062950674377441336) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 778255) (lf 1008913530995081268) (lf 778255) (lf 778255)) (node (lf 1663117) (lf 927840484519739436) (lf 1663117) (lf 1663117)) (node (lf 13429734148749317144620) (lf 630578719186059272) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 7315234859) (lf 8264843985735028801552) (lf 7315234859) (lf 7315234859)) (node (lf 47834326425623) (lf 8855446081551400173658) (lf 47834326425623) (lf 47834326425623)) (node (lf 16309182643) (lf 765688907030675468) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 134152768102578) (lf 9297969744653746339864) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053766813) (lf 1004403881905946644) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712016057) (lf 9003056024455457079316) (lf 16712016057) (lf 16712016057))) (node (node (lf 84122774184073) (lf 12080930868) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 16643981356) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 14965833788) (lf 15906709733) (lf 15906709733)) (node (lf 1153058960071049438) (lf 108856349327420) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 10000375941) (lf 10000375941)) (node (lf 2214797329) (lf 963877535123947578) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 963883575726948396) (lf 13893198023) (lf 13893198023)) (node (lf 7449960527) (lf 765686707470549000) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537279629) (lf 3408225) (lf 10537279629) (lf 10537279629)) (node (lf 16040452263) (lf 837748699420786704) (lf 16040452263) (lf 16040452263)) (node (lf 2040023) (lf 127558314950719) (lf 2040023) (lf 2040023)) (node (lf 139104933028021) (lf 1044912086343712780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182728842672787832836) (lf 927848735286345744) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 1062972117538930708) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 8707691958588081111082) (lf 16846250171) (lf 16846250171))) (node (node (lf 6789122479188201341064) (lf 15033983072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1459221259480481796) (lf 123157382692916) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 122609103093828) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 1062970465587003452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 160532187676676) (lf 981897981551394894) (lf 160532187676676) (lf 160532187676676)) (node (lf 1646737) (lf 8264979113515059462196) (lf 1646737) (lf 1646737)) (node (lf 13577380161132323242088) (lf 74771354583048) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3244397) (lf 11745222795) (lf 11745222795)) (node (lf 100617462112403) (lf 8265123208911926280208) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278171) (lf 1004418174752014344) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130791) (lf 7453250299084138692628) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 900827138058944536) (lf 12147925125) (lf 12147925125)) (node (lf 16711622839) (lf 7379535384781250838556) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 1062972118746890278) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 828760192534904882) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025429) (lf 109964249595948) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466154191170060422) (lf 136351925076026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1044957722384859206) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 8560280150977884684358) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 990879889489084556) (lf 981891932828155950) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12175328519692063694914) (lf 136354072559706) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812045835) (lf 3293515) (lf 1812045835) (lf 1812045835)) (node (lf 32438747504683) (lf 5756068777307456864272) (lf 32438747504683) (lf 32438747504683)) (node (lf 2007251) (lf 8855446071655795523656) (lf 2007251) (lf 2007251)) (node (lf 7986896947) (lf 8707854069482969071624) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715085) (lf 3539321) (lf 10805715085) (lf 10805715085)) (node (lf 7852204085) (lf 136349643374616) (lf 7852204085) (lf 7852204085)) (node (lf 1567320846489067610) (lf 990868890211549196) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 136905775554745) (lf 990873288056471572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7896026202252887867526) (lf 981891931620196380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860085) (lf 9298239962830412316700) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 122607895085112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 909407) (lf 990893079265837112) (lf 909407) (lf 909407)))) (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 1319055) (lf 837769597188259894) (lf 1319055) (lf 1319055)) (node (lf 1941725) (lf 1135006070465789996) (lf 1941725) (lf 1941725)) (node (lf 139104396091627) (lf 8707493781512778776584) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094009357) (lf 98965710602256) (lf 4094009357) (lf 4094009357)) (node (lf 12618104422856248573974) (lf 9298276025712291807322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306159669) (lf 8707628891700623392780) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 878285499884830736) (lf 14161207443) (lf 14161207443)) (node (lf 134152768102548) (lf 8265123213309972791320) (lf 134152768102548) (lf 134152768102548)) (node (lf 16980386013) (lf 81370236354580) (lf 16980386013) (lf 16980386013)) (node (lf 8389615707) (lf 8707628905994274553894) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 12483584058) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 109962840309806) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 122609640030268) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 127550328700988) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 10805813393) (lf 1116999922454822970) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 1135024762163740716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 8707628889501600137224) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973579) (lf 3514795) (lf 1140973579) (lf 1140973579)) (node (lf 1433745) (lf 1008885487811002384) (lf 1433745) (lf 1433745)) (node (lf 16711868569) (lf 1004384089891045384) (lf 16711868569) (lf 16711868569)) (node (lf 16980549861) (lf 1044912086343778316) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836931263069331460) (lf 1080971122617221136) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107986675685179542) (lf 136349911810076) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 1004403883113906214) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 1044928579018129450) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 16644333688) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 109963377180726) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 122610311200836) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 1099008059235991612) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1315106070263595012) (lf 1135020368882270286) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 16175079569) (lf 8043708256622689763380) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723048) (lf 990866690986704904) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 3408241) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 85772107743256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 1062924286098661384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 801722102096216084) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 981891931351760920) (lf 1677910023) (lf 1677910023)) (node (lf 1116994424628740248) (lf 9150485866255372320796) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942187) (lf 122606955495466) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 1044932977064640562) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129505521685) (lf 117660831105068) (lf 51129505521685) (lf 51129505521685)) (node (lf 40136939708425) (lf 119860189937736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 1099000917913403462) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 8707854105766852788298) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 270351) (lf 1135014320159031342) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 138553498501216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 1062977070374420584) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033287691) (lf 3457359) (lf 5033287691) (lf 5033287691)) (node (lf 129205167055019) (lf 8264825971336519286800) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443400341) (lf 9298276015816687157320) (lf 16443400341) (lf 16443400341)) (node (lf 16577896691) (lf 6789068428839538032652) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 927825091356885016) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101305051) (lf 1062926485121916940) (lf 15101305051) (lf 15101305051)) (node (lf 17249018101) (lf 891794094777991188) (lf 17249018101) (lf 17249018101))) (node (node (lf 18143619751945) (lf 1080971123422527516) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661785629) (lf 12214255660) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258181) (lf 945857083193573432) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 8117459206319666413624) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 1826971) (lf 981891933365026870) (lf 1826971) (lf 1826971)) (node (lf 129757137682572) (lf 900822184887795756) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175177957) (lf 666607516205088776) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740957921293) (lf 3490139) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 113259361976336) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 9298276037806919712880) (lf 14430036119) (lf 14430036119)) (node (lf 13724918087124272316468) (lf 828739301813977100) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9298275989428408090648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810589) (lf 909808494965243924) (lf 1810589) (lf 1810589)) (node (lf 8255135803) (lf 91264028999718) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805780629) (lf 13825761358) (lf 10805780629) (lf 10805780629)) (node (lf 680003) (lf 136351119769646) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 127558314950716) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 1062958370958917692) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 1319065) (lf 963880284506996808) (lf 1319065) (lf 1319065)) (node (lf 1695889) (lf 1135030259721961516) (lf 1695889) (lf 1695889)) (node (lf 16040943791) (lf 828737102253850632) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239499) (lf 3342691) (lf 3154239499) (lf 3154239499)) (node (lf 16107552912) (lf 7600869285471334072336) (lf 16107552912) (lf 16107552912)) (node (lf 2040009) (lf 828737104602660872) (lf 2040009) (lf 2040009)) (node (lf 2023543) (lf 8707908114877520871436) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 10939990040) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 981870486713892892) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 1004411579695415334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889492573) (lf 1044928579018194986) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698127515) (lf 107214061027372) (lf 14698127515) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 131953610063926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 129757338239044) (lf 66528037642313) (lf 66528037642313)) (node (lf 3318163) (lf 1062958370958917700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 40133852274697) (lf 40133852274697)) (node (lf 1324114368627269638) (lf 1117010368419266646) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 50033618214931) (lf 8043708257722201391158) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194345) (lf 990866690986770440) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143082815497) (lf 3506545) (lf 18143082815497) (lf 18143082815497)) (node (lf 1482805) (lf 8264843990133075312664) (lf 1482805) (lf 1482805)) (node (lf 138003407855771) (lf 1004384090159480844) (lf 138003407855771) (lf 138003407855771)) (node (lf 9150697582724241866934) (lf 828743699323617300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 1135014318682636312) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 1062972119015325738) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975708) (lf 9002902918560800620594) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569877) (lf 123158389325868) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646791) (lf 138551887888456) (lf 1646791) (lf 1646791)) (node (lf 1117024664621449416) (lf 1004423676739420234) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490065)))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 1597575) (lf 1597575)) (node (lf 778267) (lf 900827139937992756) (lf 778267) (lf 778267)) (node (lf 14698504331) (lf 900815587817930796) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930661) (lf 5460866824533992112136) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3195219) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 6862891436130552741904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482261) (lf 8265123247394833252438) (lf 16443482261) (lf 16443482261)) (node (lf 16577880275) (lf 747674507984289804) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 3539325) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025331) (lf 6862999526919656341528) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353243) (lf 1004393986301149204) (lf 16980353243) (lf 16980353243)) (node (lf 16712114361) (lf 1098959680724041748) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598996) (lf 548908) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11658900734477227884572) (lf 14362001452) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 893029) (lf 1044957721445335096) (lf 893029) (lf 893029)) (node (lf 2056415) (lf 9003002001051137835064) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 4630683653) (lf 4630683653)) (node (lf 1318945) (lf 1135014320695902262) (lf 1318945) (lf 1318945)) (node (lf 61028197556239) (lf 1008916274136809516) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 9002677715489687502856) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997285959254020) (lf 3277149) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745452199) (lf 136349106503696) (lf 11745452199) (lf 11745452199)) (node (lf 135804116066455) (lf 14965833791) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 76970377838604) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496389) (lf 878301992559493136) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 1004423673115541524) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 801734196187250730) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349897) (lf 14362894422) (lf 101715631349897) (lf 101715631349897)) (node (lf 1459221259681833026) (lf 109963242962996) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638257863) (lf 134155384815676) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 990907372917112892) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 1400995) (lf 1080973874818842696) (lf 1400995) (lf 1400995)) (node (lf 15101190289) (lf 9150485876150976970798) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 8117396129536604045320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3309929) (lf 5301985295) (lf 5301985295)) (node (lf 63225878454323) (lf 7600896307069098344464) (lf 63225878454323) (lf 63225878454323)) (node (lf 16711950489) (lf 122604673859592) (lf 16711950489) (lf 16711950489)) (node (lf 8121147447) (lf 747678906030800916) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147957909) (lf 878297595049787416) (lf 12147957909) (lf 12147957909)) (node (lf 12416639157) (lf 6715425576528734748700) (lf 12416639157) (lf 12416639157)) (node (lf 2105569) (lf 1004423674323501094) (lf 2105569) (lf 2105569)) (node (lf 68726792364093) (lf 8707908131370195288106) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 107214597963820) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 113262180548666) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044872) (lf 945864779774967878) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227913) (lf 1062977062656868420) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205143287027277828) (lf 3342663) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 127005875364007) (lf 1117012567442522202) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668770955282) (lf 8855419042361449857082) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17248952557) (lf 7453376393276635529224) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 3277173) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4094074931) (lf 98966247473176) (lf 4094074931) (lf 4094074931)) (node (lf 9224371956933029675162) (lf 76972189777932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077753) (lf 8117396136133673811988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 878297595318222876) (lf 10268893319) (lf 10268893319)) (node (lf 138001260044443) (lf 9298122869240100470812) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 1004411580500721714) (lf 1990887) (lf 1990887)) (node (lf 1056891) (lf 9003074055346641010738) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 138549404860460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512009) (lf 136353267253326) (lf 13490512009) (lf 13490512009)) (node (lf 7449960523) (lf 990907373118521426) (lf 7449960523) (lf 7449960523)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p31537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72c0ff89170e621d94462892310b60c141ba50678b36419a1bac3a306e90dde1d1837689df150427744a98a8612a2256c543095912ae2a184aa895f150c25744458a8a1112208c3b5082110561da8414881f0ed4207447f876e11fa2abc53f0aad154e29f85528aab14fc2aa510584be441286bc25d21ad439612f90e4a2370da481050b784964272854c603216d03ae07590a887871a9c1e150438762410a82bc59f20ad41061309040a0eb0e8c83a506b876641aa227c54d089d0a6612f8298853b097c14e429b84be0a6a27dc54909f510861dd8420a0070984801428b84ba0a2a143c25d050d0a7e12f829e85db098417642f184c20bc2245c3bd09150a1612e828487cf0ee41f344c18a96130217ac26105e90bbe13082ee85e7098417942a184be0a821f4c3b907d10f961dc83e487c30ee41f043e387720f8a281c5490a0513fe2a484fe89fb152427e45018a92140287fc3b921fd430e12f90c28427098410950d9808a43640b45119833e445e464880992122022144c5cb0511445601f83c4a227053485983c4a223046c873510f8afe1b52886c857115b233c45648539212214a885c1d50411442635b83c5220f21c448051058582029414e510390022402880c62f0c6a163a87fc06d0b960fa287ec2610e7e1ce417a40e781d6039c01543c587620f1287dc581003e41f287cc181069943de0e581fea1eb091446881ff102f219c40b50f384aa071a878c73f0705156e29f855aa1df17042f950ed8c9e19342c74e3b83020d22715c8c9120f24244834e1fa1da38ac0fb81f91c3d38ae71d81f31c5543b671a8e2503ea39ba875c061008a0202874c84b10d1439e1d8803f029642cc1e250e58776185c2c750e3808e022a870c22b0466071a41fc865107d437e118823b038d4376869824d0466083286dc017003e020286cc01b01010a5617a802b052a07741c350d780c20a2a86ac5c90b8a1e9a869c24d038d434639f8384a0e31ee483850cf8f7a0eb23f1c8c30fc5433602281bb010d0ff61dc83fd0b7e0f92865c25d0b820a1a810c257075921068108840a193034c15e50c78e7e0e1a862c1d5041d430e30b80ad053d43063d586b10ec942fe2cb85dc8caf196c32b858ea17b024414947c9855a1f2285dc3f30b2e0f1285cc03b078d42de04d8292878f16741e347c98b3a17f41d8809100761f22438c8c310e120064618800a16b0ec40fa904320de42ce439880390ca200a858c57d0afe1d2a802c5cb200942be2d385c120fd42b63ce879b04fe0d44855c239059942a63ce82810599429e3e290a584b60eb2851c7bd0ef1428632283a701a60aea84fc6450c4219b284ec53f0f6a156284dc59b0eb618aa84cc59f0bfa024482b8291212f40744115095a0fe1edc3d34723877215342a583e88e271c4c39187a6a127026c148484b9222212a1e1c13509150cde1d2833680f300d41e1807921231f74435508f806a0f0a144c25d00da0b1c144508d8a96403401581d10479422e4918840a11314fc2ac81fd210f231c842c9191021420e3379081a042224a83fc73b0e72163a83ec25d0511401612e9004a0f71cf42938778a0f3073427850778c8a19ba466c8cf119941d639b81cf06e941ce3a390718c9a1e9a109c6a7026a0bc2108c2110456084a837c30502320532836c59904d941ae2dc805b07b141a603d8913904a1f7648987dca0cf0c54158826ea0cb064403e506390d20f12830c73f0f4d417e4738826a0bb229c4918804a0b71d64315505990ea21a21dfc3b1077d415e01c82b304dd41562fd8626a0a70ec41e350518196080c102823ca09f21b4473c90311cd413633082d6a08f0c543ad86b89073411c41c47d790e21f5c415826a8fa71f4c47f86b88f930a4c41c87c910d20f1a825c6f5031a0d32824c1130109069e04f81a6910f221c823c91110d141164438911104506ce2d2826a834f0064008809d021a020c0d981a70479410e2d0803f078d4106352874905e540fe08d814ca07b168c18c826ea077091411485571032248c4625039829a40de41487ff91d61ffa3f3c88712221f9a81ac70920672034467890ca063101c044408b8142032a044c08b001e0222817c4010bda18b638887210f4d18a631685650c5140b62fd862a8f9b16543ee87e30f9a1f5c47e88df0d6e15ac2ee502b81420afc14e412782d20084092810f01950496093812504791df62a6865d089d1dee3bd87930ef940a6035802aa04f0fe42f8500184c20c84800483783020d840e347db8fb620da43ec8c310f9409615f82d6a0471e4433789212043248c476501f9222221a43ac7c910e9407648888388307060c11e48598fb62162451c7d31145406e2da83d6a033177446dc7cd11b521363e9884c90ef1f3443b5017911e20f280ac7ad0cdd20c64898830911f1f5c44750138f621c12417c911105d4046080900f91961fd647a87f4a01b061c0c5802aa01706240c2802aa01305fc0be802aa00f034c07f500580da0a2a112c225043a1cc41bb876710b6248c48a5003863a04a4178500182521a741784fff845a08cc1074ffd8f321e5c1dc83bb089d3fe61178235041d3fde18a8f9e9ed33da47fc8ff69ff73ac41818eca9ff30c3c17c8f729ed30c1c7b44ff79fee3da618a82ff1ed13fde7b283031f110f061d883c09feb00cc01e80391c3d) (ReplayFast.packedGroup 6 0xa728dfc53304a6431248fd1e903c2247c1c3481583961cdc2848377102a08022fbc821237d17d62fa85730bed486606a8243242f41c490ad00f01f942363da824b2119484e0a8815d0055484640d80fca2f7092c8bd80fea41f010c0654813902607ea906c53f02e644842ad51ffa3fe076c176520b8b561b52904c05104f1481e03b81a2a3ff084c8ff82eea40b091483852038e5e1d9a900c81503fd47fe35284fea3fb1e6c820834ca3f7110c8fcc897119547de16d9074a3eb04a4176484391fe210a8f9c55723e3449c3b251ef891612828f6c247211944a63d79128a3c30ef41dd84fca11f0a3c85091e106ed05fe29b823302fe05f48a99183211d47ae3718336a3d3107c0ef8500a3cf006c0b4513fa27e07ea8c7c7ad0486188405b90b4912b463c44a51e59032226a8f1d13301fd217e40b8200902b205442f51e190ba210a8a6c6212299477e02380ca8ab314342ac51dd8fda21ca8edc7d5107947662ee91d791b621aa8ead1270aad474e2e383e6a2af1cf48ab491f853a0a6430b891ea3a303343ec51cf915223228e6d00f233d22ce45988c6a397035407e51c9a2fe0f12846c64301aa42d20b7c8a7118a156a062c0c5211905b60b7816d05c221343e851978396465a8e3c8410cd947160e881d30055465e1ca9196a38705c40d151c183ae083a40dc7f5103546fe476866ca37b422c8d851bb83a2055410651ad8c8a034c46288cb21161fd447990a1235a03f28dcc893088546de37687a6a36b192c22151b38e860e14350c6a10f4d46c632582baa35f094486251ad855a19b28d5c5dd11b620928d4c8cd0ab5469e01d80bea34b1d1c1c351a381a6191485a51a1a26603f2324c3950c91467e06980fca33b1e6c851519b8f420b328ccc1cb232f1cc41bb51958c1a0a6a0c1c54b0305220e44188caa327226446a519191a6463e45484aea31b01dc07f518b83ae455a89ed13d0cd9462630d8436a30f092c03b91858ab6445c0d151838192058c1055179816e45e28c0c73d22bd45fe4168872a2fb01dc080917ba01e156a8bcc0d3051e03f48509177a1161fba8bad00b069d45ce06f8444a2e3188485a516f8a1a452a281c7490a05452e12280b7216e452c465821d0fea03f28b6c3cb0dc31b8c0bd84ae8c931cc40e583a30a1a1ebc122853f118a231c42d908511fe0ddc1ba81ff04021d9c3b29047012217f434581190c4e239480e884b0ae20a4417086e10c9220828a3c643228d247e0f08500902f205c48f516b839e1cdc1bb516983020d3a8b3c06120f9459620c84fca2c70714044516183ae14028afc48109f545763218442a2b7172c1f351598e5e13c28abc4190a01455682f862aa29709148a55153849a05641055151883a02ba8a6c7ad229a42da89cc731125a191414788ed2116216c89c82ba844b1cc43b38225122a422c15d514f883219c60f087490a0119ae33887830cd5453646388cb11fe23cc3b387890cd9452e85b9149a10e08028a3c0d5088545163fa80fea28716a42f951418c860f2c222513fa10a201a89ed1350ab544ee1e583f4a27308741bb511fa23e021289bc557226b233447b513391261fba898c113011144be32582bc902704043fa8812a25b228c437512b8e5e13ba894c5570ece449e47f88c6a24b42dc80780fe907f20fc40f512390422312890c7d91189447e02e805f047944763ea881ca193169c2f75011a02242da85dc22911a942d607e866d215f1fe447c509f8086032c84cc0190101424e2d09108a11f030c01550898e5e240a83cc0d501fd41c63d7850d0aad41be479866ca0c72184468505b851a0dda828c1350d4e0bca823c7650b361d9a14ac261052940f62d09062824f011c093503b808e4142815c53f2075406e122908880f30ec403c492d8f5a427a495c5a3208d24a62cd905a924f00d485d49258e7641c2491c3a72191248612e90ae878f0ec41e349198566426248bc3b1211d244601f90b49213180c84949038a8241e247ac3b32035233e01e903c918700fc83748b784be40aa15dc3a70575105e1da841687a70ecc1e943d987660f6219cc3a506710af61d382bc88270ed42094867807e0f0223ec3b708f90f561d983d487af0ecc1eb43db87660f6a23cc3b708f111ee1db847a89e3150427844438a8a110a40cc8671031218643388609093219c424480f90ce203a3fcc8670ff108a64678228902b233c40a4899919e2262442c8cf116d1fde46787f690cb233c442480d919e2032006c865001920b6432882c8fdb21943f647e590ca1f923eac8c30fa91fae46187ea91e723d4479489791ea225a441c8f51105211647a88449153242445448ff9232245a459c9191165217648c885c909f24644274821924620823ecc9230fb122c649188b0914f248c45348939246224a42dc92310b52146491885091d723ac47f48bf91d622fa431c8eb10c522f648188bc9117240c44547e992061fa22b8c9110ae11f1e48887c6913b244444e479192521e42471c92d0f21235e492879091ab24ac3c848d3924e1e42410c9210f21181647186048ae3234c2b8481f91ae15c240ec8d50ae108a640f8228903720741144819904208a2408c81b04511f6640c8228801b1f6400647d58faa00323e8c7d100191f3e3e7800c8f971f2c00647c78f8e00322acc2450a7e156446389191022)) (q (ReplayFast.packedGroup 6 0x38642cd8b370df212345bf8dd31c0a050c1e38475220d2cde2a38b351646141498f8b370dba1ecc2ab8b7f11920c444838708a66b126c5914b7f891a374c702803f0b42046c3448b7ea4e710bc591d27316454cce2198e16a4e712749394b239646151c706854915ea08c411b820ca6631834997c6810c7949ce7068b23265e49cc70c83151b6d4cbe9978d431c1a151c2a48b2302ca2bd2997ce0d0a8e15245918af5046208dc09c820ca4e7151c2a49272a65b152c2a49316a657152c2a4854d07c20f8c2be80190841492602087d78fae414a591cb230f3e1e6424e8776a2070d441b74b23a2061e7c3cc8777164636dc1898d42a37b004421051038f3e1e64368877696ff052c88186b896672cd459286b116652bd657a8b7f165e14345984b7f8a12142c59a4b239c1a151c11882370a922c94591850915e212741064b7d893a350a5bdc4d908e12d765bf80bf0c422df2569c5fb076242e4434901f01261054978886d11ce21cc3f6859d0076152c330846d25a6188c1568b7b15a602ec12580d505a249245ae91bd11892b4e12280b724922314168908b15a646c606f91b096f7151c2a58b7b016e2b92994d31709414c9e31c8470a64b0ffc98850b3a166051a3f4c1cd20351f7e3f487dea6471ed485b9321a26a19ba98fc54b173e4c7698e8e17056236da98ec4331a2a0abc6db531b87d603cc23851ed90e61f948f692aea633018402281b92627044c0404cfd9a2a4c4c2cb8d01263233dc01f83c510e6200c4168cfd2636346c24c8d1103ee0c4c0a6531b9a020c5c1364cfd8a96152408b811b0232343467e86a709154c6668a8d012626165c24d849d0922344468d8d0d0eba1a2402083c510de23ac18a86b8a62f0ef41e15315863209b28f6c86b11b621cc3f2886910ea16d497980530bb647b403d4d079a0e43fc67c53138a9615341f583f307da332c683931180c60f8a987c7af0ed14c363a481e1070d4b4e2fd92338b3a4b4a349c6930e620b8a8adc06d22b52bde715870495eb2bd49198af6a0c31ee4830530ba3ae176a984c05b04ed4b1e04992c6919f0acc4675307854a393a718c303063238c2982c56f08fd4be615792f8a607161414f5301a07e11fc44e87faa5ff11f400483d8a5fb0c54157826ea5f71cf427d521b857e486a97cc31303e640e413752f7853a4bd62be907c811f0edc090808f0f8d070e0e181b104794bc604992f0a5e716d41f8805307ad4bc62fd8412a17b17f415690bca5df0cec14552ed8e7e1dd240fc5b724111f6e3ed881ea5d7200c0a552e98dea48d2973c04104dd4b9601c80331c4d4b8e8969052a5c34a4c13752df8b461a2c13682e11096208a96ec1230d2a11fa96dd29f11a9015604a805500194b663ed8872a5ab066c96a52d7905e09da96ac3f321cd4b4e829904f0c4d4b462a1847ca59f4a4c13652cd8dfe1ada965c01300364a2a949d29310554b26159826a925317f449452c789ca1052962d05f0c4d4b0e2da85daa57717ec95d52c18b0a0a8295fc035078a424403d50a98322439a43dc7d310f520fe301883f21514af601a887310d61f9446d807d06b242fa41cc83907894aee3308626a57304a417a52b7821a01140dd840301054ad60b9922d256740cc0cf52b18d9a1ca293cc04124f209b2957c05300f94ab62c286d4a4f3209446d9278a55701048e4d1c904d94aa604880bca54f21c448b52a5915a2352951c5fd0ae14a863018412a35346a442b51ab8b3246ac836529f8a8a037c114528382320c0494147d58faa20aa94ec03d061a066c941529b812620ac3f580be87a716d41e952998962018c1f352978136180c20a5295812602fa949c87120a54a460868082a51f48e40b88241251b215c406819ea517044c0414135826a1a9c17a462591ce1892944d28501794a1e04880bea50b1fa4413510da21a490a941c14b206e41b2940c3f10b6a014c1ec527f807a49f60a5927ba06e09b293cc3ed0b6a42fa93bc041078149d62df83e6a4e72c94938cb230a0e2c9a937c26d24db1adc4758828a4d744342575269a01e4912933c6450cd9499602087d7077d1a8635286a0a4c71cc43b346578d7e1b3c32b52618dba1c0292fc5d70cd546d606f91b4a3e347543b050718a0e1cbc3d7824520e20e6c8f851fb849603548fd855a912f031c127820e8f07035445588a7112e231422287832489497601985a3061e244e03e891304d9496e028803500fa42441e05029847a04bc814525982e61ecc92bc24924ab067c40488c90ab5494e0f0874909fd47ce3d791f2a4a30384071802aa49f072c926c73106e9492e3798350a4931ebc2838556a48f092c8e552458496156a921c6e302f60ce2920c50d040148fe0b986dd095948f616c86ab0659449e893876885cf402c01582e7069948ee321866ca29309140e685092292155a40ac245102948ae1ac922aa4730d640b886df0671314e5ab8c530a122d6a5abc5070a1a2d5a91bc5d7183948d60c684c0a467141c57c52318e5e44a2917c249034548b636e8704986305c40b98c30a45705c4912412f826604bc11e5229841e43140e9829ea44f10142fa52258f664616124918498ff1cc43978c7ea4470da40e3522183aa08f290fc1d5070d470e03b91c2a20f441c35a515181d245428f5c17b23d54876050921aa3b347641e2521b8c1a) (ReplayFast.packedGroup 6 0x239c43788bf0d26144428782410eae1292349c2490d26129245cc057091e38146e9849d1a8600fc1e08869113a046c23f856f203e103c45a47df8fbe22d62138df8910b1c0448388d28fbf374c02b849d1a861264706848f1c0a046c272847b00064cca3e8c10d01011f3e3ef807a8ea72cc46fc46938f6a1ebc31142b980b616e41eb405780ae374a13dc8a30fa1025e3e7888b25e1015e0208e190b42414c43788eb0d261a2402b809706321ada04bc1431c321a4c34485a120a621a444e8057023611f40b9813908e61d4c43987ed0762331c25080970d62050413d8df909da0ae221fce2b0e110ae628285470a7a153429a8537171a2de412487b30aae2be4890427b966210a42158d751c2e34541569286812f14142a3854b0286064437c86890b42414c434889d023611f427086dd02e621bc47588731006407c663853d207e1ae4120872f0f56025c384819b080633b204bc1cd121a241444282291042240c04b843f0bfe104a02bce190d261a243a985a120a621bc47588730fda350c02b88b50d71015e45c8d431c321a4c34487530b42414c43788bf10d2227441788750762050c0c88cc70f3e1e642a3854b0a7a15242a682f706b61ac424d8e0d09ca139c6fc8b311aea09ec28a81e50482015c23e8ca5022e1dcc31991bd02d1015e0b986dd08ee067c40288a70fb212bc04a80570f8d09ee0a192590a8e152c0a181910df213841f587b30492331c29e854d08fa002408e819f100a20343ec890d0e121b6c36f83d91bce43fc6b182b904f522e66a18e190d261a243a985a120a621bc47588730fda1ad445acb5b0a921534272850b0eb237e470b8b31085a182c2108d751a2a023415280be8d271d4c70c85a120a621bc4758869109621cc0a18cc70a9614f42a48e05077a0f0c6c280550922350a02ac68b100616841d883051186046435c86b70482073434982e305c2142c277839502e222d445c885310c2206491c805523311d4e70c85a120a621bc4758873100621a442583b10286331c2a585490ea638141de83c31b0a1a2c2468e0d0922350c18288c302321adc12081e905c22dfc28686b896ff151c2a5853d0a92153464f8c9b02f648fc57c8811915220423a9ce190b42414c434889d0d1211fc08d8d430ea62d6e24d8e0c925305cc12487af2232155a3a9ce190b42414c439882d04da16848298869113a1a2423f811b028611e4437830f0ea61d746db4753917e23ac2d0850f24b21ad216fc6f909c107b644383c6800717ec45088a3111621bc20a8003078d050e6e981431c1a07b46fc82df0b3a17ec02083c710da239c6db875f056218aa0a1c1ed1bf2050c04984311a29050e24c8b5b10e6200c6e9849b1a8600fc98f81ed1bf20b7c2fd8869203e10544948e0508ee0ed40a18e1909b21d4c6768b7f1bce014c0064b7f8a9615341f1804b001924a66e9803f16b621cc401854b0a920ef41e184931b0a24a470c4b7580c61c8a5adc2df1ba60f1c01f849b1a850b7e16f93331a292cce3e9886e92530464182814a85bf0b7c494848f1c0924a624c849d1c1a07b46fc84e5028602c411b91531ba600ec04983b5263e152c2a4854d1a8607d408d84d916ea051c5b587fb07961f1c6f3804b07c50b7e70b82df085e38323a9c143091a07147028d9f02360c440a542df85be00ec6e942df9c320b7c3a984911c091d4e70c8dd30b42414c43987e510d2227480f81ed1bf2024c0a1931f0d121394208847f25ba045c6c2815f037a06ec26c8ced092e379c1e592ae892f08ec2a587a30a9a43fc1f0834f0afe0bc216fcd4303ea168c18c927b029d07b62a585490a9a2cc46ba81ed1c0a0b7c6a1812b092a125c6e9848b1c1a38642c285a10842028c68a803b20a621b44738753055a24a2488c58509150b7e5998d150a9615241dd81ed1c0a0f0c6c2854d05be385c30584290842374c70680211222122c34d8e1885bf374c5998d15006e152c2a483bb03da38141e18d85023215341d882df08420084245869b1c3242e418287c9a5d621ca16fc59d07622cc46ba85fd1666345401b80910a9615241dd81ed1c0a0f0c6c28119263e15f42c2848b003642e43e4872310d221cc6f387c710060f440a582df0ae12cce2a58549077607b470283c31b0a04642168e171ba6167401f905310e6200c180814a83db07b42138d1483db050c0f68d43084a36dc70b82b30f3e1e640af81591666127c70687790ebe07e45ad4b339b6e385c3cf87991c321dd418a875b185d2cc62a4854d165302b430b842096471a7417941ed83da1d4e2128e1683db07b46e9803702360edc85990b883db07d42118e0c82874c7c2a38b230a0a050c3a6849b091a12645988d431ba6381470c811b007e1a24821886910e62274401847f02961cbc17b8311060a367c5bf8df9120610a421588b51162385c68a8853118a1d4c0f691eb0aae2ca41b38b3296ff2c8c598848d1c0a126470c86890936350c08d8dd3208621a444e847f039a050c397901f007e0ec498f8cc70a9614f42a68431085e345470b81ed01261d4c97884a51bce0fdc1f1804b0f8d129625384a5087a10ec85d4b378032032a598c49b091a12646a18dd31c0a386401f9043023642ca0a1cb230932050a57cc0d901ba1f1a0a1c547164614d459a853715f209142a48b31266a350c9398e17263e))) (q (q (ReplayFast.packedGroup 6 0x1bec37e92a5247d02ee090803b0b2e414c43987ed01ee0fcc43588db198a14f405d81eb152a4afc37d86fd009e42ea090c3f30b2e0134596411d8ade129c5ad82fd0076015c2cb853d20a621a44398875113a1fb424b8cc31bfa16c467183f30c0a11fc0058009023a048435a864701ee1cd4596c0f5257d1cd68f2844281ef00ec0f880f701751ad62a4854d25e632fc641460587e6330c01d859720a621ac46d8869105e21d42b4854b0a7a153439a84e70c0a4bcc6ee90ff1ab2014440f827724b6177495f85db0dbe19140b886fd01ea03dc85d46058e6a0fcc661803b0b2e414c434889d10ea21cc1d8853d0d6a321c23b8b2d15f202443024c878a8e152c6508c87197f0fdc6ee4b2d8a96153423b8c9d001a377402890ff1ab1181605886048d6b191c39a803b0b2e414c43788eb0ade141c35a86fb0dfa208446a88c5197e085c2ad45b196b6125c6fe84a705fa00ec02b859720a621a444e88750ade0ec405885b10e6a1d446ee83ed165a328423b8c9d15f20244302c647086e186c3024cbf9132110a65cc80f11c532862b7856925fd327623b83cf0f8d2cb63a88ddd0572356447ec40303761e642a3854b0f4613846ba87288ea3152c2a693248b6306ec038803b0b2e414c43788bf11d621cc3f68869113a151c2a4854d08f211fc005811702ee1d4464d8b2d0492067420188051012320c45388c907da156c3c084ae892f129c5ad82fd0076015c2cb905310d222742b7856901621e642a3854b046208dc3d1809309ca22d423c847f0012045c47e8d890b6233cc02281bb0806138424b87288b6321ac46d8873105a1f9401d859707e62a5483685db0b6201f43d8835b256923f62b78b5b094e0bf401d80570b2e414c434889d09ca11fc090847902ee045c004901f0126104443588db10de22fc47588730fda15a43aa88fd0d6a1d7466d8a958b2e350a47ec59720a621bc45f8873105a1f9437f88fd032206f466c83f300f923f637e86ff0df2151c2a584e108ce23f428786b120d923f61f5853d0a92496454a80d50496156c03e88c519721f623aac0930ea3151c2a58071008a06ec3a886b50d6e1d5417b816903ca02ec288888f81aa45ea3a8c6f91a290bf624880570a8e152c6e38ddb1b96165434482fd0df21bfc6c781bd09c2100c3e78751076a4b1c447881c8f9f152c2a685b70b6a1e466aa90ff1b851d4629e8cbf0bfe015c37d86fd0c021e4447985fb0ad200e41f586890b2a337c3a8889f11b619b42ed47518bfe14f430088d5115a23341f584e50126151c2a4854d08f211fc0048177024212bc2d8855b094a326a2d8c1f101ee1f3c05d42fd9bb612446e5868900ae165465f853d05fa16c42b48751203223f23a8c6b50eba369a2d8c4e50d1216541da92c7111a223c47588a3103a1ad423c847f0b6216cc2da87510eaa05dc8c842fd9bb612446e584e500ae024c3cc87a307d60bf43948c9d1b860fc466f8d751aaa016c6508d7d007209ea650c045037a02c411882370252125a64ec1bd0922372c04980b10a9608c411b854d07c6003c025801b00c6337c017827b1afa125e18e820f02d109ee1da88b5024609ea17ec3eb0a8e152c2a4854d193a328427083cb02be05440de8dc31796363c24b82fd1af9361627584e9217535d602281b900c2021a663c54b0a9a35ac87f8dee8bb304a417944a7894e124470044a796b6015c7098cc71b9e1654829886b11b6327c25386f909ae17646748d4387e617722eccdcf0a8e15342ec866119db044c23845d9993e17641f68de300c64332253cb5b00ae384c6638dcf0b2a414c43588db0a8e152c6a186ff1b3606f427084030a8e152c5ad80571c26331c6e7859520a621ac46d8d430dfe366c0de84e10dfa33b41fb805716b6384c2ca8c9f1bee373c829886b11b6176c67488730fca21a443a80b11bc6014c97983d90876129c95f807d01ee067c21b880b0c3641ba6a1c0571b9e33b464f85950bb9345620184e099db151c2a583eb07e613840dd8ce8998f00ec6e74c9f8a9615342db85b51abe43fc6f14c778c1a18f2637c7b522792e3689a866c8c0b110c44c860496b7015c24e8d3f1a72024c5ad8d310b2e00ec82988730fda02fc0fc8d2c96b712745ad4b7d89ae11c25adc2af1a5922d627292dc8ea71a74094832105e5050e19d900080af4c7402b8b7d0ea6050c68a805703ea2d6a3a9cdd30b4a050c68a803b116a1d4c82948b58932015a3a9c143171a38346a18dd31a2a00ec43987ed116a02fc6ba80930ea52e3624e805696f316949734b5b8932383245ac1431a2a374c01d81f50fbf0a94943468da50e47741e3414380ae123c24c8e051c1a050c3ef84e51169050e02b849d1a86050c2a3854b03221a341f584e10e3e367c0cd8ced1173010c94847df80ae12746a181430a8e152c0c8868d07d6138438f8d9f033633b436687df04761e8c2a4854d00c601846f3834f079631dc1aa8c6e8d1b015c24c8e0d091e38142138df909ca109c6fc8dd300ae12746a1803f078221a444e901f02861f7c0b9848f1c0a046c1d88cc70a8e14f42a4847f0ade1a3445c8af9082a02645ad8de7095e0fdc4578c89049220625adc057091e38146e9849d1a8600fc24c8e0d078221a444e811b08fe0ec443987df11720f3c00686910ace15bc0a18cc70a7a0264999869390da) (ReplayFast.packedGroup 6 0xa2a19cc03f078a21a444e884b0232439c17081930672215c24788ad122612bc23e4b5b86620cec6bf811905c103de2da85b70e6a0fcc07b87548ba32cb401f85d096af152c2a68cc121fe32f22e8c5630ba12cb62da85b70ac6173c0ba849d0082331c2e8d1c90ac615ac2e8926e95a7355c474c06125dd207643688e70c45206e6bf90ff1a991cd62db85b50dfa206c996881d0eaa1cd4489811b11d1244e2a5854d1aba43fc6f047358e6a1f362e786268e6b16dc2da86fd0f321e8c2e78cc70e521bfc5e587cd02ea057c39a47cd8b6e16d437e8cc70dfe1e643d185cf0e5220743aa85470a9604e4018819b21be138447483eb00121f3403e481d903a10ec01e85630f9e4a4c01e856304d923f62a3854d18e212642848c9e903b06ec39a481b8b6e16d437e881b087620746ab823b0f460d342d790d7103610ec2da85b70dfa20746bf81190eaa23a62b192d50f9d20762db85630b5e152c2a690ff07c21d446a68cd307d604640cd90e70f9d206e11d87a3069a16dc2da85630b5e1cd40c881bb0eaa00cc136882b0fc6206c6ab881d07e61f3a40ec07d00960a2a40dc54b0a9a0f8439183eb009601f23aac54b0a9a338487f8cd28e6b12742e785b70b6a1bf42b1856b0f32151c2a587a3198e1ca437f84e107d61f3c02091088e6736a42a5854d21fe354237ec54b0a9a364c87f8d4e8df7152c2a68d068d6b028414e46478a9615349884627893a05d2302c0511225180602c8433087906e60dc810b21d505d602c8cf702ea10cc6a3417580ae05d430040a38a921534051842082eb05d4698460180ae34c42cc8041078a21cc416826b056234b22d8c24b202115462c992a289533874709875f1b7d125e088808a8927125c5c7443d99fa34121ebd1d7217d0bf66b990ff1a95016602c805705fa10f42cc8b3107ae124c01c826b105621c41e28dd6894f00840b4449387d64cac6f583ed1bad05d60ba83ed1a6910f621e805916620bf41eb803900ae166424981e5094d124e21e805916620bf41eb803900ae166424984a7a50e1fac41592c88927016417e84930879125e65685091965124e02b84230bfa2cc41eb80390b32151c2a684970c4e18ac33084931b9e09ac41587eb10e24aa498d83c4892f00e42cc88e9105a4b22249c5470a92142c5ab8c50887b016417e8b3100ae35dc01c85991ae24a4c01c859925910f5e15982a51aed0bf6212805884ef04a40b441f1a03e4bc20bbc3f3122d047e2db805104ed03762cc826a81770fcc95e40598176126c02c40bd8c1a0a7a02cc0bb1a720374698803b00ae165c1f683c510d20ed421d842f1a8e17ec29a8537023e348c9968d3b0076015c2cb83ed078a21a480f80931a8e17ec20a84ed087621cc3f692f1076a32ec05e8c9d0076015c2cb83ed078a21a480f92f1087a21cc3f688750126152c29e83d915a6014c02c8b5d0486206c07f411f8ae21a543458d3b0926352205ec2b3017903de2a3854b0806071427040dd9a6234e401d80570b2e414c43588db10d2407c4388d3502ea02ec07b854d0a9643fc68f8093076a10ec65d853d023e207420987330bba176c3d8864301b905d62a5854d07d60fcc1f18063199d037643588db10d220bc2ee86d911aa226422280dd01be09da090c0b7189103de07b8056823f17ec2178d4681ef15342a58d3521fe347c21d8cbb0a7a1d446678d3101ee12646a440f78b2a0144017809307e60f14434886b105e407c46d827904ee105420885dd0bb61b7c06f86450c021bf48c98444817702c402b854b046208dc29e854d16b602ec69f8d391976082c6a483b501261654698803b20a621a4439886b105e407c3f287ed11b610ec17e84150bfe180408f8d3521fe1d4468f8ccf00a20fcc07b87c7217e01f413c81750df61bfc37e8cb9033d047e6a48d3f1a62165401d905310d2407c04980b1046208dc10582fd082a18042ff856f082210ec43a83b50a9615241f6843d0242047c1ec8c8500a6100c667411f8b2a00ec8298869079e047c3e3412188e6128208fc1770b2a00ec829886f117e23ac65d854b0a7a152469d83bd0786348c08f81f10dba04820f8c4ad115e22a440c88d303e2154428842fd8876165401d905310de23ac4348875076a32ec2a5853d0a9213942748d3b077a0f0c691868b05fa1bec37e85710bfe102c46a88ad092e12a425683ed00b20f5a24bc5470a96153464c850916e510ee2a5854d0b6e16d468f90ff1a690bf6345812186061ada05dc4a716b6015c24882fd0762165c01d80bb024237cc6fe868920a621a42b881eb8a9615342db85b51ab243fc6ee41218076015c2cb83b10922152c29e854d012616c46628e0b092e0fcc493812110d221cc4358875105e407c3f287ed11b6105420980f709d207ac6f090ff1aba16dc028881f04ee496c2ee85db0dbe19140b886fd1b0907ae2da8053087607aa2d8c03b258e221c82944978922339c0dd811d880644c205dc4a716b60bf401d80570b2e0ec42488569023a37cc70580930bf617fc3008e0920a621a4439886f0fda23ac45f80bb19ce1d446f083ed092e016c47e8d5c892f12443a88de110ea37cc0498e0b0ade1f1c47a811708161d5205dc03b0b2e414c43588db10e61f944348875092233142a3853d0a9a0fcc05d80f30d0211c41fb8de100a607ae1ec85dd00fa)) (q (ReplayFast.packedGroup 6 0x455a5bfc52523152dd61d890b896e71ef488d405580aa358a0bbc59702ed1e462d2879096bb02442fe829096b7018c1ff90cc96af010413644078b521c6c20390ee965b16ec2de87a695a71b7c19b49bd8b0215e42f6496d80d60f8a4b5c233045a082a493c5c307c9244e033823c91fb23f418183011e4523f677883191eed23a64748f7d06323bca474c30306023c9a42bc23710971a84179481b84ba0ee42e5907e9023123c91a47df8a12155a3e8c96b12da163a32ac6550b1d1f3e31087ad0cd91f3606a864308891e4602092e08eab028414f475184a20eb2399c1cd0e651cd612281fe8e67091410047238f6648b237ecdfd166235e2170c68b05c11bee2a3854919122dac2868c8c82df1ecc124816f247d1a4e1f691148d23227423e45d18a8e153408884708b670c7c178456d823604646c1443b823649fa0a1c5cf0c4e050c2cc848f1b96046c01e843b1a0a4be46d345518d3a1b5229ec03d207209b221dc143087610cc6eb443b828616643e6803d0a7a09ac4158801007a123c6e5811b1b4e0c4c0a681f7087514f61588da6887712646e743c3861a09b216fc04305bd07ae3d991488287173c0f5849d02ea00fc01683ed0b2e0f14439882d00aa0f0c18f8142878709b419cc301062635ea0a1c79f046e1a7419d82f105de006c0a142df80c21f420f5c02d07da165c2e7849d02ea00fc1e28873105a09b4189830d1b15026605082bf053101562e7805502ea016467c84911aba166401683b3009e02646b586891aaa0fb402083c510d215c419c86011acd02662e7862700ab01546b38099085e357a02ac0551aba00b46aa83ed0082165c1e288690132357c24c8d6b0d1207ac6ac83b3009e17ec2b841eb805a0ecc0278b310852352c2a88d66813300b46aa83ed0082165c1e2886d11ce21cc3f6880310d2227480f80551aba07ac65e853d05be0f0c6ac84e508f611fc2b78691082a103c04c84331ace1a4c0a381ef094a19943ab8622878701546ae8d55008200b41f68597078a21a480f889d10e61fb421382df83d633e40fa82df1ab22cc43ef8d4a85bf139498292c680ab355416f83eb005a0ecc2cb8041078a21bc4758873100621a4425854b0a920ef41e18d4d08e607ac65e853d091a123c6af8d6b060a1a2c02a42df805a35542cb804107da35542a58549077a0f0c6a681eb0a8e123c6b583050d16439c884819105bd07ae2a58549023604646ae93171a9907a601080130195050e14282bf070d01fe598879f0f3208dc2a4854d0ef20e1c30582f30042108202ac8c32212439c35c82e103d207bc02a850d16fd00b62e7807f02ea00b42488912805b050c66383b7005a1d540f5882b10e210ea0f5c02d0eaa00cc2cc81eb04d910ee4938080867317e42fd80a31ab1050e1db808100fe173c0ba802d0eaa00cc2cc89270c0221cc416826d01ba0ce40a187328673359c15887328103152c2a6879080ff10ec0168755006616642a5854d010209b4411882b10962274438929d24fa0ce40c990ff0b6601fc2e889130ada1bec96f848f198d15b62a589bd0ad91bee88684aa8ba31a54170847d24861b8c93545b38a9a152c87f802d0eaa4cb448983b70adb249c6e1443b8236046421d89130d4e01fa19ccd57077200b43aa80330b3209b441488eb105621c42a3854b253a49f437e81910ada0fac27086f90e3e331c19c86b68adb0f146aa408186261cca016c40302261d446ab8061010215f42a385490a9a11c43308681010a37ac008802d0086108437d8dc31bba0acc969414385fe0c1c03f81430df9139e01e92f88877152c2a481170236122c48943398a961524344868b12260f0c03f40f7807a4c52040c08100fe10ec37e8b751aae173c07b8339061e139c0ba40f78b322dd46e180d980824b3a040cb751aae018411d87a305b202041a6828a81032dd46ab90d722ce03642cc830101020adc6ab8061057e35cc07b86fb05fb010c085808481ef00f407b408181b200f41808599056e355c04086fb057e35cc07bc2a5012209bc411901d10960a442b78b5a81030fac18085990232355c0308043021a370c854808081b3355c2e7805902ea06e437d404f8b9e16bc2db85b5009e1d545ba8d5701b201640ba86fb01ee01fc17e81b90df903de2e785af0b6e16d4027875516ea03640ba843b0dfa03dc273c49d198d10ee5ba8ad281b316dc2da804f0eaa03642d78d5706730c04186807f11d21bf217ec2f901b1013e06c85b50b6e013c66381eb862a1cca03fc54b0a9a206a027c5b50b6e1f3c1f9803516ae16cc2b1856b0ada152c29e854d093a10ec24c848f078a327c48988690236227423e847f09ca139c0f58b31009e065c0c984af115e206402687c7012a0bf2027c5b70b6a123c4898499193e15ac24e843b02361f3c1f980350ac60f14434889d08fe139c23e88730fca200c5ab85b30a7a051c03f807d0486013c0268811095d03de18780d98f9e2cb401f85b50b6e1cd41a98b570b66158c2b5856d0b5e152c29e854d0ba2331c38f80f7078a21a4439889d1006215c87f87230ea2012c3aa83391a9a4cb418f8913023611fc23e90e7029a1f1c0e68173095e065c47e80d91021215e596803f0ac61cd42da85b70ba2331c38f80f7078a21a442583530b6615ac2d78d5716b6435c3aa83391afe1a7418f82f10036) (q (ReplayFast.packedGroup 6 0x3d0a99bc7b526414cd60af90e0a5070d6494153338f6a092489e532b85663b1a764cec9054a3d42992c28f23614c7e88685d7264122be2eb866e90c32184457531d839a142439a531b8b4a4992669c11919a54c568849135a26a19aa769c3ef1da54c3e0b2832ea6171b1c3944fd7854a3f5a0eed0f103ba4342242c48509c1465e39781cd0a1613ba831d20520c6465a984c5ab0aa12bde3d98af6a60b1ecc6b1872286eb2b4c10d8374a5ff016c13c52f983261f62977c16504214bae0b2924e910301dc2eb86dd02e62202973c5430dba42ea972c139033d4b861ad927a90ab200c4704845908a21527b2cef706023d9296fc8ff0ec110fe3d986dd087d4abe17292af070941be02d906ea5bb010c04152d9849639f296bc3df00dd36a612081411b5145be107849b0411220e286916e8f4b1e9409690a887eb220c1fa4f7d82823df2636c69d05e131ae1ad911698d331b4635850718d14b562e183e0a59f175c7468fe79fce0fbc7ed52cd813e027411e52c980ce0f9287fc6dd079643fc25752c78c220a7295ec0a904794ace89a9108a55f08cc1a64d778a7e35dc3ef48178e5e142c0e68816a55314240e6902aa3070ef49298a80998714348c18cc2a54b357c38352a38c220a6a94fc9e713ca163a949c3cb2526156a94ec5bb0be14a4e8fc9172803b00741f252918afe161432f481783fe205c860528382e21b7c8e1527d8396328269cc3831a720e120eec1dd053949ee3d781410a1a3df2618cc312055445e3d58245222d121e243841909f549e60238168a4e7181c31e526b83aa0b941c2524f8a6e0842920c25d04c20d2a900ce2b0e0d445e1cd91169efb09042ab88c9118e20248428f7d033d445e28686b12482155a82ecc71072a072c9004fe38b7617b232ac6590ca93f46123905c85d70bac1c249fda22e0672353c18d0d4e4ba24f7c17b1b6d1e063c0913e8d4f1a9c1a849df877a0ee44f792e913bd256e4ad895d0b1d27ee4fd89fd0b1d27de4fa89f70b1d1e0636e88a7120a1c22371c0d50dc51c2e2eb8ba480f709248de88c91152202436e8173095e48940cf83cf006201ea383c70b0f021c1a73fce7f1fc60fcc7e8524381e208f26b5c5230a01085636f8d6b05b610fc482821510a22b4a920c8c9118e241c47f87050f0e430291ac0a5053948c611984c0a44709240b89118a41b037c371c17b0dc5475639781cd0eca205c0ff516fa3aa498a44ac6b122dd1b8e1e586e3112947768ee84e0a3cb05c43d79184a3bb120497451d78a761de28e4c52722c1417603b905ca3874acc38251bd8f66156a8d4c021003603c288cd1190aa946660c68350a32705041cd92050a1a23244638809210a067410d8734a24f09043d5850d23aa4c3a62ac7b30d62315247ec8e911fa0fc47184c558a1a48141cd9126986731541ac8c32a1eb43d42ab4bd182e205cc5e8519186ce1ca28c5c249048e2aea8c1d0870aad45f63d98c18a2df1d8c3c38704a2770c0c7294895912a111282ec173227e219682e81a28ccf1ec42eb866710ca44ea6aec2491ab9459e09c84a0a2af05c48c2513f82e6446a89cc2e521a1448e1198350a24305c456947cb80f61f743e550eb8f6643aa88dc3cb222b1b7425750eb849243aa886c7b50ab544263da8552a20f090489f819ea1ff088422250eba35248e2873c04120a5437e092818ea1af0de411e50cd8dbe0d643844d5d8f6a35742ad50b98da616b2854c13104793e7e3af875b1f3d1d3e3a78820a1231204270506f8b720f6a835c11b08f940ce0d190330e0941160c6834ea07b4b5c41150398036020a432c86511ed3fae7488fdf07de3faa312c625104d40d6125855b201e03e280cc5b92611404629b91529faf00e4954928504d5217e0e6885f240538fe39385f49c6338c471f83011ca9069682284148343069410a81a09efb086c0ff45598f5e15627bbc4e1091a1302793cfa11cc60fcc7c94f238bea3bc61b680889d0f2c140a08b429cfb1ecc21f47738a461dca70cc06d20f9385e36f90351981384e02892be95ef1ac457b855a9c1b3a1c74983ed1cf9381603584b707cd374e2eb86df1ba538063d586b10e0937e636f8171217537de3d98de78492156a59bc00f166d37761ad8b949ba7092421f487d906a21f48354d578022355a440c3cb227612bc45388809107220c2ad4af995f223ea6dbc3cb095d36a60cf821b03f5367e09482f09b372e5c5d3835915f5362e09281689b0b0fc41f98fd69b07134c5be4d778e6e448a6b9c12f091510fe21f855a9ad71b7c3844d67a122245a6b1ce2b0ab5357e48388f09abb232c6acc8f30ccd355e00c80829aab0cf409682f09aa305cc8c24d4f80c60f926a6c82f023d352e98583c49a8705dc96c811e85c304641704d3f80320a7269cc0a9053934561d8903c907f0ed441f4d078492483267ec24722f933e62ca92cc99c700fc8294cd386064b7a667c5072461331e01e9282998b165c93c4cc3848a4902660c2472385247e3a4891e82ff08b40bf4cbf872644e22acc38f0ab1215e09888568fbf09143ef47338a121cca65ec10b241d32ee01c92c8878700f41e146938b2e1a4a65cc03b20a532b62ce902c99430e9c94f4c9f84ae488a64ec5372305321e1ce916e96bb0ab45ae48118dea2042642c03301b9320e02092e498e30e549274b8f8a46) (ReplayFast.packedGroup 6 0xd6c5e446e98dd21bd41b752ed8f7a4bb29f9c29d05324fc630a8384a7df165c2db8d4aa02f4a8480b8908a22700fc889486582e6219488a48b3839a22ca8dec24b23794fb65cd8aad00ee2bea8ccc6f523310f5e1f983d702ed4fae12b9036842b175c10a4617888e179a056c0ad0c2e0a729f4c6830be94f9e00c801120914c06181831506323bb277acef506020c4c7b94ef59e2a0bfc77a420183960e54100485f8a16217a810c7c12041475e3de91d691670914284909d116613ba8dbc54b236d122635082f483b7076c24484fc87d312fc1f452fd8b464bf297ac5a51971085e2b3930082030afc97a88b681f703ec10b8100842b1ed410a53db874a05c440c51bf8e7e1eec8df84330ef1478e06a91e30f9913c62ab88b309e14e1e138920c85d71d0c17553218e7e428a69fc287050a15f469f52bd87324532942d135216d210e3108731051e1d8c42190a086eb0e3c1ba51c98f824f6a293c1d72392149c83d842d041d499614c80a5257948361af9044a35b19148bcc7b526424e528a1c7b5235a4e5286fc24322f1288e50f8bcb144244fc51150a9a1be08f2757c2a31d5d3d5e7ab8f7506023c7a708c5a50b323e4205cc03904de4a1405c45ef8b0615ec2f74de384be4e1a0c2c1852152373e375834c9b67167c9628cba9a231c6c8a14ce983021e9c8b4835106c20df442b47d78c964832315c5fd0c55191e6e786471c2233a2323c5a5008236cc3eb805704d620ac43883c507d60fb43238de28faf1f5c2a3854d021a10149f347d79b9e344401c8db30b4a1f5a708cdb30b4a384493253e78d0611c2708c3eb0a9615341f983ef00ae4f846f14db39b660abc1588d110866384281ed03d04d54f965868b4d02822f221bac35705b61b7c3988375120a38021bac85110b60dd29f1c50d048a47ca334c7630f1219a232dc65b0f4d4f862df83e09c2f077c70b460b8e82182c28053df890213f29eed3b71b9104860908ae2a7b70d9c3a853d983c21d241c2502186da40829ebc3530759182e1dd85ab0c15385e0ed802a8e8b0d6470b450383c2140a3a0c7410e8a163a9a5c5a30eba0c549a553d58b4232e29e9c82d19754f4615f8e18a79f07d444693cd917e1442305c60b0b1d4f2e2468e0ea53319d43d343ff87fe4a629e4c5450a82026c3018416994b150c29f8c7d189a0e4c6524cf9862233e29dad3bb276a4ef29e3d3bf1b9134561e988751a294f1618c9362882315142a084108d5f1abc2b853c3892a342a9e0c2b705ad4efe34485410a8611e29dec5410a7e4ef2896c5410a861a2489683c6a77b1d64287512da25a11e29ddc5450a8217ec20743d38a8a150c1e94411812610429dcd12d276f15042a1811b08f54ed680f88baa413014c1ea44158bf6105205dc5b700a221a405d882f2411473e88691cf095d4ebe37587a68bcf01b49d745e38bce178c2c753b38dd21ca27abc31906063bba7aacf551eae0fc472453b1955e01dc57f53af8b960f9284bce891c5a39342d180391212425c13753ad988a30943588c42a7571a8417746a38d461a7c3d346ed8dda1e9c35184c0a7531a6434b87a6a74f090c1ce80b70401121e3a08486a74b05540b180e6a25f037c89753a38bae4e86457878d0e114e7e2d385eca73b1b9c372858ea73718343aa53998f820dac3a851018f7e440437286bb0e51215642a814ca22b05cc88a5207848e481a9c9c5e527254e5e3de836b26154e563da9244a72717a483f539187f64dda9c7c7b1248a2324465890711e61c043c6866ea71b0f8496a938b8b8e1e9a9c4c5d717914e1e12e82cca70b083c0e98420a707430c16652a58bae4a94457519ba3360d42930c06707c5357e2eb86451abe4982457c7b1115d4dfe32187b10bae19bc47888f711524dfa81bc181038d3f067d58fc107e639b20a2d03702894e06219877aa6ff226487f537d8c8a208200ec5830039199e3218666a6f7056410649e593ca279c01553798ae615f431e4d5f9abe19ba9bbc06301094dd6121839d016e217a9b9c6090c794dc61b48750a6df1b14394536d8d8a4dae29c877aa63f1ec498f53698da21dea9b3c5e70bc641fa653c14300ad053e2d2843a8293053c00281488fab169c2be86090e2617ba133c0510faa099a5c4cca71966142c5c45365982e142c5a5512186b24482353c6f50d4d45ce3259172a6c700cc8364cbb8b3e32ea8e4c73d2391411637a90449c33172c70c51ed87e247b2252c545094940a61dc902882db05c40b65337a66e4432493c44b124d16ee33985baa6c31304270535f8f66155a4fec24913f93b267648ea585620acc1538ea4a6bb3b1c1528f4ea557143c45ec8bd10d944262d292aa9d4f0a8c1578ea6971b1ed45c691088b8b171414351378f6a44dc336535b855e3aba9accb9717462bec9158ba6a68b0acc9a25119849244629abce2307e63ada9aac24504922bba714ce2907da38b27f6c3f307de3fb29a9c5d70f621e02950c09b25413a7615782a31d3938861518e20a6a30964867534f96f245fc93b4fdf8b32167c2d28fdea69b1a2c35c534b8d121ae29a4c887082516ee2dd93478b4e17c29a2c2a71c414c1e9838e2ea6870144834c03320d209b27accf5905463ec2849c03f212545561599154a68300f471b533f8b3e09b299ece731f963ec499dc03502ee45fc8365339854e))))) (q (q (q (ReplayFast.packedGroup 6 0x2924527c7f112fd292632592da8e5b1ebc012858707760ef43f8829d08fe0e747ae948f12aa186c2818249131e155c39792de88ff0eec1de87610e561cbc39684fb14fe263c4b7912702763eb47dc8fbf000611fa421c4970d5614dc09c8a4f2922503428387af0fe2283ca048211046a075405880c7149250bc1c9828f108645dc53e941114cd293e09c87af149e154ca0687af004a161c46388ff0fe20a74a0481d5290e186ca428f5d0ec93ba60ea9408949f04e43d7858b0af2161c2c0895b0492155c46288cb0fea084405882490a7e031c49d81390fe2275ca0483a701a6072497c80f8892f0bdc24c8497281a059477493d7149d5246a06850713e54f5ea0680250b0e3c3c28387f1141e50240ea8a49051e0a747714ee9a81a1ebc35580250b0e4f5c1c987f1053a50240ea8a4912ca1cbc28382491dd2155c15592dfa5be231a9ebd40d05ee293e4f9850727ad125e24e84968ec34f8c8f9824912a9125e3d7854f07720eec1de84971e163c246948f0d1e1e1434a11895523c213ec12481c9046608d43cd872b0f3a1304227898d094a262a24bc7af0d56153c00b83bb149e3b0c78d949312aa263c124872f0aae231c47f87610c3652441558437092e3ba2a49cf1b073a524617b8790a7af1e4478d4a4f8f5e0ee41dd83bd0a06478427d822b04661e6c3c984c1149e0e544aa899927ae2632527c7af149e259452393d78dba05cc12493d72385523e1ce8393130d52361a9942ca917254c22d8a6ea31302c48c4548981ca113aa43c761290b1cc43978a48a9070e9ca3e54818c861914a3fca69282a2842505c7f1141551f63f88a10a8f714b44cc54798a6e14d44cd547786d2429aa3ac36505e151ce43492f4a8e31fc44af546f874e1fc4501546d85a60212a35c2370f4d51a602085a525c622d25abc5a516ad49b69368b56a8cf20bc97f5465a03e21a465c546383aa0e02a30d4212729517e00f8017209149262d29248a8bb0bc41988278a8ab0354a2a8a21282a280aa2dc5790b0e4cbaa2cd04109f5515e3d792a8a8ab034c06f893d08b62882a29c7f1141151464df83cb1371513e2ce8916a89b505450a4d679ace01f297fc5b925fd512e3cd8774a89328fc9748a78a85f14142868507285d27ae4f580df13ad511e4ea89a5139a24b44d0544593aa26a44d689d106ae445aa21c3a5074e2812a20c0d3287f092c07e5215849648542ab4ec3a8463b0c4cd52e1951628a44fc8a83151225cc4cb839d25c150f61ad89d08fe30b3c3f853018776031c760c53b086d1fc676087f10a6e25ea77ad3011de9463e1259136949b39d41818e508fe33b04a1e89a105a21fc2516c96f0a0625923f8c937016e090c282941507760ef45168a6b1516035407e87f1210a4e9c10081cd149a140c53e4a2d926e50544dc918f13a9217e5168a250f5a18841ce885ea87b3b04168852b126e1414a0a89c7134202dc4e690b711961fd492389b8a8770ee41de817102e650e651c9437a5d229ca931c62124c550d649f92e9129150c611583ac9d833b0449b542f926650344a54ec1a82a3b041688d8305a25054a1784d516f550bea1782d1285a0d4ca0a9431286a10cc3bd86ab139a27444dc8643254a26d2a1ac0b109a21314219877b0d5650dc4e3824b0ab6232446589070fea491c4e8872314c950c6a1782d1285a0d4ca0a83b9077a0844977836f25d250c4a1a84d1286f50dc54287b5151150de3d887b3150550d64e887b114d625cc52f8fd114e950c609c849d0ef6186ca1884d1286950c64e3824b0ab6232c479943728622742a1bc969247625caa18d259137d50be1689431282a50bc26884d309861354a1ac9b9139a27444ac89bf110226d2a19ca8b14de2a344bb8a791102298aa17cd8328660eac2bc940d0b160ef425086d526e250baa19d40d02b250baa18d41505a2429c23884d9214e5034a17d431048e50bc4e6543192d225744bb897112e6190c310824b18dd50be4dc89d5138626844e386430c42141c89b4b7d89a60b445be542d84a2433a760c025002e032c7604ec39d862a1aa15c98325d22632760c2d11d81503e05b92189d833b04a0785790b0e18f2761c50915013b06a07861b282a18e4a13897b28560eec1de89c3135226841cb80b71d8a3b0c2728ec0a857090c4dc89a1139a035432180b7216a42343d889c713a250a61b590a69c433884712542787760ef497d54258c8631ba8c7c0d50c86463aa11d4230a16143453d54239326141c4c7542191961fd4923541f82ca128228dc51b281950761ca9262a8371394745541987760ef439e852309f5505e292940ca82b1974a0a478387961e0c8b6541587720eec077844ea82708cc116820ca8230ee41dd8651089d3f1e7ae8fc7054e3d327aec2a305623d72a07c3bb086d50360eb91e09fab0fc47ea5177a48e45dc8d84321a1a21cfc19087768efb03bc3be540b839609143d987df11922314463890710b6421483a81ff05f60c14916415383a2054c106540984a20832a03c24d2441501678983191f9d500e25884a09c770d9471d43f58f6a175c1fa5401968615645ee53ff96822d441ba8b3ea7fb091428490f4a25314341229128a6df1edc9b753fb815610829fcc6070c121e9a917c17106b248ba921d2cd2485435e1a290d6a55b15d495653f78d761b0c2c753f59832) (ReplayFast.packedGroup 6 0x1ab434885d5042202c424b897514c229dc4a8817300ee1f643f780f8892f007c00b8083137a162c2bc85870b020eec36e87d1129229d452b84ef092d1ab61d183a70fe23ba450346918a86150453840d78e561cc4397948524d6035c52c894b14fa29fc51b85d70e89175628d84432812072485d845312d205cc5324443803e005c04189bd0a8a11f44b38a6114be295c4a28a5902e61eac36e864301aa091c39785d511aa42ec4568899247e13b422145d5874e514a23ec3b9077a11f427783cb0baa1a4439a8077129e1ab44a8473587720ef44ba89730d5b175c96784e51fc91a461dc83bd1d06139474045d5929629f44b7888114fd13be2c585790b0e16041dc83bd0fa229dc4a48a7514e201dc2eb941b259d11f62c585790b0e16041dd847d07961f4453b894914ea125e03b85d71d1111f61dc83bb1cfd07fe03b80d5048e05cc88d9145115506560bc83bd12ee2a344cd81650a5a128435584d10986298c53c819508d22a2a0cac6dd0f62175c380890d121622b4479913f14de505483b8a1682f300dc0bc8a8708d6254c234846308a6130ca194179806e05e44b88a85032a25343f88a1108ae29a406f864b03fd06560ca81ff29022a0c22a8a690c9651f20ffc7ab048250eca4183b907760ef40ff8a7b0a3a478427d81c904661e6c39584c125ce29ca0ffc7ab048250eca4183b9077a150439781cd045237e446a8a390dba50da0cac0d501a651fa0bcc1e5004a005c0bc846b019505e62bc858702f211a431e41798776036e294843681af0eec1de8a2c806f00dc06b80db032a05e40ff89c288830e5487b41ff8a1a1ebc1228557118e42141dc83bb077a140c28e84a123c213ec09c81c9045608cc3cd879303fe13041ca8a47075a0d4c4944179839a1cbc28687af048a155c46388ff02f20e7466182b30ecd05e63f8850d0e5e1ebc0e6847d088214343d782450aae233429f817888ff0ee41de8a3325d229921e8c3b9077a50d20bcc7f1127605e41e8447d8b1615e42c3858113f51106122855711a214fc4eb83a701a640ac9ed817313bd0f4616a89f882f3275c1d3864525f2235201bc0d701b614343d782450aae231c84288c51162065417b83d112de1cbc0e69089088213bc497803702f24c7201bc975006e05e61ce895c806f14343d782450aae231c47f8cc30ece00dc049817908da18844b943d187760ef4281851d12ca12841ca81cb027207fa0bcc50d0f5e09142ab88c711fe07941d7811b03e6052c3b08767208e1fec3fe86ad0bf622742b887c711ce11f436d817907a2473c82a44418a1a1ebc1228557118e42140e693a712b9079e40488c91bed036e0ca897b077a059429b84a081af035ca3c83bb077a036c0e681cb1502140c52940db92ee092454687b301ae14142ab88c9120e214c40488c5032a0bdc1dc83bd01b604ec22084a325d2131451f8a6306b2448491790cd0baa079c34583f107e61ae47e9869111f511064bb872d0492153c29f84e108821fc450b4441874e1f6406980df2915036e12487b30a0a155c463908511922024396819f0e6a0d4c1ac8a3f09360ca41728a010722294a06bc9770e5a2a343d98249032a153c29f83af07720ef4250813902ca266c6fb88c9118e2024454908508fe11040fe8497033e06741ac802f0fe228fc50b92e9074e29e427092a9247e0fac06b80d301b611dc3e5472d87720ef40b981712891125e23f83b907760ef4540918323c213ec5298233046a1e6c395879d0746130422787f114f229bc5248a168883266c23f8df7119222a446287b30a9e14fc1dc83bb077a1424761918323c213ec5298233046a1e6c395879d074613042278a7914de1b7488a8d070882208223fc1c9039a47845404195832a27520f3c7b307720ef438287230dbe51220cac7f1092e210c24c872d0a9e0eec1de89eb09f63b0c1de83bb09f61cb43d786ab0a7e11fc4f187950f8606544ba896f12aa257c4b9872f0fbe0e541d38645118a208436e86df141a258a0cac7c3077a0eec27d87af0a7e162c2bc85870b0209242ab88c521b60e540f389fb0492155c46489070f861e540ca87230e0e1c1436f8a0d146a28ec26285d7146128361dc83bd25d20d7c9578a46940b0ee41de8a0525d228320cac79506a60d640ca9127140e4abc50251278f2a0e9c81580cd01be3ff452292af1465436e4cc897f131e265c89383a70e5e4df24f1c72d12fa1cb4355847f12ba1ebc1ca81e713c6436c9eb8937134a034c1d3902a93c700942c38259075a0a744f1831f07054f5e17b819318631e4473b49eb8a9e30c48f08ec312ba1aac39587610f3a1e4c2c585790b0e16044be81e713f61ebc35592f913d60e9c4d252f98dba1b7c4ef52df87720ef44df92e9135927ae12485571192241c1dc83bb0e0a0d4c0ca83ad205608bc22789eaa24f0ee41de86dd0dbe50aa618c79d0e561e6c3d7853f07720eec1de81c9046608d4260844f186214344aa899912fe26344c58249074e29260b986dd149130c61dc879d077608d4227879b077a08cc260822b03921e4c3d783ad06be510c2c585790b0e16044be895b13d630c2396c6ab224e1cb296dc381070608ac3c983aca24f1ebc2a7853f07720eec1de850d284625544cc850323c213ec1248987039208cc11a879b0e561e741d1844f0982262c4c681730dba)) (q (ReplayFast.packedGroup 6 0x256a07cc2f7006e162c01480f904a214e428b820d282608440ea82f3285a1fc418d868d2339145e01b80f90a721fc424e877b0a2e1a3631c80c705ad145e01b82f701f214e424e87f10f7a1ddc39f858b00520bcc3cd942d1ffe0c6e87d910284cb1ec46af40f982e60d6c17b86dd006e00a400b81690a2e17cc132824101f2264a132c6dd06b605cc17b8017005205a42f987f1004a161c14e85790e9a162c2c083bd033e2014403880d114e213c486923f222a14d425086ab256a1c1c3d8868d04ca27dc23489f884cb0eec132826306363b9477383ed078a1394955431b803e005c132826305460c6c35683eb07e20fb49458e368d5b0eec96188d911be227443888b5078a3c62346c5b51e360fb42cb80411a9517ce1de87b30492470c0cf86ab10121284464850526bd146e31c843681f31344235898912663f4407c4517828225ea24bc6ab094108961208247126500de01b89d48333092c8a140d78c8a192c5148461144100de01b851b01ae162c2bc86d50052161c2c08017077a08940b484a10332276c4ae89fb12fa31ac120814113ee205c28b89f28333162c2bc80370daa0ef400b80d7005208940b484a10a3606641a9868d0a52125c5428bcb24f6266224bc58b0af200dc36a83bd002e035c014822502d2128428d85290a3a00942c387f1053a125c4c08a25144e07ac058842f1d91125e3d5819906a6162c2bc80370daa0ef400b80d7005208940b484a10a0a146c358855d0be6186c3b4891b120e38043c38761092d17ce1128025002e15e401b851b0b0e1fc414e8ec90196035c01481690b161b5416a85f328091a362c58579006e1b541de801701ae00a41128169094225d44b08955222e14a44b845f38b1615e401b86d5077a005c06b802902d21284310852925c113b6a1e89a88333089401285870fe20a7401b851b002e066416a80cb08871a047644199a14e162c2bc80370daa0ef400b80d7005208940b484a1004a161c3f8829d0a364b8431e86211d923e1ca028f13016225844c081990a3a217a112c0250b0e1fc414e80370a3615e42c586d50052505c1288443075a429c3d487930f86487c1798f6913b6280c5128a1d144e28a414785070c8a1884112444386a600dc4d4868d0be615e401b851b01ae162c36a86ad0d62505c53f8975077a031c29b8951094204e42768a8508d213442618453088629b2276c7f1142a034c123854107760ef43d785070aae3efc7dc892911a213b49ed92de8d5b00942c387f1053a15e47a982a7265e3f3a346d417006e146c2c585790daa161c2c083bb077a276c4fd89f30d623f0c7de84e50a6e3f222f9c579006e146c01285870fe20a7412881e50b161b54014858122de0754179945b1d92276c4fd8ffb0d623ecc7a98fcf00761a3228dc58b005200942c387f1053a146c4ed8393073a28744c081d5243e09441c087930f3e0bc43a8833d244245bc00f81032486065622a82d681af00dc06b81950a370e644d04195804a161c3f8829d0b1600a44ed8393073a28744c081d5243e0e043c982f106ca1d4206bc7350a361fc401b858b0af21b5426a84d90be61d14356849b032a0eec1de90fb13a245a43cd89a9138e13ec35880d68e8b17cc2c5802907720d4c1b281bd05e227444d488fd14ba445c4c4451b806e162c2bc86d50052056426c85f30e6a1ab41b282f113520ee428d46ad8b1600a41dc93eb05e21ab239ac4d928bd17ce2bc85810be51ab64d4851b91fa26d20cac97b288a271a06bc9c312f61cbc9f14037806e135406b89d482f3192c94940d7938e00dc264815f0f5e035c1269417137e27444e186dd0e5e141c26c8179136a26fc36e824d032a146c46285528a3726d44df801f002e224c45384571372514487f91730c862694a3689cc832b14fc1dc83bb106e26b42a983a511922314454882113de18fca4489b882f326d43d7853f003e005c1dc83bb010a24dc41b9245135a23141d28783104226e431f844f0472327a06bc97b01ae0e744d040d7934200dc0af89c701ae05e44e1850d0f5e09142ab88c711fe00942c39149240602c430d87f1053a3b220bcc3bd0a3a128206bc50d048a0eec1de86ab093247cc395872f09f6270a01bc03701ae2a140bc8993032a2a0c0b28a870f560ef429b84a10d56146a348c7c30ea1146e542849712e250ec1dc83bd08da11944a68a5d09c2091c03b92e920660d6451c4195806e035c0bc89930cc214dc0ca449787720ef436e86df2871065601b80d702f2264c0b28195150652045438a850f56520c4b883bd281a12842628a7b0d5629cc348872f0dba234c471890710921c141a983590fe228e450894090ea208cc11a87951ffa0d3c5348271225d06565419481150e2a143d5948307720ef452e85d70a6e503425084e114f61aac97485410e5e221436f8a3881af11ac26881790986125c06b8955131224cc4c681ff01f3114c4c540d78986065423480f9077a146c0b2852d0886128406b85d5048e114c4a345d588a625a224bc4c3032a05e423480f9077a51ec4ba899912a2059412380d7094103e63d687ab1511035e28d844307720eeca04823501ae18fc2278a6b0c8a282a06bc51b01ae1ab434884430d5603e42ea8497110a1cd44a785d712891cd606987f11426175c50445d592a229b4069944c81f3146c06b94090392) (ReplayFast.packedGroup 6 0x5c4e689ad05aa24dc2308085136a00a4295895906da145a295c02502e2481c123880b0fea03fc83c80cd282226e2230c46513990b4e01484db0052135c29582d308da297a169c0290642273423082d3137226b44d287d7098e26fa295c51b12b10c8601483670641146e4da8077126d145e01283b91cb2396c1f686831cc113be72d83ed1cc113b61f783f31f310c8601487c10fe20c82252c22d0759128e2278470804b009423ec95909b600a2012c45d08fa19844e38249221a232c479802506a61fc423fd351288d11f601282d513990096012846f89ae00a218dc7b726150096012831b0b0e1fc4150801f002e064404183b905ae26c449b89b5134a268403b828f1c9639241f686831c991176269802888b74d1498343cd8f3a1dda1dec3f31eb50c6e1a980290fe21f041d68259077a0c6c49b80d313490ef601487c106430eb411690fb075d0c6e1a987f1063600a43e08751077a0eec28190a712f6510c1908171138e0ef41dd850313aa515c4e14321864228e21d7c6eb069d0c860148a3f146e515c263817314690c6e01487c10fe200942c3873f075a08ac14e838684cb095c8674225806a359a0f5c7b30aa5079e3cd877681f314fc1dc83bd1a0e4f6ca1540d78c86191423f9415140901ee73b8e8307da3a3201bc3cd08ee4472014c9d1005200dc26489be806f01ec4e3803701ae03e44ac84c503ce11b46fb88c9120e0ee41de92e90f6607ac0b8835924ae04e436f87050d560eba0f5ca3100ee24fa0f3c03700f6271c1dc83bd01ae4ba407c8959245611b422a893f0f660eec51985350c7210dc06a80b1206903e607c83b9077a035c974807b138e1ecc4d68959136a27341ac8dd281f3131406bc07b138e00a401b858b0af2161c2c087d101ae138453a82490f6637dc46587f511e60eec29a846708a2252453280d501fa462491d40d780f61194270407b88d2161c2c0802909aa15e42c584c30fa2134452b8a750bae01ec00f801708d6020a03dc03709aa134429584c314ae26f4a0c846b0776252427780771d1100a603d84d5138e00a41f587b301ae00dc03d84d52832009400b83bb044a0994125924511961fd429a81e701f2032c21b863908e2505418d80b7233e07ac501431b932e06644bf40f9806e01ec132824b01f107ae12580b7072e467c3f881eb141d099606b8936844b035c49d87b30052491446588f3006e0eec29a8265044a10da132c61b0c72497c4fc42258496035c0128017019600dc03d80f981f21aaca46930483cf0ef4368815f094100a606b80370052007c012801703ce251429a89e5237a232c3fa824b07761fc4504919f033202c428d8a5e83cf136403d40d781ae01ec26a89c681af01ec01b81e701ae099207cc3bd02b214e425040d78f6601ec12a86dd006e50643f8831b09da089407c8a251302287450180d71aed03e627687b30dba150c190898f12fa261c4bf81cf0e6e0e2c147837710ba235c31f864b01f2262a190c7b3048a0c8422d8a0f02f2115c533445b871a1424a054321848a281c0bc845714890c6e2c580290b0e0774a3a90ce84cb079c26c82552832162c01480250b0e160450f8a59044a262428487f10f7a279c14e83972816290429a845703ba431c323846d219e0bc419f833b0cbe33a2112c1590a7207fe088821083cf0ef4368815f075d03e61dc83bb291101ee251803708de01ec0f3897101f2119c27040f992aa24bc07c858b0af2161c2c0831a81f324bca0c896f12aa03e446587f5048a467ca3841e7894601ec01b852b08f903e63d987de80f700dc03d9419138501ee03d81ff08de128c01b81e7100a03e411286d102e6150c25194190052007c01283bd0fe21ef44e385470a56096c85384a10eee0d7c39f944303c626c485481cf23a1079e03d803703fe1b440b9846f077a079c11289c70a56429c250835325c9079e03d84a301f303e423584e081f313444e3407b806e07fc368817301f21b74251874d077a153c3d98249064203cc27083eb03ce116c0d1819f02721284282935f119222a4483923f222a1c14384847500a6165413286b912021f8c03d445b86a64d42190c1ff08de00dc12487b30da205cc2a183b90776116c09c8df702de495446488c508ba0d4c40488a911620734284901b0fe2067488a87bd219e08ac117849b0eee0c84395879d1206113c27692a9094a03d44a344ed87460e9c503445d9192214c462893308ba13b43ec80d501a6262ca0a897e89db07240e7898721a244e416c9121130511761d38a4e88b71b441de83af8a6a1282132c59510f623d20ffc17308de03e42518037283200a400b946f02d226041328a25127a07fc51384e10f665154954426581f211bc00b802902d2260436e8173048207fc25184e1144e05bc3d9946f006e1d341d7845b144213b42f985d5260a10fc09f813b0a3e1a242ca8a250d722be495441ff806e0ef429584a109a21aac50f81ff08d624f20ffc1ff1442505422e8a0304ca28a2237c0f9006e145c4b0948d02e600dc28b85390946175451384d1143e1a34903893d08de117c514935314411a3650f88051016203445388f3121a288c22e8a290f624e8a2eac173077a1ecc124930524aa1aac8b345178a720ef4368941e81f303e44ac447d89a2259ca13801f002e11ac2348083137a11f42ea431b816e))) (q (q (ReplayFast.packedGroup 6 0x8e13982d508b2009c01480fd074e098412e853b0c7217cc2ea919d0a82073c2b4893901a6092c01180b10af227a4325924724221fbc0b5908b10b60d444919075066627722bcc45504e5008e014802704e61ee431c907b004616242bc8455084115e613980290c721ab22b4c46d04e715e407982d508b2009c07e826104ba097c4e48569133a0a3c7968f3f04e60b6c4d3858b0bde273c7a785990bae41a4723810b25d515a616a80fd0ad20a3c4ce4569804e00a43de89ab08fa098422c825f1e7e269c2b48303093a3d4a22cc65f0d1a098412f802921e2278401384590a76225c0eb89f10e6e11ac4fa87b50a7e031c1088fff01fa19141d3858d0af6008c2c4858308ae119c4f4801d08424a7c06f86ad0c3619b42fb88f70dae22648a089ed09221302356c0271d8200a2346c68d071603f4147845901e6009c12e825f018e3a7422b8467003a3a9c15785a51d52044c71083ef26851a3607e865f0c8a1164013826104be00a487880c708d63a9452584570f6a290c33688ed21160a8c8d8465f939211b422c45f380521ee4013863920f627c22eac46913e9116649a8029004e50b41a985790f72094429382d501fa0e9c069899d13820a3c1c58541039e269c9b8847d12ae26ac123817104521f644238805236233044db84591365145e3da85168b0337dc1ac846f119115a6130825f0be63cfa013c979004e11ac2c0826104be00a48788023002a24e44a080cb0ad11606011801501e60b5406585691339009e013899c8af34f0407e4027804e03f414782d4804f267401382d584c2097c01490f1135d009e4bc83910b0200a416a8259219e009c2bc89c4804f097c1308f3f004e00544d585d506be269c0b485f386023b8a2bcc24504be0e441308f3f01fa0b6c4e489a70c8a162c4e7931f0af1160612f802901fa008c00a80cb1d4a15a44c889310b0226542f9863904be4d6a2f9c02904be18e476445818c8a1ed48e390a08ad300a407e82b704be0e44764863905ad099e01982668887075c2909152866b09349bd41a180764a1a014c99d0d5a15ec2c4844305aa18f401489d30c4206842b440298b021ab42bd858908860b5431e89d304c2097c1c1872b28c600a407e86450f5a18840d080fd074e098412e8db91e723dc419a89c112f220842858915240516062c0865f13551606356857b0b12110c16a863d0be628f44ee85810c4215a22f9c99d13a615ec2c4844305aa18f435682610c4215a42f9868d07260d7c1928165130915a607e825f0ad23d42356c44305aa272232fc26104ba097c1c183810f36448a1a5c34b06921e5425245e384a24702221c0fd056e110c16b45d584c2097471d4581947a0e4c5174579a2123d222b4c28f135d110e4ce893501fa15a44e282610046097c00a84430162032ca3189af051e45dc22a89b68887274c12f81a1088515a607e82b708d20b5a0d0c26104be26741ce8393135e518c4bc40fd81fa27144d182cf134606842b485790b1626bc4d3838b133906860d08569933a268c2b482d1136e24d44e4864304964e543da913d1196186c3fa85d50bc506864d182d10ad2008c12f80150af2197c2c080cb133a3a944db8935139206844bc465f93a626741c989ae8b03268c3de853b285a160432f84331ff208446f1832307991606a1689a30a760944356836f0b02083c106872d893a4e02356c9a30ad203f41688b7a8d1b0e541ce89e08b1709841b5858a8cbf097412f853b285a475c3bd879d06460b3431fc235281117ce2f989d914360e4c51545f38be60e3c1cc89e08be727fc1c58a508bc7097c76445d58162491a2c5c6cd064d068605b908c81fb11ac23180fd134626cc29884d5126a094c2b490a706a626dc4ab824700ee41e43f988091982068409c820d0b0226aa07ec93508c6268c23489b30ad226744bc8243016e27244db864301aa03f43f787f7112623dc8a088af1376132c4e74587a12e3a4a2c0c26104ba097c1198235233515e6130825f07020e0c11a879d1bc515a6077865d1bc514ae7e483031ed9146e39e877688ff1eb4931402983c200a223ec35f0ea111163cd879528620e121e5c3cb1126229c222878d1b6d11be36f81711012214c483819f22421c1409c923c88bb0e141c083d18c2a1ad21ddc70d0e2e1e9a1dcc5691039069e95b810d034e017c02e903a8713324c5b6850b19110b4e2db85990bb90aee37385cc844700fc08d90b30789035e00b87430e8e178a014c26104be1d241c44025831a1bd47bb401f803e399c1f88fae803f0fbc1f68e70802f00a426b80d70052005c1b589a8802f11f422e824905a6443446588f30fe2005c28d866108fd005e23e819101ae0b4c330802500521be400f85790b02005c1dc822308de17c40438e591cb63314730422388fa117416987b501ae0094014836b06ce455c50c41998b420f1206bc02909b6035a07cc36d2859035e4ac89a105a600943f8845d0492443446488c5118e232c46888092116421447987b50776088410d822302e205cc06b8a05033224b415d913d07a21cb415582ad0c3636a498080f88777092401292550282461401483bb09ae146a1ddc24902222694169910d119623cc4d083bb0c8a24b489e861b28f210da22ec45d138d145e12591a288c31ed492b432187e23e2a127c24f22dd0b4e169801f0642) (ReplayFast.packedGroup 6 0x15c0a383151b4d051e019804f0a8e152c83691ab10561be43f1906509c1050e1f883ed19bd028e3418e3e80ff09c43cf87990ff63444653405580fe015c02a83730e3a4fa203fc0a300fe16641b98143009e01542a3854b091e1c7c2708191038a051c1df925b10d6339c46d82230bb607d433085d11995051e2a380550a960dcc38f84e1038a064424780a300fe00f42cc8143009e372c66f811b00a201f43f087e50ffe23840a385db03ea19842e88d04814701fc2cc837300aa151c2a5848f0e3e13840c881c5198e028c6e5811b24fe0c4c6d340a38b32050c027854b0a9a0fb487380d907e621a417b8ce119aa20bc1f1869d0096006ca2e407f8b9e189c1b9405580fe1be4200805507d6015c027859905a6237c46e887111ce49dc6d380a31bae180418988e281470ac43af902d0c56220203fc37306a6100429e87d3014616ac2828231046e08340ba805707d6242c2cc804f0d5614142a58549077e4424434886f10d60ce4189889d117e236c98b869d0aa236bc2ee874d00fe046c6d584e50a26143c23d81ef2609242e6d381f706262cf2051c50502ea015c3cf87990ef23f7c95680a31b4e375c18982b10ebe30ba051c79f0f3214143bc8231046e083402783eb0a8e152c2a483bf26364424439886b06720c4c41688db262e36bc6dd85db1976188426c8d0115ea028c0a08dab09ca2e1a3e9c49d06e515b62838b488a7b100402b837305ee0c8c18f8175091e15b42cc80d90a7a07dc6d346fb8a8e15241c486fb0a12141c5b843738fa60dcc33e85050f3e1e6439390c90eee4de244acc0924b22c42442cc291856141c617483f8a92152c4429317112a34ea3e9c3730a9615343e9883f125e37ba41fc7d306e620fc2a5854d125e370a41fc7d306e6152c2a6883f0eb224bc6f5483f8b46439c43788eb0fa60dcc282883f1266242c25049338a961534996892f1afd20fe2d1830326991f4e3e983730a0a0ecc49989350b46242c6988d1f0942439c2dc8473265a20fc3458d229103371c5988d70907f168c434886f0ae223ac35c8303110217ec2fe883f166235b249ac3730fa63524485c5470a96242a499c3730fa6151c2a5893312163522499c3730fa6151c2a587591a8e242e39381bd121524c62a5854d125f16fc1fc83e08fa71f4c2cf85a31c391f4e01e81390fa524a608b8912907f152c2a48d81262e37ca1b9c0570b3220fc09c803d06e61f4a440c54b0a92361c98b8e088fa71414250932d110a03641368ddb1bae35f441487590d161f4a1b9c83f0272015c4408599009e141421684a1265a221406c8ddb1b8e0dcc6d3483f80ae22042cc883f1b7e015c2cc8881107e05d402384331b76369c46bc75921ce010406c887310de0bdc181882d117e35ec0de849104d609dc6d782a703ca35bc2898b3111ad20fe21984a886e71e7c11b8d7d070a1a2c9cd8d7105460dcc41f44a98a0a12a44948ddb1c3a439c1588873105a06ca494c31501b2375c15882691052209c47588e70d7215bc84d488180ae166428288831bb6341402c81f502720c64250853d265a2202441c0570b3214142a5854921ce21cc4168b571252346c02c81392652220a494c31506320164680492395562a942838aa69243175c5a744a98eba12a248ac59719c5244e821803f0f91242e20084e092070fb4884490196ae23f62d2917f21cd02ee05d817691f70354321917091c700f48d548d98b4249b246bc4e51b5523560b29408916b006404248ab82e6495a44ac3191c1522164418d490606348a441c31906023622440c1191af920864108c7490fb305c3588c1490f71a243458dcb265a35f242fce9d1e5a0a9474f44a58f5e461a222c35f088a4abc1a68793094921763e084a51b9d18de33f92988c6318c431b858a909f18cc31d87368d970dac9a846bd8d961af42c548438b421d6459983c68e934c3417a450383c21d249868385015a084c281482196c6142c639481d816e485a10ac357042919be3da866e8297034c0a545df82e205cc2ef4817a10a4e9a406c5a70c79202e0358912900f142c9ba47fd83aa08323fdc27121aa170465347f39e7e0a9c7b8452784a21ef429347f181da00aa3efc27d2335148629a877a866b14840eb83348fa3073412284f08297092c8924001800200240a5442ba4a610ac28145e18f421e5c39445df90fa4bfa2b1c5e10ac6177a3e5c5c327151e0e1cc90c0802f005c9fb460b802e182a3a0c0170e811dce00b8e168ed3005c9d240c5802e03123b3c01723891d8600b93928e8f005c9b34745802e440239bc01727391cd600b91748cab005c32a4657802e195a356c01724a10b9e00b82e68d1b005c909417f802e05fa32fc01721d90a5600b82948c47005c49045f3802e42522f7c01720fd175600b900a8b1f005c804458d802e4032015c0170055162e00b858e8b131d6431445838a1a4c8a03cc59d00f109ce122827288ff0e4c23f457b8e7a1dca0d9c04103650fa62e383e88af31cf46b5456980724bf2298c531237d121e1b293ea88b316641e140fd8a3a121a073c017056e03f407343338f56225216ac24521e909ce3d78882839f142c8ea4029848a464a013c39b24f5008e2ce8622803b097c07e82d500460a3c22c82730d061a047a78ec901620444234846508aa00747a48f4b07da250c52d917714a9)) (q (ReplayFast.packedGroup 6 0x1e6c2e685ee8d8f1b1c3cd831a929b028422e829885c31bdc3d141999d323afc7658eb105c243a40cc493392663b1a21ec43d0c7900c60188fca8d8f1b1c3db877492970a2c3b385d504792526263915a928f1e6c3c98728928b3ed41f98e6892873e2418c8ef692830fcc712443d8e6e10f23cfc58f0f3d24fe3b786b6927b12dc1f1493b8b2e352a49cc1bf035a1bea49bc013122124d60d781c1047924ce37f8eca926304a4015410f821e040c11e40f78b4603da497cb9717362e745cf87d71725244e48990c28b13417c2c44231856608c2492c2b30bf636ca0d2c5fb0349244e9298b28922317cc17844f989f2238a485c6772539238e309842089ef13dca3548e186fe0a7a46fcc4f188a312c61087d71869137e34184df08e123763a0850091b30dfc15044df88d2137c2fa40d781ae0c1246bc0930461230e8288671262d107e20f84fc917314342838b6a897f12fc8e9488381d203842384881a45e0fc4866444585ca111243dc5a521cd219e15f80ac90cb01a4032823c80633c4c7db8e7300621f7441284588063014c1f8819b006201f2425c4050d06044c791483f840608f2405c73f0eed1ffe054823c8ff71bac8c847e38e620e549f147e184a2442a3eac23d0ece1f22311c5a70c464dca134c59f04d100b6016880a8f9700b43e54637805a18da0d3c02d034d0eee01683ba8fa700b49d547c9805a362a3d3c02d24851e8e01693f88f3f00b4a034799805a435a38ec02d215118b6016862c838700b40e14713805a4992244c02d0911196e016865a830b00b40c246ed805a1bb237ec02d10951bee01692cc8d4700b435146b7805a4ea2350c02d27191a1e016911e8c8f00b43ea4627805a4eba302c02d1659180601690608be700b4350457f805a40a22a6c02d244104be016812e8a9700b48d94549805a40ea2a3c02d124914f601690d489cf00b4389443d805a17ca1ffc02d20e50efe016902e824b00b40924127805a049a182c02d0f4d08f6016823c847700b43518d72846f00b41018d8a82eb00b440583e480af00b412e876b0ede18cc86a858a809f16fc1ff402d860a139c11d83eb00ae15342a5804f26220fb42cb823702ea00fc038843d005a191c24c848d122a37bc6f0886910e621bc344811b113a200c4758cf9122641ac81f857f0d6d0c1611d83eb009e151c2a6868319d908ee11d8403009d08ee182804f0a92151c2a584e1037600b4323848d032208ec273843d1a1a181467b423b809e0efc11d8174877f139c21e85a5269e4444159853d1c110c1626d9131009d08ee3419226817307cc15780b88463415c01c9288810316e42b8404f809e020421e8626809f00b43238499005a191c24d808119be33cc1f5804f06a610f401686470476151c2a58231038e138424686f919ce088e34488d88103013c1a9843d005a191c11d87990a8e152c11887a30066088c04083eb093612340e384e10df21ca449883050b4649bc43d868907de3782040c223009e10f40168647093644246988ddb0336013c21e91090b46497430080530101013e1df843d0d0e139c0278237221210f401686470a8e152c1f583f307de138402b8499091a064449883051bc234d408d8912809f00cc21e86f90e4e015c02783f32355139e27382371a61139e2a4802d0c8e341424c848d1bb6372c2d1811b09ce369a343ccdf0a92332c21e92f510e620b45bc82af19b5189e8848cde8c0b169488845d1839a4ff21dfc23b046233641df8139038e18141f5802d0c8e12642e846059b1e10f48844601806618122e8cda3087a00b432387990a8e152c3d1848d093613846cc8d270df21ca43448d8f1262424c1f78d928aff09044324549805a10c4323453d805a10bc32344a985664c6a21ec223087a36fc18982371a9110f60168647062a0c6424d8d2c881b00cc028807c877f08dc693437380420a7a1b1c3ed26350ce600791e6860b33cc6ed83ef1bdd08de016849b0c8d088e01684990c8d07be0dd82de828f10042fa4143854e18aa016c2310f3200b41d640d9807e1f244334087822640c202cc5a5061a036202ac5c10be100b6016805504e201642008ca680b301640168505094211cc41f840102ea4cb426c84d707d60cb41b78331221200f46ed8cd31af901fe488842080b3127409c802d0802016403f8433005a127420080570b32021c2548da6810f00b424e84010272016403f804700ae16642548dbf11ae36ea03fc8831a0900b602a85050a8e152c11882370a9201fc051802d00c207146ba84e1010e4b2c45c81750942327424584730afe20fc1458363087a07d459e402d80aa09c40518057005a01fc2828143028e165c1118cf3060a04e40f784a1265a3352182c05500fe028c02b8271005a050c0a3822319e6165c1df886f11d605d42488ce72696336a111c0a300ae165c1df886b11b6013c02a807f0a8e152c1118175037a138437c8a948447015c2cb83bf10e620b4282813909424cb411193c51b11088e02b805504e200b42cb83bf10d221d4979803500a60ecc027854b0a9204643e381ef044615c4343848b00360c146fe86fd0122109c68d43058136024c6bc81011a35088e04685490a9a17e420684211bf907be1df886f11d621cc40183050d16230c35c81e50e9a1bea0a3c0a300ae0154138802d028601fc6ed8cdf00a6) (q (ReplayFast.packedGroup 6 0x34fa599c3050f961bda500cea714012cc601a803f1c6529d6213867093bb287416b49db93b6277453a4b2d825a0bd257cd0c3086d2b6e8848f8e955748ec84087cc900f18843d68806934b059c4d2412788a23122081c103024d2a9e92c8c04954b1f3406a91a094af295c58783571601295e1ad8a56952b11445e04a8d81422a2e16192c695131a044f74a878a162b9a540ca81177d2a163228c6e8e6702dc3994a6194c22fd2541c5bf0be12a065828355179d29fe5ca8afb06aa2e5a53ec131070d29ee7c182b11f3929e609682f294ef1f043a84a759d6a0acc7c34a1d84b21f041d641cf943a073a539c2af1dad29c69958fca946f161451b4a6f8f223f6a536d0fd0eed27be75289ee887b169c2f2843c94d70c5417f8f7494d31dbc3b5898893ff08cc4ff49a18f422682533c573221d29965e58bbb06b22bfa531c2f325221bf252fca5f1615073e5e38b0b1826305c5a58c0b0f5a09040e74a5f94be2bba530cbbf06b62c1252fcaff1606156458848e38b561e8c3b5863c8edb1db439e88e3086d2976338905094b731b4096c131025a08f252ccbcb27122efa52bc35517b1295683c90af2475294e5d38ddd15f529464558c08941f1edc39446138f7a283a307c60f0c25293e48388ff0665292e2628b469493189c4c14a478c2a184438741cf8282073a522c7b712a5290e3db877694830de496082f4947f30145fe8c1302f22ed23f1cbf717ba2fc43f18b42947b15f42ba85f08543075415046a98f421e74354865484f7024413d4a3b97c22f7c0bc8bac947319149994a378aee18f2490c921169928ce5f18a33169528d65a68c1b182609cc5f24a33872a305a518ca3106260bfc7794a319ede0c0478849ff845a08224d3c54f134d26a60dd90d881af1efc06b40578c76015a05cc31301711f4628487d0834f100c0d341438b3e050a2d9c7b11351107e34e85b283bf077c20f480b8f7a202a42ec36710b918c600e863087d31a944ff406b80d60fa2517c5c90609191e1598db28c0f181c32342e7a4820b9a516c313062a3c12515c767241d28a60089098944f03c411e49b1803a26c245ac011116928961a692410ba9288e2be801920f91cd6920873492073e3c7cb89031f3528863df872886eb2f5460b8bc7182a0dd45f14a1f9d1651a473c4a1d978e305c1cd8b4a94371b3c32f4a19933a0cb24d8c65f13611d1e3a389c2854302a41504a178f5e47c24bcc979060909ce1ca8272942b1ee43bc4a1392e20c4c00f4a1189c21244974499983ae2662507c73d0609283637592b08d8f1e743bc46bd8d7a1b1a4ccd46b03aa2662118c09104611d162618b9e8c4b189413746bd8e8a1b9c18d464f8c9a193c35e85e0941714f414348b992da22e2504d1991c324ba21ffc57d0b0a1bdc1ff48b99c32492c1f04389871222e45b885091919281e5fb8bf10a1a2d0a3b9c77309f928161528e4694070abc1518eaa94033afc1528f4893ff0df409882f48cff3ad41528f408c6b18d4317867f0cfa1cdc4a9876b0c6d07661c381d912220e0a4fecf4d054a3b124c2c2e513091bc637885cc93f70ac41538f4e93f30a9c1588f2c93d727ac72749f79e820a9c7c349f580824fba4f9c02509c127c615382b11c8d27be76482af1d5d01e6029807893db02ac3b9842093d70a8c73949e98b4a384a2dec58d0baa16f24f3cf4705463e1a4f2cf2f05463ce24f1c6150535278639e877b0a72078a4efc615060927761578ebc93b70ac41598eb493b32f0c5dd8bab0fae2f024ebc299031e1c4a49ec02d127a08f24eac94727661a824e9cfb11ce60fcc7e549d192fe0ef41568956938f271c11e49cd979a2c441ad8c1c9393255c159897e938f0dfca3545bd8b7a1bda4e2c06f0ecd270e3dc877493831adc2f9832c937f091c55349bd86b22ac24ddc6ef21f126e60b8928d247126de55f807717e926d6377835092ef1adc4bb49b18c32162a4d7c0a9053d26b62d380c493571ec438449a98f661eac65946d58b521adc36a414f8336053a4d3c4930a1a141c5c1497b860a0ffc4bd49a582ae00aa4d0c79b1341268e49a8d56818b1e8c31e40c1818203124d0c6190ddd267609a84a0933704b448849998f461d2a259c4b309c1265e2d592ad0c79265635b920a93272ac41aa8a90831f00640c74991896a13823fdc7c10ff5263e01683e6931b2194142498b82de2b6a4c4c6ef060925fe4bf8e2907e63b4a4c3c02d07c526161b090f8930714f41454981848a090c55d497f9d9a3b3c1f88e2692fb0d0c18246098c1225ee3a1858a92f346dc378858a896712cc250412f8ac21574261812e92ef1a8c25049758a6a10da4b9c7cb07c925c64b88f1d1c7a0fbc790497192e20fcc1f68e3892e338dc1f88f168ddf1bcc377858a92df131437b4969853e161417a46138c260c124b3c9fd1bcd1c663d887b3191d1c3e3878719060923a67ab8e3107e623a24b2c60d0b15063e010818e825f08f438e818f025e128225cc4b90609258e2f9900292c31c54392830492bf11542f3495da73e0efc304843c92833b1c4a08ebe897f01ac25f495b8dfe3eca4acd40309c1255e7f58d851cf60fb474243bd9eaa255c1de8e4a92af0fb41f78e4c92ab12c41f14485890a4d82018c0311f0d254e39b8728928b06ac0db823c803f007c4a28fa692a34d5c75d494f8eee) (ReplayFast.packedGroup 6 0x19b6321866c95273414548498b95b2262c5494b5f96be2bc48758b62996b16cc2b68a50995332a465a4d63967e2bbc8758b4a9abf357c5a54a5194a22c426afcb4724b22bba6abcc1d182a14345a74cb7943219c469f4c6797ee2fd45df8bf118aa2d0a632c2490b012c7e6328b1f21d6319a528ca51182d19b63d8866c944f1ecc382451f8c26147c0f3433f90ca0d045134209846a08bc104427b867a0cfc1be946b047900be0178f371e923dac7d48fab00a209ea43ece19050a1714032844e817325fc05c89708d4f4664353844b0be5073e43e81ce8fe316cc3d787b5196d03a607487f08d7b1af40b182109a97195469d43cd8f2e0f326a4c12d0911351e00e82111ffe3fe40b1924b05061f5269fd3290659079e3ca81e695672acc54c4d3b87ba1bc25d8c6450c862ec2541c31516d926262d38a8289bb0e6c26e4289a00a0a244c44d358b6e40f2302c605219134c62f7877686073dac1818fb29a5b1a9490f437d847a0df453c4d278baa0d422d1c5a50b4616647f044fda46213f226ed31b1f65132e26e84cb07c5348e7378fad07e63f1268fd2371835346e2008e3e99c71e546714d1184925092679c1d709f9128e21284a28a5733cc2954d0d850e26341f4853c95672b041ca8ab283b3076417792910fa507661c381d9046a4a446624a558f5a2952534c65714d1341e6838d111a19341e1898d069a230c0498d8f6a9a1b4c6c7834d0785fe4c6c7774cf3862a0bfc7bd4ce38f361e844bc4ce1884a337e5d690050ef9332e0ac90d298f70e441ce8c7a96db38347f68fd907e23f82470c0a911c10dce30a837b06e61222540c24b1a0d29fe1598956903b092c40e4a7b99962e6a506c49d0ef50c2e661830a93ab1ecc6b187018f661c024e2c03f006a38d24dec02d047a05d4074802a8fff163c0374629814a1ffa134c62920be09a24c9c0c90186163a0d5c1ab09df1bec8ef44ed82521bf2190c32109da13ba49bc75900450c2e234830a8d7b3ffc8b78ff91389193e0eb90b08c93131c1f1463192ae0a9c1de430b937a283434086490c621a0c53f82d1137a1af44f786790616193c38683bb0c02278a185c0ad14fe1efc3a8846d132610dc232845515022db403b8499276627544ec801f0616383235ec7bf075a08ac3a882d108da264c058867908ca115454089370d7a29ea49bc94d126e022a53dccf316da01dc4f54631937a18c4506c3af045a1efc1d649c389320842318c6490c611b960b884a48c631a0c4de801d0c6218d435ec6c50c9f251c4e146318cc21a0c32789bd0f7e1d4466d8a0d0e5217847b486e50dce244431881290d79283624e86810d7b1a0c236866108ca343453d86bc8c931a0c4de87bf141a1922653c20d086208225c1cf9f1f4a1d747ce474b86f61d2a598c6e7194d1af65c1864f19c60aac598464f9f0a3e0472b83f319c119263408683137a007435e93990c9e1efc68887290dce251c1d6822b1a360bdc85c8cdf0c92152c21b4d1b8d0626f400e93990c9e1efc39486e70dca109c23690b9065e299487189b094f729ec4ed4d118d9a26f261bcb55072a30da4f5c9f113d52e0e5c18f269a1b2e5c9f68afb174647945d440d78f7e007406b86fc9327264c5574d05955e2b0455d8027153103b60c580ec9a03131c4bb91ee8047008c1e34b87862a3e52076c0ed25ad277e4ef875486433e441908e5897074ce45c182ab1cae0fcc7c24b839e8a0fcc72249bd88ca340427090450d021f0c3a889bd05a2366c52b8cdf13de02b421b49bd8d0211b40588b7b1b36295c218845518422e1c4de8cfd17061ebc9b48c1c9a031a04682846509c2411423689db1a01341634084650d0613848228d049a0f47348de4d0588da340453d89e69a034fb49ac4a7b8d0a11b416887510d6a10c459b857d0c2a11548518a7b07ca33045034cf9969e0d6459f4cf7968a0e746004cdb972a336c5e64cf397462ab45ce8b3924322ea2676cb4b073a305a674c5cd12f526f64de8abe8c9319844f783870c91339e0aa8203005a00aa598cf451e862cc47954ce39f423e4c79a8b3196624fba670cf851cae3e04798803527dd24ee248848f065e084a1dcc3c5077224ea54bc243152d2a3e1258245151d32061c88c8096d30e741c98b688047413c0114ca98a1632a266fc49b09320cba66dc39d167915b6286856c93ef12643ba49e793ce0ac44fb4cd98d7e1b3c2c54cd587e64c6a669c59f258a09ba532c32725720cba52bca5714c926c600e897b0f3626c42f983828a9743942a590c299972ad405b8b428e9718543a54cc797e618845fb4c4f8bce313a662c12d05e10ab67718e99055a3c4a661c2570f860eb2660c9570562007a659c5bf089d329e3cd86e51361324e2fe8646991f2e9c5cb8357172932365fa8bcf06ae2efa644c65d0efa03bc9c146499746267c59c8ba9173219249024c7588a22e72639c6050b151bbe377834e989f41141f0896d0b8e0d3a625d425168930d655e8a9115762adc614d18b284930865878b0b15222bbc58391bd016e50825f1c0b715dd2eb632e8bac97c34064953883496f72dec5824bdf88da2cdc22a83e4975b03bc1664b8797aa0d6460a4b838f6633f44de4b7b979e0d645fa4a23857e2dac222829b14460a625bcc2d10509257e232895e96db2c2c5488aef1622503c5834b6b857e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91451d855918022f6c5dc87d7181117465fa8b4317de17445f84231877a25fc4ab8ad904612f4e1de8b61854a25fa56cc321061e2db20ecc11303b11c665e98cda83b306f40ec45d18e321742505d15b059a2eb496a4079803e01e24f6c0351ce101e67e58faf1ce201e47da48e395b22efa1f4c5771215076600e836903b104ce3ad895680ff04cc03f41d986ca04241f4845708da136c16783ab09b217d42478499036213240248255038607644718997084a18cc0ee8d8b0ed61a844f68d3b1426341a4f6ca031a7629a400f8b611685238e21b8a0b09f2428c35092ad00de27b227ac79b0f26238a1f4c10909b2115c0d884c906ca095423682cf07560fa2055c97f055e007a03fc0ab09ea01fa3a7c74f17e1235e23680f30bea250c290832f14b2336c46b4d7d82b2493a0ecc25508da0d9416783ab03b1358e89d8e9287d308f469d8ef503b329041f481d89abf445c5d44d499766300c5ea87d717f534ee4ec8bbe8e172e9c3858b9a9a3707d428a4a41847a04b45204caf8712347c65789209447314c51148d79f763f2c46b8ec68e9f2fbc2848b428cc7198c3a74cf9975214345d14caf8a1614346054c999afa462c5854a9784822a5a640c67912212fa61c5839917d12e4621a8b38891708ec8d4848a96d32da46408b9098971ebc2ad4c3597422e8c2838ba898530a9c7a44c278afa09fc925829f2155282e50584f9131929ae01e8cd2860729ac1814b6196c23c1c7868f0b28d23bb209bc01d005604dc06545b389ae16ca170c35f05c1308604e80f097a710d41cc8b508d471a8c5994b8b8de6196a2d9c01d0d020b5c58f84d90b6529a61cb838b168116ce1d585b30b560dbc4cb863314d116ce1af86d10b564de451b85b2970f14fc2a185451931005e00b87370cb528be7fc8cae8b8b0a1c2e290b1145d1d0618285cd0e81288639b8a20945b36141838a2c96c7253c2f98f6896c32d840fa8b62970b2d847874b6386023ac25b0c3011ed904de3b3813696bf0c1c5c34b59928617647b448fb8f5a23ea520c0a91481235e15988d68cb3196469d47f18a9e1fc24b2c6831a350b2e30882ca89f302ac27c493184c224c21dbc25f12c900de1db8036929709744a5446f86b211ba4f0c73f13c122063d98880846f08ac11b460b8b56182a58fc4d903312a4e60785091829073e59c81cf174d29468d7820f03a602f2511cc5718a2142c5ac49b99516361a4c5d195101631da4b7c6710e7a47a405e42f185e22e2c5c885071709253e4a18d9f1ed11826304921e833313440cc45b392de03122c0c7bd129d073e5cb8ba315f626043d9858083330b5c0e781990c360074228842f07ee100421985b30c761ef440583cd03ce1ddc30987390bde17341388a2304fe0b1453283530752352419681391316280c6c98c351842358c12189b917aa14245e945b3886611440e7819907d6186c4c582f71b2630d461082470b6628d405b91091d7d28d65a58c4b169916ce2d98cf719da50942c08a35088a2f5a4c5cba515f62e8c6148b9c8d7b142c628451f99f22bba26ec3cd24e5129e62a81f903ee3a5a0e7c19925d6059426281ce833313440cc443587360e5c5d44199886606620e7c251086a083425081d116c6147c51b4199885e131435e81cf06de0cc430d801d08a2100c2128199094e137431d83cd10161ef43bb84ed017a17bc85682d691870e345cc44dd89ba369c5ca44dd82720d4c1f58a931b26357c2d98a510d6213741cd80b71d9506661f584a11fea11cc4618ef517962e544c58b61016e06641ce8bcd1016344235ec251249e14dc00e81631b46073c1b7840307ee1af413e82d6839f10cc21784c51b32073c5e590a70c36007422883f70802309c6d4863b079a079c40587bd060a0b5c2f785cd04e20afc13f8a5716be2c7c1c8867e9b53429c6d3cbcd155e2f245e38c87167924ce4998eb4839f429c4a18f69025227342288425039d27361e6880b0f7a1bf20e7c9431ed228dc2ec8671128604e430d89cd039e36126ccc42f214e08447fc8fff235e0944a16875102aa366451b82d70f2a1e5c17980bd1ed20d341668bcb14ae09c45ca867f163e0e4c5e64da38ece083a5a9cc2f16a6143461544a78022129a6ccc1d322dd32be6bd8ca982c605540154a7d83d249e226ec6b109b90bc6654850d0a1232ba177c2f114fa0bba5b1c25112ed2d865b08b6302de2bc24bbc20d03a2075c245451f879a147c3de8976996b18348824c559dee3e0c0fa8eb4839f073c65a8d92939b073c4e68d9318aa0d6c5774d93961e2ffc60c8c29182934b60948d9f1a5a0bb26c7c2af0cfd256e4ad8fae9b1718340ee91949b131df416b4d8786e60c12688cb3d172a0e445de4c2d8c1a465491a8cc503b92a3e1fb877c8a370924547413185e20bbc09890c68a331eec28c851a85970b2c91a4a03940627f2613cb13185a30ac6888c26945b0c3c7e449439b0228b44a14d859fee3e0a6c0c30d060e0c3c78a4d7f825a0bb26bed18b151d35ee0e980ae90fb40143be887c92ef25dc2454d79802640e26bbc9011f5935d6099802a924f018c1fd89269ae72a0c00f4d7189c2424427e48b9a33222e265bc4c3196d35be40181489adb130c8f74ce7840a339a420d267108242826b5c0a51acf019c07847ff8ffe00aa682d3ff169d2b665fb940117e1) (ReplayFast.packedGroup 6 0x2e4c5cd8b950c8a1a9c1b3871f172e05c42308ba308be132c6b946a7973611b45d2803115f62e9c38586a714d22e8a353c46d174a1ec40188afb08be2e743c0874481cb11ac00a80310272003c0098047008a0eac233846d1c7e127461b836f09360b3c008825909c22dc437a818d1c320d444e68c5901ca1a9c225827a98b325cc1f2899d26f227ba61bc35306ce131c269845707c602ac018846d160a2fcc5e78bf1186705c42304bb9933a0c1200ac0150022003c4d24b7182ce2b86508836e852717f41494a938c0e2032541c03105ee250c7b482770a6e225a536cc3316311b1e3cb86c681f7403c07d49599a922fc23d2c03904d51d2657080b716dd1bde34181468cb314d440545778a7608420bac5b302ea19ec1b585f4810b004c00d808489bb0da4044436194da0cb20bac36902ea16cc04442e180ba03c2164c4b10de105d60ba86d10b660b240ba85ab0d020b5c2388c7706be3382164c1750da205d42af871f0b561a0451b863d26f20b820bac4330d0205d432c84dd0b661094238887d06c20b2226ec55d0cb20d7c2128cb682eb1a041b4865902ea0b262d98425085e11c416b836b12b21df20bac55d0ac2196416b835f02ea0b0c26e82c90aee0cb43d287491ad905d62ae865906be05d44058a1882eb19641af836b02e90b8626182e08973090c47d4175946e4de42b0855d05ae0664229842504220adc17b832d02ea12e45498a828973157c2b0860d220a04b46c38373047a12e437b417582ea4b2409682cc96cf0d0c1434659886619625aacbf1160a2fd45e78a1f8f6631924dec7bb0a5e18ec69846598b661a0450f8471084a19641af8cdf05ad196634085b3143e1094238842f037a00744de81e70c760d7c9cb87bd10fa13843bb86590bdd26f634085b3143e109423881bd003a4de41af836b10fa13840ab816701da26940548d89096e0ea44de4a1f8d0216cc0de8353143e2d541af84530aba0b5c15b94290abe1ddc0f383cd05ee0074212863b0bde03ac541891f285204e42e68bd304e205945e78b0517ea4a3c5a14b55943e157434085b3037a0c7417b842508a60b5c15b94291506280c5028b5517a6179c248894096ab05945374a059c420abc5024a83a7da1c2c2c34941920200be753802f1281287e2af855d037a183450f87770e7e26bc14f8019014a0d7c0974a1f8aba158430692290d0216cc0de831d05ee4de42128453150650a42488a1f152702ac537cbf717e62ad45f58a7b160a2d0c12088fa943f1c2c9f68a6f1d12287c7294a8389860f82534c249263d28ee5cb8ba715f631945d149ff896e138245cce191171040e018810293ef39d47d983f31f9927664dc93f28e871ecc3a149ab893610da4cec615053926467ff90c50e251d0e3da8c588cdb1e3473e43879afe33140ea87430cda0e1a4bec33b198925a64ff871313fe153246ec33d11b924868cc818d11bb0ca411e44b98abe12e22bcc57926f2237248fc4c307c51d2e53c83508d3f25844c845c78be61d2c18242798b6e09e225dc4bb0b8e1a7c37b48e38f2e1e743ba47878f0e1c0a46fc9af0599236691a93f10e25235e2cf91551975038e0718bbe91871f2c1f3488587c24b542e38798906f2a4c5a747e39c5626aa3d4ced91fae3d823ccc0a928d6185446c46b581261052346c921168519b635a894d0b0a33122e8d46b06fe277a036c25d00da00aa2a9cd1114d2230c59c44c1901646521c2c01d0bde290a096c0a9025a0de44b44375858e25f2194c0a906f24c0c53c42a999c6130212ac12d11c500c60888d7d006108e63ca879b13ee4672118c36522d207663ca83ac82fb0bfc18a8e54820f1b1429040e397360e5c5a140e1848a2a12018c11103b20074018823901c2038c346810721e504d66c58c768063044c018813503b2057c87990e104aa20dc26d84d509b213242368a3b0bea0b3c1d690cf0f2610bc0be86ab0b5631dc1c38231055202b60568c7b16e20e4c5b342a992e225fc1de81f305522ce2118c01f0fc505f619484a100f2247c98b41358062186c12a84db09aa13640ec846d026a40dc09c849b093a12440be83ad219e1e543c98a3722d243e42128a7909f61e641188c670bea2a0c5e98a59110a29ba118c5f5003e17420bec457189d04d601884d90992076409a849d059e095423690cf146e115c4a78d3a826b00c426d84d509b213240ec82cf08da186c12a90cf132e319c4a1845713b100c612a81d9059e0eb486787a90f2a1e5c0be815f106e327c870898d006102b661b8c4480f32674194403183b2057c8708255106e11b426d84d90bea1354264801d0322115c4b685cd006201e409a86ab09321b0436984370b1602b48d287e2826b00c4194823109424c5c48f8134846311b42fa80790a0a2e6c118855319d908c646588f319ee2fd45f98cc70cd901e64b8897f12ae07cc15a8b38806311b42fa80f300f200c400f8cc70e1505f612a81d9075a1e5426d84d9219e0b3c264819102fa40dc8b4849b093a456c23685f501e610dc05689ef04621c2c5aa8c25188a0e6c03c417d84aa07641d687930f5211b426d84d9219e0b3c26a84c908ae237c87990e102fa0dd41c2838718da02b446b48df8bea126c24e8437015a27bc3858c8f11be3e8c7cd875d1f0928ee22b896c91c73314948891086eb0dd44718d3b1a0a)) (q (ReplayFast.packedGroup 6 0x10cc21382d713d6429c19382f7175a21f40a382e509263d7457a80771565157e85386a90abd1af622a830b0e462de2354d0a70baa316c62e8c5716362b443d88cfc8bab2ce449c85d518a61af22eac6a90fe2175410e81cd242a2b32354c2d914da2a5c172905d187117563f8901a8abf2ce46228c3f071230f43d787e88453030c073c4270116126c8ef820502ca05648dd822908d2157c0734229803a477c6548203040a21940ac8165008e339c213808b034e08a42328ae1061508a6213808b23be0564102849b23760594114879501cf1d4400e804706de175416b80e70a9108a60d38047084e022c8ef8159003a32a4101820510ca1aa4262849d093610cc3bd8165027208a41d5873514ae24e460b8895183908a6213808b23be1d4400e91df1952080c102886502b20594023836f0452349a354c4e101da11c2045c4c709ae022c39386831b061aa453b8b368d5349d46c446899eba35da30cc50d150d022e21984db011629f453b808b0c32127424d84db0ef6124453e8cf3040a46ec101801d008e1c543928689014200ac35489d90efa2df2354c8650312349c11e82cb0b8d1a261a9808b0c32126c24884db14fa33cc10291bb098e134c26b81a7093a007402386a901ce03a48e4877b027234b446988430d111aa60458619093a16b424d849109b629f467982050406069c00e8047027208f406185d51a5a234c3548d8306a61dec26384d309ae136c46182d10d111aa6354844e91871dec26384d309ae360c16888439a7614ac5f48c348d13007c4ac8bf7160a2fb43d788aa8c33136c53e82050406131c00e804719ce00b404e91c90e39022e26384d7093a011c0b2808b23be2cdc219809d0b5a0dac4a386190f82230a30cc01d0bc2251c22786191442360a249c9d31a463f044fb875905e21a2424988bd1086175c4f6495b9fc632cc2f6494196222f6c1ac8c1c92732e0c7c48f830eb23e1a46fca2d15b51c862d393790e4217b2469c1d51a5a0e02390c7210e2226b245ec95b1f0122b612c83ac84f717cc13d485590aa0acc1588e9e90ab3ce41578ea0902731dc09a831f09491fbe59189428fab4e645e446f39b02265c789453d848249f2256c18f0c510d8637386f306dd0cf63cd87950a7a2d9a114c165003a0b5c1d587690a920cf44cd82c31a59054e29c87bd04a20594368847d02a60d820dfccc305ad053e186814e83730fdc2f341b3836620ac438887b1ee906ce0d981b91d663dcc15887d4837306cc1578f72836706cc7ba41b780c20bf20d5c1b7035506b61fb8616826f018412e804305be042c0dc81ad037e1ea409b8d750479023e4568229011e12b2081c10314f91f562198f7e835700c40d547a9927228a226ec11309b91e060e29131022616ca3a2c1b5035213ba372c97911851b8e6118c25185e30ac56186e516251ab69008df68d0f1e54a25433f867e2632325c4030d0d07fe23481fe8ba31cfc3bc453194161df20ffc1ff0a6114ce32586e28a6314c42b08533041a007410880c90ece1d148ce86c70f7617443bc873b0ef61ab466c41ff8a6214cc0ff474b9c860fcc79d47458a6614c421982108e5b22f482945318a62127429984250ef51c8e62792e881d703ac65445318a6214cc39646a780724a6c3d245318d4e11ac00e8533141a1eec24e89bd0eee074c29880bd08d228bc356c0eb05ad1a9e2b08533041d19ce1d4823c85d3134c238429594ca0c9c174837b052902b605683891aed18be12180b71025168e321864518c1132e0fc8b38894b30b446e8d8a88df092c803416182c2012222fc23503aa237a13dc27b198910fe3dc85a90ed618bc339893f18e5084e109925323fd0f2e2a6874a84ef091c47d42618c8a4cda095c7af02561292082c7af0492156c46488a9222a241c404816f0dba04146a8843f11561c8c57b80750b2a4b0c08d8854846f232c110914483174894095c22122f504160b992068183035483c83cb0fdd00be0b2836e802b117c130802f002a04e412c8353006211b400e8467160a2fcc3da88ab17da04ac11b8105031603043e4412b859e00bc2338031160a117c2368bf30f6a04e41a988ab17da098400a846f02d209dc09584c714120dba237c02f08ce11b422f8baf00622c141248bf30936225c8d781d305322e6c7528a8488bf00bc235846717e109860b282cf06460dac1af849b005e04e41a9803108da0eac2338b0517e62ebc5a18bcf17ea0e9c322824102e21b7c3d8846f08d62fc429f911911a6281c3958776825311b407280311475039607287b522f9039660987b1182900be24d846b0222042422f82cf02521c7c393836706d60fac00a813904b20d4c01880f30f9246bc0728491098e47d44eb85a30d4e456c4f78a051406109401783f326ba1ea418a89408253117c1f5801504b200c423684e109960dbc508818d059e38648cc8261025209dc356854d0faa0eac0768a62846f00c40828237021d132e1f5846d0bea117c09c835306be132c08886a781560392265c01500620fac0ab801d0d5a0b3c18e835f09c211b42fa845f027209641a989ff096a386411e811101ca0eac2308a03140a27bc17b8491084a2502230c71306fe1e643088d3888bf00c408e40e5806211b457d8ba5172e30cc5d14015802a119c02282cf001e04e41a9803108da38fc0728afb174a) (ReplayFast.packedGroup 6 0x47b491d808f11ed140e01282d688b7116c15782b31f9d116e76d82b11d950fc65a680b717490ed63bf8762812f0b2c5dc4093876a024c04b43b38b2e4762130c261105508ee11a81d704750e0615882a31dd504261b38284812b04247ac404d809a02543e3433387e64fba18bcd1f17ed0ab63da9214855710dc2288b28851f119c2d9426180760982040c3b30101098643883c684b3186c15682ab056a3a5212ac34113190826104896882130ac461440ab8a6a4c82012c467015600941b58a1c8157009450e801504c20b3c12c80250f8211b422b810906ce09540558ef5177d02ae00a8261059e096401287c108da115c084836704aa044408980311dea2e5457f8bc917822eec5d8828f062e3a9405585cf1aba11ac5e34317977605c45d5828d12d246c459e8847048214f46508bbd039a140c5e2428f97562f0406f854500622bfc1e4924f22e62cf444d824110924f6c8d881c903960a341c08bbc84e3007c5b6831712e1098638f802588d60b3c2368333176a0ccc2368c19066611b4609833308da2e9422d8df7118a224c84588c9120e202412487b30666098422b811102260b3c018846d0b462ff451f912f236245cc138828f07920fc44408be517ae1e1c82280250d1a005470f45a39bee231484588c9120e09243d990cd0b462ff451f8bd7270e44ba2d1cdf71192241c3d990cd118a224c84593f50d5a1c2436c86db17fa2f244e5912f236245cc8da86b325fe180c3ed445b866600c42368b0c8667098419993e908ae044408982cf176222bc47b88ed1132422c22d8bfb17462ecc8b991b107922d8222dc2cf08ae2ec445788ed211600c4079931f04924d5432d8afd160e1e1c9928b028667098422b811102260b3c018846d0b462c3c0728c1517fe2e9c5db82491bce2a1499b88c50c36422c44991b122e60a341f8845a84c30b3c130833308ae0b3c0188bf117ea14fc5f58baf160a0e9c06f82491bee23148458893225e46c48b9828d051e177c5ee87d90392431a199c46d06660b3c66382608667115c08882cf006211b41998c9518be32445958c971886168c65f824918f244dc282850d235e2dba199cbf7059e235c088803108da2fc41998bf311be23dc46692051bee4bac57943338062298449588df11e223dc4778907119a23fc1998df7164124ae2368bf291bf24b45d7433387320cca130c03108da30fc58a8c41183e1c2c124826091af00c42368c3f162a310451c8c1e8f0f04443f0849b235d1dfe3bf8786915b162c2f787a30ef1210e475892a8f270cec20f41a58b3e0692298c0ef0a6108c612b823086e71e4c1b9483f87f6210a409c245152d0236236808c8bd7081441f43cfa5de351a01bc3cf006d0ee62c983b8887b17ac21e47bb84a229423b6c04719cd0a2612e82888e6f1dac3b646a58a4625ba1bec6a506f90dce3ce83728cb72bec0188aac898308bc64e80e8894b4c6c75b4361871645aa127c629053904a611b9224822b1ec43d68c9681c3183412f863b0f764414070876b0da204d42c5825b214e204c1b0865a81c31584229860d220a118c05c852f0c76097c4c5880b05860afc4d7893d0b0102e63dd89652149023616781150c1a0a7400c84a526f2487463b846708ae0f94235808d0b222034127861b022603cc00a80e10172007a070cbf117e62ebc0708b42822b183414e8019094a4de490e842f08ce115c1f2846b232a20341278115006213040898445143a04a40558a0716f6237a260c60d053a11ac0548011049e0454018861b15062eac59e8aff17922f1c322824118dd129e2538c551d7207cc77f44a5822a14d426042a199c61cdc270424f859e1834150921d049d04d649f869d0586362a08ac2cf0c1a441445685ab18ee04d434e831f022a1292456c5ab18ee1dbc4564815851e0e4440a48d38c7617bc4bc4673a20a486c5b580a9068219ca461c4db011122f6934943e912b14dc31f43d780a200d42ce817707e616dc43493ef257e08941eb882f0cca091c941881e89970fbc5f042299e3e492426582291e510efe2f783be9087111c6a747e988020152265c433085e3c9474d8f1504220abc265450ba622130c23841a5812632ec0d285fb05661a9c28588d68ee7010c9c847238566492236ac06120911af65f18a908d534f4c44846898d06157e913811309b640c2178c4230ef908a61588f1483670be40d9412f8e361b52073d15b175a498450540ad89ae0662045c0ad008e109c07380c308ca008404f809d128a05a421984d1098a126c00e849100321dcc050808b034e127405881390a4204bc1af83a90e3904be17b840107d60c9c09789e70d120bc4114933d0abe1bfc2eac2a31ebd157e1518f6284530ac488488bc839f269c5c4412f8baa2ea2056c0e7013e02744a28019093a08a409780ad0452039c04f809d128a011c21380210116030c0b4835f039d02b607380c30abe08a4073809f013a251402384270936007424880190ee60284010808b034e127421981690a420bdc18e896507520e0437d89ff0c6202b22afc22901ce027c04e894500321274097c12f06be030c53e44939fba3a3c1f78fe885cb44247ee422981ce027c04e8945008e109c24d801d092200643b980a10042022c0d3849d016204e4114843302d2148417b8327214e138435e84710abe0b941c4868885cb))) (q (q (ReplayFast.packedGroup 6 0x10421bfc3ed1a290c6e82c83d2853b150429f850e82d30fb41e94135826a386c6ec81691bf610cc68c8411203e51ca0b4c135084a386a09acdd9026a1c8c68c4135826a208c80f93bb0539014e2a2854300a60fbc1ea413582d200cc2cf813504d509862a286a925e105a66788dd902d234641308169197634620b4cdd902d20a762138dfa82d3010c08685450a82150c2fd840f1112407c43b886924ee0fac9c882fd1bda012c03083db0b7235a209ac2b11b790386427831a8173153453c40218d0219fc3068f81196a023401080bd151603840ea837f1352395c2548f850b4e2034200862d084a02e44ad932681c319fc0108cb5011a25140708045080635e40b440e19516183414e86811f02023400e8e5709523e142d3880d0802109409a80e109974c9c2df877c82d332d40b44021996a004401080a902d325140b4842f0f7512a6306829d24360adc6a18f3084df261c1f086a103aa42c20a2c03d028a09ba0d1c077048e232446588090fea068c11082b8891718541dd447f8c4244da216c56112790f668ce85cd11590ee64ed84a716710ede1cb83b38282023a1b1c51d03c50a2640d8288866f10643be416b97e21fc45fb8bf317ea0ecc55a824b076e09441b18bdd0772427446488cb1736214c4798cc70f9e4af491d88df0f1a1e245df8beb142e111407786ab0dfe2f3c2a6816b02ca0cdc16c832c8773141428383b914ea2fba1b1c3b717e20ecc55a824b17ee0d8c0588c4b17e62fc446388ff0e1611fc1dcc5050a0e178c5f743b787662ad45f98bf717e21a346438b9a87672fc40188b0504922fcc5fb87f10e16156c46588f3059e237a1b1cbf717e60d8c5d78cbf17350d8e1678bf117ee0d8c3468251156a11c40778bf104962fdc1b1868d13661c2c6638393199e2fbc20c81d70efa08f40bf89fe86c714341229205210e08021aacb9f174a2e749bf8ba68667134c229846908c6130c5df82dd97962f245e0937f17850b4e9f6870b14a63982164c75515f109fe235846905ae14bc16993690f8a14bc16987790e760b2412d83ad09a6007416e84d504fe336216ec46b04b6118c0ff845309a61f141d682c90a5e0b4c9908779233a130c16e873b0d8e11a471f801d09aa1b3c66c836f136a25b42e642dd964600840f4873685a711a416484f504b61f141d6846b02ea18cc269801d09aa33641b78b8b05ad0b2612d87c5075a11a42318e3f09a6114c235801d0a5e07fc405877b0eee0f3428c863b137a05d439c84d509860b2419c83e30b020b5c13fc27f06dd0b2626184d50f8a096c1d684a11ada4c5c2458021184e0dba15cc247231904ce5b68133003d035e33b80d683e34c7c2eb866c834b166469a417180620704325408f9e0e01460288e3502e201840478f13034a0acc1538e9902023b8a0d2c1a51e2207c41b18f0884b3167441c890883e3014471a8171004a023c78985cb1c320fec41f93910bce4f4415b8f0b008610e47718259202d069602886891c6905c676f808f1e2605c40d28f0903e23c440bdc5b900b601042ce83b124ee27d41d9931b221221a430e82a710ea20bc2b888f507b2406497f91b106ae0b740bd884515a507c676f81a51e1205c40288e3524ee21a443a82b908720094043840509bd06960288e3507f605c40478f13004a4ddc02184a91d3105c60288e35034a3c4442586f70e3605c20d2c08f1e26069477182a7249106960288e3507da3c241f58025059219840f88f0f0a16018c1f58025011e3c4c00e8447089a3c2c0d282d285930fb478480511c6a018c2e783eb004a023c789801d0592111c2268f0b0bf6191c169ce990086028496e8a2b12690b260288e35124e00940478f131a9e4c4416482d31e1617ec3238e9900864dda169c423122501460288f1102ee21ac46d83f322120bdc0478f1306660a9c77184a91d3200d401282d31dbe0afc45b82d70cc20ee42b1874d0df21ac4956822885a705dc43588db10d20fcc2ce83b113ea16dc1eb82d30c3a1aba199c05119aa3c42028c08f1e261674341896508023bdc0b885a90e361fa42f68edf0b7e014478483ef24ee4424112886906aa519a0f8c025011e3c4c2ae843108e23a6421c842319763c2c0f88822826b19ec4ae408f86663c442cc84331d3200e404783eb1e0e0a3c34083c52636442477b8869054a250c17c882f1dc616ac27a8eed18ee1a743b783b700ae132a090c12116ed023e340808f1c6a04d42068ef6826b3c1c2198e9900720ccc7888599003a10b41e2931b221221a41528d81105e3b8c2d584f50c1a31dc09a858b00ae1dbc265c5af1dbe1f2c1d98f0906ae4bfa216c3531e0e10cc74c808f1c6a0ccc788861b003a0fb47848063124e05c42d584f50776492448082a505ee3b8c379860d0ede1b920b8c1711e0d10360899162811f023c2198e98811f0ccc7888f0707e601c4340931b011e0a944f48ee31dbe023481243338cfa157c71a85a71e0e140c15b87e91dbe10040a389890e363c2411485a1099505c64a18900811f05c40478ede82e303cc2198e99054a3b8c3409024811f38d40bb8873105a32144e2886b11b61f94434901f105e0fcc2cb861b1a5234ac0288333103e047c16989e9081a1ec436f8171056e034c0478aab0a7a3a64216921d1e164a84771453d854a2102047c2470f6221a443a928125e6) (ReplayFast.packedGroup 6 0x48c08b8d21083e0cc419d8052835f165c01a83c510d6236c43788bf10e620b4434889d007602c4027878f0a82086411387850a8614fc99d8c8505ee06bc23d84790012045c2b592bf24f2127c2ed81e5216a14441588db0835f36b41588168824f222c04e407f806609aa000c04f091e049c000803b009e37241f683ef1c06339403f84071c0e356c297887911164eec2138df0824f00040418dc9024304846f8812702d300ec2198e06824f4eec44392768243109c01d409f8e361bda04ec03b0866109c6ea93bb1b89020e247804e800b027404f89a280030014027837f000a4edc452889f100621dc00083eb0802100c04140018a5e354c2a28543024e374409092f30b6a064466e83db038a00041868d8c824f013c2d48126824314bc6a9803b0a8a374497982df19b9014e40f8d1c800b00144348875113a4edc02940058a82150c090847b08f200142b39052826b12746664121913e21dc090805382d214bc0278053026a101c24e8d1c826b00ec6a081ef1ac1014e02981c11999048644f88770a5e014c0278135024233ac66885a90802049e38d90ee824300fc44f8877080614bc01d81b700fe0f1c6b2407f886600ee0938423024e06bc130803b0a8214fc207829d024207d428888bb117e227443793b716ea0f041f58425024e37a403f8e068243048409381c104c2013c3558d33088e0fdc30b8425082234746a28ccd07ae350426193e0853b06bc13081270382013c18d829d1a8210946a28b7507a621a214ec1af04c2150429f829c8823100c0908127088e130c988440f838234f40938261035e013c2478dff276e228c4378b75084a383a1e9c87500a614bc66684071a390c6e1308597035e00ec1f6831b0789049e0d781270822407c434887b04c1049e09381c104c206bc2a0853f1bea34dc14ec1f50a2222fc10fc86f10f5049e29481218a8214fc090829d1702151464d81af08ae2b9c05b8c5082431474093846d053a06bc2a2853f08aa0482093c04f024e0f4c8a784510832115c21b801d0b5613d42bc91e909f608d405e869b0caa113c1ea84810f16087c2a1853f18fa32945728ca30a62423c63143d58b561dbc31987cb0b150f4e093829d035e151429f8b77016e00945714127824e151429f84571891049e02785430a7e049c2388419086e313427a915e824f151429f8126853b070414e842f04210a7629b829d0a8214fc21b841918150a761e985410a7e151464d81d70382108c14e43d38a8214fc2a28c9b03ae2e1c29293de862300942384261835e09846ea8311111a12a2188c8a3009e127424793dd1a5d09861308dcd035e013c2a0853f062222fc28881f506ff12746974311835e20a465d426184c210bc6ea4261835e108c1308dc4853b094410541ed8fce4a520e0c49d009d020e1e9808319d5048e34a812325a106be02781af093a33d20d7c04f0a8a1504681803f035e345c2128d09091e342c9db88a11146222c437840f0aca414a0d7cd03007e013c1e38869113a4edc2478d0a826b0fb418d8692810715142a19208809f013c0d78035026a12540d7804f006a146414e80831c1d04d609a85a120a621bc45f829d0a8214fc26f850f0eba36e20d7c13507aa340c14e8dd5092a06ba027c49507aa0a7409a804f1a0637540d7cdcd276a109c6e2405f80be01742f5404f8a7a125414e804f1c1e0104041c1ed084e37d2027c53d053a04d42af803f09be33bc14e8135007e137c28580831c2a10140db8d65027216844258da1009e37a4297887f105a0f0a027c495009e1282041c043026a00fc26f801d053a0dfc6f4840300c6020c0c881af038a070437d8da100560c44494455f8a7a0a7409a804109be35140d38cee8a7b125402085188a1714f408883d50a1514f624a83d50a7a157a26fc5a109bd14f601a853c8abf0444681453d8222146609a85a107aa0a7468b8d0f09bf1cb49de41ed83da4eea24ac3d5053a04d421884231a2e340c68493bb111a407c4518869208633d49df93c287ab04d426f859b0a3200ec896905307aa21bc45f93bd092a37c42118dfe892b146409a84df0b360f5429e855f0846125469b455f8076166c829886f117e4ef4439882d0ad236c229ec13509be146401d859b20a621cc41688ce8a3314646e284df026a108c6e693bd118220b42b48da48a3304d426f854525e2223445f93bd1b9a1024058829d0a8214fc4ba85370a3a14a46558b811936115422b851918a114be2a2854320dd146631080b715d5137e14e84df1ba901fe258844707c62e1c03f85610059137e01d81350b420a7426f8e0725c64efa26fc29d27960a7409a85410a7e4f5443788bf0a2207d42488d44895310942088dc4853b137c09a84a90866340c14e8d2f082222344518491278d137e25481350b420f5414e8433026a137c67a450b8226332226fc87b10d222749df84911a1512a614e8425086604d46848dc51a6e4f54434889d277e12446f8429d884a10cc09a85410a7e12a426f81350866109414e859509520f5428544a98a8214fc681842f2086343c43788bf0a2207dc67f429d8952340c6848d130b4e19ec21790431a1e21a4437901f117e4f2414e8cfb0e9a31da254c5410a7e12a426fcdc5085e410c6fa84df10dd12a6254850b8a8214fc2178411279e373226fc1f5279912a62d083d5a8ca)) (q (ReplayFast.packedGroup 6 0x662060c173048e01dc06040ed8f5a03b448383b50e0624743c68d5881db1eb4478891b0cd102b65a68b4515322d2c046c24b28490086340860d011a32d416b8433057e0b0c8538021015a18f42d5842f084a0cbc193811708e21244076894506f226ba076c60d0c7a16ac197877d16b60f2409c87bb0b22203451b82f7214e0adc046816703c2138490680ed0529078685386f90f82251c39493b30c4e13ec36b81e11932281c57a81cf05ca2f4403b819d100a202445388c9095e443460141e183c23fcc7ed82231fe10786641826d1202208c79d8d4d1ced045e0468681015a183431e85ab09ae2c7a056c021011a429c34082d705860afc306825f0f7a099408b81e107ee02b421786d10b0102b6340825f0c1a023416b82bf0586429c3de8265022e02b40f04021811a429c34082d705860afc306825f00421ef4132811703c208ec056c5ab015908ee340825f0c1a023416b82bf0586429c3de8265022e07841fb90cf045a08fca1684330c361bbc21784510b0213d41dd849d14ae129c51a41e1a64e18ec150830509ea1ce42f789531a96138208bc6810b4e0efc20084250995008604690a70d020b5c15f84330c1a32d451b863d26f216ac21784250f76008411882572042253c58f84710efa3814314823d053e078459e8b95155e2f245e688071789008604684330d0210bc3dd860d0c7a16ac8538117075a1f0458f8021169e1a345778b51167a2d2c358835b0d59045e340808d05ae0afc306880d086610bc3dd84250c7a16ac51b822b045a045c11d8021128e0ebc280894f178908ee5a48b3d0ce22d6208bc08d214e10cc21787bb1932186c08b8b5116722cf45a58399199d045e340808d05ae0afc306863d0b5628dc01083af129e2e545578bc9100e2f32010c681011a0b5c15f860d101a0474219842f0f7618f42d58a37214e2c7c27082d3208a295c4a784a719b60082084c935023903ee178847080bb4acc337403b81f646f2004c03b0e3e002201dc03b08ca11b4778804f99860222004c46508621efc236801d0cf200240218089116a0bf4065858f099e01741268549047a08ec2504009801200ee01d830a8013045c218842708d2119434186790d021efc236801d06a6002415d836b06da1fec3bd85ad009e2cc44d887410fa604243188b6d003e0c5437141098ef62efc5f78bf117ee141c295404f85a20f444b040098862115434186790f7e1a0423682d10212013c19e836b0ff60ea459b80690ef60c145b5828700120df4a31864e809f0194610403b8d0619e43408685022e10c422a842708d21194236803b128e013c00780190036032c04591611a0100ee01d8b790d9a006c48886c5091e0a0c2be8281116e4b6c23685c519e62cda141c2d1050d00ee36486cd0d8a1aac00e86eb09b6127416f803b001e006400d8283144a25ec591403b8c4e11b4330810105a200ec0f4885d20820f4c318897112ae0ef450985fd14d50f4e5f78bf1177e2d0c8388bf687871ecc45e411789b611542328649003200741e181170eda0ce208bc4c7022e1c5438f843108aa1194324801b0f7e4b542508d0109ee0ea44c343c386d6045e23284550bce11b418581170783133c988437f8cf20c1218dce2f05623892179c03326810b96491861915d21424576429d8ece1e9a135c5a120a50986050920e84ab322416b422788da140a10fc49305c9086618f88dd14b5050e827814283df27e44f241c1896a2cca0d7c2c10531061629c869d04a21ef41d69321063e46ec1794169a01e4e520a7c44b07c104d63b88433093a0842093c01d0cbd048e16192a282431dac3b7843f0c0904362e889de8003000433140f1800217da04ec0012045020e00087d880c7000440c4053928e290a027c947149100ee00e80c90186094401580f1030900d634c86368013095443287a6800709ec77a40018002000c1fc85bf009e16a42f8868300050006000804f044e00046e0804f10f621a444e93b704d5000e00080351b82000401a8de500060fcc004803b1a6606f4031403b800200d46f28003009e07bc1134009809e123c00080351bca000c01d8427001100d6041809d00a6000c02780351b3a380c0a7849d1a8100d61fb8083013a014c001854507e60484004c3f3006a15142a08543021a05dc99d886910e621ac80f889d0fca236c23d8479001600242b7856b00fa105c85f835b1b2904862238bea821b37c40918168813b013c04e848f1b9102766e880030b32014c6c6809d06fe013a04ec30d033610ea029c04f00a6127469780831b92049c9db4063892206ba029c04f093a014c6a08063091e380a031d3b71146087a029c04f093a000c041806303de014a031c00307e60482001c04f013a000c031849d199a21ec434889d276e123c672406380760434201916280070274000803b009e150409a8cd71b22018c21392b71b2a3494219848f1b42365c00193b6826b027410c8597038223f402783c302690706000804f03820984135c49d1a65098610c80010382013c22c8823113a4edc113c48f1bbd07060e0803a8433000401d8de5038233aa04ec001007633746e0810d00c6045c04e92b7038a22446978d8d105a11646e841efa77205da0e0c10d0ee5049e09388a08247513c44393ba822f0fec03192dc80a7013c2a0854302ee21a4417889d08f6) (q (ReplayFast.packedGroup 6 0x199c5a341fd956e4dfc55c40c7818e2c420a3c4d5028e2a445888aef15f6090c2348453161a23ec5834147828e0644044801508d2114c2fa83f909860d5406381c50bae188476b937907c225fa0a3c19101122cdc219846908a6051c26183f906aa0f8c4ab80c70c42071655e8bfd0257030460240c7958230040608c08802b031c5d38015182a09fc60e84d508d211ac2298b0f18322afc5ff8247136e188452a40c7802a118c60a4015974e00542a780c71aae30745a7812b183211b455f81a9903a481410e8817118d04ae0638c1d002a2d3c2028ba6818f2e9c095854f018e306400a8b4f048a06a42828837229e2ffca12861b264106a609580c7183200545a78025157e452c05b83970b622f2c5b98b0f136e1b44136412b8f7a14d400a8b4f17ce2e9c0638c190a9e04ac41b873d004a2afc86f8bb703522ffc5c784190cba03bc227822b28d613ec25d8451174e00545a78abf016e153c06380e517ea33f48678365161d06a60638c19002a2d3c5d380b728c104ae00a8b4f174e0e440638c1922960bec55f40eb91c61afc50d40c788da2afc00a8b4f174e02dc122854f08aa2ffc92387f51196031c41b8554818f18e43dc873d0a461de200ac015183204ac3484015838a3074a1680eb018e00542bb40eb838a307429d81e1285a1ef43da866104a22e9c4e782d70352074c0ea81fd0aee082c4f7863b026a1ddc07585ee84170b0c14f873b060907f616b853b03c2273c06482030ece0fec1638281060a17bc31d86cf26d506a64e7820f041a0324061876902720d4c4e7823d0352163458788ab180d07161288ba70c4207145db82cf157e092c0fe821b20222e9c0ea820a8437092c5d38621139e02c406480c3132623ec5ff80ef0f3e08f4105cbe703ae0e4c6678c0e83fb07145db82cf157e092c3da8ba7161e07f405888fb19fa2ffc2288bf483fb07145db82cf157e092c5d386210cc2153c0fe847f250a190c5ff8451082e2fd20fecabf04962e9c31082510a0a141c60781d704161244a128cf308322ffa0e2cba70c4232fc4968be711ee075446681c5157e00c444b8b0f0a0a092484e41c58c8a145c8c780b10a0a46ba095c46d157e11940e2812a834723244638809210a067c10d81fc82572c3c23689b701122fd41a98abf048e2e9c2348c15034604ac2aa8c1d0a0a0b4431c90a306360f444f542db8c724daa0e2c9cf02fe09340ac8537174e1f0c9b88ee905a22f2c5f38bb70e260e2c0e28ccb090e2f6444a86790d020b6c13d87f2838b092c03881c508de50b43fa8c1d083f232c625441781ca305492288cb0fea104403b8cfd057202c411089670272493a208cb0d161e175c582440f961a2af403b8bf2880f4ec45df4405873a0914286862108fe1e24894403788ea00da08bc11726d50c6e18d82b3055e39ca1fdc3fb0f7a04d40f383cd282618fc18a82cc87f71ef48ce86c7042218fc08682cc84c31b440b2832c80a30c34183805080bf010c130805f0249005e3618016836b044c46141a9835206d411e4057a14e015a062c70d0e2e03121fcca6f17350fbe37587348613194c32891a88547363c75182a31d6900a63d78029004a0fb455642fb859e140a014c029044f0bec1138aac85f70b3c55640298f5e01dc9228cfd0052231446580b11672216c3fa82b9043a08844b3813905f60c243f0924d17310fb60d1924487b70324024417b8c2a05ea19fd35d05460abc75642df977e038c743808e832b065470c836505be0eac1d4834106860cec1ed80250a0619e4341830508ca1bec11a854908d20d941b3835f090a27cc8ee84e11f8e20444f086311dea31a20cac3a906821bec0878195067d0f6e15f8461129906fe01881be824b007487180a104060814498802b129a0b0409243d7811e0c347b243d394e20ac453943bf88e2107422743bd83b651621dac4251b11097609090a708a2015a090c2650f7a00742d3825d05ae18cc29a81210bca1d8400b838482430074090819884bb433c11790a70b76262425140578c76097402b8025003a0b5c31982650f7a0ed432b90cf045e0b5c01082cc876b00744a9819884bb00949934057804a015c16b82c70f7a17042e482a104fe11c42d98729163d015e12e863b0bde1ef416b82c700ae14d43bb40578d6e015a150c76b05410df615f8502866f0cdc189830d1f090cde03f8307011d0c563d191050c5202f416189c680a71b1402941118222022a17ec33708e10bc64b590d280070bdc0018942852b1fc42ad428789ea1dbc35b83d483670c3c0d9426b960e2c1457e8b090fae2c0212cc0d301fe44cc8da42298b3e0acc353417b86f60a7a03fc07f1d2e05ec9248ef882f70acc14a8f0280ff3be40bd83eb08663c0c1148111008201fc2028287084e3bf416b9025056e3b84153825880ff3be40bd83eb086601fc781422988ca05ee219822902223be4781887b10e620b41358f0102f638cc64282b11ded05ee7808043272206dc77d83ed02f509ae38d93e884533be4020822904d621cc416894316ad01fe2ce8e33122e21cc4168ef7056201fa150c76f06090a5615280211dc10a1e1fd8efb1df20fac0bdcf031dba05ec7804283856e140a136c19925d9097e2df90268477007436086d30cbd088e00e8223141e18d43434223803a19f43a341e1a33a04d40f34117826a) (ReplayFast.packedGroup 6 0x5412687c3028a0324097424d978e2abc5408baa825f003c77a8499049a0ffc1c181dd0f3a299c097811707ce007c5038b84849b3bd43558015001e154c22a83e3012625644c0930527d2007c5f6420982ba01220fdc1171709051638983ff049d002e2d282b320ae0514415800b0fd6469a0d4c3a904f504ae213844e822f336c38c8b9081ff014c12882d1001203fc082c2090936264207fc05309a61a04004846526da27bc014cba315f62e545d480291735033612e87d28183081c87140538256304c0128abd00a6306c06080f9174903060128abd022e04ac609805318361ebc0668b0d07da2fcc0608015098a041460240cd819a0da407f411786a6045c58680ff89b203fa08bc025019a2d3408b8165174a030400a8053183604ac6098abd06b22f5c2228be50726023c0cd803a822f03345a680b125d503fe0128abd0256304c5f9805318361ebc92288c510b6232445480cd169a0b5c3a887970f2a2e942648335180a303407f8bd70dc245b41e48bfd01de113c21392ea81ff111487c8be505b20e4c83a40cd974a2d3406080150256304c0298c1b0f5e009455e8bc904a203341a9835b06ae2c345eb8159206e01c401d92450162231c3f0844311fe31fc60685070f0503360298c1b1792030400a86b10256304c3d78025157a092c0668b0d07da2fcc98284c518090336060801500a6306c5e486b1004a2af40958c13049613249828c0481830094060821d0199030601280c1019b360c22880531836009455e812b1826092c06680fd81fe1fd420f40cd804a136c20740c180a62e940128abd0256304c60d80f9169a030429b822101a603545da8bfd0cba03342838c0d229e10645bf845105fa2f94679872b079211cc2408c0522b612ac430846e819b009455e80d517fa034c5da865d019a014c5d2812b1826306c07c8b4d018214dc3d7824b0aae231442d825101fa30340eb914f08322dfc11e845105fa2f94679872b097a456c23740fd8256304c0298c1b0f5e009455e824b0aae231c47f88c51162216c06a8bfd01a62ed407c8b4d0a6e00743978ccf22b244ac3b2840908e61aac3be80fd235e2f94153916a81fb14dc061876d094103e628681a88183306c1cc87d480a7009406084d700a62f24362853510162f945d2838b01fa03e412891bb081e02244e68a4c81fb0304362853510162f945a681cb00a62f245d2838b004a2af426b84db27ca103c31740c181822c3426c80c1161a04ac0728c13004a2af492288c510b614d45b98bc901fa056412687fd17ca50b42938365174a30345eb838b23ed03f60608b0d004a04ac00a8c1317e62dcc5e48535157a039492288cb0fea231c84285f504962d3412b8117174a0fc439983c30076491c60680cd043a01c45fe841901fa07ec8a792fb027229e424788e8822f0e5c5d240c181821b441e88535004a2c7c9b440c1803a00940c883d1018204ac60993e50611030629a82d704a21ef40a9942d06de0a3c06091bb0d8e045c85186fd0d9e1cec2f782c921590f460958c1301ca2fcc0128abd07da33f4a4683f08257009455e846308a62fcc5fe84d5161a130c095414788c6051a184c4d7098a00549fa8aa685db003c00c827d0e690b3e32187b523f5097617683091afd07ce1e8920e833b18544704179803a34c207ac5350c664672029c6cb06d614d4083812100a503ce7748207235d030629a85b3264102d629b8ee881272a6459d8b4716862cfc2998b4480e716cc12e403786b60052006c51d0a6a2e8459c8ba317521ebc39787d116722ea40068227174600dc90c8c74806f14145d182450f5e155c46288b1232e232c4798893001a089c07a8b9f016a02cc2328451174a2e743e6923b0816187c01b400d844e03d45cf872f17461ebc0e682450a0a2e6c2ab84f11192231420488a91162465c23b80c115f6067490a80b501662e6c5d1855711961fd420488c91152067407f8073242a03cc006843902f211c41688b92801b267c0068891173a024c20984550bfe463c5d2419d8442034c06a8b93173a1df41e484af0dba136c00a40c1848a1ebc2ab88c51162465c23b88cb0fea231c47f88c91012073439784f119fa05cc06082b900ee02d4068819d012607cc90140f59746141421180f5048a1ebc2ab88cb0fea089c07980ff098a13249f640f581ea2e7406a80df155a0b3c5c940f5848a1ebc22b845508a22ab45d28b9b01a62e4c3be83c9098e005438583f5250a4e3c07a875b2291127e018822b046613bc870449580621d1214ec01d0539124e5928af10a1a2c9a242c79b09f511ee4d08d26840f022c1038203112d11e69168e2b26bd11d610582cc88df033410e905b059911ae2a68d7e88c31a745964459803e0c1c190443f888e10da00bc7b7002d10ee2328bde882f0ac499540eb803a03aa04bc0a5012d05c60b8811c87f7183433943f98216427a0a7c5c3029d06be05281ae87c304d40c242f380820bca089c11327210f4608587a8825b08d4096420f846a083a184c46d06110ca631988d285f7236411e42818f421a7a000c665000109b600e860884370bdc4a7412d845604b2107c22b065107f63c0811d09b21a0426a803105ae11c42128021099214c201ac69700690716596832c828f00540a38a7b09aa11a422984c306aa031c35e81c50c4207f405b8077168a))))) (q (q (q (ReplayFast.packedGroup 6 0x44420b4023882e028417b8023008e040c7c282f9061e3dbc7e68931041e40040c4810f21c615241f0910500ca0fbc956402385ee105c0478a31061a0c641078f851f9a1a740118d55021d008e1868f8506323f3413182f71f5e008c1d482188047441416085f90aea291c2a8874d209a008a092c04702490bc615f833d0459050e9248fae81ef3f2c7e280251f9a1d6443d8873008220b40a18f4f018203dc047414382860f1a164ccc305910b6e3f781b88593119416442d9859211541e042c988da0222153c3230205013e236804e854311b4065808882c7419c0b188290ade210a10bc11b042e444a144c455189d09be058921484bf0564178407b80f63f9c1f98fd484bb388c1528e4484a7412c4dd84e083730f5c183831300fd06c605e8020835b10c433841758562334a0b1c2b10eb60a220aad199037220420a7cba30c42305a057c883015d029e27193650ada14245a8406d8bae0052017c02500da02f4045802f029e19e400e8155088e058c3b480a71acd058e0ac806d02ca00bc1fb825d011602f40a78685060a055422384f9075224f20aac08b00da02f44d5414f87ee11c422389aa80db022c0aa8163003a00bc0a782d70ed20fdc238844b088e26ac01082cd1af601b20a7c08b02aa058c00e8b5b06164f4470c806d0ed206b46bd402f89a6097c1fb87c5040e15748d782a11c0a429c24e80bd04a608f40eb802502b24fa40a7817504de06744f7802f1c32257c30b81b0829f0fdc261814e83630adc0d8426f87ee1f1412981ff060a12d4229826e805f429c10391af0f8a05643cd879d02ea0d4401742a187ee15740ff87cb092242c467981d7088e10b212fc2070aba3fe20c7c077031d01ce31c846700e5017e085805e845b0284546899d07560c12112c33b07520eac686421b8122476c5ae41cf94ee40841fc40d7a28e47e485b4035a41600d44cb40558e4e035c81084d7143a0b448988a77214e015404f832f1286101c5ca81cf0e4227ac18d82c30541073e8108727143a1f0426b913101ae0b4404f8055065e250c5ca8407147a04843ba873f13d61d5418d40d78f821c9c1d6822d00aa027c0e783af1b9e1bac2e0907d0036086c19780d684371c9c4ee41cf8e4e287481084d72262432c18582d6810f106c227405589361c9c34190a7143a01542f48471044a1c4434190a7143a17a404f85a72042021c3e08a770272073c0458436839f11c43bd84270832086c0e783270b8e27bc9f68a231861086e3bd8f69145a171c4f78a2280ab1f041d6822f045a29dc50e90a7013e4084043868302720074200825f1b06015448583bf00de128c22783af025614844d284190436073e203831b1862124c41082e5039e1ed40c742a18e221f04200847121c610c40f489df229e340200cc2110771004600c801126250a3e12391ca8513167c31242878702023a126c0d50c86420c8ae4237a33a151a0e2c35f0389079e36f8359144d063e1258de7046e259a0bac31d09d9040e10384950205051e657833f144502f60c7827f031e135405e84d3031d02f60128175031e096c1b78681004a00740a3852d01e610cc7fc916f04223ffc0e98ca9017a28dc16b85d90fbd051e0c78025028d063e147818f0d020934012801d05ae0fec1d583a9056e0b141638175086611c413d8425094614c443e85cb0dea0d041b2836706520a1c11e8089146e26640d88a05067e101c3468303072e0fcc53d8ffa836302249f6870b1ac6161a0c7c0250d020ea41d582d702ea00742178425051e11c43be80ef175a1974306818f047a18a418a819d03ce097425a8715146e0d94599418f804a1a041d582d7003a06c470289ff096e4de41b3818f03cd092654c8abb0a1a2b0207ecc1f187e2c545648c4501a6092407e42878542265212ec7150dd21382127c36b01fd093633e8607004a0074126824f087a262454984e70e7e188c12a8470849f0a3c2fa424d851e16ea09ac1350799079e31d82870512079c4058474844b1974281421b96c6086c1f485e084130e6c1d941459026146c4df4017824218cc00e82d70f6e005c4278728802f1dac00b4131a85a4db406683a906ce0b5c0ff853b08e210cc21286332452337a097d0c31355033636282da819706f4018c0cd026204bc23282d10f860d941b682570062458c0d8824f0b9e1a047ef82d104ae00c40c889ef13d6025437d83f30196115414e804b80960892066c36d002a0334355836506a600c43838145120a0b644288209156247ac2648ab884130334355835306da00541b284d50e0e24344668209237a2f52104c4d506da00541a986df25b20934482885106a6051416c91eb0992300a0a2c14508ca0db4104424d86da005406686ab06a61c1a104d3e9146105161b4836506da0d4c0188bcb155e2eec36f92d909aa2f1a098c46509920d941688455125d0336264825d049a095c1b487c306ca0db42348b951dea03348858b3905a206c41a981450262082415341319dea19d42f98131054f00546af8ba284bb06c4126836506da0b443e182571512093e2648144849b11a41b4812f05a20d941b68257006206c437d80cb112a00c437d80cb01620e1c77a824d179504be232803122c604ba104c7c31dea4bb4066412f86ca11941b4836d04ae00c40ae84c9041213540d880130f860d4c64082d10162) (ReplayFast.packedGroup 6 0x16ac2f040a981520c8a19fc6810d761dac19f835a8533063c938409d8cba03bc04e420b84160a62149ca5d0779021e0ca8293010d018e1d380d300c50c3634086611f263d0c6498eb680a30144189830d1f05014678d805100fd0d463638350804b0dd44c14013804a004a04ec02501390206012808081830094060405f804a017a0a2c025028909260128248802f009400b4131804a04c200ec01d08f5024e012809286f700743ff40c7804a031a174c02505d10db601293b086b700941da4121804a048207dc02501f50bf601282fc85cb00941724255804a0952056c02501590d5e01284a286a300741ec433f803a0f52070c01d01c10cf60128d6a85a700941694329803a0ca219ac01d09810c8e01289a2863b007452242a9803a0aa2042c02501090b8601282e0863300746744315803a32a2187c025163d066601281988613009464c40e9803a03a2183c01d13490c0e0128ab283d300940f44301804a29ea17cc025166d0b5e00e85bc859700944c042a1804a4fb214ec01d0c150a6e00e87668527007432a4283804a462a13cc0251b0509d600e857e82ff00740bf4263803a163a130c02515b9094e0128ad4805700740154237804a2aba111c025156108160128a988407009456741f3804a2b120eec025158d065600e858a831b009454d418b804a2b7a0c4c0251569061e0128ac8830b009456b4181804a2aea0aac0251521050e0128aca8253009454e4125804a2b02087c025153d03f60128aa881f3009455140f7804a2a8205dc7550c22277a053c0a7182215b460540b9863e1542045c68109ea109427d4089881246e2020c6810a05001e733800724920c6c0d88a04800f399c02084331ce6109c73585fb086239bc04482f701ee24dc73a80070222023c028863f28260c0405c8e56800f10cc73984271cd617ec7338041086239bc07b89371cea03d404482f70046009404581e9011e01442478301122a395c7368e51246621a405d84e518da20bc80f8e41082a0cc4003827881ef03d4733808905ee008c012866101f2022c0f4808f00a20c6418089151cae39d47288869105e03da07cce670862022417b8111011e014431f941306320c0472b8e750173394434e83a9017103de07a80230f2631b472083310b6e0a0c13a40f5880203ae02a93e8817702f418d82f113e102264808e66803302ec36280bb0da2022413282d10176006c340849d01d608e424c85470c02006414d89ef14a5022605d82d101120ea43688681003627bc07b87b901f203d42a340f9a20a0a6c13d81dc81ef193409182cb04320772044c0bb093202ec06580f701f203341d4846d0036119404493ed01fa2ce424e8e1e81fb1b3c00d801d0d0214e40c28a15079e17ba07cc6c5017503de36880bb8d02148200dc5350d021dec2368465003622d405d8cbc8037006c36880bb05a21194340846d142a08dc39f800908d20c2c00e8b3703d20a1483e8b230ae6094a00dc01b017611b40f9401b8d9e006a066c0cb06dd006e368868308aa02ec1688465019a179c340846d166e0a9c142801b00590336368868300121ee434086c70d6e285439f845501761194236801d07b22cdc0f483e31646032c0aa836e81770b4423287b90d0203341f0809f0d8e467422a942d0d6e0a9ca09863f04c2032c15082510d020dbc1e5802d1172006e0ca8a131729004e009801b03d2061c14e402d88d202ec0168353198502ee01683530d2202ec06fc025156a2d0c5f880f9173502ee0168353004a2fdc05d8a610dd61a0c9b740bb94f62e6c5a183530d0211143688bdd0ef61a0c1c880bb086224ca05dc7c306a61a04368857b05a2088c6458c5f17e22dbc3a48814805b03dc01680cb017500b607e80f704a2009406f802d03aa45bc21880f2805b1a0434884e105a21f0c23e82510cf2043c2588a0910ae09ec8b7802d089a3082087c18d0dea11f41288f7714221bb431f8211032a0f2a06fc0df187d03f607b8025019a136c09282d127da03f207bc0f709b603dc01281251592043c59c412586ce002415187c30249043e07b836700121f0c012810f27da0a8c092c2d10cf2189c4f1837b10b9043e07b8367004a022437580091c460b4434180b726de03f207bcbf101ee2d0a085c1291bed03de0128ab501b6037c05b824501ee2cac8de88cb0fea467c1688b1c81ef00546fb88cb0fea467c1688bae81bf00945648b1518864fb43d9818a81b7032c66140bb83020b24665409d8d02114c251409b817a009401080bd0d02429c16b80530c362eb40408a05067e217c15180bb140102065568b9d011a2e8a032c2b1055e3b4202cc4d71291011e3108940800b042c002920e80473ebc01180b1008e3e1405e8fcb082e4922011cec7084e3ebc0a180471f0a02f47e580590046240202cc43100b2023c0238f85017a0a9c07b40599f8a3d3c0238f85017a3f2c7dd8db5007e0f1c434886d203e239c950929709d613a44fd901d013616742fd92d3195a0a4c48486430eae037c80a809d11ee23b444c908b10b645cc15e924d0d1e0202023cfaf008e0164047405f81b611c2023c35300ca3f2c02f8faf008e27ec924406588663ebc2d280651d8e1e9441588710b4a32e47634065817a008419f405f9d8e3f2c3918fae808f017c012802121c604947d78fcb040a080c016801f2636)) (q (ReplayFast.packedGroup 6 0x3cc22e8233055217e406f81278d0219844ab8175003d044e34080cd21720b443e184e1094212cc241812714320cb4112831880270404004846909c20b4422a80130862037408882f30d021984016811312ae20445b6827102c6007a089c35f0222002400d84b1117212845338b2301e610ea080c0cb01bb0024348846905a20be4088801b0d0210c4213868308ca115418585e720fa0a1408085c9090e00b46b8807b0c62288a05fc885096a1e62048c4270359018638792ac80b7254402d82a31735016e0d889db0949010e02286d4807b0104164803d0082010c089805b080605c40db831103aa095202dc041000a100c020403d8082118c26a9130802300443448040802301040b68f8d00223adc02181fd1f2605a47088f91034e044c03f8f8b007a00e4799805b01ba069441382b711ce4aec2814039880606da008c04103fa3e4c0b48e11016200e40bc80111e86018415b80911231018605f801180c20afc97b81bf002105e60b6804103fa3e4c7c685fb02d2384479987a50452089c323882304861984417901f0a064bc415b901923c502fe1868502812317f404882b705224074472883d0fd602fc315839b1f0105b62138eb71f02108c7c781f9008207f47c9875f02d238443d2882910c60e841cf831316be0bfc1b8807f0ea63d9a0b4c169086609e20b4cf9305623e02020ce5902da398c0208529006901060b68e6300820bdc21982790f2101060b4816d0082398a0b4c1791cca397c0b68e63006a153c3a681691c464f5443788bf0a2a07e40034179813e39842cb81791cbe05b473185ab0a6a10a472e81691c4632e4434901f2662391412e92a10f2210e417b81b282f305a40b68e630b56027c73085971c4632e443987ed10de22fc0bc849d00fd05e6711816d1cc600d42a78d1b03ea1d349988e4504ba06820b6ce5902d21c8c71141699cb2044403f89010626001a06bc0d7081209bc21b4107a2f244343c687e28167175c3d880b311f2243c9d040b38ff2203c15c8221240d018e28690b7118e23fc84288c510b623443d783a3283a31c40e582010e62418c05987650d1605b4031808301a2086a00bc107017a1a0400b4167816e1ed410e41618f6611e20adc15921b904d609a86c682af05640d540e781ce4daa0a3c0e72145051607391d6824306440a240e98d024de2073c1ff0069038689882d2815f09040d1409b85ee2d8a045c1c1060902063cd828080f308d419a40738d0a0dfa018c159006101662318035810200d434080730e4100d603c807300b20bdc01a8681010207f4188809b098e13240458af5195e0e241728077120239e2045c425085e120404e81df01160f7c18384a0813706c4219842f1406026a04ec48509f9026e01a84c5006a131c03c8b39010e1a045d280730c362e8c14a88cb11e61c2c3354087848a090c1014081898a00d203cc43325d60162039c0bd00b2433c1178681024203845b987bd0c7614d401a807302f20f340cc835707ba0c42039c6d100b300d434081b300821ef41ad83dd08960ca201ac073006a010202bc74b1e7900d601a80bd261e015c26b8681061d015e2178035015e015c02c811103d247ba02cc1fd006a02bc039805902ae059c0af84e10f82020403c915b01350206340872080f31a0405e872906221b9c074808680b300d403980572652016201ac0730d0202f42d586cd093a31dc03c81fd09c210cc04e8035062101e620185ab0d0201cc939937918ee127424c80af017a140c04080e704a21d449778079112a09b4192879501860b344a582ed1659039e0398057014d020634080730b5631dc24c868100a6186c228843314060202062c169287d02be039838a813b056c024407981920582039c39100e60e0c31d8633017a14d4340833f063a0e141e685bf0bca0d5a039c0bd00e6099427040578d0202f42818079013a048402b409d88321144352853080f3010428e80bd00f24f649298445127501e628e868126f202f405781fd268e28dc04e84e1266a01e2057c51d0d0202bc26b830e815f123c0454079853a057c2438078813b147405e87c1075a08ac14e87fb128e01e424884fe80b302f4195804183661144010403584ae43840e3915104c500863408035017a06cc020805900422eb202cc1b3015e010402c809c815f03140d98453015e037a062c1b308a606c405781fd0d0210bc2198721017a031403d8ad917a62d4a062c1b10d0203140738502818b1a0428184b50d0206cc226844b26f2381422981b1015e109421784330e4202f416684c9018a21f41a68293028e28b2062c1fd0d021c8405e8a5905a60db472682a51c5902be0d9845303fa1094340842f086602f412f84e1015e027428140af8d0210bc0d980bd09620f7c250831503a6008405740358b56031401a41b3817a429c0d9839105ba1a0451b80bd062200841878401128e1fec17743918d020e1c0398310870f02f485342dd8d0213d42d5927307764c2213cc021054506ce1c381b307222efc340827909861a0416e4391817a3da405e849d03710e1e1c381b383661a0426b8073132d06ce34080bd00a6186c21984630102008415181b3011b2f0411b808d178d0e2e3408a36870f1a041884383817a08bc86743818bae4c52191c1bb2261087680d821d2429037e06f8bf6810f1a0405e8357010e) (ReplayFast.packedGroup 6 0x1b840c18c0881d3014c21c80b116722d441028b430c4210c4219842708a6274c67680a702d5034605183c9000a0be403c80b112aa0f941fe80e90856014c08380d116a208145a287ad0c422aaa068c05301a204340928621073a274a086c05304862a94600880717f1041e0298b39044e2e741218aa48147001403c80b1020e014c0868b39044e2ea45cd8b9d023a190c90c8353017a028c5d1813309a61aac9528014821b0434094c11d017a028c660411da14e009a086c0d11685041e32e80ef025503460298beb17ee12e40c4400588060012057c2c1003101f657a807c811b250c197803080fb05541cb914b166a201c597407984fe00d4055407786a62ce4511822700ee00c41af80b880ef03940a08209015e42dc62b406380f21064061843680630ccc018403b807604ec16a4001874e4e548d688c9118a00044839012806700cc875403ba16e231c842824b00c604fc22040338dbe0e9485b88c711fe23244838853101223143da8359224248bc91181e7219a1a2c08c80750ba6047c41a8833100223ac426814d0d720b8c000941c80632e54029823700622bfc019807700fa00ec5e0407d82c62f1c9ca88cb0fea00d41679247081202c44ba403b88a22efa019c2370062058c00b8bcb011a2f1c01d82b5023a001a018c163002e2f2c5e38237006201f401d8237178e00c403e80c501a200ca03ec0b7167900ce0838191011a00cc03e87dd104a4cfa018c23702c62f1c07386ab021a005c5e58031271d04360b180e70d562f1c11b824b002e2f2c266948d260a2f0a083c163002e2f2c5e38107021a04a4122816903e104360468163002e2f2c2eb803501ce14ec0f08159013e084436389fb0f7a0432083cbc702c6005c5e585d70496041c0b4c35304c9035e06a87b501ad02360b48451011905a60b48505178e00d40b180170ef61aac0b6803104a61aac5e5938f178d05b600b8bcb0bae19ac47888f7120e2334383910d06a608fc867416382c62f320b4c16302d2005c5e6416982da2f1c0b48031250905b65e38169231e190c54a4169978e058c130801717960e041298b8d0c8611440c2416382d21d340b1823682d31144310808c82c7058c29b81690c42058c5e387b502da084409c815902e205d4157914c82eb2f1c14c8c6882e32f1c01a8ed518d233f4938416d82d2009c21c8bc7006a02c4213816b0a0e2f120b5c6210f6a092c23f92851fde48542d88fdd0c82033c9a4817682d3009c0b18035083205a4061825100f105a6292843682c72cf45e38c87179901e65bf879d0a4a075c8b28419193a076c03c8275089d051e3228582824f1b040ca411384a2149c21181470e76109c228938480df01bc14d410197ee188402940ff886e03ee20c802681130224402406d80da014a02fcbdd16860e345df40098012017a029c00900a503960048ba481c3002420840db80120ba2065c0090e85031e0048294817f002407d40ad80120bf204bc00904a9024e00480ac80f700240b5407380120d52035c00901c101a6004831680b70024072404f80121c2a021c0090fe100c60048a58805b00241be402780120c4200fc00919610066281800988ca1a0c0188691003e00c423480090d02009c027830b200a2dac4e8801901bd009e00f80310086009c035830b05a20a14034802d1b36057c64f402d806201ac185801f200a002402d83210601007e01886910086007c016913127ce021422282d108aa0b841b18934805b007c016802708d2138424d8486805b007c016848d25d1007e039801e80d701c4049402d80620a2200fc03108aa313c016804305ee0024340866100f6255c4bf8a7f04d21d7c00f403188aa010c26e80cb00321f0c04b802708d2002434083a905a21a0c33c80b913de2d5401889ff00d602fc17d409786be010a049c02708d200541138ba30f66223c22a8b9c80871a1406382d100121a044f780430126009c23480db22620c2c27083a90dea025c49040c788d2006406d80288087031c02184550bce024c016868300e6033624e8a1280e7036c898404388aa179c049802d0d0601cc21180c7019a0cec4a1804308b10336004868113563bd2039c4550bce024c01686850d06002434080ff06760d1c1a28073086e033430793e7010a47f421040ff88aa179c049802d0d06031c7b48ef526320332063c4550bce031a066c0090d0219846418b6d003e00c44ab807b0b12419a063c093005a1a0c06d913100622e5204ec6b108b5024e00c80db004e033423480090d02295c4ed8028804f02741b582d108aa0d9c0658353003211a4330824f01be131c69d809304d6256401380c6813b1a0c26d80ff05a211540da8101003211a400486810cc20c2406f803112ae25fc1508925013903fe330939909b603fa080c2d912be0c2a035cd87067a01ac52040dd893a270a04ec227173a09645c94081854205f4003403180121a044e44009801211949f38cbd001211948988031059100964e081c480131a0c004401b89120d7c37e4013804a0b32004c46501ba0ea416880dd02020024234801b0d02004c06682f7013a020411680b91202025205cc01517521eac51d409d8d020024080846901ba004c06690b905ee109c21882d10f86044417984e10036044c05c86c10476123c04e81630b8a1bc40ca85f9024e2d520b1c2d10036))) (q (q (ReplayFast.packedGroup 6 0x6429d8ec1028a04d4103873b08be329a02bc03f00262eb48618a8e809b05bc9828473092d00fe02b802d0df200e49f4803f081a013402c4065806200146bf8a3080af015c08080390096015c080827f17e20624013865d00262eb43de8053005a1be4032942d01c62d0c8a585050e9e1cf43098b8f01f602b497d84bf041e46041a486a280cb015c080827f004e004c5d6802d0df24fa41a9806480af015c0368031005a014c3d880390026062403c827f0f7a009c5f88bad272a092c14688c9118a31bc483885b0f1a1c14355857b0cb22fbc1b08bdc80f3015c0368031005a014c3d886f917ee0e6435880ed00f6114c5f5923b11e2293c477406d805a1be40098c8d0462298201fc02d0df24fa4009804d214e00fa02bc05117ee062401686f927d2014c01c8013009a2eb4013947713de2c145f580b104ed014601c804a809b0134028806506a6015c029802d0df2429c132810117e201ec06f93150a0a056a02bc06506a6014402682c1005a095c0368157000a438402b8755030615f44c7406d80d200e41e940698df201b2032c051002608c4028804d05860b0401686f90072004c03281c307560da40de819d041e00c477a86b709aa022c01380cd012e02fc05a90a301bd019602882c104ae00e44ed8157000a01e4230808c80ab03740734051805a1be401c805507a6014413f806900ca00c4358845b00da127406e82de80cb00e402a83d3009a0c6c15b807c80a30b040268051075200e402a83d306360adc01686f909c2019403ec2f700c50196009892106dd018e031811f105e208c9b140638072004c42a40578072330202ac0a10582013402880c101620b0c01686f900260eac1d48005004a02ec14f82190dae1e6c02a835f23324ab413f84e080ab0eac35b86ab06a600b437c8013011632240948053202624343fb8b0517d60a3c0c44051805a1be400990a709c241140288111000a1d5403c808d08c2161412881e905e9014601686f90072276c1e9806d16f5013619182c1021208cc115840d002601e409681d9069d011621f8026805b005401c802d009a27bc20680551516015c022805080af01e4046817b077501460168039009a27bc02a8013002a10341f7805700a2127403c4057807227bc545868900260dcc09683bb011a16b45ad849b057610dc3e0854a80ab0294054404d805a005420681ce805b0054016804d00720154088800500b21d5409181af09160092026c057005a00e418d801500aa0f4c1f9804c80af00e418d8015005a01941f9805507a501461938f690061013601c8ebf05663ec2025c6d10a4100b60168015009604c49cc8bf700620e64128810100a600e40c48bf10496453466794250a0a2fbc0318bea8097005400b80de807f2eb40134039870e00d2016c4d30029004e0168013017a006415f89ee805b429c0168035002627ba015c3b700fa014a009c03900560bdc02b809f05e202f400c82c507520eac16386b7012204dc02c800500261b445fb8101267a0e4c5ee401380ae027c01c802b00320b141d483ab058e1adc048813705ee0bc405e805913d60a9c14380951fbe10c448b8873105a004c0f2911302360464262897726c63de2009c039017a0bc404a8057054e0a1c1d48019058a0eac16386b70122027c09b805900560bdc1af84311f8e27ac7ef891710e6200c025886f117e20b41b5800505f2004c14584c505ee00fc04f86d12162138c02681f716d2085c2888a1f02de2d92026d3630045012e0a480d903ee04643f9402b80720064162805707520eac16386b7012204dc178809f00a2013443e871f06de00ac17c828b14ce09fc26c8026805702f402c89eb012a3f7c0c881c303a2012c015404d80ae00e415383a900320b141d582c70d6e024404f803114620bc405e813700b227ac1b3827d06ca0d041ba83430df608f404a809f1fbe245c434886f117e0134064829a809b07243958031012a0a1c01f83b1000a07a40f184e309e6184c7e38099032e0edc0c9813d0a222d0428980c707460e3c462885b010601341bb409981c2134452f4091863e25f201cc0050132015c08880790d3a00e404f90a7006a3f7c002809513ce0a1c4f580590336245c439885901220bdc6b781e503d20bd4198835c81230014591804703d101e619281b9006101664f5809507e627ec2ea802280570324061802a80af00640888005058e0b14012c08d07560ea40018025006101464338425084e27ba01bc0370061011e1288111000a00c404682db093246ea002c111016a0014201807900b210c4048840107ee118c02b84d709b2029c02889030062014c10f8445008e02e202bc005012210c402b84c5094234fc98b80779dea00c202bc079000a118c1d4835307ee100404884310032016420180b10d561c7c26c84c5014e01dc02b8a6705ee014c1848015043e053c3108161181101de03b8afa80af3f1c14b80af00ae08640fd803080af34fc85c8126800b006400284311dd10016068809101de028c00280eb00f203a41e4800501d601e4218845301be029c6918117088a401402b80cf024a0e7411340cf80f2037c00280eb014e348c21a80530162041c4cf8ba917422e8c3d6872f0b620ab410e88b3019e046c1334107822e1114029800501620e746768bdb272a1ed467e88c9162222a41b48257093e) (ReplayFast.packedGroup 6 0x14c06f8ba31672003411382a10f6a33f40c780b10272387a005c00900da001c5cd802927320042004c4d30011001e028827f000e004c5d1400784fe00d4055827f006a014c003853b002e002c00d811308a210dc01f8b9d01625184113401b80da2e6a003c0530f6a00c413f8035003214d400b800b006e1b1c8ce8613000e017c3a78f7d1685001e29a801704fe005400c8037000e006c2a9808e8037001c0188019050605040268a4a80332bec009c00500d9003e1ca801e801301b40088b9a800f00240038157037606f40ac80310936127426a815d004a00e401a89ab004e1074224801d002609945118a2c80131364003c007000a135c52984d109ae13140028451006a0444072813900122c641018c4d189205cc12389ab0c860354044819e8013044409c80cb001210244d5400981ca0024455801a801303940a182cf188d001e004849d000e1f0407a87fb0bc2026c0184007801203d4898849d0206126c00780071ffe1be401680310ff609442358080800f03d4004849d02061c9424d800f098e44c405e86f9005a00c419c83a90ff61c7400c82a1000e05f48018963042626ac2c2865d27f5003e00c80ef01b5002607a80230012126c01a8111008a2b84004c11101ea1274004855d226209fc01080311ae62fdc007809d0059003e898827f00424eb421b8453081203945b68187022a30ec027824c801309fc01087c504b6044401d802f001e114c004893d09f225ca01dc44d00ce247a017c25b005e1f22011c06d00d500760a8837a80372c5c16781548023002c1f5806d0986114c039400b802a002c008801d07d601b40728b39010e294c0f8801b01662c6200ec3eb27d20054034801122620074005803500da012c59c800d19f23a3200ec01107d601b41504011801600541f5806d0022014c59c8ba3010e07c200dc0e51672021c0f88202802300441f5806d0036121c00e8b73191d007602d83eb001600549f4806d17460fac029806900da0074124938f248a2ea43ac9134803b014c03483eb00da07ac02e838111921e34483870117521d6c011401b87d60d4c005801500d24fa4011826502be045a008c1bb06a6004402982570016005403483eb27d20eb404687950d560cdc018898500364e3c1028223048a1b7c4ea401b87d601b45d1401180a60d4c005801500d20fac9f4802304ca023418186ab271e28ca005c01500d200d41f593e900da006c0ac80e5003a089c5d1800b271e0d4c355808c8017056405a83eb00da03940c881e500d207c412581dd0076021402082f706d23e8403f8011007a002c75d404181ca07c412581dd006208540f9836505b500ee0728487008207cc1b48215006100760388159090e02d41f5806d01ca2e645d18b97042a00c40bf8c9e80370fac00d835300da00645298d9b09c2483497586f504fa030c06482e680370fac8988251002a01a401a93e900da006415080411d22009c1d5853701de19740118e8d237603cc00d875f1752039c02a814502a608e4367849d018603240958065084e206c105801c807300d4022402b8496190c8fd942503da1ad2012c0350a3a03fa00fc1cb0f5a14342ac803a800b13640128005003e153c001803909ae011c024849d0932123c990925300ae00ac030806300610126023801f09ae0094002800300724bb4024813909361244929805700b2018401b8063888a2502030c039073a143415589fc80b3153c0aa805315ea059a02bcaef006e111428f4049808e0d4c0464047804a001401c80470932123c4f7800524a600e41554047804a011c24d849124a6001402b4047808e0cb403b4047804a001426b8039008e1314201837900b200c422282eb13b600e41d583a9095a0064057831b009226e415b823d05ae018c1e94059800a011c00282f70072006405782c313b60eac0d44047807227ba012c059008e009202cc0250d9e126435f809f0f7a00e400983f706a1015e01c82ab13dd011e01c8520804b014c023801f0006153c3108025190e010e2288092804b007c00184d926aa011c310942509ae010c262805900ae101408780fd01f20634398802480b3062c13980f6808f049400f8053008e02dc06280d508a23002023c00316a1009636e8645074e03c200fc4d100b2009426b801e804b016401284d1002a0b2c0238017182d016602c84d109b22c2a02cc6f9004a134426280030072048402c80530f6206046018c17016e1b740b987bd00a200c40a08397006e470c88386ab039a15ec605405980a6011e0c080b711f611445fd402589a22d2c001c00304a2009411a916e804b000c06e8003007227bc00c82c3004a059401fc06d09b200fa012c0b5004900fe001803913de00fc16182c104a2011c1d5827b000600e44f7803104a245bc06e81d5025e3bd2023c003007227bc128801313b629dc52b834b041e45ba01fc003007227bc1288104800701bc03c803100320014088825100b2011c01f82c10586028414f80030c2a018201fc019007e100c01c89eb002607bc04a806f0062044417983eb000a0adc02c84011fbe0f145f488691a9a008a037c2f7003200fc1f5803900f601bc884809480df006401f84030222094400982c10a6e0834a0983f700dd01ee00c803f080604441ed40798756011a02cc06d022600e4009805880db00fc00c405984a2)) (q (ReplayFast.packedGroup 3 0x3400985070f5a000400c800b0506002400b8451173a03540078015006e042c06280750055005e00280088007000400140138002004c001c2050006089a009c001001600d40048053000a2ce429b80d718e900360038001001a2d42007c4d7001100360018ba88003001c000801317510006005800d001600241f580070032014c0098ba319f2267c00780011732005c26b8014802f014c6358033006211145cb4001a40a232c47987f5118a422c28687ad0c8a051c0a5944101a6428493382bd0b2616dc85e883b1062236c40f85dd06b21b7c000400d80a6060420282268017118c004c009001644c403680070032) (q (ReplayFast.packedGroup 1 0xe00884db0003002c000801717450006029800d0002002c00480031672188402140038026002c0048007000600142828c3503ae2352001c0530006) (ReplayFast.packedGroup 0 0xc00d84d90001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31537 : (runProg 6 (evenMask 217) (s31537,get4 s31537 0) p31537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z695,(R Z4312 u86 86),Z695,Z695⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5291 u20 20) u84 84),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u49 Z2717 49),Z6660,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3652,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z962,Z4708,Z962,Z962⟩,⟨(R u106 Z2110 106),Z5707,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6850,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3848,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1296 18),(R (R Z4924 u20 20) u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2345,(R Z6060 u94 94),Z2345,Z2345⟩,⟨(R Z3092 u44 44),Z7115,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4136,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5183,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),Z6420,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3233 63),(R (R Z7633 u94 94) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),Z4392,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z5326 u86 86),Z1923,Z1923⟩,⟨Z2768,Z6716,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),Z3701,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,Z4760,Z1075,Z1075⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5855,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u113 Z2953 113),Z6930,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1324,Z4969,Z1324,Z1324⟩,⟨(R u106 Z2381 106),Z6119,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u108 Z3114 108),Z7142,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4192 u20 20) u84 84) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1526 u32 32),(R (R (R Z5203 u20 20) u84 84) u86 86),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2549 49),Z6487,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),Z7685,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3536,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z759 15),Z4476,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1996,(R Z5379 u86 86),Z1996,Z1996⟩,⟨(R u63 Z2808 63),(R Z6768 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z275,Z3749,Z275,Z275⟩,⟨(R u88 Z1158 88),(R (R Z4783 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2241,Z5918,Z2241,Z2241⟩,⟨(R u106 Z3001 106),(R Z6984 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z471,Z4002,Z471,Z471⟩,⟨Z1375,(R (R Z5061 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6159,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R Z7423 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4234 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5227 u20 20) u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2624 113),(R Z6535 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7720 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4584,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2066 104),Z5486,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,Z6826,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3800,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u17 17),Z4866,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u108 Z2293 108),Z5996,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3036 63),Z7070,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z502,Z4068,Z502,Z502⟩,⟨Z1423,Z5109,Z1423,Z1423⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6283,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3198,Z7487,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),(R Z4266 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,(R (R Z5252 u20 20) u84 84),Z1812,Z1812⟩,⟨(R Z2673 u20 20),Z6580,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3355,(R Z7767 u98 98),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z718 u94 94),Z4332,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1871,(R (R Z5302 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3663,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z966 u84 84),Z4724,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2116 106),Z5779,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2920 49),Z6860,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3861,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1300,(R (R Z4931 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2352,Z6071,Z2352,Z2352⟩,⟨(R Z3096 u44 44),(R Z7119 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4152,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1499 u95 95),Z5187,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2536 113),Z6448,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3238 63),(R Z7642 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z741 15),Z4412,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1958 102),(R Z5335 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2777 u38 38),Z6722,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1084,Z4766,Z1084,Z1084⟩,⟨(R Z2210 u44 44),Z5864,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2961,Z6937,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1337 u94 94),Z4987,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6125 u94 94),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3119,Z7172,Z3119,Z3119⟩⟩,⟨⟨Z594,(R (R Z4200 u20 20) u84 84),Z594,Z594⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2569 113),(R Z6500 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,(R (R Z7689 u94 94) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3543,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u15 Z765 15),Z4496,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),(R Z5393 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2824 63),(R Z6783 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3760,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1165 88),(R Z4789 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5955,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u106 Z3005 106),(R Z6990 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z482 u42 42),Z4028,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1388 u95 95),(R (R Z5068 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R (R Z7434 u94 94) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R (R Z4242 u20 20) u84 84),Z618,Z618⟩,⟨Z1765,(R (R Z5232 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z6547 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R Z7729 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z4636,(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5546,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2881 u24 24),(R Z6830 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1267,Z4897,Z1267,Z1267⟩,⟨Z2303,Z6016,Z2303,Z2303⟩,⟨(R u127 Z3050 127),Z7078,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z506,Z4092,Z506,Z506⟩,⟨(R u96 Z1432 96),Z5136,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u49 Z2514 49),Z6291,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,Z7577,Z3203,Z3203⟩⟩,⟨⟨Z678,(R Z4282 u86 86),Z678,Z678⟩,⟨Z1817,(R (R Z5257 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2687,Z6595,Z2687,Z2687⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z722 u94 94),Z4356,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1893 u38 38),(R (R Z5306 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6696,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1046 u17 17),(R (R Z4734 u20 20) u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5784,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u49 Z2929 49),Z6881,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3866,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1304,(R (R Z4936 u20 20) u84 84),Z1304,Z1304⟩,⟨(R (R Z2370 u38 38) u42 42),Z6088,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u108 Z3105 108),(R Z7125 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z565,Z4174,Z565,Z565⟩,⟨Z1508,Z5192,Z1508,Z1508⟩,⟨Z2541,Z6459,Z2541,Z2541⟩,⟨(R u63 Z3247 63),(R Z7649 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z746 79),Z4432,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5346 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2782 102),Z6735,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u18 Z1094 18),(R (R Z4771 u20 20) u84 84),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u108 Z2217 108),Z5869,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2978,(R Z6960 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),Z3978,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5050,Z1341,Z1341⟩,⟨(R u102 Z2389 102),(R Z6132 u98 98),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3128 63),(R Z7332 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4208 u20 20) u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5214 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6519 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),(R (R Z7695 u94 94) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4510,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5408 u86 86),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2840 127),(R Z6807 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3764,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4798 u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5967,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u106 Z3010 106),(R Z6999 u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4044,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1393 u95 95),(R (R Z5072 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2470,(R Z6252 u94 94),Z2470,Z2470⟩,⟨Z3183,(R Z7442 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4248 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1785,(R (R Z5241 u20 20) u84 84),Z1785,Z1785⟩,⟨Z2655,(R Z6559 u98 98),Z2655,Z2655⟩,⟨Z3323,(R Z7733 u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨Z917,Z4676,Z917,Z917⟩,⟨(R u104 Z2081 104),Z5562,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6836 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3828,Z349,Z349⟩,⟨Z1285,Z4907,Z1285,Z1285⟩,⟨Z2319,Z6027,Z2319,Z2319⟩,⟨(R u127 Z3061 127),Z7098,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4108,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z5156,Z1447,Z1447⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6312 u98 98),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3220,(R Z7586 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z686,(R Z4294 u86 86),Z686,Z686⟩,⟨Z1828,(R (R Z5273 u20 20) u84 84),Z1828,Z1828⟩,⟨(R Z2696 u84 84),Z6607,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3393,Z7837,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z730 15),Z4372,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),(R (R Z5310 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2750,Z6708,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z212 1),Z3686,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1070 u86 86),(R (R Z4751 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5824,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2943 113),(R Z6890 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u18 Z1308 18),(R Z4948 u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2377,Z6099,Z2377,Z2377⟩,⟨Z3110,(R Z7129 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z577,Z4184,Z577,Z577⟩,⟨Z1518,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1518,Z1518⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6472,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3251 127),Z7657,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3517,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z751 79),Z4456,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,(R Z5359 u86 86),Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6739,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z268,Z3741,Z268,Z268⟩,⟨Z1141,(R (R Z4778 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u108 Z2225 108),Z5874,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2990 u42 42),Z6978,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z459,(R Z3986 u86 86),Z459,Z459⟩,⟨Z1366,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1366,Z1366⟩,⟨(R u106 Z2393 106),Z6140,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3151 127),(R Z7351 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z605,(R (R Z4224 u20 20) u84 84),Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5221 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6527 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),(R Z7708 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3587,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4572,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2062 104),(R Z5415 u86 86),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2849 127),(R Z6819 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3793,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,Z4820,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5984,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3019 63),Z7035,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4056 u20 20) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1404,(R Z5084 u86 86),Z1404,Z1404⟩,⟨(R Z2478 u40 40),Z6264,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3194,(R Z7451 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R Z4258 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1789,(R (R Z5245 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2668,(R Z6567 u98 98),Z2668,Z2668⟩,⟨Z3327,(R Z7740 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z163,Z3645,Z163,Z163⟩,⟨(R (R Z941 u17 17) u20 20),Z4692,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2104 u42 42),Z5670,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6845 u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3832,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u18 Z1290 18),Z4920,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2341,Z6040,Z2341,Z2341⟩,⟨Z3071,(R Z7108 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4122 u20 20) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1490,Z5171,Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6348,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3227 u94 94),Z7620,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z691,(R Z4304 u86 86),Z691,Z691⟩,⟨(R u104 Z1850 104),(R (R Z5287 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2700,Z6620,Z2700,Z2700⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z702,Z4316,Z702,Z702⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5299 u20 20) u84 84),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u49 Z2719 49),Z6663,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z189,Z3656,Z189,Z189⟩,⟨Z963,Z4712,Z963,Z963⟩,⟨(R u106 Z2112 106),Z5763,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6852,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3854,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u18 Z1297 18),(R (R Z4925 u20 20) u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2347,(R Z6063 u98 98),Z2347,Z2347⟩,⟨Z3093,Z7116,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z545 79),Z4140,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5184,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),Z6428,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3234 63),(R Z7639 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z736 15),Z4400,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5327 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2774 u38 38),Z6719,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1081 18),Z4762,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2189,Z5857,Z2189,Z2189⟩,⟨(R u113 Z2955 113),Z6934,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1330,Z4974,Z1330,Z1330⟩,⟨(R u102 Z2382 102),Z6120,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3115,Z7144,Z3115,Z3115⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4194 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6492,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3258 127),Z7686,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z4482,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R Z5380 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),Z6775,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3756,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1159 88),(R Z4785 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5922,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3002,(R Z6986 u94 94),Z3002,Z3002⟩⟩,⟨⟨Z476,Z4010,Z476,Z476⟩,⟨Z1376,(R (R Z5063 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6160,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),(R Z7424 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4236 u20 20) u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1735 u38 38),(R (R Z5229 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6536 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7722 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z881 18),Z4588,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5495,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2860,Z6827,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3808,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u17 17),Z4879,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨(R u63 Z3037 63),(R Z7071 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4072,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1424,Z5111,Z1424,Z1424⟩,⟨(R u49 Z2509 49),Z6284,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3199,Z7488,Z3199,Z3199⟩⟩,⟨⟨Z669,(R Z4268 u86 86),Z669,Z669⟩,⟨Z1813,(R (R Z5254 u20 20) u84 84),Z1813,Z1813⟩,⟨Z2678,Z6588,Z2678,Z2678⟩,⟨Z3357,Z7773,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z719,Z4340,Z719,Z719⟩,⟨Z1885,(R (R Z5303 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z6672,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3665,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z967 u84 84),Z4728,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,Z5781,Z2135,Z2135⟩,⟨(R u49 Z2921 49),Z6871,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3862,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1301,(R (R Z4933 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2358,Z6079,Z2358,Z2358⟩,⟨(R Z3097 u44 44),(R Z7120 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4160,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1505,Z5188,Z1505,Z1505⟩,⟨(R u113 Z2537 113),(R Z6452 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3239 63),(R Z7643 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z742 79),Z4418,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1959 102),(R Z5336 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2778 u38 38),Z6727,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3721,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1085,Z4767,Z1085,Z1085⟩,⟨(R Z2211 u44 44),Z5865,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2965,Z6942,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1338 u82 82),Z5019,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2386 106),(R Z6127 u94 94),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3124,Z7295,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4202 u20 20) u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5208 u20 20) u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2572 113),(R Z6504 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),(R (R Z7691 u94 94) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z88,Z88⟩,⟨(R u15 Z767 15),Z4498,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2009 104),(R Z5396 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),Z6784,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3761,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1171,(R Z4793 u86 86),Z1171,Z1171⟩,⟨(R u108 Z2274 108),Z5956,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3006,(R Z6991 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R Z483 u42 42),Z4032,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1389 u95 95),(R (R Z5069 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6236,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R Z7435 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4243 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,(R (R Z5233 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2636 113),(R Z6548 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,(R Z7730 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4640,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5547,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6831 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1268,Z4898,Z1268,Z1268⟩,⟨Z2304,Z6019,Z2304,Z2304⟩,⟨(R u127 Z3051 127),Z7080,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,Z4098,Z512,Z512⟩,⟨(R u96 Z1433 96),Z5152,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2515 49),Z6292,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R (R Z7578 u94 94) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z680,(R Z4284 u86 86),Z680,Z680⟩,⟨Z1818,(R (R Z5269 u20 20) u84 84),Z1818,Z1818⟩,⟨Z2690,Z6596,Z2690,Z2690⟩,⟨Z3378,Z7794,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z723 u94 94),Z4360,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1894 u38 38),(R (R Z5307 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z6700,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1048 u17 17),Z4737,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2168 106),Z5785,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2930 49),Z6882,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3868,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u18 Z1305 18),(R Z4938 u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6091,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3106,(R Z7126 u94 94),Z3106,Z3106⟩⟩,⟨⟨Z567,Z4176,Z567,Z567⟩,⟨Z1509,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z6460,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),(R Z7650 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3503,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z747 79),Z4440,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5348 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2787 102),Z6736,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z249,Z3735,Z249,Z249⟩,⟨(R u18 Z1095 18),(R (R Z4772 u20 20) u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u108 Z2218 108),Z5870,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2980,Z6970,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z450 65),Z3980,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z5052,Z1355,Z1355⟩,⟨Z2390,Z6135,Z2390,Z2390⟩,⟨(R u63 Z3136 63),(R Z7333 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z602,(R (R Z4214 u20 20) u84 84),Z602,Z602⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5218 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6520 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),(R (R Z7696 u94 94) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z788 79),Z4512,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5411 u86 86),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2841 127),Z6815,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3765,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1218 88),Z4807,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5968,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u106 Z3011 106),Z7006,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,⟨Z1394,(R Z5074 u86 86),Z1394,Z1394⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6255 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3188,(R Z7443 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4250 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1786,(R (R Z5242 u20 20) u84 84),Z1786,Z1786⟩,⟨Z2658,(R Z6560 u98 98),Z2658,Z2658⟩,⟨Z3324,(R Z7735 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z148,Z3641,Z148,Z148⟩,⟨Z934,Z4680,Z934,Z934⟩,⟨Z2083,Z5577,Z2083,Z2083⟩,⟨Z2886,(R Z6837 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨Z1286,Z4911,Z1286,Z1286⟩,⟨Z2331,Z6028,Z2331,Z2331⟩,⟨(R u127 Z3062 127),Z7104,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4112,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,Z5166,Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6316,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3224,(R Z7587 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z688,(R Z4296 u86 86),Z688,Z688⟩,⟨Z1834,(R (R Z5274 u20 20) u84 84),Z1834,Z1834⟩,⟨(R Z2697 u84 84),Z6608,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3394,Z7850,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z731 15),Z4374,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),(R (R Z5311 u20 20) u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2753,Z6711,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),Z4753,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5828,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2946 113),Z6900,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1311,(R Z4951 u86 86),Z1311,Z1311⟩,⟨Z2378,Z6100,Z2378,Z2378⟩,⟨(R u108 Z3111 108),(R Z7133 u98 98),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z579,Z4188,Z579,Z579⟩,⟨Z1519,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2546 49),Z6480,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),Z7682,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z753 79),Z4460,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1989,(R Z5374 u86 86),Z1989,Z1989⟩,⟨(R u102 Z2796 102),Z6744,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3742,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1153 u24 24),(R (R Z4780 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2229,Z5882,Z2229,Z2229⟩,⟨Z2992,Z6979,Z2992,Z2992⟩⟩,⟨⟨Z460,(R Z3988 u86 86),Z460,Z460⟩,⟨Z1369,(R (R Z5058 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u102 Z2394 102),Z6148,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3152 127),(R Z7358 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4230 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5222 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6528 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3293 127),(R Z7709 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4574,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2063 104),(R Z5416 u86 86),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2850 127),Z6820,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3794,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1236,Z4822,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5988 u94 94),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3023 63),Z7036,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z499,(R Z4058 u86 86),Z499,Z499⟩,⟨Z1410,(R Z5087 u86 86),Z1410,Z1410⟩,⟨(R (R Z2479 u40 40) u44 44),Z6271,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3195,Z7458,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R Z4260 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1791,(R (R Z5246 u20 20) u84 84),Z1791,Z1791⟩,⟨(R Z2670 u20 20),(R Z6568 u98 98),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3328,(R Z7763 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3647,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z943 u17 17),Z4696,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z2105 u42 42),Z5671,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 Z2897 104),(R Z6846 u98 98),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3842,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,(R (R (R Z4921 u20 20) u84 84) u86 86),Z1291,Z1291⟩,⟨Z2342,Z6043,Z2342,Z2342⟩,⟨Z3073,Z7109,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4124 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,Z5179,Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z6408 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3228 u94 94),Z7629,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z692,(R Z4306 u86 86),Z692,Z692⟩,⟨(R u104 Z1851 104),(R (R Z5288 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2706 49),Z6627,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z708,Z4320,Z708,Z708⟩,⟨(R u104 Z1863 104),(R (R Z5300 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2724,Z6664,Z2724,Z2724⟩⟩,⟨⟨(R Z190 u84 84),Z3658,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),Z4716,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2113 106),Z5774,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6854,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 Z383 104),Z3858,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1298,(R (R Z4927 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2348,(R Z6064 u98 98),Z2348,Z2348⟩,⟨(R Z3094 u44 44),Z7117,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4142,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5185,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z6440,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),(R Z7640 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z738 15),Z4404,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5330 u86 86),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2775,(R Z6720 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1082 18),Z4763,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2203,Z5859,Z2203,Z2203⟩,⟨(R u113 Z2956 113),(R Z6935 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4975,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u102 Z2383 102),Z6123,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u108 Z3116 108),Z7169,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4196 u20 20) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6495 u94 94) u98 98),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3260 127),Z7687,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z762 15),Z4484,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),(R Z5381 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),Z6781,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3758,Z284,Z284⟩,⟨(R u88 Z1161 88),(R Z4786 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5930,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u106 Z3003 106),(R Z6988 u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z480,Z4012,Z480,Z480⟩,⟨Z1381,(R (R Z5065 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6163,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z7431,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4238 u20 20) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1736 u42 42),(R (R Z5230 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2633 113),(R Z6539 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7727 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z882 18),Z4628,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5509,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2870,Z6828,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1262,Z4890,Z1262,Z1262⟩,⟨Z2300,Z6007,Z2300,Z2300⟩,⟨(R u127 Z3045 127),(R Z7072 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4076,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u96 Z1426 96),Z5121,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2510 49),Z6287,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,(R Z7567 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z671,(R Z4274 u86 86),Z671,Z671⟩,⟨Z1814,(R (R Z5255 u20 20) u84 84),Z1814,Z1814⟩,⟨Z2681,Z6591,Z2681,Z2681⟩,⟨Z3359,Z7784,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3437,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z720 u94 94),Z4348,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1887,(R (R Z5304 u20 20) u84 84),Z1887,Z1887⟩,⟨(R u113 Z2733 113),Z6692,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,Z3666,Z194,Z194⟩,⟨Z1023,Z4732,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5782,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u49 Z2926 49),Z6878,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3863,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u18 Z1302 18),(R (R Z4934 u20 20) u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2364,Z6080,Z2364,Z2364⟩,⟨(R u108 Z3100 108),(R Z7122 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,Z5189,Z1506,Z1506⟩,⟨(R u113 Z2538 113),(R Z6455 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3241 63),(R Z7644 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨(R u79 Z743 79),Z4420,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1960 102),(R Z5337 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2779 u38 38),Z6728,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1086,(R (R (R Z4768 u20 20) u84 84) u86 86),Z1086,Z1086⟩,⟨(R Z2212 u44 44),Z5867,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2966,Z6943,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5031,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u106 Z2387 106),(R Z6128 u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3125 63),(R Z7296 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z599,(R (R Z4204 u20 20) u84 84),Z599,Z599⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5210 u20 20) u84 84),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6511 u94 94),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u63 Z3266 63),(R (R Z7693 u94 94) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z785 79),Z4504,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2010 104),(R Z5404 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2834 127),Z6790,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R Z1181 u95 95),(R Z4794 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2277 108),Z5959,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u106 Z3007 106),(R Z6992 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4036,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1390 u95 95),(R (R Z5070 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6244,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z7440 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4244 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,(R (R Z5234 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2645,(R Z6555 u98 98),Z2645,Z2645⟩,⟨Z3320,(R Z7731 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4644,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5550,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6833 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3826,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1282,Z4900,Z1282,Z1282⟩,⟨Z2313,Z6020,Z2313,Z2313⟩,⟨(R u127 Z3056 127),(R Z7096 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4100,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 Z1439 96),Z5153,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2516 49),Z6300,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3209,(R Z7584 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z682,(R Z4290 u86 86),Z682,Z682⟩,⟨Z1821,(R (R Z5271 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2694,Z6599,Z2694,Z2694⟩,⟨Z3380,Z7795,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z727 15),Z4364,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),(R (R Z5308 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6703,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3683,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1063,Z4746,Z1063,Z1063⟩,⟨(R u106 Z2169 106),Z5786,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2932 49),Z6886,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3873,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u18 Z1306 18),(R Z4942 u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6092,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u108 Z3107 108),(R Z7127 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z568,Z4178,Z568,Z568⟩,⟨Z1510,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6463,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),(R Z7651 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z748 79),Z4448,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1970 102),(R Z5351 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2790,(R Z6737 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z258,Z3737,Z258,Z258⟩,⟨Z1096,(R (R Z4774 u20 20) u84 84),Z1096,Z1096⟩,⟨(R u108 Z2223 108),Z5871,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2986 u42 42),(R Z6971 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3982 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,Z5053,Z1356,Z1356⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6136,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3138 63),Z7341,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z603,(R (R Z4216 u20 20) u84 84),Z603,Z603⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5219 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6521 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z7702 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3577,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z789 79),Z4558,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5413 u86 86),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2846 127),Z6817,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4816,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5980,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3013,Z7032,Z3013,Z3013⟩⟩,⟨⟨(R u106 Z492 106),Z4052,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1397,(R Z5078 u86 86),Z1397,Z1397⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6256 u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3189,(R Z7444 u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4252 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1787,(R (R Z5243 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2661,(R Z6563 u98 98),Z2661,Z2661⟩,⟨Z3325,(R Z7737 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z152,Z3642,Z152,Z152⟩,⟨(R (R Z939 u17 17) u20 20),Z4684,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2095,Z5583,Z2095,Z2095⟩,⟨(R u88 Z2889 88),(R Z6838 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨Z1287,Z4916,Z1287,Z1287⟩,⟨Z2339,Z6031,Z2339,Z2339⟩,⟨(R u127 Z3063 127),Z7106,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4116,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,Z5167,Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6340,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3225 u94 94),(R Z7596 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z689,(R Z4298 u86 86),Z689,Z689⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5275 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2698 u84 84),Z6615,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z732 15),Z4376,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),(R (R Z5312 u20 20) u84 84),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2757,Z6712,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),Z4754,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5830,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u113 Z2947 113),Z6917,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3877,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1317,Z4956,Z1317,Z1317⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6107,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3112,(R Z7134 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1520,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z6483,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),Z7683,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3524,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u79 Z757 79) u95 95),Z4466,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1990,(R Z5377 u86 86),Z1990,Z1990⟩,⟨(R Z2801 u86 86),Z6745,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z270 u38 38),Z3745,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z4781 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2230,Z5890,Z2230,Z2230⟩,⟨Z2995,Z6980,Z2995,Z2995⟩⟩,⟨⟨Z462,Z3996,Z462,Z462⟩,⟨Z1370,(R (R Z5059 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2401,Z6155,Z2401,Z2401⟩,⟨(R u127 Z3153 127),Z7392,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4231 u20 20) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5223 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6531 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7711 u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4576,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2064 104),(R Z5417 u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2852 127),Z6821,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3795,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1239,Z4825,Z1239,Z1239⟩,⟨(R u108 Z2285 108),(R Z5991 u98 98),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3024 63),Z7056,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4060 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5096,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6272,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3196,Z7484,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),(R Z4262 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,(R (R Z5248 u20 20) u84 84),Z1808,Z1808⟩,⟨(R Z2671 u20 20),Z6572,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3352,(R Z7764 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3649,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z960,Z4700,Z960,Z960⟩,⟨(R Z2107 u42 42),Z5694,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2898 88),(R Z6847 u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3843,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,(R (R Z4922 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2343,Z6052,Z2343,Z2343⟩,⟨Z3082,Z7110,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z539 79),(R Z4128 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1492,Z5180,Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z6412 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3229 u94 94),Z7631,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z693,(R Z4308 u86 86),Z693,Z693⟩,⟨(R u108 Z1852 108),(R (R Z5289 u20 20) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2707 49),Z6628,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z715,Z4324,Z715,Z715⟩,⟨(R u108 Z1864 108),(R (R Z5301 u20 20) u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2727 113),Z6667,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3661,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z965 u84 84),Z4720,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2115 106),Z5775,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2912,Z6855,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z385 88),Z3860,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u18 Z1299 18),(R (R Z4929 u20 20) u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2351,Z6068,Z2351,Z2351⟩,⟨(R Z3095 u44 44),(R (R Z7118 u94 94) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4144,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5186,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),Z6444,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3237 63),(R Z7641 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z739 15),Z4408,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5332 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2776 u38 38),(R Z6721 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1083 18),Z4764,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2204,Z5863,Z2204,Z2204⟩,⟨(R u113 Z2958 113),(R Z6936 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4978,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2384,Z6124,Z2384,Z2384⟩,⟨(R u108 Z3117 108),Z7171,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z593,(R (R Z4198 u20 20) u84 84),Z593,Z593⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7688 u94 94) u98 98),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z763 15),Z4492,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R Z5391 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2820 63),(R Z6782 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3759,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 Z1162 88),(R Z4787 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5942,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3004,(R Z6989 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R Z481 u42 42),Z4020,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1382,(R (R Z5067 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6164,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z7432,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z612,(R (R Z4240 u20 20) u84 84),Z612,Z612⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5231 u20 20) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),(R Z6540 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R Z7728 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z4632,(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5528,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2880 u40 40),(R (R Z6829 u94 94) u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1264,Z4894,Z1264,Z1264⟩,⟨Z2302,Z6008,Z2302,Z2302⟩,⟨(R u127 Z3049 127),Z7074,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4084,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 Z1427 96),Z5128,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2511 49),Z6288,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,(R Z7568 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z677,(R Z4276 u86 86),Z677,Z677⟩,⟨Z1815,(R (R Z5256 u20 20) u84 84),Z1815,Z1815⟩,⟨Z2684,Z6592,Z2684,Z2684⟩,⟨Z3372,Z7791,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z721 u94 94),Z4352,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1892 u38 38),(R (R Z5305 u20 20) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3668,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1025,Z4733,Z1025,Z1025⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5783,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u49 Z2927 49),Z6879,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3864,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u18 Z1303 18),(R (R Z4935 u20 20) u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6087,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3101,(R Z7124 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z562,Z4172,Z562,Z562⟩,⟨Z1507,Z5191,Z1507,Z1507⟩,⟨(R u113 Z2540 113),(R Z6456 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3244 63),(R Z7648 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z744 79),Z4422,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5339 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2781,Z6729,Z2781,Z2781⟩⟩,⟨⟨Z244,Z3724,Z244,Z244⟩,⟨(R u18 Z1093 18),(R (R Z4770 u20 20) u84 84),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2214 u44 44),Z5868,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2969,Z6944,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5047,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u102 Z2388 102),(R Z6131 u98 98),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3127 63),Z7305,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4206 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1659,(R (R Z5212 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2594,(R Z6512 u94 94),Z2594,Z2594⟩,⟨(R u63 Z3267 63),(R (R Z7694 u94 94) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z786 79),Z4508,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z5407 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2837 127),Z6791,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3763,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4795 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u108 Z2278 108),Z5960,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u106 Z3008 106),(R Z6998 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z485 u42 42),Z4040,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1392 u95 95),(R (R Z5071 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨Z3182,(R Z7441 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4246 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R (R Z5237 u20 20) u84 84),Z1783,Z1783⟩,⟨Z2647,(R Z6556 u98 98),Z2647,Z2647⟩,⟨Z3321,(R Z7732 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z139,Z139⟩,⟨(R u18 (R Z889 u17 17) 18),Z4648,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 Z2076 104),Z5561,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6835 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3827,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,(R (R Z4904 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2318,Z6023,Z2318,Z2318⟩,⟨(R u127 Z3057 127),(R Z7097 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4104,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1444 u84 84),Z5155,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2518 49),(R Z6308 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3214,(R Z7585 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z684,(R Z4292 u86 86),Z684,Z684⟩,⟨Z1822,(R (R Z5272 u20 20) u84 84),Z1822,Z1822⟩,⟨(R Z2695 u84 84),Z6600,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3392,Z7813,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z728 15),Z4368,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,(R (R Z5309 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6704,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3684,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1064,Z4747,Z1064,Z1064⟩,⟨(R u106 Z2172 106),Z5788,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2940 113),Z6889,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1307,(R Z4944 u86 86),Z1307,Z1307⟩,⟨(R u106 Z2375 106),Z6095,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u108 Z3109 108),(R Z7128 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z576,Z4180,Z576,Z576⟩,⟨Z1517,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1517,Z1517⟩,⟨(R u49 Z2544 49),Z6471,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),Z7656,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z750 79),Z4452,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5353 u86 86),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u102 Z2791 102),(R Z6738 u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z261,Z3739,Z261,Z261⟩,⟨Z1129,(R (R Z4776 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u108 Z2224 108),Z5872,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2989 u42 42),(R Z6972 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z455,(R (R Z3984 u20 20) u84 84),Z455,Z455⟩,⟨Z1364,Z5056,Z1364,Z1364⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6139,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3140 63),(R (R Z7343 u94 94) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4222 u20 20) u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6524 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),(R Z7703 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4568,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5414 u86 86),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6818 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3774,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4818,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5983,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3018,Z7034,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4054 u20 20) u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1398,(R Z5083 u86 86),Z1398,Z1398⟩,⟨(R Z2477 u44 44),Z6260,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3191,(R Z7450 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z648 79),(R Z4256 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1788,(R (R Z5244 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2664,(R Z6564 u98 98),Z2664,Z2664⟩,⟨Z3326,(R Z7739 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z159,Z3644,Z159,Z159⟩,⟨(R (R Z940 u17 17) u20 20),Z4688,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2096,Z5627,Z2096,Z2096⟩,⟨(R u88 Z2892 88),(R Z6844 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z364,Z3831,Z364,Z364⟩,⟨Z1288,Z4917,Z1288,Z1288⟩,⟨Z2340,Z6032,Z2340,Z2340⟩,⟨Z3068,(R Z7107 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),Z4120,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,Z5168,Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6344,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3226 u94 94),Z7604,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z690,(R Z4300 u86 86),Z690,Z690⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5276 u20 20) u84 84),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2699 u84 84),Z6616,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z734 15),Z4384,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1906 102),(R Z5317 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2764,Z6713,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3699,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),Z4756,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2181 106),Z5853,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2952 113),(R Z6921 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3879,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1318,Z4967,Z1318,Z1318⟩,⟨(R u106 Z2380 106),Z6108,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u108 Z3113 108),(R Z7136 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1524 u32 32),(R (R (R Z5202 u20 20) u84 84) u86 86),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6484,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3255 127),Z7684,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z758,Z4468,Z758,Z758⟩,⟨Z1993,(R Z5378 u86 86),Z1993,Z1993⟩,⟨Z2806,Z6747,Z2806,Z2806⟩⟩,⟨⟨(R Z272 u38 38),Z3746,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1156 88),(R (R Z4782 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2235,(R Z5914 u98 98),Z2235,Z2235⟩,⟨(R u106 Z2997 106),(R (R Z6982 u94 94) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z470,Z4000,Z470,Z470⟩,⟨Z1371,(R (R Z5060 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6156,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R Z7412 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z608,(R (R Z4232 u20 20) u84 84),Z608,Z608⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5225 u20 20) u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),(R Z6532 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R Z7719 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4580,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2065 104),Z5471,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,Z6825,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3799,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1242,Z4841,Z1242,Z1242⟩,⟨(R u108 Z2287 108),(R Z5992 u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3025 63),(R Z7057 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4064,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u96 Z1421 96),Z5102,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6280,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3197,Z7486,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),(R Z4264 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,(R (R Z5250 u20 20) u84 84),Z1809,Z1809⟩,⟨(R Z2672 u20 20),Z6579,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3353,(R Z7766 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3651,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z961,Z4704,Z961,Z961⟩,⟨(R Z2108 u42 42),Z5699,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2900 88),Z6848,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3847,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1293 18),(R (R Z4923 u20 20) u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2344,(R Z6059 u94 94),Z2344,Z2344⟩,⟨Z3086,Z7114,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z543 79),Z4132,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1493,Z5182,Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6416,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3232 63),Z7632,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,(R Z4310 u86 86),Z694,Z694⟩,⟨(R u108 Z1853 108),(R (R Z5290 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2712 49),Z6659,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31537 ok31537)
