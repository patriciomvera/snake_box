import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s26864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886881576763476) (lf 57349) (lf 57349)) (node (lf 12349489300) (lf 8043735284817523802176) (lf 12349489300) (lf 12349489300)) (node (lf 16980386013) (lf 882786896194338836) (lf 16980386013) (lf 16980386013)) (lf 1007711)) (node (node (lf 12013707411) (lf 1134990677303197720) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 8265123246295321624660) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 14764703780) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 120957017735316) (lf 8043708250025619996712) (lf 120957017735316) (lf 120957017735316)) (node (lf 51132727140427) (lf 11140849702) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129722695729) (lf 15570108464) (lf 62129722695729) (lf 62129722695729)) (lf 3391829)) (node (node (lf 31339370061863) (lf 8265096203806836424750) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327135043605) (lf 81372987424776) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 9003002007648207601732) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3408255))) (node (node (node (lf 4764803079) (lf 7084306412609045069848) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925158) (lf 9298167925027583557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 120956211920916) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1958111)) (node (node (lf 1220755) (lf 9150593950447406153752) (lf 1220755) (lf 1220755)) (node (lf 565315) (lf 8855446081551400173658) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 882796791798988838) (lf 132506789404841) (lf 132506789404841)) (lf 3244337)) (node (node (lf 1269903) (lf 9150566937645734903848) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929465358) (lf 122609640030268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 107764488110136) (lf 7852679251) (lf 7852679251)) (lf 3440993)) (node (node (lf 89464347826477860678582280) (lf 7084387493895012302902) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1098995421161226388) (lf 828737101985349640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956283577) (lf 9003056054142271029322) (lf 141303956283577) (lf 141303956283577)) (lf 864783491727163427))) (node (node (node (lf 2751537157) (lf 7895990173451506008088) (lf 2751537157) (lf 2751537157)) (node (lf 12416639145) (lf 1008923970718318668) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 393252) (lf 1876163) (lf 1876163)) (lf 17249050849)) (node (node (lf 14429642899) (lf 819747496258879528) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504854511682) (lf 945830694914506760) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 882806686598234160) (lf 7315742795) (lf 7315742795)) (lf 3506497)) (node (node (lf 12953329817) (lf 8855256906177794457646) (lf 12953329817) (lf 12953329817)) (node (lf 7583965263) (lf 1004418179181199434) (lf 7583965263) (lf 7583965263)) (node (lf 68727329415253) (lf 134152767569976) (lf 68727329415253) (lf 68727329415253)) (lf 3244397)) (node (node (lf 11142328850567662002190) (lf 8265123229802647207990) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 104576584825608357357961242) (lf 9127460872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 9003056058540317540434) (lf 16980599019) (lf 16980599019)) (lf 954870335063883822))) (node (node (node (lf 13892968591) (lf 8043618169236979400728) (lf 13892968591) (lf 13892968591)) (node (lf 136901614182553) (lf 9298113889528636407886) (lf 136901614182553) (lf 136901614182553)) (node (lf 7852564549) (lf 1044942872669356068) (lf 7852564549) (lf 7852564549)) (lf 3211529)) (node (node (lf 828750302635278484) (lf 7822284270745919422504) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13289160840) (lf 12818284580) (lf 13289160840) (lf 13289160840)) (node (lf 7584210991) (lf 1044942872669356080) (lf 7584210991) (lf 7584210991)) (lf 3244363)) (node (node (lf 127005338443943) (lf 8265006131814288850990) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605361344659) (lf 14764728412) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443547861) (lf 909834882237677636) (lf 16443547861) (lf 16443547861)) (lf 3375481)) (node (node (lf 1466419) (lf 9298239979323086733370) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 747678907372978196) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658419772) (lf 981891934036115520)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080980466318344259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16376021140) (lf 9298113881832055013440) (lf 16376021140) (lf 16376021140)) (node (lf 794719) (lf 8560172037099036901396) (lf 794719) (lf 794719)) (lf 115457138689183988937637950)) (node (node (lf 12013756563) (lf 9298086838244058185752) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 9150666041026793046100) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 120953527566372) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 221207) (lf 7896161319033439420456) (lf 221207) (lf 221207)) (node (lf 59929625469003) (lf 1564720) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225898279995991999184944) (lf 1098999263142838320) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3490135)) (node (node (lf 57728185999399) (lf 8265105211006091182126) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510330785989) (lf 882780298319003656) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 127556637229126) (lf 66528306077753) (lf 66528306077753)) (lf 3539327))) (node (node (node (lf 11208302727) (lf 7895963151853741735960) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 954876376337989708) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 9003001981259928535060) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658067577)) (node (node (lf 14295441557) (lf 6715398561528040243240) (lf 14295441557) (lf 14295441557)) (node (lf 1614019) (lf 9150666047623862812768) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 108862791794726) (lf 16175145189) (lf 16175145189)) (lf 3473719)) (node (node (lf 1564823) (lf 9298167911833444024360) (lf 1564823) (lf 1564823)) (node (lf 131405532717199) (lf 13153894463) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 909828285167910968) (lf 16577896691) (lf 16577896691)) (lf 3539297)) (node (node (lf 128105521160329) (lf 8265006136212335362102) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248672278) (lf 1044909887320358920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360888) (lf 15570108496) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 927848736896958504))) (node (node (node (lf 10268778631) (lf 9150368770466037219352) (lf 10268778631) (lf 10268778631)) (node (lf 136902151184567) (lf 1080983764853276748) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990891) (lf 11945787428) (lf 1990891) (lf 1990891)) (lf 17249018049)) (node (node (lf 1253401) (lf 9150404808059149271080) (lf 1253401) (lf 1253401)) (node (lf 14430101703) (lf 990866691188293640) (lf 14430101703) (lf 14430101703)) (node (lf 2056427) (lf 1098979471933243440) (lf 2056427) (lf 2056427)) (lf 3195205)) (node (node (lf 319523) (lf 837765193303277614) (lf 319523) (lf 319523)) (node (lf 7584096337) (lf 1044946171204460618) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250566740) (lf 655420) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3285391)) (node (node (lf 1071961176664227982) (lf 9298239977124063477814) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 1098953083654373384) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 15570141288) (lf 16846315707) (lf 16846315707)) (lf 878307492667850806))) (node (node (node (lf 1225005489071439880) (lf 8043645190834743672856) (lf 1225005489071439880) (lf 1225005489071439880)) (node (lf 94905178124558541550665754) (lf 8265123242996786741326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241477) (lf 111056043720740) (lf 15638241477) (lf 15638241477)) (lf 3440913)) (node (node (lf 6107389979) (lf 8855301938875533361192) (lf 6107389979) (lf 6107389979)) (node (lf 15570862216) (lf 111057050353700) (lf 15570862216) (lf 15570862216)) (node (lf 16175194343) (lf 13556596784) (lf 16175194343) (lf 16175194343)) (lf 3408207)) (node (node (lf 127005875364007) (lf 927837185985052718) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206032956583854226) (lf 15571083368) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 13153992772) (lf 8121147479) (lf 8121147479)) (lf 3506553)) (node (node (lf 12550856883) (lf 981890277923455040) (lf 12550856883) (lf 12550856883)) (node (lf 53332555767885) (lf 909808493555744788) (lf 53332555767885) (lf 53332555767885)) (lf 141304224719069) (lf 1116998268757762112)))) (node (node (node (node (lf 13020315782) (lf 1008923977362178134) (lf 13020315782) (lf 13020315782)) (node (lf 93696104730989123407855638) (lf 9150548936441364922432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 111060607123476) (lf 1843423) (lf 1843423)) (lf 2105567)) (node (node (lf 1220629) (lf 9150539907251877609496) (lf 1220629) (lf 1220629)) (node (lf 96718788228421268288241696) (lf 9150566962934502342742) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243881) (lf 882796790993518630) (lf 62129454243881) (lf 62129454243881)) (lf 3260709)) (node (node (lf 778263) (lf 9298113868637915480104) (lf 778263) (lf 778263)) (node (lf 59929625468997) (lf 7248535600) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279994892218925104) (lf 107764085456946) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473755)) (node (node (lf 57727649128485) (lf 8855419035764380090414) (lf 57727649128485) (lf 57727649128485)) (node (lf 117112149942421) (lf 1044909887320260616) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515448) (lf 13556645962) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 864774695634100248))) (node (node (node (lf 11208417415) (lf 9150341748868272947224) (lf 11208417415) (lf 11208417415)) (node (lf 31339772715033) (lf 1117005965339246668) (lf 31339772715033) (lf 31339772715033)) (node (lf 876645) (lf 909818389160312868) (lf 876645) (lf 876645)) (lf 8658034801)) (node (node (lf 3691192343) (lf 7822203205952626606120) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 107764958093380) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 11140726822) (lf 15638241449) (lf 15638241449)) (lf 3391803)) (node (node (lf 4362346521) (lf 6863008546213539004462) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998050958) (lf 990899676537126980) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 990893079265935416) (lf 16577880275) (lf 16577880275)) (lf 3309923)) (node (node (lf 1044936279962468488) (lf 954863182198439990) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 999917328870719638) (lf 101164197019656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410180968632) (lf 1098999263142838352) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1008913530189774888))) (node (node (node (lf 1171471) (lf 819738700165857304) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 1135030259721961548) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 990893079265738788) (lf 1876069) (lf 1876069)) (lf 9482761497348356702400)) (node (node (lf 10330428900450345598984) (lf 7600896320263237877800) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14430036103) (lf 81370236190740) (lf 14430036103) (lf 14430036103)) (node (lf 13429734148749317144652) (lf 120952453562416) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342661)) (node (node (lf 10773348921001831055364) (lf 8264979110216524578862) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222141603906) (lf 778320) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662549) (lf 14093533244) (lf 16443662549) (lf 16443662549)) (lf 3482023)) (node (node (lf 4362477615) (lf 9150449853951027707962) (lf 4362477615) (lf 4362477615)) (node (lf 9224371956933029675210) (lf 9127690248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 1099005860212736104) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1116999922186387510))) (node (node (node (lf 10035389090458612383752) (lf 9298023787849274884120) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 16845856947) (lf 9150593980134220103758) (lf 16845856947) (lf 16845856947)) (node (lf 7449944167) (lf 111057922768932) (lf 7449944167) (lf 7449944167)) (lf 3195157)) (node (node (lf 12550627475) (lf 954855485617045544) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385855918146) (lf 1826852) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 120952453726256) (lf 16040943791) (lf 16040943791)) (lf 3211601)) (node (node (lf 1035923583082487942) (lf 1080959575597350958) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327672045651) (lf 16376127604) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 1098986069003206724) (lf 16712130791) (lf 16712130791)) (lf 3375485)) (node (node (lf 16308986035) (lf 1135012667535753280) (lf 16308986035) (lf 16308986035)) (node (lf 105181121531399715726983244) (lf 990873288056373268) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 140754468946140) (lf 116561319460940)))) (node (node (node (node (lf 2483200005) (lf 1117024662070427760) (lf 2483200005) (lf 2483200005)) (node (lf 101717107859607) (lf 9150566950839874437184) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1098959680724140052) (lf 1843297) (lf 1843297)) (lf 2056415)) (node (node (lf 1243039678052057092) (lf 8855401009271242670104) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140750441922744) (lf 9298167937122211463254) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196222757368004648) (lf 828753596270444582) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3375401)) (node (node (lf 1319055) (lf 9150548923247225389096) (lf 1319055) (lf 1319055)) (node (lf 44535523139655) (lf 12819251250) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181843694) (lf 882806686598266936) (lf 17181843694) (lf 17181843694)) (lf 3293533)) (node (node (lf 31339370061833) (lf 9298167915131978907694) (lf 31339370061833) (lf 31339370061833)) (node (lf 134704470204565) (lf 7453232278088559411208) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554793) (lf 120959835799626) (lf 136905775554793) (lf 136905775554793)) (lf 1080971123154092056))) (node (node (node (lf 1122313) (lf 7084333434206809341976) (lf 1122313) (lf 1122313)) (node (lf 66524816023593) (lf 1008922871206674508) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 101158828245028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8657969217)) (node (node (lf 10268893319) (lf 9150368779262130241576) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 74773166325768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016041) (lf 11140956198) (lf 16712016041) (lf 16712016041)) (lf 3375425)) (node (node (lf 6510092321) (lf 7822239238048180518958) (lf 6510092321) (lf 6510092321)) (node (lf 62127843434573) (lf 13289119814) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 945857084065988664) (lf 16309182643) (lf 16309182643)) (lf 3228009)) (node (node (lf 1925307) (lf 8265069186607118663734) (lf 1925307) (lf 1925307)) (node (lf 1794139) (lf 8560172030501967134728) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 14093746258) (lf 8389615675) (lf 8389615675)) (lf 819750794189783086))) (node (node (node (lf 647183) (lf 9150404799263056248856) (lf 647183) (lf 647183)) (node (lf 16711622825) (lf 7896161339924160348238) (lf 16711622825) (lf 16711622825)) (node (lf 7047258149) (lf 909834881834975268) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 101715094446217) (lf 8855274917277769089064) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277897) (lf 81371108990996) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 909834881834975280) (lf 1957999) (lf 1957999)) (lf 3260743)) (node (node (lf 30239724216359) (lf 864786791067549742) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605361361107) (lf 14966997074) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114405) (lf 16375513148) (lf 16712114405) (lf 16712114405)) (lf 3277173)) (node (node (lf 62126769446953) (lf 1080966172667117626) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224371956382669815962) (lf 81369229459476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68727329366077) (lf 107215269232704))) (node (node (node (lf 5570207763) (lf 981868287690899480) (lf 5570207763) (lf 5570207763)) (node (lf 532543) (lf 9298276019115222040654) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 127550328799268) (lf 6912794663) (lf 6912794663)) (lf 3375385)) (node (node (lf 1810587) (lf 1080956277062467624) (lf 1810587) (lf 1810587)) (node (lf 119860593516738) (lf 127550328922148) (lf 119860593516738) (lf 119860593516738)) (node (lf 1974385) (lf 14093533232) (lf 1974385) (lf 1974385)) (lf 3162451)) (node (node (lf 26940786663461) (lf 8855364992568851546158) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327135158293) (lf 120953527591004) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 120959433146436) (lf 16577880247) (lf 16577880247)) (lf 3506557)) (node (node (lf 12416606357) (lf 8265069192104676802624) (lf 12416606357) (lf 12416606357)) (node (lf 15101305051) (lf 101165002326036) (lf 15101305051) (lf 15101305051)) (lf 1056887) (lf 138551552344140))))) (node (node (node (node (node (lf 155653) (lf 981901280086278228) (lf 155653) (lf 155653)) (node (lf 16376070322) (lf 8265096213702441074752) (lf 16376070322) (lf 16376070322)) (node (lf 16980353237) (lf 7748515297854340235284) (lf 16980353237) (lf 16980353237)) (lf 974959)) (node (node (lf 14161191059) (lf 7822347312344609701912) (lf 14161191059) (lf 14161191059)) (node (lf 1564859) (lf 8855419056655101018196) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 15570108452) (lf 16040911015) (lf 16040911015)) (lf 3440927)) (node (node (lf 270359) (lf 8265069178910537269288) (lf 270359) (lf 270359)) (node (lf 59928820162635) (lf 105015708942384) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722499121) (lf 884784) (lf 62129722499121) (lf 62129722499121)) (lf 3359063)) (node (node (lf 26940786663433) (lf 8855392014166615818286) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544308438262509879364) (lf 747672307484622856) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 1044942872938086468) (lf 2039929) (lf 2039929)) (lf 3441023))) (node (node (node (lf 4765048839) (lf 756688305382555672) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925142) (lf 9150666030031676768320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450596896) (lf 127553281785876) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1958079)) (node (node (lf 14295408787) (lf 9150666008041444212760) (lf 14295408787) (lf 14295408787)) (node (lf 581699) (lf 9150593986731289870426) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 107763280150566) (lf 16712016103) (lf 16712016103)) (lf 3162419)) (node (node (lf 1564827) (lf 9298140890235679752232) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929432590) (lf 1564732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 8117450199120411656248) (lf 7852679219) (lf 7852679219)) (lf 3473761)) (node (node (lf 101716168335497) (lf 864791189114060854) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098999269653250196) (lf 882780298319101960) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641238713) (lf 14093533264) (lf 136905641238713) (lf 136905641238713)) (lf 864783491928686632))) (node (node (node (lf 2751668233) (lf 8043564126041450856472) (lf 2751668233) (lf 2751668233)) (node (lf 12416639129) (lf 1117010363385823308) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 127550328537124) (lf 1925351) (lf 1925351)) (lf 17249050817)) (node (node (lf 12282159239) (lf 7896026211044618059816) (lf 12282159239) (lf 12282159239)) (node (lf 12027664488512300269574) (lf 12818907144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 101160438923312) (lf 16040943819) (lf 16040943819)) (lf 3522881)) (node (node (lf 15100813465) (lf 9150404811357684154414) (lf 15100813465) (lf 15100813465)) (node (lf 62128917192781) (lf 13557555274) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727597867093) (lf 990893080339775544) (lf 68727597867093) (lf 68727597867093)) (lf 3260781)) (node (node (lf 91277957943850287122137102) (lf 9150593966940080570422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357895706) (lf 990866690986868744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 127558113624156) (lf 16980599003) (lf 16980599003)) (lf 1008913530592428078))) (node (node (node (lf 113261375774854) (lf 864774696439644184) (lf 113261375774854) (lf 113261375774854)) (node (lf 9150449853405433495704) (lf 8265105228598277226574) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7852564517) (lf 107759387836452) (lf 7852564517) (lf 7852564517)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 7896071247040891846696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 127556637982856) (lf 107764957872164) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449960527) (lf 107759387836464) (lf 7449960527) (lf 7449960527)) (lf 3342667)) (node (node (lf 100616656707719) (lf 8855301942174068244526) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056162730178) (lf 14967079004) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 111063828348996) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3408249)) (node (node (lf 11289920815357227327522) (lf 927847081589702720) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398294605) (lf 91269397528596) (lf 51133398294605) (lf 51133398294605)) (lf 114852675792889672658288700) (lf 1008913531800387648)))) (node (node (node (node (lf 1204359) (lf 1080980471888609364) (lf 1204359) (lf 1204359)) (node (lf 16376070292) (lf 8043744292016778559552) (lf 16376070292) (lf 16376070292)) (node (lf 778331) (lf 882786898073387028) (lf 778331) (lf 778331)) (lf 2105595)) (node (node (lf 14161240211) (lf 7896161310237346398232) (lf 14161240211) (lf 14161240211)) (node (lf 35738222010417) (lf 9298239993616737894484) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266164902) (lf 127550597431332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789)) (node (node (lf 221199) (lf 8265096200508301541416) (lf 221199) (lf 221199)) (node (lf 51132727140421) (lf 778288) (lf 51132727140421) (lf 51132727140421)) (node (lf 111225344864161882050265136) (lf 1099005860212703280) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3359067)) (node (node (lf 57727112241161) (lf 8855401021365870575662) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206611) (lf 909801896485879816) (lf 134705007206611) (lf 134705007206611)) (node (lf 70926621024313) (lf 13288439878) (lf 70926621024313) (lf 70926621024313)) (lf 878294296514854936))) (node (node (node (lf 13355786375) (lf 8043537104443686584344) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558569) (lf 981897974504865868) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 1044916484659019796) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658067569)) (node (node (lf 14295441557) (lf 7084333443002902364200) (lf 14295441557) (lf 14295441557)) (node (lf 1630403) (lf 9298240000213807661152) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 909818389563260966) (lf 132506789388457) (lf 132506789388457)) (lf 3506487)) (node (node (lf 1564815) (lf 9150666016837537234984) (lf 1564815) (lf 1564815)) (node (lf 131405532684431) (lf 13154902084) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 111063023042616) (lf 16846332147) (lf 16846332147)) (lf 3162467)) (node (node (lf 101166412513416) (lf 8855301946572114755638) (lf 101166412513416) (lf 101166412513416)) (node (lf 12618104422856248573974) (lf 1098953083654111240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284664) (lf 884816) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 954870334661230632))) (node (node (node (lf 11342520455) (lf 9297942723055982067736) (lf 11342520455) (lf 11342520455)) (node (lf 101717107875993) (lf 1135026961187029068) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925315) (lf 101159096746020) (lf 1925315) (lf 1925315)) (lf 17248952545)) (node (node (lf 31337759285257) (lf 9297978760649094119464) (lf 31337759285257) (lf 31337759285257)) (node (lf 15503843527) (lf 74774039224328) (lf 15503843527) (lf 15503843527)) (node (lf 1925323) (lf 107756703416368) (lf 1925323) (lf 1925323)) (lf 3227973)) (node (node (lf 417827) (lf 7600896323561772761134) (lf 417827) (lf 417827)) (node (lf 12396716473473078771788) (lf 111063493083210) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104933028083) (lf 120952453726268) (lf 139104933028083) (lf 139104933028083)) (lf 3375473)) (node (node (lf 35737416622121) (lf 9298276005921082507318) (lf 35737416622121) (lf 35737416622121)) (node (lf 138003542139083) (lf 115457848393736) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 134155988795496) (lf 16846250203) (lf 16846250203)) (lf 927848737836482614))) (node (node (node (lf 1225023081257484296) (lf 8265006119719660945432) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 11585104751533025091610) (lf 9150566958536455831630) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16443547845) (lf 13556596772) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 1269907) (lf 9150449844055423057960) (lf 1269907) (lf 1269907)) (node (lf 1663051) (lf 115455096930340) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 111057922768944) (lf 16175194319) (lf 16175194319)) (lf 3457359)) (node (node (lf 127005338427527) (lf 954858784151928878) (lf 127005338427527) (lf 127005338427527)) (node (lf 8929206034056095482002) (lf 1564780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 990899676335702084) (lf 8121147447) (lf 8121147447)) (lf 3539321)) (node (node (lf 12282388627) (lf 1008911876090331200) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057749) (lf 81369229557780) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609606975708) (lf 1116999922857476160)))) (node (node (node (node (lf 1409359877) (lf 1135026965952036954) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123407757334) (lf 9298122889031309770816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 9932767252) (lf 1827035) (lf 1827035)) (lf 2105535)) (node (node (lf 1243006692703223812) (lf 9298113859841822457880) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 96718788228421268288176160) (lf 9298140915524447191126) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 62129454227497) (lf 11140464678) (lf 62129454227497) (lf 62129454227497)) (lf 3309861)) (node (node (lf 86441664369572614215221262) (lf 8043744278822639026216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100344827939109294114947140) (lf 134153237332016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753663541480) (lf 115460666966066) (lf 140753663541480) (lf 140753663541480)) (lf 3490139)) (node (node (lf 31338833158153) (lf 9150566940944269787182) (lf 31338833158153) (lf 31338833158153)) (node (lf 134704470319253) (lf 1098953083654012936) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872496543863466164280) (lf 990902974870585418) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 927848735823216664))) (node (node (node (lf 13355901063) (lf 9297915701458217795608) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136297) (lf 1135020364117164108) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 91264834125860) (lf 876647) (lf 876647)) (lf 8658034785)) (node (node (lf 5838675991) (lf 7895990182247599030312) (lf 5838675991) (lf 5838675991)) (node (lf 11953940565911115702338) (lf 12818677855) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16712081641) (lf 91266713518118) (lf 16712081641) (lf 16712081641)) (lf 3178813)) (node (node (lf 6509830169) (lf 7084369475098456277038) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998018190) (lf 1044942878508122180) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 1044936275599687736) (lf 16577880243) (lf 16577880243)) (lf 3342691)) (node (node (lf 127555698237576) (lf 1008906378532192310) (lf 127555698237576) (lf 127555698237576)) (node (lf 1108007568553951382) (lf 8560117987306438590472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615731) (lf 127550597431376) (lf 8389615731) (lf 8389615731)) (lf 1080971124227833896))) (node (node (node (lf 122891) (lf 7822239225953552613400) (lf 122891) (lf 122891)) (node (lf 12953526425) (lf 1117024657037197388) (lf 12953526425) (lf 12953526425)) (node (lf 7315726437) (lf 1044936275599491108) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 10330428900450345582600) (lf 7822257249148155150376) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 127008023109831) (lf 12819005460) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408012) (lf 127550328635440) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3162439)) (node (node (lf 10773348921001831055364) (lf 8855274920576303972398) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410953392339) (lf 1826896) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 14764703804) (lf 139104933028069) (lf 139104933028069)) (lf 3506545)) (node (node (lf 62126769446959) (lf 9298023806540972556346) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191345281055680184474) (lf 134149546344456) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2072701) (lf 1135014320695902262))) (node (node (node (lf 1225023082331373576) (lf 927825091357147160) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 1126004372998078618) (lf 9298167932724164952142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986815079) (lf 115454224498724) (lf 7986815079) (lf 7986815079)) (lf 3277077)) (node (node (lf 14698111123) (lf 963862685006004264) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385788735498) (lf 120959097602084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 127550328799280) (lf 16040911055) (lf 16040911055)) (lf 3244369)) (node (node (lf 1035927981128999046) (lf 1116988373153185838) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132995624981) (lf 16375513183) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 115461874925636) (lf 16712130775) (lf 16712130775)) (lf 3391869)) (node (node (lf 16308920467) (lf 7822347334334842257472) (lf 16308920467) (lf 16308920467)) (node (lf 12839492372788973043788) (lf 1044916484390125588) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 139105000128732) (lf 119859854393420)))) (node (node (node (node (lf 4630683653) (lf 6420223625954293252120) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669479) (lf 9298140903429819285568) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695248) (lf 115458653700116) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2056383)) (node (node (lf 1243039678253408260) (lf 8265123213309972791320) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1153027620231119008) (lf 9150666042126304673878) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044840) (lf 101166210285606) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359023)) (node (node (lf 1564833) (lf 9298122875837170237480) (lf 1564833) (lf 1564833)) (node (lf 61028331806735) (lf 122607492759602) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753663541480) (lf 12348522552) (lf 140753663541480) (lf 140753663541480)) (lf 3318163)) (node (node (lf 57728186064937) (lf 9150666020136072118318) (lf 57728186064937) (lf 57728186064937)) (node (lf 1098999269653364932) (lf 747672310303211528) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775554745) (lf 127556905664586) (lf 136905775554745) (lf 136905775554745)) (lf 1116999920173121560))) (node (node (node (lf 1677795335) (lf 783709903146827800) (lf 1677795335) (lf 1677795335)) (node (lf 66524816023577) (lf 1080980466318344268) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 4026925092) (lf 1892581) (lf 1892581)) (lf 8657838145)) (node (node (lf 12282175639) (lf 9297942731852075089960) (lf 12282175639) (lf 12282175639)) (node (lf 15369674949) (lf 891817738707189768) (lf 15369674949) (lf 15369674949)) (node (lf 9150666052579048063144) (lf 134151559610406) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408193)) (node (node (lf 1319065) (lf 7896026214343152943150) (lf 1319065) (lf 1319065)) (node (lf 5436465229) (lf 13288333382) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056519836713138) (lf 120958627840056) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309929)) (node (node (lf 15704998062) (lf 8855392018564662329398) (lf 15704998062) (lf 15704998062)) (node (lf 51133398278219) (lf 8560181037701221892104) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 134154512400466) (lf 8255332443) (lf 8255332443)) (lf 837765192095219747))) (node (node (node (lf 5301985295) (lf 9297978751853001097240) (lf 5301985295) (lf 5301985295)) (node (lf 16711622809) (lf 8043735292514105196622) (lf 16711622809) (lf 16711622809)) (node (lf 7852630117) (lf 107757508788260) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 101715631349897) (lf 9150422822457658785832) (lf 101715631349897) (lf 101715631349897)) (node (lf 15637995657) (lf 12818186276) (lf 15637995657) (lf 15637995657)) (node (lf 7584211051) (lf 107757508788272) (lf 7584211051) (lf 7584211051)) (lf 3293511)) (node (node (lf 88859811084653856798556166) (lf 7600923345159537033262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410819158163) (lf 115455969452114) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114389) (lf 127550597431356) (lf 16712114389) (lf 16712114389)) (lf 3309941)) (node (node (lf 7583703081) (lf 8855392020763685584954) (lf 7583703081) (lf 7583703081)) (node (lf 1810525) (lf 9932406804) (lf 1810525) (lf 1810525)) (lf 68727329235005) (lf 927848738507571264))) (node (node (node (lf 5570453523) (lf 1008889885857775640) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 8043744303011894837332) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 7248412708) (lf 16040927463) (lf 16040927463)) (lf 3424537)) (node (node (lf 1319061) (lf 1116985074618302504) (lf 1319061) (lf 1319061)) (node (lf 128656686538946) (lf 12818677796) (lf 128656686538946) (lf 128656686538946)) (node (lf 62129856946281) (lf 990907372917112880) (lf 62129856946281) (lf 62129856946281)) (lf 3227987)) (node (node (lf 31338833174565) (lf 9150512897748741242926) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045637) (lf 127550597431391) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 127556503011396) (lf 16577781975) (lf 16577781975)) (lf 3539325)) (node (node (lf 16443187379) (lf 8855365002464456196160) (lf 16443187379) (lf 16443187379)) (node (lf 14832853205) (lf 828743702544842772) (lf 14832853205) (lf 14832853205)) (lf 1056879) (lf 954876383787122766))))) (node (node (node (node (node (lf 286725) (lf 1008922877850550356) (lf 286725) (lf 286725)) (node (lf 134152768077972) (lf 8855392024062220468288) (lf 134152768077972) (lf 134152768077972)) (node (lf 1135030266232520916) (lf 107762072190996) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 974943)) (node (node (lf 12013723795) (lf 8265069170114444247064) (lf 12013723795) (lf 12013723795)) (node (lf 1564855) (lf 9298140914424935563348) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 884772) (lf 16577781959) (lf 16577781959)) (lf 3473695)) (node (node (lf 270351) (lf 8855364989270316662824) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 111063492804656) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129454063665) (lf 16375513136) (lf 62129454063665) (lf 62129454063665)) (lf 3408215)) (node (node (lf 57727649128487) (lf 9150539919346505515054) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544308434414017740820) (lf 74770012209160) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528440393833) (lf 1098986069003436100) (lf 66528440393833) (lf 66528440393833)) (lf 3473791))) (node (node (node (lf 9597689991) (lf 7600815246673852039192) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651826838) (lf 9298239982621621616704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668572) (lf 9932996628) (lf 140752589668572) (lf 140752589668572)) (lf 9445859000902036996286)) (node (node (lf 14295408787) (lf 9298239960631389061144) (lf 14295408787) (lf 14295408787)) (node (lf 614467) (lf 9298167939321234718810) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 8560172046994641551398) (lf 136904835915945) (lf 136904835915945)) (lf 3359031)) (node (node (lf 1826971) (lf 8855446054063609479208) (lf 1826971) (lf 1826971)) (node (lf 131405532717255) (lf 778300) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 882806689282687032) (lf 8255332403) (lf 8255332403)) (lf 3490145)) (node (node (lf 128105521160359) (lf 7600923349557583544374) (lf 128105521160359) (lf 128105521160359)) (node (lf 1761367) (lf 74772159791112) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 115455969345616) (lf 141303956185273) (lf 141303956185273)) (lf 878307491728326696))) (node (node (node (lf 9740061028098481635332) (lf 8264925054926368129048) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16711622839) (lf 1135024762163740748) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 7248150564) (lf 1990887) (lf 1990887)) (lf 17249018097)) (node (node (lf 14429642887) (lf 8264961092519480180776) (lf 14429642887) (lf 14429642887)) (node (lf 12027736546106338197510) (lf 9127583752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958123) (lf 12348489776) (lf 1958123) (lf 1958123)) (lf 3547567)) (node (node (lf 15101075617) (lf 9297978763947629002798) (lf 15101075617) (lf 15101075617)) (node (lf 6510223437) (lf 13556768842) (lf 6510223437) (lf 6510223437)) (node (lf 68727329300565) (lf 1044936275868319800) (lf 68727329300565) (lf 68727329300565)) (lf 3309933)) (node (node (lf 11745419407) (lf 9298167919530025418806) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825607806998102042) (lf 1044909887320621064) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 14764834908) (lf 16980598971) (lf 16980598971)) (lf 1080971124630487086))) (node (node (node (lf 3288457225) (lf 7600923333064909127704) (lf 3288457225) (lf 3288457225)) (node (lf 1531963) (lf 9150548944137946316878) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 1098986069003108388) (lf 6778560549) (lf 6778560549)) (lf 3375377)) (node (node (lf 828750302635278472) (lf 8043645199630836695080) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 127556637982856) (lf 108864469516324) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449731119) (lf 1098986069003108400) (lf 7449731119) (lf 7449731119)) (lf 3391821)) (node (node (lf 127005875314855) (lf 9150449847353957941294) (lf 127005875314855) (lf 127005875314855)) (node (lf 8043744303020015894674) (lf 15570821224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 8560199085085080240196) (lf 2023543) (lf 2023543)) (lf 3424633)) (node (node (lf 11289920813158002606098) (lf 954868679756578880) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605909) (lf 828743699055116308) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792889672121417788) (lf 1080971125838446656)))) (node (node (node (node (lf 1597575) (lf 1117009268907638868) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 8265105220901695832128) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 9002893894868871446548) (lf 778327) (lf 778327)) (lf 2105591)) (node (node (lf 14161436819) (lf 8265096191712208519192) (lf 14161436819) (lf 14161436819)) (node (lf 96716463925156082222497824) (lf 8265123247394833252438) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1908841) (lf 1099005860212703268) (lf 1908841) (lf 1908841)) (lf 3195173)) (node (node (lf 516123) (lf 8855392010868080934952) (lf 516123) (lf 516123)) (node (lf 59928820162629) (lf 1826864) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279995991998988336) (lf 134148204101680) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3391835)) (node (node (lf 31339370061861) (lf 9150548926545760272430) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510330785941) (lf 74772159692808) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515496) (lf 990900776921169990) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 783709901133471768))) (node (node (node (lf 11208351879) (lf 8264898033328603856920) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558553) (lf 1008919572671742028) (lf 35737953558553) (lf 35737953558553)) (node (lf 140752589668512) (lf 828753594659684388) (lf 140752589668512) (lf 140752589668512)) (lf 8658067553)) (node (node (lf 1745045) (lf 783718699239850024) (lf 1745045) (lf 1745045)) (node (lf 1663171) (lf 9298276029010826690656) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 8560199068592405823526) (lf 16712016101) (lf 16712016101)) (lf 3522871)) (node (node (lf 8191210140627507527822) (lf 9298239969427482083368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998051014) (lf 13154115652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 909828287046959160) (lf 16443662547) (lf 16443662547)) (lf 3195235)) (node (node (lf 127555698237606) (lf 9150449851752004452406) (lf 127555698237606) (lf 127555698237606)) (node (lf 135804116164807) (lf 801715505831755784) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521933496) (lf 16375513168) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 963877533915988008))) (node (node (node (lf 11342651529) (lf 6863008534118911098904) (lf 11342651529) (lf 11342651529)) (node (lf 136901614297257) (lf 1080987063388209228) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 101160438923300) (lf 1990851) (lf 1990851)) (lf 17248952513)) (node (node (lf 10330428900450345598996) (lf 7084387486198430908456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13893165191) (lf 81370236092436) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930637) (lf 5369200688) (lf 68727060930637) (lf 68727060930637)) (lf 3260741)) (node (node (lf 1315073083908046852) (lf 7822257252446690033710) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1728595) (lf 111057922941002) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 7248412732) (lf 16712114419) (lf 16712114419)) (lf 3408241)) (node (node (lf 3288719401) (lf 864793388137316410) (lf 3288719401) (lf 3288719401)) (node (lf 138003407855819) (lf 120955406614536) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 16375513196) (lf 16846250171) (lf 16846250171)) (lf 954870335600754742))) (node (node (node (lf 1225023082331226120) (lf 8855301930079440338968) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11585104751532957909018) (lf 9298140911126400680014) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134155989721284) (lf 990902974870536228) (lf 134155989721284) (lf 134155989721284)) (lf 3490065)) (node (node (lf 1532059) (lf 9298023796645367906344) (lf 1532059) (lf 1532059)) (node (lf 50033081294923) (lf 1564708) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194287) (lf 115454224498736) (lf 16175194287) (lf 16175194287)) (lf 3490127)) (node (node (lf 819750800968704134) (lf 963865983540887598) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1744981) (lf 884831) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1044942872669454404) (lf 7986667575) (lf 7986667575)) (lf 3187075)) (node (node (lf 16308953267) (lf 1080969471202000960) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057741) (lf 945837291111579668) (lf 68725987057741) (lf 68725987057741)) (lf 140754468946164) (lf 1135014321366990912)))) (node (node (node (node (lf 2483101701) (lf 1080987068958376032) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957927) (lf 8265123235300205346880) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 1044916484390387732) (lf 1827031) (lf 1827031)) (lf 2056439)) (node (node (lf 1243039678253408274) (lf 8043744270026546003992) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 96718788228421268019740704) (lf 8855446079352376918102) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66528037642281) (lf 1044926379994775590) (lf 66528037642281) (lf 66528037642281)) (lf 3326245)) (node (node (lf 1319067) (lf 8265105207707556298792) (lf 1319067) (lf 1319067)) (node (lf 12249124504285802504266) (lf 122607492366386) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140753663541480) (lf 127555295051826) (lf 140753663541480) (lf 140753663541480)) (lf 3244381)) (node (node (lf 57728185999397) (lf 8855446057362144362542) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206597) (lf 6789149491433807593480) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259417144) (lf 111057922818122) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 954870333587488792))) (node (node (node (lf 13356032135) (lf 6715398552731947221016) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136281) (lf 963886874261880908) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 11140382756) (lf 942183) (lf 942183)) (lf 8658034753)) (node (node (lf 5838921751) (lf 8264925063722461151272) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 666607518017028104) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803241) (lf 120957419880486) (lf 136905372803241) (lf 136905372803241)) (lf 3277117)) (node (node (lf 532513) (lf 819750794793762862) (lf 532513) (lf 532513)) (node (lf 8781650092016033906830) (lf 1044942872669577284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 101162318168120) (lf 16846315731) (lf 16846315731)) (lf 3178857)) (node (node (lf 1532079) (lf 1080963973643862070) (lf 1532079) (lf 1532079)) (node (lf 1108007568553853078) (lf 9127297032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615723) (lf 134148204101712) (lf 8389615723) (lf 8389615723)) (lf 1116999921246863400))) (node (node (node (lf 122887) (lf 8264961083723387158552) (lf 122887) (lf 122887)) (node (lf 16711688377) (lf 1135039055815114828) (lf 16711688377) (lf 16711688377)) (node (lf 7852597349) (lf 5369200676) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 101715094462601) (lf 7896044225443127574568) (lf 101715094462601) (lf 101715094462601)) (node (lf 8486466157489704943750) (lf 9932890132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590604) (lf 7248248880) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3211591)) (node (node (lf 1315106069256880132) (lf 9150422825756193669166) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605092925651) (lf 14094426194) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 15570108476) (lf 139104933028053) (lf 139104933028053)) (lf 3539313)) (node (node (lf 7583703087) (lf 954865381221695546) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029675162) (lf 9003056017858387312648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732084797) (lf 878307492936286266))) (node (node (node (lf 1204243) (lf 954846689524023320) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 9150666037728258162766) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 655396) (lf 7047274567) (lf 7047274567)) (lf 3293461)) (node (node (lf 14698373275) (lf 981877083783921704) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 120952655151140) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 7248412720) (lf 16040911023) (lf 16040911023)) (lf 3293521)) (node (node (lf 1035927981531652230) (lf 7822347324439237607470) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327135158341) (lf 16376389748) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 8117513256112264724548) (lf 16712130743) (lf 16712130743)) (lf 3416479)) (node (node (lf 133603213598867) (lf 7896134310629814681664) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709890978005) (lf 81371108605972) (lf 123709890978005) (lf 123709890978005)) (lf 140754468896988) (lf 131954482479180)))) (node (node (node (node (lf 4630814725) (lf 6715371531134182948888) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418983) (lf 8855446067257749012544) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600452128) (lf 8117513229723985657876) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2023663)) (node (node (lf 10268876947) (lf 9298140881439586730008) (lf 10268876947) (lf 10268876947)) (node (lf 140750441922720) (lf 9298239994716249522262) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860028456) (lf 8560118003799113007142) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506479)) (node (node (lf 1826977) (lf 8265123222106065813544) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 12819300408) (lf 61028197556295) (lf 61028197556295)) (node (lf 17181843688) (lf 7453367412465659838520) (lf 17181843688) (lf 17181843688)) (lf 3375457)) (node (node (lf 57727649128457) (lf 9298239972726016966702) (lf 57727649128457) (lf 57727649128457)) (node (lf 990909030104334484) (lf 91268592222216) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775456441) (lf 13556875338) (lf 136905775456441) (lf 136905775456441)) (lf 878297596123529256))) (node (node (node (lf 2751537159) (lf 7600842268271616311320) (lf 2751537159) (lf 2751537159)) (node (lf 66524279021593) (lf 1117009263874179148) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 107756703318052) (lf 1925349) (lf 1925349)) (lf 17249050873)) (node (node (lf 14429659287) (lf 6863008542915004121128) (lf 14429659287) (lf 14429659287)) (node (lf 125358554259650) (lf 909832137216704520) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925227) (lf 11945787440) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 1581217) (lf 8043600166933097791534) (lf 1581217) (lf 1581217)) (node (lf 62128917192783) (lf 14966898758) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157)) (lf 3342697)) (node (node (lf 1433647) (lf 8043744286519220420662) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 111059801817096) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 990907373990936658) (lf 8255135803) (lf 8255135803)) (lf 837765192699297838))) (node (node (node (lf 11745222791) (lf 7084387477402337886232) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184553) (lf 8265096221399022469198) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315693637) (lf 13153894436) (lf 7315693637) (lf 7315693637)) (lf 3326211)) (node (node (lf 6789122479188201341064) (lf 864783492532666408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15637979273) (lf 6375735332) (lf 15637979273) (lf 15637979273)) (node (lf 7584211047) (lf 13153894448) (lf 7584211047) (lf 7584211047)) (lf 3162443)) (node (node (lf 100617059377319) (lf 7822284274044454305838) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361377491) (lf 122609640243282) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 108864805060676) (lf 16980549861) (lf 16980549861)) (lf 3342709)) (node (node (lf 7583834161) (lf 8043744288718243676218) (lf 7583834161) (lf 7583834161)) (node (lf 53332555817045) (lf 747678905225494548) (lf 53332555817045) (lf 53332555817045)) (lf 68726792364093) (lf 954870336271843392))) (node (node (node (lf 10134659219) (lf 1080947480969445400) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 8265105231896812109908) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 134148203872292) (lf 16577798375) (lf 16577798375)) (lf 3473689)) (node (node (lf 1810593) (lf 1134999473396219944) (lf 1810593) (lf 1810593)) (node (lf 128657491845314) (lf 7248535588) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856913457) (lf 1098993765584617520) (lf 62129856913457) (lf 62129856913457)) (lf 3277139)) (node (node (lf 22542605918217) (lf 7896161322331974303790) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995510293) (lf 7231790284410349322248) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 13154222148) (lf 16577781943) (lf 16577781943)) (lf 3359103)) (node (node (lf 16443138197) (lf 9150512907644345892928) (lf 16443138197) (lf 16443138197)) (node (lf 16980353243) (lf 9932603412) (lf 16980353243) (lf 16980353243)) (lf 1056863) (lf 1008919579315667022))))) (node (node (node (node (node (lf 155655) (lf 1080980466318344227) (lf 155655) (lf 155655)) (node (lf 134152768077972) (lf 9150539929242110165056) (lf 134152768077972) (lf 134152768077972)) (node (lf 1826911) (lf 8117450179329202356244) (lf 1826911) (lf 1826911)) (lf 909407)) (node (node (lf 14161207443) (lf 8855364980474223640600) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 8855446078252865290324) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 16375513124) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 778273) (lf 9298086847040151207976) (lf 778273) (lf 778273)) (node (lf 59928551710789) (lf 115461539381296) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991999184976) (lf 120953527566384) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3424599)) (node (node (lf 31338833174537) (lf 9298113871936450363438) (lf 31338833174537) (lf 31338833174537)) (node (lf 12544308438262509764628) (lf 828737101985251336) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440295481) (lf 13288210502) (lf 66528440295481) (lf 66528440295481)) (lf 3506559))) (node (node (node (lf 10134560903) (lf 7822176175558769311768) (lf 10134560903) (lf 10134560903)) (node (lf 9076653868811560468630) (lf 9298276011418640646208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095008) (lf 134150351650836) (lf 123709958095008) (lf 123709958095008)) (lf 2105473)) (node (node (lf 1253525) (lf 9298275989428408090648) (lf 1253525) (lf 1253525)) (node (lf 680003) (lf 9298239996915272777818) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 882796793678037030) (lf 15638257833) (lf 15638257833)) (lf 3424567)) (node (node (lf 1237135) (lf 9150593959243499175976) (lf 1237135) (lf 1237135)) (node (lf 113813078204559) (lf 909834883244310596) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 108863999754296) (lf 7718199347) (lf 7718199347)) (lf 3514795)) (node (node (lf 128104447402121) (lf 8043645207327418089526) (lf 128104447402121) (lf 128104447402121)) (node (lf 12618104422856248672326) (lf 9127198728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153058410315284712) (lf 14764703824) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 107213658619944))) (node (node (node (lf 92919001325703) (lf 8855220865286147522584) (lf 92919001325703) (lf 92919001325703)) (node (lf 106115288719529) (lf 1008926169741606988) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892547) (lf 134148203610148) (lf 1892547) (lf 1892547)) (lf 17249018081)) (node (node (lf 14429905047) (lf 8855256902879259574312) (lf 14429905047) (lf 14429905047)) (node (lf 12027736550504384708614) (lf 14966390792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 1044936275599491120) (lf 16846250187) (lf 16846250187)) (lf 3178821)) (node (node (lf 303139) (lf 7084387489496965791790) (lf 303139) (lf 303139)) (node (lf 7583965261) (lf 14966931530) (lf 7583965261) (lf 7583965261)) (node (lf 13724936101522781798484) (lf 13153894460) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3342701)) (node (node (lf 16040452263) (lf 9150666024534118629430) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439179) (lf 74774039101448) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 134155183489116) (lf 16846315739) (lf 16846315739)) (lf 1116999921649516590))) (node (node (node (lf 5436219401) (lf 7822284261949826400280) (lf 5436219401) (lf 5436219401)) (node (lf 67624059232307) (lf 9298122896727891165262) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443580645) (lf 13288128548) (lf 16443580645) (lf 16443580645)) (lf 3408145)) (node (node (lf 828750302635262088) (lf 8265006128515753967656) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15570878600) (lf 111063492804644) (lf 15570878600) (lf 15570878600)) (node (lf 16175194347) (lf 111056043720752) (lf 16175194347) (lf 16175194347)) (lf 3359055)) (node (node (lf 100617059360903) (lf 9298023799943902789678) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929188018558074372242) (lf 15570108511) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 945863679390908484) (lf 8121147495) (lf 8121147495)) (lf 3449251)) (node (node (lf 11289920815357025861650) (lf 963875879145537600) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605901) (lf 882786895388868628) (lf 68725718605901) (lf 68725718605901)) (lf 139105067245789) (lf 1116998268757737507)))) (node (node (node (node (lf 1597587) (lf 1135023667417153620) (lf 1597587) (lf 1597587)) (node (lf 31339772796967) (lf 8855401031261475225664) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 909808493958610964) (lf 778319) (lf 778319)) (lf 2105583)) (node (node (lf 7748434236364146507923) (lf 8855392002071987912728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96718788228421268288241712) (lf 8855419057754612645974) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66528037642343) (lf 134148204101668) (lf 66528037642343) (lf 66528037642343)) (lf 3227941)) (node (node (lf 188431) (lf 9150539916047970631720) (lf 188431) (lf 188431)) (node (lf 59929625501773) (lf 120952655151152) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225898279995991730552880) (lf 101167015591986) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3440987)) (node (node (lf 26940786647049) (lf 8265123225404600696878) (lf 26940786647049) (lf 26940786647049)) (node (lf 134704470319301) (lf 9127100424) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950943288) (lf 945866977925791818) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878301993096364056))) (node (node (node (lf 13355835527) (lf 8855193843688383250456) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023607) (lf 1080977167783411788) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 882796790993436708) (lf 843877) (lf 843877)) (lf 8658067521)) (node (node (lf 1237015) (lf 7600842277067709333544) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 9298276037806919712880) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 909818391442309158) (lf 136904835899561) (lf 136904835899561)) (lf 3359035)) (node (node (lf 270361) (lf 9298275998224501112872) (lf 270361) (lf 270361)) (node (lf 999912930287337614) (lf 14966882372) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 12348686392) (lf 16443662515) (lf 16443662515)) (lf 3260771)) (node (node (lf 127554691580040) (lf 9298023804341949300790) (lf 127554691580040) (lf 127554691580040)) (node (lf 1108007568553951430) (lf 828737103596027912) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315186360) (lf 120953527566416) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 981891932425502760))) (node (node (node (lf 92369178402950) (lf 7084369463003828371480) (lf 92369178402950) (lf 92369178402950)) (node (lf 136901614297241) (lf 1117015860944044108) (lf 136901614297241) (lf 136901614297241)) (node (lf 1089999768121016514) (lf 12348489764) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 17248821441)) (node (node (lf 10330428896601853558792) (lf 837761894768394280) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15503909063) (lf 105013292957716) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 491568) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293509)) (node (node (lf 1315106069458231330) (lf 7896044228741662457902) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 50033618231379) (lf 1564752) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549875) (lf 134148203872316) (lf 16980549875) (lf 16980549875)) (lf 3457393)) (node (node (lf 62125695688745) (lf 8855301948771138011194) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410684874907) (lf 127552476479496) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 9003056064037875679324) (lf 16846119099) (lf 16846119099)) (lf 1080971125167358006))) (node (node (node (lf 1225023082331373582) (lf 9150449835259330035736) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 12550824091) (lf 8855446074954330406990) (lf 12550824091) (lf 12550824091)) (node (lf 1892455) (lf 1044946171204288548) (lf 1892455) (lf 1892455)) (lf 3522833)) (node (node (lf 1794203) (lf 927833887450169384) (lf 1794203) (lf 1794203)) (node (lf 58829174317131) (lf 778276) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943823) (lf 655408) (lf 16040943823) (lf 16040943823)) (lf 3178833)) (node (node (lf 1035927981531660455) (lf 1008901980485681198) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132995625029) (lf 1826924) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 107759387934788) (lf 16712130803) (lf 16712130803)) (lf 3219847)) (node (node (lf 12550824083) (lf 1116998268757835840) (lf 12550824083) (lf 12550824083)) (node (lf 68725718556749) (lf 9932505108) (lf 68725718556749) (lf 68725718556749)) (lf 1153060609606975708) (lf 113262784528460)))) (node (node (node (node (lf 4630585349) (lf 1117015865977405536) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669491) (lf 8855419045659984740416) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 81371108868116) (lf 1827023) (lf 1827023)) (lf 2056431)) (node (node (lf 10182981044251920580612) (lf 8265105198911463276568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115624272032) (lf 9150593984532266614870) (lf 106115624272032) (lf 106115624272032)) (node (lf 13282160193960349040680) (lf 1098969576328527910) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162407)) (node (node (lf 1319063) (lf 8855401018067335692328) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 1004413779524010034) (lf 1695823) (lf 1695823)) (node (lf 16175186152) (lf 11946262578) (lf 16175186152) (lf 16175186152)) (lf 3277149)) (node (node (lf 57727112224777) (lf 9150593962542034059310) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330671253) (lf 7231871349203642138632) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710125199416) (lf 115462277578826) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1008913529116033048))) (node (node (node (lf 7305658333200028598407) (lf 6862972505321892069400) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953443865) (lf 981901273039798348) (lf 35737953443865) (lf 35737953443865)) (node (lf 942187) (lf 1044926379994693668) (lf 942187) (lf 942187)) (lf 8657969249)) (node (node (lf 10268893331) (lf 8855220874082240544808) (lf 10268893331) (lf 10268893331)) (node (lf 11953940565910645915652) (lf 105012487553032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 127554489745446) (lf 16175145129) (lf 16175145129)) (lf 3350935)) (node (node (lf 794657) (lf 7600878309163263246382) (lf 794657) (lf 794657)) (node (lf 53331750412365) (lf 107759388057668) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 115461069619256) (lf 16846315699) (lf 16846315699)) (lf 3211625)) (node (node (lf 1925295) (lf 1116992771199696950) (lf 1925295) (lf 1925295)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 120960372670546) (lf 8389615707) (lf 8389615707)) (lf 819750793317302307))) (node (node (node (lf 385039) (lf 8855256894083166552088) (lf 385039) (lf 385039)) (node (lf 12416524441) (lf 1135043453861691468) (lf 12416524441) (lf 12416524441)) (node (lf 7047258181) (lf 491556) (lf 7047258181) (lf 7047258181)) (lf 3252619)) (node (node (lf 88520954912905) (lf 8264979106917989695528) (lf 88520954912905) (lf 88520954912905)) (node (lf 15637995717) (lf 14966489108) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314358860) (lf 134148203708464) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3227975)) (node (node (lf 1368103) (lf 9297996778346138517550) (lf 1368103) (lf 1368103)) (node (lf 118211795902611) (lf 14093639762) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980582645) (lf 884796) (lf 16980582645) (lf 16980582645)) (lf 3178869)) (node (node (lf 4362477609) (lf 1008908577555447866) (lf 4362477609) (lf 4362477609)) (node (lf 9224371956933029609626) (lf 81367081975828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727329366109) (lf 954870335869190202))) (node (node (node (lf 3422724115) (lf 963853888912982040) (lf 3422724115) (lf 3422724115)) (node (lf 173731159212093) (lf 9298239990318203011150) (lf 173731159212093) (lf 173731159212093)) (node (lf 7047274535) (lf 120952453726244) (lf 7047274535) (lf 7047274535)) (lf 3326229)) (node (node (lf 1269909) (lf 1008898681950797864) (lf 1269909) (lf 1269909)) (node (lf 1053962173398212802) (lf 127556167467044) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 134148203872304) (lf 16040714415) (lf 16040714415)) (lf 3342673)) (node (node (lf 1384489) (lf 8265069182209072152622) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 1044956066809110620) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 9002956971651933814852) (lf 16577880279) (lf 16577880279)) (lf 3441021)) (node (node (lf 1089973376620322962) (lf 8043708263219759530048) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103322218715) (lf 1098959680723877908) (lf 139103322218715) (lf 139103322218715)) (lf 1056891) (lf 136352529055820)))) (node (node (node (node (lf 1105927) (lf 6862945483724127797272) (lf 1105927) (lf 1105927)) (node (lf 7010591510958326464662) (lf 9150593972437638709312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 9002956945263654748180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2023615)) (node (node (lf 10268876947) (lf 8855446045267516456984) (lf 10268876947) (lf 10268876947)) (node (lf 1153027620231119008) (lf 9298276023513268551766) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175145191) (lf 7453367402570055188518) (lf 16175145191) (lf 16175145191)) (lf 3211569)) (node (node (lf 1269911) (lf 8855419032465845207080) (lf 1269911) (lf 1269911)) (node (lf 100948774286038799349235726) (lf 14966784056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 882806687403638840) (lf 1990771) (lf 1990771)) (lf 3408225)) (node (node (lf 57728185999369) (lf 9298276001523035996206) (lf 57728185999369) (lf 57728185999369)) (node (lf 1098999269653364884) (lf 8560036922513145774088) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956283625) (lf 990902975944425546) (lf 141303956283625) (lf 141303956283625)) (lf 878301994170105896))) (node (node (node (lf 1677795333) (lf 7822203197156533583896) (lf 1677795333) (lf 1677795333)) (node (lf 12953526455) (lf 1135023662652096588) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 5369102372) (lf 1990885) (lf 1990885)) (lf 17249050865)) (node (node (lf 12282159251) (lf 7084369471799921393704) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 909801897895477256) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 101159096746032) (lf 8255283307) (lf 8255283307)) (lf 3473729)) (node (node (lf 1843361) (lf 8264961095818015064110) (lf 1843361) (lf 1843361)) (node (lf 6510223439) (lf 108858899685446) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867123) (lf 12348915768) (lf 68727597867123) (lf 68727597867123)) (lf 3178861)) (node (node (lf 11142112670088899641358) (lf 8265105215404137693238) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 104576584825608357357961290) (lf 8117477194329896861704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599027) (lf 9003002015344788996178) (lf 16980599027) (lf 16980599027)) (lf 878307492130979886))) (node (node (node (lf 13892706439) (lf 837753098675372056) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184537) (lf 8855392031758801862734) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693605) (lf 990899676335603748) (lf 7315693605) (lf 7315693605)) (lf 3482023)) (node (node (lf 720660063086346376) (lf 7600923341861002149928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15570878660) (lf 122607492284452) (lf 15570878660) (lf 15570878660)) (node (lf 7584211023) (lf 990899676335603760) (lf 7584211023) (lf 7584211023)) (lf 3195211)) (node (node (lf 96218610196615) (lf 7896071250339426730030) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953375891) (lf 14765514844) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549845) (lf 9002902928456405270596) (lf 16980549845) (lf 16980549845)) (lf 3252619)) (node (node (lf 11216124835161333678120) (lf 8265105217603160948794) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332555817037) (lf 7231871355800711905300) (lf 53332555817037) (lf 53332555817037)) (lf 114852675792889672658419804) (lf 963877535526600768))) (node (node (node (lf 10403094675) (lf 1116976278525280280) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 8855401042256591503444) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 14093533220) (lf 15638257863) (lf 15638257863)) (lf 3490073)) (node (node (lf 1810581) (lf 7896134297435675148328) (lf 1810581) (lf 1810581)) (node (lf 44535388921925) (lf 12819152934) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695761) (lf 14764703792) (lf 62129722695761) (lf 62129722695761)) (lf 3375445)) (node (node (lf 57727112241189) (lf 8043735274921919152174) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045589) (lf 666607517010395144) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 134153572876356) (lf 16577650871) (lf 16577650871)) (lf 3383707)) (node (node (lf 16443187349) (lf 9298086860234290741312) (lf 16443187349) (lf 16443187349)) (node (lf 15101305045) (lf 7453367392674450538516) (lf 15101305045) (lf 15101305045)) (lf 1007727) (lf 1080977173353726030))))))
set_option maxRecDepth 524288 in
private def p26864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x120425d4dbf8052013a6c0cc291b020ddc6df48c98542006c04b8e6b056d0d9e29c836690b3232442c4e998c7e17b267ec4150af60b3c1da4bf799ca2fdc1bb8cfc86cf02341b34e97881218ec20f8d0f05253a5615684cb089d09ce14182729d270da41b180c1076923267498237045a2322749c8eb046226b242cc859106208ac4374e919d0604ec08f81009d1f020c1b44e8d801a013a745c00b009d3a2663f836f18b93a1e01481729d0b104c20a8362890f121c241862483cb052c0f24e8382760372740c1d512c939fe157808306cd39f62e282728537190c14d4e7b855e0d9a331c71b0cc51d2e240816e8d371d2c34d4e7980ae070a0e4c287039139de140813d052d39d627a84f1089d10b6325842c9ce7185430585ae9493292452a83e1149939c608a811f01bd39be22e82b88d9f1c6c3674e6d822a047c07246758e3619d2735c6d10cef1adc33b4de189123782734c2810c9e051414d4e678c8617c2732c71d0efe1a6c731c4e104fe075402b81c09cc31dcc3ba874c9cbf190c14e4e5d8c5e0a4272dc4090c6e0d2421045f58bea00b40084e5985420c3422e82b49caf116c00a8e2e9cab170431e86249b0b193c6c245a58b3a169431246a38eda1a8a6c2c411028a10b2632cc6508c6117c6c24c6598c6116c6324e53831e060c6174e51987a05f464840e781ce35bc2308db481cf116c22e8d7081c7038c08b80e69c9f02341b5421184fa08423a0c2790e81393600b82b49c970aac017806105a9392610a8de09c8f35a41888da69c8b03bc17c4e43882a37ac00880eb025938d63bf869a9c671d2c37345c18b8216fc2274e2d99ea0c1c673429f85020a7a715c5c307fa17c2714c4e1039e143a703c4e102b2070a198c41700c20cc26a0c3fd0be5346e20481390e821084687c6c10e4b1c9c392474182720a52330c5bd01d209a2214c41107fe10a232dc4130506173c31245558aaa17ba329c4390ca6135232cc38100ee026232bc2370462268a0a9c45902a51956346876f0cc10996276851880fb114403e8d3d08d2313c6908147003a055468d86930cb61b3c34886590eb21a3c32b874100fa34f42348d210542313c00e84671a8234fc22885d904ca0ae426a8655098234aa132c07d1a7a119c6a084691a4234fc2288441087a0c1c1888d2b1a76195417e8e37078e148469b407d80fa2ec462781971a1e09922d8c48d05c916b62d8860d0b59343e00a8c4e8e6f38e434746978e061dfc33c465587020dec1ba8bf91a7634dc0418441087e0db41ba8e2c8ca71cfc3b6872a80fb313c7198c4f00fa2fe400c8265828e11440a9868f0cae1d0434686550e6e34fc7148d4108a2346c66285d90a02381a03ece2b088238a46a08c4f002201d40a38451087a2c7458f80811a1e148c721814f0d16194c35181e704ca06ec34b8c9b038a03ec03e4697887a38a46a08e2b189e110471a8d21002202046878075028e148c2288e43029e1a2c32986a303ce09940dd81bd0d2e11dc0ad802305b2349a0a7c147029d390e7198c4e9c8313042684e359c6a1a4c32d86cf189e00741508e2b1c5235042288441002239045fc8381056d3906349865b0d9e0a847148d4108a2020c69b8375056d38d671a8c4e9c7f04ec0704e2b8052326c0a48451189e05fc69f8e2b029d38f615a84d51c771b2c71cc75f0e8138ae0148c9b02fe11447154e378bb2151a715c68d0caa1cdc0158d2708ea38ac24b4e299a7e38a4627846b1a4238d600e845102a238ce0c88cc49c531a4c32d86cf189e11ac690801d054211447198bf9056a0c447144e338d26196c3678c4f08d6348400e82a108a238cc6958307056938ce2358d21088210f471a8e3305f938d6627846b1a4200741508451056d38ce1bb837d1a760f1c69b4e318afe031c1114e2f828e0552716cd37078e0da2715c501198938a607f8d3a9c4f118400d838105713896226843f0579388e1bc80790131388623181549c3f15fc06383b29c3b026470dc6910ce71d24339459f8b32167c3124e19816615a406885951c2f19fc39387689c2b13ac28c4e138232045c0e4861d0449384627681c89c1f09f4058856b04261654706c6a50efe1d82704c411085914761568e0889af12040d2821909a700c40b9443189ae10c426945178a2e183c28e4e0b89820c2426a4e0989960bea703c4cf0866125a03ec07f00fa04b26fecdfd0d2d0cc627b83309baf105c27b83348beb03dc07d812d00fa375a2f9c5f30c1617d26ebc01101ee03ec6eb4e058176090c06e4e03882e0cc236dc71b0db53806304850f0efa1d2e3bf874a8dbb1db436e46d38ca61b4a6ffc005000211dc0ad4dfd8eda1cd26fac2a91be937ee1848cde8dfb196437e4df988ea0b126fbc6550e6d1b5632a86d49beb11ac1cc82bc9be71db434b4df1826610241a28043084237be0398ded8e4619ae3a8866a9bd7030406280109bd3030c05f80109bcf02e405b8010853b0a0414e4de58b8603bc1ea4de380ae07440384de1806a05ca149c2790525377e1a186370816015c09b84210cbf1c8c32f866b00dd351628285031a89377607782fc9bb70034223817482a3051c0a84d5b8c26182c07682728f8b1f143f281d50f7d1f160ee81d10f89334e6ad850309fe334a6adccd50a0a356a6ecc02d1baf00c40964dd58176038a6e9c1390521) (q (ReplayFast.packedGroup 6 0x8927a9c61b0be13c2e09f8f0a9ea304fc2164f4f9bbe00427a6cd5917fa0e046a34f4b9bbe013a7a4c2cd065d3b1609c8ec49c5b38b466d4f478e0e1c827a2cf1306413d0e16683329e830b2416f4f3f8e1a1c7a79ec43d05f93cee02c806e9e733bec15b4f378232382279ac63f04c93cce381871d08453b263208ec89e6303ac0084f2f817a0ed2796c0b101a11a1633586849e5700e417240a381d6028c0804f298c1a18542f84f278aee1892792c2ed1e47139419045338a661892790c13d1e3f193414e4f1d89323c6e6fb868c9e331b0439284229e2f13240dd4f15827603926e9c05709c2374a789ce4d00dd3c4602b81d100dd3c3e0f082109e1b1c8c3a7866b0e3a38d40ed805709c238a43b7818b00e13c2e325842a9e1318bc14985e51e0f1d6435d4f05813a0042781c15d044a049c7084f01821609aa77fc4231d76034277ec03902ae06ba77dc6950da13be66f684229def16f417683c29deb0a4472e80d09de737a41124ef18b9e0f62777c34903ba3b12776c0bb044539e626f8e789dd70a4c774cecb00dd3b9e07485bd04d53b9607483c29dc7046409380de9dc300a40b84e079c0e0b1a76fc48102e13b7605980d09db704fc7044ed981de0f5a76bc4df06413b562db83c29da703d42e783d69da30b241974ecf85920ccc288c61d0769142e28885fb0a153b3631c82929d9719b43604ec988021092763c63b05253b1631d82931d3f343c1634e938176038273cc059064139be3a7850e8eab1b0c3aa4e5d8cfe1b02729c4df0a1d394639287529c9b1b9c33241c389ca070a5fbcea117ed38f6038866f0a1d388637e86cc9c2716dc1e04e0f824e0392703c5e51bf31d6438f4def9cb6378e6f680709bbf0094013812c8e670d246f78e5a8227044c3994dd380de1434337c66f0ea910e63a484389a3713ac289485985920ed240ec05900e11e261578e928f0f0a8471e478587be377a3c1ce531ca1107e319841e839f073c703477f84f2346a3bac2351c1d1dce2058e9e8edf09fc73c476d903a21623b3c2791cb91d7e1508e6e8ea30a8472647278c9a146238dc11b1c251c4e1518df88d8b00647104153828e054a32cc01b0cb1155631e8554829b051c0a6429584f20a520e0c27f03810bce15282f2884304d46f142c788121082160c2a30581084e15182c683cf09f4109415b8292056a0e1c27f038506fe13f81be8297052c0f341e38296078a1a8c2791ba50a4613c8290851f09e4147428d84f20a3215ac2a105690ace15082b285730a8415c42c385460b0a162c2a305890a9e15383508787102c1e14321881e0c821dfc40b077d1a0e36286828d871b1436146ad8d8a1ab2337c6c50cdd044e39381128ddb1c9c37646b78e4e1c4a336c7270cd919fe393867e80131adc00446958d6e1a5238cc71b0e311bd638d86f48e9f1d443a746eb8ea21baa383c7670e0d1d663ba87728e1b1dd438647018eea1c02372c7750dc91ac63ba86b08e5f1dfc397465d8efe1972385c77f0e151c0e3bf87028dcf1dfc37346af8efe1aba352c77f0d491d263a487588e2f1d2438b46b58e921ad238ac75f0e291bce3af86f28dc31d7c37046a18ebe1a82378c76f0de11a7e3b7869e8e571db439546f98eda1be2304c7850c111e063c486088efb1e0430447338f0e1822398c7830c111cbe3be860888731cbc21c472d8e5a10e2395c72b08711a2639984388d0f1cc421c41138d0e044a342c68502251a0e34481128d031a0c089465d8d02044a004c65d001105560a3845b02a90e5e1cb8ec084db09ec136426984f609a2135c27b04d50f1620583c48783102c1e043a7881a0e9a1d4c40d07510eae20683aa863f103c18f4323881e0c8a178c2a505e13b0e204841e8837102420d441d88121072751c1391d4510b6208842c85370a0414d4e7d850639f2747c2af1d1d39262448e489cb704dc72d47418c761d02722c2ad1c89393e29c8e4e9c4f0a847134429827e10a2330c27b0cc138461438e109bcb0ff46f24335882e0cd215ec2ad05790f4620983d09d830aa415e42f9855a0be217bc2ad05ed0cbe20b832e865b105c1964333882e0cca110c285044108961428224844f0a141134363855e0d8a1b5c2af06d50d961578364876f10541db43b5882a0ed21d9c4150765087e142821e84470a1411142d585560b5217dc2ad05f50bf615682fc86d30abc1b443af882a0eba1d8c41507610a661408298852f0a0414b43d988260f621eac41307a90f4e20983d287af104c1eb4ddd855a3772213c411084d10962088424885710442154ea985563aa2752c24f1d493a161578e849d7f04f472f4e1f882a387a718c2851c613af60668ebb8e4219ee3b3867a9d73006c03c8e6b813239ac15b47098e4e1c22353c7670d4d3ade016812c9d6b13b428a4eb3856e1b3c3ad46999c6a1a62758c13d05393abe0a0829c9d5b19d43ad4eab805200d41724ea9806a122416a4ea780ba004215bc2a1056d3a9614285750176088a751c4090c76107a750cea106f20dd46024ea198360e046b94367855e0d9a5f1cca307022f8a67ec0bd19f935d61bc8d749d2f04e474b4e9f81d216f41a783c0884710242114e9d89d2139c22748bf881218cc20f858d109f1c843b2c7670ec9207642788bf104208bc40e48bf847608d445f484f847a08cc11c884e9d37) (ReplayFast.packedGroup 6 0xa54589c6c30ed51d0e3a48742960f18d414a4afb887a11242b14abb95da2aec2328b2a959f0ae471d84d095772bec5698acf16563fdc55d837716a92aee0a9801d15752b3e5958afb159e2b4c58e8ff703f600745b88b551c6e0542567c15302f22b3c0a98179160e2c4c0fd8b02960f054c0bc801d1fee38bc5838e378d262cce33a8e2295ff0de42908e3695f73ce42248af295ef08bc11d8834957705ec55d4af385060a1c0dd4ae5860e3fb239bc14f0e6e1342570c505092d2b6e23a8496958707540ee8838956f14b473d46db8bba4022103cae502a1054e57f8285050e081c0a9874b034e1b6c57b8b2b1586007400b8ab695870a14143874b05022b0c56d8ae1051603fc579895903aa12dc4f64af395e60c4457d4ac39612119414282870e9605dc0a886910d6a1a4c3678b33050a0a1c3a581a715852cce15b875116660a2c5914b33964609dc1f780ff16bd2bde36d8b2b050a0a1c3a581a7090205d400f817715da2b4c57b80cb15852bde00e846502a21a4c331804515852b8e00e8aba8db70a14143874b034a2c72343c6db0d0d054e103815315ee116422b8ae295ef2ccc2328af682a72bfc1038152a02b0074802500d8da21a547174fe78e7a3d1634a814e9e730a0c1428e41810207da59cc0b31f362c1670b80cc95cf07740ea895c957b14b404183931cf52aee79c8150949329240ba473983ee11240dd415396ca054c39c8b2b16d62b9c8058aba8c37186c7174abb803a2aec55e8fe702ee2c1255dd015050a0a1c237847502ea00a455d4ae7860e00747178ae58d261b3c15a473982a640545718ab715ca2bec7f3847502ee2b6c28084970e7238e48058ae7060e39020a9c283050a0a1c0a9817702de292622181ba82a72ce45768b2b1492054c3a84a49802a29220a9c01516d60c34183815308ea008434586930d1a1b4c3318df70e26011424b812f00b2140427d8f44a0170a0c1438f57899606ea582c1510d1a2c146fb8b4f8a02125a524d00d0da1081e1038287050610f40dd461f9eae126230dcf1b092d081e805820715fe188c309811b15863f9c16e81a316123b045b2804d1c122d3c28d861f0abe14141ca861b14922d7a807c1dd03aa256230fc6130c3e169c1428281163a403c808c87f0dfb1bf44db500d8d2a054a805cb4f00ce2c2278ec70907551bf6116823513dd081e1038afe8db31bf436c4b4b88b23c740a94b39a02a2ce232ac01502a5081e5a78ec1202a0a0c14282872016403432a82f90c3640443a58481034a05d400582fb089207dc103461b8c36048c1c7839507a9195632a8b4aa02b0a141439013891200d40ba4655a01a402c09482850c3e0a1c1ca838907663aa4808874b05ba12040d28175003e2dc45618ad3163a2bb40658654a023184c08d8e092016187c2d382e71fce068c7ca900f963a2dc42c48b64a01b402c30d8123072e0e441ea82f916972d7c18783011695402e311812b050a0a1c19982cb059a05d2804c45f1c5e1cdc705500788d20e5a802cf391c5d400e23a82c0a0030f1c17e4ff988d63fe27ffc6ab0cfe03327fec933046a20e27fdc52d0ac53fe61ca8ec09fef0a0c1428ff5811a14e40fb4ff388d23b027f8ca23046a26aa7f7c4531fdb140426842138042084a072c04d01c9025e00c80971c3605427f5c7490d213fa62968e8e9fcf0a141438fe5805205b27bcc4e11ef13f8e13d85b90e5d3f8635286b89dd718e409a81dd1dd53f7e77d81508a6f191425a85148a6714dc29945e58b7217927eec01902991e160ea87849fb707240db8161089d3c8e02d8f229fb302f406f4fd78c6616427eac60d0c3a14527e9c56901660eaa7b9c13700b23dcc2114fd182820a5a32ac0150326118c022865502a13f3e07a85cf07a937e63168df89f9b191c2d54fcb87fe3f2632384249f8f3b2c14a42698b7209a27e2c3df05da0cdc6c94fc3826e0cfc79d4fc18ada02d40f34fbf816615a41d44fbd899a208a7ddc1e10a7a08227dcc19318853ede23282b69f6b192414f4cc79f6a3edc629818f198d3ede0ce819718713ed65d08bb303222e1a7d9c7210e461d943a785950c06141a7d8c4231f4a1ab635687289f5f08fc14b4fad9bd200440f582229f570724307829c9f5307bc1394fa79bd60ed2045c23501153e9611a80b11f4715ac0f34fa18a8622fa729c4951ca53e7e06383b69f3b04cc0684f9b8ad21642045c0b11f31021e045808702593e663198eff82663bfa7cbc13f07fe109a7cac345067629c27c9c28301da04b27a1c05f09d63d0a7c8c33f13f93e3e1f58e969f1b02a406f429b827a094414d4f8b89ee018419946b18d621aea763c1391d8d3e262de8ee49f0f12dc28b4aa995520d141a48a5295532aa41a38a4e9f0b04d473186391c6a1ae414a4f8380ba059c0e446858d0a01ba7c0c1371df201c27bfc35307653d9e27b8f669efb193c2154f7b8b6e17927bcc1d50a193dde33f86aa9eeb18542bc857f1cfe0f527b9c3211ee31bac3914f6f818e0ed26fccec31bf2178a7b6c05900ae25ea703c62d1c0d3dae75381c89ed30abc15683d29ecf01840e44f6581da04027b1c10f00e13d8672680709ebf182c30783d70242380a7aac247053e18343078f549ebb02f442c4f5b84f61abc32e8269015e07841114f5982420f5a7abcdf70e593d560ae81c9024e))) (q (q (ReplayFast.packedGroup 6 0x453e1768d9ca29b0abc15583aea297031c1138e1f1eab0abc29c844e8a23045c288471b848e3d540ae871aa29312e42d7514784a20a628a2c1ed044542fe0f68eec8bf3064462743c18b7a03a41e04597a17e06440bc8cb68b27165c2fc8592a28715a42ca514186aa0eba849d0930332331a899d13312cd44fe0a1842ca26f18b489b513d84ae06ca89dc2750b72150c2f1513980c604b289bc3ed0835440e1da9103075d44d61ec811f076d44ce4b2854312b942c611d90b0a26306440bc8b9ea25f02cc77fc62d1dfd44b603c9056a257063c6415129833a060c0c78c36a23b090488e512787fa3b623b1c7630b212c165828590a24b25cc19d897aa247448c4b7833b12ed448e19f834512d144863198422a23f0d341db4145828a10b288ec1e91c61446e0638226a23310641a2908e816b02d41d451178086022a77ecefd011544560ae81aca22702c4318808b1f3a141433f876918d9444631683eb1d85443e335806aa21b04541ea510b869e0ea2884c23b045a271a34bc69701a1441e120820aa20b02c411a90e918d9440e0608368a2030afc7b750ff82ba09040d650fd85da247a87dc1e91cf92ee6630818f177143de87b819d03222e3287cc0b1211543de63c818f17893a7e31d8e9f06a143d63198fb08ec71d643b14fb182663ec2879c637084543c631b841aa1df15ac11a8594a1db0aec2b0846ca1d72f3c2808bd0a1d3385c06850e78c6643960688e170b21438e0638224a1c3094473450df803a0542103c01d040d43766f6806a804711e4011469f8d3e1a340a850db8e1a1aea80cc70b1ded034e30b860f2031033e0698103019d436611989aaa1af23a411788c6a1ab066c0c08c369deb18d477a4d459a8a34d42808d32a1a324148688924a1a708f44364c89905e23a411688c698bf317c6388c63060a3222868c33711f1433e01a8170a19b2e0c0c28b90a1972e3c0c18c349bfb37f424b4fe18c6a04c47f050c98ad640b2862c63306463dc421150c3a18a430a863cda90a0236aa862c5050a0630aa861cc170a02305281cc29120721af2860c60f0c3a16ba089c56b0162044a85fcc83030a30d285ec029004e089a85dc6330266108a85cc0b11dfd42de0a18e089fc33e947f082909deb04c477a50b59906140464250b380720342858c13121553af675e8422a15f04e485550ad9d46343c1a850ab8c763c641a850a98c1e18742d34c6d8ad6165262fcc6d18be0c2462c4c6d860e0c4463650a7909e108a852c0ed04e5428e391874f0a0d426e2b586a5213542860598efe9fdf10cc7f7509f88ee125c39a873b1be61b3c6ff82b4a13b13043c3509b8ec2164284cc43f0876085480e800b03ed3f6e075808e8e6f117c39b4e859cea3f6a6e9c1d51ba51e2674287888f0f11743c3502d8c5240b212fc30704bd3dce19f8f728cbf04dc32f500b88ca402a7c2c01902a13c960ee8f849e23016c7924ef781d23bda777c1351e21107e09b8eee84ff102420f41cf84fe073a84ac465212941fe061907ea12f13ac19943518c760d427f4c3931fd137962098de4a12b007415a4ead86f23ab2849ccc7212306340cd8b90a11f23bc19f88f69edf15fc7b7508d88f611f4312508787f6421a845c56b042142261638f710645421e1a9908581de0f52841c13f084d3e3609d8f8c8a77187430b853b1d394206017812ca0ff058c1124fb98332067c7dc507d80ee415a0adc47702b541ee0fc81008e2b04c406646fb8e2a1bea83cc409081a2a5a83bc4cb07fa0bf283ac4ef089d41ce30b8e028cbf075402b83490cbe396a3bfc63b0efd41c602c834109be0c8a7bec1451ef941be2978562a0170074805506d8c1e185c2f5506b8c7a169a0a0c649028141a61ef8e5aa0cf156c2d6506589be40c2831c22f045a2282830c6331f35417e1818319145d3ab600c8eac9e6718cc0998f331f7d41761f08880a0b714b41b5505983b601c22d8c2bf0b61415e00c8e1d02a1415652f833f150d414e19c8902a0a30db4760504f86da41362358ec0a09711640c8902315c13fae7f58150a093068c74346c586de0c143624ae188b206445704733826e1cca567c38b159d411e09c863b052a343c75150458cf21c0c1d550439ca21432820c7650e613ab62908ead1c4540fe42785948cb319dc32c503d847a386281dc413082e0be281cc7650b2940ce0ee9032a06f3c1c2f04fdf882a104c14f42b9803a3f7c15c4ead9d5a151a81ac0ad020140ce31c84df026a0d04737ce6f052940c631b83491cb640be728850e9cdf39bc35f4e4f9e0e178a567c52d1d0914960418364853f0abc727425f89821174567414b8a4a16e40a541418282097c14f502d88120fac2a1841f109e1642815c6450b5d008e011815aa053120480e50278b860f42362c3bb146d051e0a386c4a04b132c17e50239e360542810c19d188d407e07783d88cab065c32a4b3395fe2ccc3ad501d842a05ca80dc475093140662ae85ec9f3f15fc7cf501785aa00ac1745005878e3a3a55dcaed1656401455d50158c6a0a445898590a00b119400e836d200940360f286a30d15402e80682b895e7119480a4ae588ca00747174abb95da2aec5958201041200742328e2f0d1e38e48058af3097a10f42248b6b202e174c2b185a316122d0c5728b64a02f13541838b42a01318d47f6c5911c6f) (ReplayFast.packedGroup 6 0x23dc19e88ee98a71d542844c379d9a30b63aa919c976744a489890cc97072e0c1314b9f904623ec11d88dc972b1db466248c980f20ddc4644b9195ca3bec84a4b8784162e0e10a8208831717b47fc85f0831311646e8417d82fa062c5c88b8303122e1a0c5c18b032a05ec5cf418b972a2eca0bec17d033e061c0c98c3682fb05f4616818b18a505f60cb817d1939117622e84571915477e22c845f08ca360a657c2ff195d31a663d830718d12e560bf8b9497db05fc5a54be999ba34141c08bee97532ea40ca8b848d8b2fa45f88be70d8a2fb28eec5210a8d476e5d38c9302fa31028ecc4951839475e5d38d010316324a8eacba71882065c68051d39762313c0be8c9a9933034c2a78e9c98672f0463a817d19612e6e64c8c3317362e32619c187032630ca64ccc99189a05f45d74b9b82f62e6a8e8cbdb0196313a8e5cdcd06ea36e28e4c53923952df600c8b7ca38311746324cd986060c3466c50ab8c2e418e30785f0960b08d45824c1d8c6a42ac14a49c3a0c6270c11d8854980f30741ba8c06a36f18e414a51a988ca081a8cfc22f047621428cec6390a19464667f8cdd19d21b1467c4e519ca2142a78ccf190e81462e6628d010b1234128c3d04308393b1e09c863b0846343c76345098c7214227f6c6350b0615ac8318fec874f15a41d3513d85560aa41705121811a0e82887c6e50e3d270e83189c2a1d30fb416350a78c66429c83049a5934a07748e44df98a860fac6fc50b387f21092855cb130b253dce05990e91f353bf61a68e1e8f8702440664623899a179223dc60f1db611ea2eac3f91db111ee23d85d50c1e3ac43e18623048246da75bc55103e60822311ceb70baa183c75887c308f6012c3118115233a00423e1c7c303a21f8a75bc47b035e44948c34ddb8cee1cf2636c63523512b9e19d8a6e934f02c43ba8c6d02ae1da485981ae8c4746dc12086230c42465c076919d0022377c0d7918b1d6d24de5738937140926968e481d1133924de0e889828bab183c8a391c10ba91f1e09b91208bab11ec89e84eb126e175409b87c70c66108c391866b134a00e40d949a5826e01ac887805900ae256c11d883c926f0d1419f896903a2278a2eac2570f8e44f423d84eb045204dc31984230e4619ac8878039035e1c7437384e705f6102426c82412322376c8cf802d239e175449b89a504fa15ac77e872f10e216dc43449a5934624cc4d28f11134d24de31186170c4203bc1eb80fd0259175609b863308461c8c335910f007206bc8cf87210eca1c7420484d904f2074485589370ad63bf439785910baa212a49bc6170c42136449a8945126e09d47b9893105da03b47c9893d01fa0f5a887c13700d6443c02c80571079471609c8422a27b44f48e0c47b1ed944f630791472279443e31984231f321c8c087910ea27b11ec89e87c5236f18748cc81b3035a00a48c3513d95861f1c23d91bf04823bf47c84fb18eb2177a7c8d1c503ba470277ec6331dfa3ec23e3c47b0f8e3db6026913c9d6f188c310919f1d6e05d23e3c60f228e46dc30791471d0213ac7c8860f228e3a043e391cf23a218b42758f6d026611ec21187230cd601ac01c81af2322449601a82e69f233e440e89124a1bb437416351d1933e074451351cf8c2e463c0698e9ca07f18cc81f51cd85923dba8e5c08d06d147168e289aa88f7183c8a3847aa377029c105518583d24614139447b896e1f14258847b2375472651281d512cd40e62b5822f207142ce33f90b2a38f0d241a289eca377185c26291baa38b075449948618b6e16e443051c38c5a42223e3c7eb03a21f1a8e0c1d1128146fe1a28349237b25c40e889eca37706ec852844ea37325642668966a36b46e40ea81d1141d46ce8d981dd236946e64af81dd131546de43781d1109146ce50e81d113293a067408a2303a2266a740c1dd1d012b0e56191b2a36b07544b051b390da0744423489f908a075444f51418c3a450483a51b1853a04548d051af9ad236ac1838d90a35b0b3401b51939782464c69751ab9ad236ac63a845d040d44d630b861d22691cde2608736a35318a4510426784ce1cba8d3c01d003230128d2c6350521468e3198635143940e631a9038a343185c1399196a213215c117886c9fe344247f8519f8062461a863d0c70a0a140c6e4519d8c2e3ea48cb519b899a27ba8ccd07f1f59465e26281baa32b0c3410351938196304a8c8c1af036609048c34c0f981e305c1838c00a31f153c74c4fa7a29a3e9a12fc01d04bd32a623b8ca8a30714bc8c1518d9b2235a46d186c51b4d462e23d8483035d462619e834312d1461e31186170c42183c24381749d2304ec05382571d2204040238f30a30b047c11151839eaa0e8219bc7e30fb20cdc3ed51818c520fb4761517f8e121b028bec543160945ee11a823b135542960f890a4a2af0fec8ab503fa24215a481f5017a02e0b7a8bccc7502f232c28bbc2551cd145d637686c0a2e7094c73450bf848642fa8b8c137067e108a8b7c18f17392c16058856b160945b61118221018605c21aac355076545ae05380e2a2d3155c2d54ebb9d763b0a8b3c0ed22cb07a41395163909e164a8b0c6170c1e17b28afc47b097545061649140a0eb13cc83a515d8a7a0e828adc1f104e5456631485430b21455e1ac9084a2ab14046be515385f635928a8c0ed1cf9)) (q (ReplayFast.packedGroup 6 0x185c09083d8958310342048a95157f10342048a6d868e2902535c32d065e185c7ac4a6581ea3bc236cc40f081a1b6252cc34714fd1d5e5218a450a8628d21f8c40f08160fc23a8d1350659172e2e385cb089d1be623183710bb64772379c34715291b6652c8a650a86299a153c021054e1b6416146ef8c3a0c941db43f194d6150c536434b96da2afc00b86f307e20d2c5b0838916590d2e27f840f08120c3c1a586ef0da61d421f8cb7316da2afc59683f10df22d82379cb7316da2afc3798b2d0eae2d841f8c30f07e22d5a3abc6f30df32db400b8b7316ae0e5c56a8379054e1be43ab8aff16491bce5b68abf002e2cb4379830f16c20e261c48ec08de72db455f8b2d0de60b6456246f396da1bcc5774abf89fe0c343658aee9573017c0084ab5891a0b9a38bc40f081610342048a8d059229a237bc1bd20251bce27f840f08120d2c7a386f6802f005c5b986f30e2d1d7e32285128b4f19142d346f388a210f42348b6d0de62c2a3a8d00316751bce27f851715de0644379840f08120d2c187830316c22d1417e900107f62d5c1fc80ff150e0de456a473b8a0a2c4238bc01708d22d9a37dc3f921051bce379814e802f005c59646f5881e102c204850506961bbc37a86dd0e760bc42198ae0803f103c204830d09fe0d2a00bcb73087e007c37d86c70da21c5c36e8695002e2b2c55c830d246a00743af8abf15820f1c56681471569005e36386dd087a114400b8e2115a20c3491a875115d6400457447518da21a5457246fb88a22b2400b87511c42396437d4ac995962ae400e8e588e2f1b3438b8add15962b24186837b15b12b7656e837b16c12b76366871715a20c3456c8067161d2b460338b10803f007c5b94acd871a3a3a00fc01f061a2b34363909515dd2b3637c8acd06ea0a9a566c01f061a1b7491a843f08a22b3456e82b315a21b3256ec36d06f62d845ab900516892b4638b8ad916c22d5c5a2838d20092b3600f830d081e10245688acd1c4e1b24378834b0a062b7256cc40b081248ea568c01f061a1b2c28190950da21a540a38ad0803f114457e801d1c421bec84a86c70da21a543698b5b003e2cfc0a38ad8967f1104919401f881e103400f802b05862cfa37dc30b0df538861ba8e208df70bfc37d4e21856e388415346fb887a2de45a6900116b50a9e205840d0a420a9a1f8c40b081a14841b883f10df60a9a1f8c40b0812175c1b883f08ebf102c20683750a4248e43af523b8bae0fc291cce21054d48de1868b6ca46b103c20584c105e1400e207840d200548ce04180108de71bcc34746cb881e102436552318a4e0792917c64305313d1e34a8654875743cc7a383aaa45b18dc1634e9f82723a7a81ec12f008640f2915c143084d37666ec8174a1e3165c87852298af60ed270cc12f00863862365d0950d960d2a34fc69f03bd489e24081728d971bcc36552258a5614a43124b1f8b6e0f942ef49df81423a9a0e1ca9904ea277a02dc05b03852c7658f8b1d0259488e27281590edd48862b8856f089d397611b8e5ca43f0afc7c5521d897209640d9521b8c92095414c521989be0d04286520f826a483a752c0bb028615d4752824f01c207f47e645a78ae6169a90bc573242b0b2442c9213824e0cca908c1350086075c907cfc700e148360ee91b69bb7376c04c4e5d8086075c7ce8e5d0e81482e05985690c6a0a5435e867b0e0e1d9438a8fbf06f21642904c2c905cd481672e91b68d37128c34d4e298c6e481234dc4ad0b81073e24a863100ae38a434d81cea40f18c41a492050e421c8c3b2874f0b1a180c2875205826e0d24211520384761d02900c3e9208d47fe2b983b486c30d841ec51fda3fa22dc0e888e8a3fb07740ea88aaa3f7191c215505b80223a9c01481c89b9f23ac0ee892a993b05e40c68c9c986f04d461b4dc18746416c1ce4da1826a0a4a1ddcda11b9e0eec6e051f99f8e01ba8fbc0bb01b9386e00c81510127386c04951f5826a30728f9c52d06c547c609a806b1d960a428f7c20b040214bc0fb4cfb86823baa5f8ccdf19f60ddc5f851ed880617ca8f5c49f095217028f4c60b0c2a169a8f3c5570be53c6609c8f188957185c30585188943128425585c08137050c04ac6471c11000e04d80030129479617684df0c5613341f385b70a0e1d4c35b86ed0786478e08583209f533d5c7d48010a3c308dc1158854a34718dc3168a249d5b0e045794c6d88c63ab257fc45b15fd1176232845c8aef18cc63643558aee0d528c7c631234516fe2df918ea28b15e48a250f9846a43e285fc579217d455e2e39156a14b172485251278b86449a871c57f21c5433e24490ce9ba337448f191e113dd478e1158239136d478611989a2a3af08dc11c8890a33b34bc1818d2a973f2e7c8eb919d13dd475e11c823d10c534761818d1ca33b08dc43f44c3875e0f1c88142f789860bda8c3cc75196205fc6d45131987e2bcc66d50f1988234040bf8c92a1a3185c30e83b720a7047c1ea50438686410a759c01b003a2f622a4c46100360e04759854899174344645834320a5228611c88a0a08718dc82190f0a25334f40c28c9aa19b12542b5858e8907120c0b74c5398a646da851c9a9046221aa77dc637230d2ece5d991d6985b30b48db4cbb8c6e428c1634be397c632ea766c82311ba08b44604dd191f6237411788c09917) (ReplayFast.packedGroup 6 0x2a542758513244a0b5c09583328a53102c204840d003e2a3400b852d0a56407c294889b153202542c1836d0dba1b2c2758a95131f13345b6489b88161024206801f151a0ff42058409081a2a342e185f08cb703d42e78272812b3b6c204801f081a41e440880170aae15642a6921b20ea283404a8b248223178c1f78a40812b1034204881108162a340e181b92442196a00fc01f0232049c04a81111c12102c2048aa3065715cc42c41118812102c00b801f012a0cac1648061131e04ac08c8121080e044467e83af1ede37644e08fe916023f640ac804d12390d6e76082de82230db400b853d0c0a102c08381110bfa102444d8a5b138208d4872804300ce24747f6835a94b714f47cf91c91c6208a412090e50086247237ac4670a250cae79b801e812b007c19583cd0dea1bc419682f50af6005c04a846b08ce0b7a521c2951626163a50ac2ad002e1b7c55c4757802e2d841858b2d08d60af237ac32b003e0f341d786f18c2a0eb41f843cd8256049c203862505920edc1e6832c8657007c093861d06560ed236fc46b0db31b6436f46e1868e249236fcb31061a2de236ecab1061a2aca36cc30b061e2cda365c017080e48942b1862508ce0f2c5bb8b3116f22bd427f830d0d951b1e233856285a713cc169833286b7451c50a401f802e007c192835b0a5a0f4616483ae86b718741b682c92205007e00f832585920cca04ac2ad0a5a113a00fc017012a11ac233801f064a0b7a04ac017012a14b430e914d20e9007e00b846b08ce0d2c1ad8b2d003e48d45a48ae909fe1b2a00fc6dd0d8e1b7c378801f212a2be21adc34b002e119c5a68b7b15fa1bd4588434b802e11ac153c6d7169a0bfc59b40958c3a0ebc1d983251541005e1538edb002e0a9c04a834b16e6103c306860b0c960d6c1e886d9084e045408b83d7076a1b8459a8aee8dc3297c1a38a288db302541fc82a68daf0c0c1868b2687a30fd47bf8117084d0d6e00b83598c1e183490a42c3888a0b4c55c4017854e103400b82c30c8e192c54d834714850b0e76d82a6802f0a9c04a801716e6103c206835906b6150c16184251c120fdc08c8a6707a2380a161cb7306b6150c153840d0c9619041618a4487a34144577435b854e02541ad839b87ea420a1adc2a7081a28d476d864b14b10d662c182a7012a2dcc206860f084a0fdc1fa87570db213ac52c82c38a860d1c54e42a7854e0b0c1cd835b055e0b3491942a786b20e6c1a582a716ce0b6c562806717d10e6e1618b73012a0a9c1ac8aef065a0cbc30e84eb024e2164560435b96e60254153835915de0b0c5648b73012a0a9c1ac8aef0586005c206840905560b2416585cb07e2380c27582f086b30a9c1618095081a10241ac839b05920d6c53e439b86b20b0c2068409075e29f404a82a706b70fec1cd4359854e0b0c04a8017080e103420482af07a20b8436b8a7d06b60d6483a832d06660f3c08c812b1e9d0f4615782c3012a005c206840905920b2c53e85cb06b241d422782f51c0604841fd83d6854f0b0c04a8017081a102415483d1054e1b8416482cd14fa0d6c00846e18552103420486d714fa0d6c1ac907515491b5e1ae8ab8854f0f441a58b73081e103436b8b6705ae2b145ab82a716751b5e16e8b6687a3005c82842f194da2a52161cad514b62c2c1e88a5b05ae103c2048017069602542068a630ffa2b5457f840b0b962cfc1ae844f097a2cec5628b4500420b0c36b86e105e20c0c5b64b3f87b2047c59a83b095ff0f4420784090ffa1034531809506962bfc52e8ad1166b0b5c5b34b0f81e60042585c40d0812103c5318cfd094e2214481804315892bfe00b83d115bb0db415e43d195aa10242078095002e2dcc17482e108fe2b7452e83d115df2cb41ba837b16ae0f1c5b04aeb84b6038a538c1d918a50f4620784090ffa2b54170840d14c602541e8835f05a200421e8c40f08122dcc00b809515aa0ba4170847f081a298c56e8a5d0ffa172c1e883d9023e0ecc2b98a710a862bac5394add8812103c3fe85cb081a421c5314ad5881e10243fe840d14c602541a5801715aa2b745168ad105b62cd41868b7a95bb0d2c5b382db081e102452e840d14c61ff46f58adc95d70ff404a4add96e602542068409081e298c1da91ff0c1a1854538854314e60ff4207840916e629c42a185ef14e52b5620784090ffa103453182d91d822b461a98deb07612ae683a832d06660bd40939229089d2a8608f812720e60f6238bd23716590fc6090832707b10256207840b081a10245508095151a29a438b83af87620ebc093861d06650256205840d012a0fc456c8a9087e310342058ec9012a2a4c5688b72812b3b245508b7315720ecc1d78117084e02541ff82c907e12ae63068eda9543102c2068aa115722b547648a9295ab2a84206840b15722dcc76d864715222b462a18f9714f52ae65508b7315720b245688ad507e22b6609f809495ab3b245504ad19f2e2a8255ccf97027e0254704860d0c1e19041da921307e1296e1a58b6687e3103c20583f114b52a86204840b081e29a42068a8d055e005c38b8aa115020d5c8a08aa595720cca550c40908162dcc5238aa5068e2a82552c717081e102c2048a69081a2a342759097065a485c09382fd1546216426385430c1a17b45524acd865a0cbc30e8acb824e0eda564c32d065e)))) (q (q (q (ReplayFast.packedGroup 6 0xe1c380871e8fe7016467d47a7826a07743abc0591ec241c23a8c57903da089a1e1c2c71e7e0f0a39dc3071bf51c5e324825d05311bd632682988de717248ad46238c56188a377c6ef24362242378c3491ca2396a377cd85111a04f478f888f1d7e224c75882970c1a183c37782510de208fc42946f184520d2409b8827092a40fc445820d0f2a1bc40288121024e277c03083b50202220c15f83db09be470a378c1c91bc23e9a377c13d052e094409e8f1f111e20fc0ea84e1111a3afc4498827092a40c41f688748dbf075c11c87408dbb08fc87146d98aae16b236bc5750b5d1b2e31b8e29069240ba1e4c3c906c519565fd83771a49181e3ec80108c0b11640a746018262482a2fec4a5095e113a1ddc441089a1e9c3fb87f10fea1fe43f984950a86158c1dd45299a4234dc1bb8bf88a1308e486944c3914608dc511440d888610f425d4407888e110425d43f79c3e37821f8cf6f219e438a1e8c57504450f3e02680e2879b07648ec43af9d3a14521cac15913450d2e23b8496865330946be83771b710c962318feb23b90bc61a1922c85bf03cc04742cf88b2065c32a8f1b20350b0e3268514858338a4687920c854f03bc09f83f9020104461f28772820f0a1c27a8624803f14b41c78562802f005c00f8ff9020d007e088801f081e102c51582f9054d041e841810682231bec083c40d0812103c00f8a6302221114167810682230b042078409003e102c53481110ffa005c2e5844f0a5a0bec80f42c18812007c20782c3081629a41608a2d07fa29cc1fd83db0222005c29e86070c0217f42248563243627e408382f105d2123425984b914de240c26681d90bbe39842844107881e102400f8017081629a416083fd02220fec2b1921b13f210345318573058628b4303810709860b7c7978f6f0dae123425984b9110a26e45378903045a29c2178c2db0892103c204801f081629a41608a2d07f6044400b834714de139c178851a85eb02f4169c13b01bd0b0616082c38222103c204801f0ffa1034531840b14d23b048438ad1059e172a160c40f0812007c36c8a2c83871b4c1604111822210f400f82fa8223007c2078409069628b200fc01f06b20b4c20682c30812044400f80171482070c37982f18c8a18fc2b141c3803e0b0c206840914820bc416981111022070c7af82f5089e2afc54a89c101de40d2178c2d3081a0b0c20488110386044400f860f0c16005c1ca838b064a0bd422782c3081a102416582df093e1bca169c2c3081a102400b846b0e2e2902161c6fb03870b4c7cb801f05a6190416185830222005c2b1801708ce11ac00f82d30c9e070c161840b081a0d64505873b04720ba4026891285a7007c2058409081a0b4a0e1c01f0816103420481c305a70d6454641c38586103400f864b0816070c547864f14160b4c00b82f108ce14a2178c01f0c820b0c2c18111002e3e5c2b142d3802e14f430281070bfa13fc2818a428587007c0e1840b081a102454686471521070e1ac801e8223007c0e1864f0c82192c3238111002e14bc306853d0c02102c08385fd081a0b4c5498a0b15220b0c91583db06520bc4114822f1dda26f2194c40b081a09d46ad89dc85e3178c78391a4858710342058a8f1522282c54980170a7a181408385fd0e760b0c246858f0ed61b0c3b38275214a2772161c0170a7a181408385fd16ce16442828e3683871024088840b003e183430780170a5a10341618a8c8223005c296801f0c1e182c192811103861d5c178801f0c16005c296811107aa047c306840d08120ecc52042f1803e182c00b852d02220f5408a84268387154400b4111802e154400f80170bd2180408385fd081a102416983f905e22a6453e853d0c8a193454b8a0d214a070c088877b0d86469411d822f112e42fc4df43279e0e0a4a192c32d07e2380a178c40d08122a543658a9885a7007c00b852d0c1e1834161c2c915960cca00fc01705e20b0c296801f05922b32161c2f1002e0b0c23584671e81007e00f82d3112a0bc2161c2f1003e0c9420382c2864b0abc15682ab0ea10b0e83a82c31572172c22782f51c0604ac3788624803f0b4c17883f7003e005c205840907a22a02169c2f10592102c1fb840905a60bc400f8a81002e0ebc1c786d9148d0b4e17882d3059229aa169c2f107ee007c00b840708120b4c090812b06520c9c91283cd0c2a0f541a98a1514710b4e17882d30c2e0c92169c2f105a60ab41fb801f002e101c20486dd05920ccc8688353079e28e436f889a8dbb14b41ea811f02461bbc91242f187ee103420482f10dba007c1fb8409081a29f4408840b151a005c27586f522ae03bc44d80ad02022706275811905960cca44dc5cb089e0bd41eb46dd803e0fdc204840d14fa102c1fd8a8c87ef3e5c44d801f081a28d452c801709d6103400f889b081629ec21283f7080e270436e9224938313ac37a8563131f12cc68d489b9c12045c08c8ece87a30e2c1e84895878e0f4239dc40b081a282c11d88948dbb046c704401f9db6007a294c73b16f5025611f8e68803f02542c1801f06da005c205840d08122a3444d85290a56158c23586d9148114ae295852d210914a600f840d0812226c54c80170a52119c68d8a950d97263c5204529803e10342048a41002e0db444d80950b06158c1ed8409081a007c2038529068e) (ReplayFast.packedGroup 6 0x145c0158247009a0aca123c47100f60b6c28b82bf056a091c44c884715860b2402b8d8504ba221c44f88a309ca0cfc09b90c4848f01ec12882db0a2e04bc123807b111608a401c8f9101621a5c8d980d10cf21a9412c8e810ad643e487381e10a7a26e605082088d2f00ac44582db0a2e0ad48da82c900c6026409f80c1082a021c50a8e08856b01ec12c824700f608a416d8517057e00e415a825115850ad6059812f0d2e0ad44e3424780f62214445822905b6145c15f8039141626e4123824d236a3a04561812f0d2d26e603d88851116282c433822905b6145c15f8039105e245c4dc82450d2e24aa505c3cb011a387a4dcc1310266083c47448858346433a344c3071a5101ee34482db035a282c73b851700f51a262448a0b05b6145c16c8a41218e1a2444289b88d13145c5218c4f03221a2203dc07b138129060bb804d14c605745058e7705b6145c16c90c71481298e5058e7705b6145c03d8e80948301ec0398a429417290450582db0b5a298c24482ab0a9a15640db844e94c70aac5314a6b98ba31fc1bb8bda94d3075c4364a67904207744174a4188e2282c244802b05560fdc4ee4a0b8556222c5058de702762902505c2db05b239dc0d688670556282a1abc35714cd282e5058517218e32245214a6781821d721b4c52d06d1298e8098575233111768ef845d18c6114c6304a5b8a96154c2274a59a2aa35b42818d82948734bc6908d3f189e11748ca4a41813e0382515c60d0531285630683b2941715d477949c19382373a4eec13b1e0a03824e0c1db03ae288a4dfc11901c11b26364890c937b3d9c28e46c983ae2812293c1db03ba238215ac56d208a0342159c04f04a647f2150c1d5117101fe61283811b990016445886705b20acc62e86c9056a006c4de8c85003600141508c3517b611dc84f808300fe020424b81bd18fe312439a85270e5612f426081bb18d60a0c13949bd97b632040418e888567219c16c86c9056631724dcc07b12551b263648df7092e11dc61a489787060074811489588ee186a449c2ff1b39224639a873d1be61a546ff8150911700ac15580108efb0c343be486785b643c23bec3031ac91c061298fd08dff07340eb895c8def1bdc617818518c11bde0c8817919491a8e351819102f232b2351cc6f030a30c22fcc33b13f1077e0ed81cd03bd161e0ed89ec83bf075c4b1407b911601ec0ef85f90b0d1a8683782008d3f0cec48145f985b634f42fc8517009a0e1447c458b868a1b822c3c1df00f611c40bb838503c511c6015804e83db07b41004433832232721c2cd2f061a34fa0f1d1a9189d077e1c281df00f6078c0c6888b08ca00ac155801100ea02845fe82011cee386c0f5917a872713b423d438585b6145a1c1cda9069632c2107cd851249077e445828b03c6063403d801d08ca1a7c0de82db00560aac1c181ad2026083c0ef820087070b6c01583831fa2013a1c1c51711d1078e0f18bdb04cf00ac155820f814200420f2cdf71c723fbc24b41e380f6078c04882010036115c01582ab002201d40468c7f06ee39aa0f1c2db1905052e377886680f70b6416d8d7b05b2348416c8c5d05b216246bf8d690336222c16d802b055611640a5807b1a2207f46a391a70516412c34f8477037a328c80981df83d6004203dc4590b1235fc6b4819b03c2053c03d868b0d1e1a346b986a30d4237dc570843508ee328c0ef81e500ee30141c98abd1c62145c4dd414b85b216246bf8d690296083c68884590b122cb4594858b0b0e066c0a7807b0d161a3c34686a30d4237dc570843508ee11c465181df03c6079403b83850dfe099c6a341df841a08bc80981bd03bd083e16c802b055607f460283731ae60234008414b88b20b642c48d7f1ad2162c2c3819b00560aac6be814f0d1e1a3471c8df715c210cc23b8471099e328c0088075029634440fe81eb1a8e469c809828b037a1a7a0a5c14f0d161a8c5968b2900f6052c1c187010ef901ee03d814f0d161a3c35186a124620834117820f03be1bdc651488d88ca2b8a445c2db218d22160cd818d19051a5e05986971fa5220e31e85ed0c2a41aa3aec57307651d6e0ed90308df30ce48f2468980fa12ec69e44d3868e3de21fbc0bb09a50f2e2bf911a872f0f1c8e4428787ee3aa2141c4c707960bf20a1c53d040503960a180bb04960392095cecb00d904a61168f2c8247076c0ee88ec82373fe4080409982a604a4095811b02460a0c58c8ff716aa0a1c5af8b2301322b4c0fc81fd15da2c745b8817b0df2118c7a2875c81332bb41418b191fee2d541438b5f06e62c8c03c8153025204ac08d81230032026433986750d221d6c37c8b7103f62c740bd8fdc850f2c8c4428b7105062c647fb8b5511062cac5b585d9050e3ce421f8396850f2bb46368ad285072bb459188831656054c14182871eae2d0c344801915a606ec5b5843d1612117c0bc814f0d1e38e41cb8b5f0bba382a344c28705063d5c5a18b6b09820a9459181e111062cac0a9814908be1b6c7178b5f0d2a22145b882090a461a2423b900716c922164418ff91655220e5b5828705063d5c5a1830702a62bb458481792351214e20a8f268e2314cc0fb410585da16f40748ef707861c4408286eb064101ce7f888a280db01b408280728ff309f405886828fef32041bf8c868feb047c13943879d86)) (q (ReplayFast.packedGroup 6 0x386214bc29705520abc056839c853704f47da4297827a0a5c1288eb10c923afc14d8d851e420d443c282a9055a0abc20383bb063a0c6c6d78d6b0bf70c1c6c9444d867e0d243ff44418c62125481e441d855a0abc813431d868a0cec3fe4105863a1f8c08283218c96099218ec7850fb61f6419d844d08820aa415582ad055e04dc3fd83db0fe21f8453287d5064210743f6862d0b720b1c38f87590bf60c7440087eb07f61f742b185430bbe0c1c6af4801820a12cc3e481048bf71fec1ed87850fb61f6419d8137083a1fb431682c70e3a0abc15687f10fc229943ea8105081e3f8c2fd87eb0fbf12cc3e4c6451d6917ee15582af0ad615a43e48f9f0fbd107615787f11bca1f82190c7fb07b604dc3c287db0fb20cec02c88010bf60c84373871d083920063c287db0fb20cec3fd83db00b204dc3f887e1020a0abc163871d0dce0c8430188011bca1fb2400c2af055a0f6c1fd901f0fba182c75a848d09663e843f547f1826e1e143ed87d9067604143f882648ff71e143ed87d9055a0d447e287e08fe30f7c3c287db0c4e0b1c0da871d20321f523ebc543163d04163f287850fb6137c1a0805905520aac3ec87d70fc604dc31b81050fda13341f68cbb091a3cac86e41058f0a1f6c1578de5036a1f843ea83df02091f5e76487d90fda1f9426687db055a1f348a787e08f9b0fe41a847c18cda01b23d5cec90fc51e1627b87848f3b1f542db8a650fc11e561a887e08f0b0aac156806106691ac608f811702011a160eb81d10f39190e6db8d7906ea371a2f7c0bd07610f46275832c86a303bc7b4431b87de0f8c409429b8536048418d880501de200c15582ad065e29b218dc29b01da1f5c0908d850fba0c6c15582ad1d923c2c197880f10161fec13a8cfa86370aac156805700b21ac214dc29b100a0c6c6c287dc86371fc47b488030536201418d880f0c5e29c43ca813104f229a420582ad055e0f9c785880b099a0d1c0ee8dd31b7a367c3e083bd05da1a143fd84f70f090c6e14d8ec910090a6e538879506a20a6c3eb90fb1cfa1f3418d87dd07a217cc31d853d0aae203484d8a7a8637190c09e8a72853729c43ca8351026629a47b4880308160aac156827b01d216f440087dd0536190c90d8a630f560a644068091047a08fc0ff8633019a3af43e685ef0cf219ec2b586170cba1cc4196831b0ff520067b4880310020f7c3f848018c763da440185bd01d209ec538879506a204cc534840b10023b0c38e870b0cba3b94831878494d30aac15780b1016629a2400c5bd01d209ec099840b05560abc30a86171d861c743858ee50f0a197405780b3076e20023c2c2ab055a014419a87fb05da1fc21a8ca710f2a3da4401880f07c229bc3eb8351101a486c3ee8275083e202c8568e97045208b411b81d10f9a1eac3e085751e050d4653787d71ed2200c40783e114e21e54099827f0e521b0c3c287dd04ea08ec1a847858e3a1c2c53787d71ed2200c40783e105560ab409e8f1f0fe2202c77b87850ff61f0453ec0611bad29be7b48803101e0f845388795026629bc3ee921b101a09fc39086a714f6356c7584a7b83c207a487c87cc94e741ec14c4a6f901e29c4537879494e304ec053810094df3da440183e107a21fc41a2877f03a206d43e043d19ed2200c15582ad045208ec116880d0f9a459c0f4861707a2049c19a8a6d8ff63f143f84a698f9a3e7c40046b18ff6375c3e046618d621982533c0eb014204022d3c4b30b4d298e09e810094870d0c2668efa948308fc37a4a1582763e4a505c1d713c9271e0eb89ea914708f411c8870913f09d46fc4383870623e244cc1dd11cd225e2ac85ac9127075c0e6895891231cf4492488b83d2089a442cd691b5a0e0460945e584ea1792433c6470b5d10ce21990d522511fde86790f08efb0fb41f48910856b238c0ee82b48e7b075445a46e1816208d47ce469791ba0744456461b87d623f22c3c64d1d5d13960ea881a89a314b41044471822e049c7d5438389f20774159431f8afe452a15aca0f03ae245a133c1db14cd097647588db04ea24ba123c1d71449081e534882e83cb09142d6415b8c7a16ba03dc7f717b500162ac846c80030b6c863826700560004433848900f641240bb8243009d000612e824700f60b6c28b8001034623e41a2833b0dc2241419886fb2049000612e824705b60b6422e8001190600144de815182a2318c17f8c7082a30c341818c5880033d9c0de82b5040e00046048d83003205443478e3909a212f426091528003081c18f81e502a2000400c8bdf08ee37f40ad41e58d1e079434642b5937a0ad41c191950606327c5ff84770032412a1c1c893063f329c1c18c0a856b0ad43be8d82856b46546e4425d848e06f403d82db05b2117412e81770346431c18f82b518ea36a444b8ca118020e0e23b80190c350ad616c82db05690c7e12381bd05b60b6422e831f040e32846b684771122125a18fc2db05b211740028c78856b117415a8c5b18f603fc1888c76856b0e0c39a873d1be61a540a88001003a32840ad8d6c8567161c46e425d80f600ac027825d0912090c824425d80f600ac027824705b6219c7b390c7036a0b6c28b82bf0072096c46c890500b208a4495870111d204d431a806b23e2199413a86e7125a0c7c47c851d224e43f2123c2db218e01ec442886705b6) (ReplayFast.packedGroup 6 0xebe00683ae952f00345874a95801a416a549c00d1e61128600684a08d37003434d4a91801a48824efc00d13bd2a3e0068ef2951b00348f54a81801a326253dc00d239d29ce006919894df00347484a6d801a41d229dc00d0a7529a60068e8494cb00347d649a7801a3c124c7c00d1ce9227e0068f4e9033003474e45f5801a17d240bc00d1ca920560068e428b8300342e04813801a37a2408c00d1bcd203e0068dea80230034008444f801a113a406c3e709be133431585b7079e1de42ef425f96de2d4c5978b470a06097a405c0770a464032402c645131d0f2e1e582628fdb10fc3f64803846a444a3edc1350fb51ed631787b48bcb18bc2f247a786821e9a160c139058120060e692228fff18ec8e243c98a6a0f223fec64d04c90d8609a920c81e703cc1b047fb8c76468a00bc01716a11fd60068ea68fe308d44d3411384fa044a3f7c13721b91fb622291828fd718bc89d47e584763bd23f1c05f23591f861168fe08fbb185411347db83a20a523cbc6370f2d1f6685d82350f5a1c823eac2950f5a1af23e9c64b08511f4609d80a902011f3e059862d047a15a48738f9d0bb63aea3e6c62d0845061e0c38c348f97125428747c580b2483a133c239092a099a2eac5d507f2182c21247bf8b720f9c1768ee48f6b09d46d047b3846e48423d8c3db1e151ebe31a920e8f5b15ac058867b0d4e1d9406690f90b2202447dd47ab8902069c74347a984a239da3d2c4df04cd1e7e23b845902fe126222bc46508ae310a3cec1470032024a364c57109150a3e3178e4f051d077e0ef91fc8707149c36442b38566075c1c1479b81962e9a133c6391cdd081e13382068f3304c490287148f2f04dc1a48dd28f2b18ec78c40b58ada02d2396c647229116d63168ec28b6716d42d9872c8f170d3c1d481091c251e162b5822f0b210f3611c83cc8dc716e409c889e8d0b08ec098920c816b0d3c05a437598320dd4600460782663af224bc47b065911c60999180889b04dc6f1444783d20802203c25723750f3e37686b706720bb48f18ed4840b07a410243bd9f621c7a1c2c261079d0cf6317920e86370cf426f8cba85e718bc2ef42b98b6e18bc2f142af8aea3f320c0c2af031a060461a42af988205ec64942ad88ca437a004c0090dc60bca155c46505710aa66b983731809074e1c28d20801b003415682a915e62b9434986cf212a101c0e980ff1b4e0bfc6cc41d3855e0aac17f81d31b450aae15682af1b2e0ddc60842a98556319c1568c6b18ea0c6400682ff0fde0aac1568785077a0cb4197860f0232310414e87c483a70ddc609400d855233741548c5d227a074c00687011d190036154800d089a0aa489e84471a420c6c0bc8ca32092090c746431b85520ab46b182ab1aba11c43c2831a88e31a14006431b8f520c646b441d3855231741558d5d227a05dc18d8d21034606a41288ca31af6003423c8459029e1a2c3468df31bee008c0e98496863708a418d82a9089b0a2c6a3444b98ae063c5da422183d2088410f86150fe91076865817922dd101e15682af060a0dbc6cb435199ba46a4620431b9cee003214bc63d22d104167508d7f184e0ddc6dd400f8c2a17b2006c2970fda1eac14b87ed06a210743f0810506361f943df800f001a197c1ef860686a30c6c3f281050f7e0f6c1a8865f0fc50d4614b84010fd90c6e007800d0c0e0a5c3f6831b0fba0cde201831d8abe17ca18dc2ad052e1fb489387e106363c2c20387e286370c6c3f582ad052e1fb489387e107c604143df84010fc618cc09b8337058e1c743738f1106390c6e14b87ed020a1efc15482af23ce155c07f91610a6e1e940e68bf6852f0d4414b831b0fc60f6c1f0879486a30c6c3f1833786920cfc3f2831d877a1f6a14bc31b0fc604143df831d052e0c6c2e9810508960ab4157840514ca06ea14bc31b0fc60cdc1fd87e10fb204143df862d026e0b1c38e86e71e221f6c14b84cd077a1f9219bc31b0fc604143df831d86a21f8432f87e5080e1f6214bc31d0fca0c6c14b83bd066d0a5e18d87e30fb20c743f2829706a21f84203c2ad077a3f143ed43bd85560ab41e842978ba60c6c1de83b9080a1f6420380ad052d101e18d91370fc50a5e18d87e307da18b414b82a9055e1c7c3ac915d0bbd0ef63f08105055a0abc532844b03750c7618d87e3077a0f6c18e43bd86361f8c1a887e107c20c7608287bf09c213e43e2813706923bea18dc13f085a0c6c1ff87d90fca13343ee82a9055e03fc194431b8f9a1f843ec83e7027e0aac156842b1e16183c3f2832d099a36343ed8daf0632367a14bc2ad055e16e43ce4105820a0a5c2038f210f160f6c90d80b1025e032413e820d0f0a003422382ab055a0abc6c28e771d620c7411482510c1a182c3078173203e11c40e483b700a20c6c204844d058e1c7439186e70cba19ac1de87b3222e20621dec7930f521eb43d787b51dae0ef47994793825e010c82c478b87b61e1490d87010f261e643cd84df1b0a39dc3cb82510f16076c3d8478f8c621e3a203c105080e3afc1dd812f0f0a1f2c3e9813d24361f443148e7704a21e7c021878f1e3e1f3a3c7c0590682137c0ed84951c79101e08284070e021e3a3d8c4952061101e08283bb827a3eba14bc29702090c7618e88170c6e206218ec6310c66205218dc7b1102e20543cb8811092a))) (q (q (ReplayFast.packedGroup 6 0x11948e08c8e96cb12043124b63860a36722d5c61d0c1e16aa2fec5c90b9a17f220bd06d082d0296052801096c318fc28a4b5f8ae205d25aeceab02e92cde0d781b304822cda2d4c24511fe16a25adc8ff21512d666f082e482b715d4122815a96af08b44654b5586fa293a5a9ca4f070236025a8c08f0021214e429857b089d2d361a28b41867e278a4d4c9a91682287a5a4c3eb1c0d146e325851a810f021c73d49b7936e08d44d14b47940a223c11689ba968b0e041bf8d788afb15f42bc844e8b3718f42cd810714b52d0e2cd85a1056d2d0611a886a967f17045984b3d928608b44244b3b813204b253dc63f14f6145259bd01305c92cd614588209663155c597c63d0bd92cb60b98a93102604b2595c00b15292ca60908b2782320402592c0fd01f204b2591c1a51d352c862a8820a83eb07d42274b1b83e2080a58cc1a31dc12c5e06d80d502592c5610a9012962737d41744b118482404a521c8ff14852c3e2438174961b2a4c0964b0b81020042584c5d70bba335a582c121024e023a2f5c5c10bd52c064088e3e95ff0e3c1d84afd8c1a187428c40739fe244240394af98bba176c6da4af588c63e1239bcfcf1ead140e281873695e3203c1d84aef998a313c0bc8c9a8863177421843d78b960f5a4afc1cd03ae257a576ccb5190205e467f4aeb81ae269c07b85a4936f08b411d89b695d338b4571ccd919d60bfc67140bf817e023a56fc645096a3ad256bd0bb1a1e480a568c09f0fe9205e40b818f03222f52567d0d704724362563c0bd01c129ce018802d025913be0908e451bba13bc1994a4f949e29cc60f837b180529ce1b783711819293e6038c289463018484b4a158c6643bc70b86e08b27125411e8592913f09642d64817988e342c0cb8baa8f0f090453944c785f60be426383d48e93071c8cb411da3a22e3a019c11d00651c4608e8f4a8da3047489c46cd823a285233bc11d0e21041e08e81068cb304749124625823a376230cc11d211914ce08e8532810f047404345f5823a227a2d2c11d1bbd121e08e84868b3f04742fa4437823a169220bc11d102d104e08e859e856f0474312412d823a04b212fc2291f72424c5d4411d84be04745b180ff15ad097e81d8417056e0ddc1588b0d04be2bc215bca3116a6105c33b82b705fe40ec32c8412856f10dc20b846100360e0415b86d10d2a186432c8ae515bd18660f08618886f196421b8677149d10de20b846100360e0415b86cd0e92151c21b8786949f17645684659882e118400d83810cb20ada33bc41708c2006c1c082b70da219dc7114a31823a2d8c5ba8acf16b1196632c86d08c4300a40d38ede8c233e54518833f149d105e5978ac705ba2da431086110a260b6420b8b3d16de2d4c27f905f20762d1a563cac716a6019c5864ae18d1a37dc56d4ad585c211fc25d4ad3887e12ea568cb211fbe2c5248cce9b044d105601481a520510b5623f82d4882710542098b17053e2d0230cc41508262c6c14f8b5c8603246452e412580322fb208ec30107b604740929034860318641804a4b815a298a523c9e907c227c2208c8fd07c223d2180c3010822104c51b8a4714a20f9451c461987b6186430885f0946f28dc1f583dd149528de51f83e1146d181e059860690f3417443c4301a0762d1c1808b52959b187429b4acb87da1dfa3c5c98f15351de63bc86b70eee1c1c3c54a8d84ea42b248cc33f06822a1a055c0ab15d524261f68e9e91ff15642a6844e91ab18fc53d8518918707440eb88b49167433c7b74829868a1f761f68ec489a718ac26684d28b9f04dc03745538c6e143a2a5c3530761037e40880de806700cc8404421895a128c22740f581ea173c8b2440187da0bc215ad16703d2204c3ee40cd9d7e238c1ed840107fa245448988f30272033448b82f10e3a1c2c21088b3036a0ad456688d488433afc4718401122a04e447983db019a245c73282f0856b3afc4718401122a04e447983db019a245c178871d0e160ff448981b511aa3e241758330819b0f6c75f88e30802245431d813911e60d14163871d0e161b9c1fe8913019a23fc77b8f1111aa06d445940cd87b63afc4718401122a18ec09c88f3068a0b1c391866b0e421d9431f82b50452033479a8d1b11662a3425984210bda246401c853d04761e144148dd511850ad675f88e30802245409c863b07b6242456585e91d861c843b28ebf056a14f42a589190b26123428b454b8aa6152c25983ae959b3bdc47f4acb8802245475f88e312123afc56840cd9d7e238c06680a71596100448a8acd12122b4655f82b4959b20a4114823b045a24644618575052d2b2e2f980cd819a3b2448a40cd8aae029c48c8ebf11c604e431d8abd1bca244c29e8091105208ec58288c303fe23cc1ef827f0e4219ec3b280cd0b2202bc2b281fd04452b2602f8010958b043c0684ac184863a4a538c0ef07fa29c255fc63f1d32185c28c4909880623cc9008908957318fc28c4ab38276029c06f47d187f603bc3e84ab1869204dc6f746878d0e0b12552c48108fe00dc00843cf87ce137c1e74aa38c5613347bd4a438c3a183c2d4438d871a39fa24ec3f50856045c7bf449b87da290a217c49d085e126a550c04d243900360068fa893bb00344ee4a5b801a296a54dc00d1ed52a6600692328bfb00342fe489b801a226a2e5c00d0b95) (ReplayFast.packedGroup 6 0x98c1428bff81ee03ec3884bfb97f62ffc55d8cb50eda224c5fc8c8f1a760df46904cb5809e00a40138225198236325ffcbfb1bd22e525fdcdeb009e009c01482630ea2013c0158f6f1d162fec65a81fb0ac235b485e860d075d2fee027802b1ede2ffc6b6838303f62fea5ffc029004a00ac7b78e1117fe07ec7ea90bc9bd7098c6f4c2851bcf224c5aacbef19ba33fc620837d15e5293e30e8fd51a6119163228a4f06fe2d5236bc6470dad379666e8bef06fa33fa6f1c3f91f91377e51782fa89cb13944174ddd868a2a1a517c0011f16077a516c58b05ba013c01490f08ebb28bc516435f86be1d726ecc4ff1a0528be1a4833f145d066e0cd818d18f1033e06781331d75375e66d8c3f19ee3ab45f54dd5845216b264ccc991899373e04091208d131a246454dcb865a3e2c8cb4dbd8b8a06ea6dcc4c9098a2d0a6dac87d069221ea6cfc263041536766d18dad18ea31b460945978542165c39e4d97809e00a401382630ea2350a6c9c2370456216a6c6c61d1a6135d64de865a8e7b322c39e8d749b0707e46b64b5796ae2fb2137c26f0e7105a60db81689b0315d45324ceb919e237413a88fc8987130c4178ceb11d1130e28484c29af33e2c28e4d779af6308c1c08dca945b28b41a08a4c81db03b40dd465ba04a196c7ab4d75918e2494045882e9adb077c745804f152a187485e4ad3888a2b4a6b2c36f1b75357e13a88d69abb207c13a88328caf195c7664d5b94720d2451d4d4383be263c698ce8b152a077a696c08d0021200e87888029a3735e45c88c808543346c1504803991633ba39ec4e50e7a200c454c1d5115134a60ed81cd1339346e0ed81cd13350a86150892a9a23245c4968925225e20ba687ca6d066533f64c781c8987730ec8d48cca99f723e41a488f697ab2f54678908e97ab2f54678c1cd03b625c2675c23b125533667c18010999330ec5c88cca998f28f44788495147505a60b4844e97f70db45fd4caf9b7e32ba660cfd5151d32be0278a8f03f242f2281c3030a051de61f28778995718a46554aa387ce2a8a3c2c6350f091fb622487ec88cb18c42324cad803a3eda2e3c3411cf103ce2e380f2890f012c00842a582ae121a004c2a5001132ae11a917c987318c47d94c378c62394a5f2c1dd186d2d065f28cc118723ab46644477968227aa092c4770249224e07e80f90e210e564ac839511b91a5e4f789f10a862792344c1cd22450bfe449869683eb07d4186868883eb34b417f8d3481e303c40fa4b1d81ee03ec58e4c8394720cfc5144c6f89962a5c0064b6f9af235fc1bf8c04921f243c64141159fea06e47aa409f8a2e0b7416d84a9093e04540248c6f013e036406d80d5157612ac0088a930da207d45b791970659027e08a80490022027c5804c6f8a2e2bbe57e8115009212a424f8011016e2bbc06c8c6f036e3844227812109a307cc268808e98df045428b8afd15de090c3d54aef809229943d581e39c222b444df41158a2e12a465581e30e4e139c40c8f1f022a1bcc0dd41e38a2e0b74655862118de12cc131876d15de078a637cf210a2e32ac31082dd05b612a424f8afd195a3dbc657804f1026002c85e875103f607e465a8bff97fe1bfe37f8c6e996b0e841d183fb06d532be0278813217a1d440fd81f91d2a30365f48ae9181932b628b82850c422bf4112811f022e1c42655c4ed1656013a637c8e103a222c2617c52f185d195e32b8c6e994f0c446784ca5944227ac1f78a029943063c5e04bc399e22f0c0c78c769937204c11148a19142326a5e7d12b179d0c4e189910f058d1d0e3a184ce96ab0dcc5aa8d76993b06345d349c3975e063c626490f93860c2c1878d24904f243c470823b104d22864508237047a287a64dc8e7124e08ec4164c99832234ca4e1cd351a3e0c4469841e383a6078a4d4c9c31351323e6278af31a41320e6a18d23061a34c2638c089025931be431822b10a131ae47b90af11b92fb65f6887096af2d5c41946f7a30e1a8c17f86f698c718bc81b876683eb06e40fa827296e311242648b71056d2dbe5b78f5698c3203c1d94c5987d627c25a9c13310c519166c08b531aea293a274c64509d130d67fa8208886f026421b44e989d214521dec62d077a0b1a618c3ed07d22822250c4a1056d1b867d28f770dc1078e0f18d2090a7214c15b4c2f8a5a023a601cc03198930a6254844e983f2f34640818f19fd306620e91da981b33748058c40981706740c88b8e830306045774c0797d231045798cdc98072ec40c78c4e98030afc7e94b9d814200425add037052513a627384e916b505ee0c9817b1739290e27384e91485121e0a9848697ff08245fdc36702092a5e54b82fc97db23b411889ae97bf20b4473822d1189246e4f28ec71471097e12f8cc6922324bc41988ed1222246c300c23b0c011f9605987e497ab23ec41188c1011623da52dc783174502fe0f580be8a27296c2f6418b8c7e144c30b818a9757150c4704ba9902620441314b7b887611142b14b79996632bc6534b77901e204c5b84b7599420c1c65548a1914221aa5b9c0c70afe222a5b8c47d0b012dbe3798e94936f006c5eb46fda0221bf48cf88628dfb26dc37e4b6d81623ffc7d249bf824e26fa26bc12709ae07225b2cb6503552dae46b85b912512da604c82b696cf18c42ca44658c6618a4555446188c2)) (q (ReplayFast.packedGroup 6 0x205e40b8c8d20422e4a5accb591765383e2ff8efa9c17057c0084e0783b61bc261acc35074122a645488c69bff0d8c0824dfd8c6214326fdc1db039a2652568cad11dc537e672581c8833b06740c88b889bdf223c0ee814a9bd72abc0ee8a269bd307744f24de795e6351a288c5111c112fc68128a7c86df2fc467c836f19b9377e61e8ce1032e2e8a6dfc92911da24bc56b883297ab055c0a981c502be2f526dec0ad0411367e66e888d188134060ab81531a012c4658890ce9b2f04ec4d380de8ebb39fc292844507ad10ce3ae83450865364e0218ba68c4b06bc1268624974b43dc61f8cf3032e2e926c6c2bf20e1360e867816d090600b419a4aab868e2aaa6b6c4650c5a18dc5574d65911a35a23f6c1f90fd9122e307848a9abf045c3a8428f84ea0a3a6aec813044d34ae1a089fe923345fc7e946439a56190a2bec57d123134ae6ae837b1a5535766b28d7e8eab1d548db49d5947e279413a89d49a8b24a46af88e69a8712542854c5987d231621e9c0ef07a534e609b8f0c8eab1d542854d3384b6009a698c243004d34ae1b88d7284e309c40dd4cd782ae054c07e80f914e626825adc9a71d05268607e80f90da1186e47b861b11e117b62e085ec90bb00cc008484d8c5e2d6a115c22b046e08c44d0422b90ba08ac4264cd599ae33542eb8cd0830f06ac0c34d2597020e045e947d982661f6268ec3ed0779346e1a2879499f71d842c6469f8d3e423a32ac6551a710bde68f91a91899061e0c38516844b357441041878966061c3258e69044a11a4216913f05ee045c28c876d228a206217bc22508d2061c3258e150a3209942128ec11cd20fd417b8cc505fe467469f4225830e192c1328cfb030e39a4216913f022e2bf43b688950449209e41391d7029608f45034d1989da33620c3d16b030d344e1018e410415061e25981869a2320840e8881a9a0302842cf4b3591d6074445c41878dea33ec0c3876d1142026424f8afd196a45b40f58b9f151e167c1a28cef1a92464c59a447786ca11da67dcbb1198333140338d2e996b13b4657cf8314c906360c68199171932762768a9a991f04dc81f4c71843a0802625c303061e366234fd1190d3d07d60fa8d251a3a347a5f6cd192352312a5abcbed1b262d5a603c87d18070d044394bff815a082a5fac41311fd2ebe2c58cfa972b0464707403785a200da5c2c57523091e6e5c28af317451bde662879b17dd061e60186f7180606640c34b55989e2e446904b038666017c76f4ae7987e2e940c98cc2949f1864227417b82f6474a517c4691d3528b62be8224945745b43a549d98842104e26284c90825275e5988615052d1cf639e81f6912b433c170478f808604bc3c7485584662152449c131236d220e6998baf032e31320c3cba7032631020bdc17b030d200e5398ede8def32745c743f187e205b4867816f018a48a20c3c187171d1a26536832c80ef01dc03c8d128b43155c44140878b42196404342a99a3629ac5c882a88bf328941f08a168ba313246de45979aae355427f8d488a6b27644f6827514a910ce1a38ae686cb0d142fc42b593d6275c13a8a5082ff11640bf8894853b0d044f1409f98fe2f6c1bc8c86810f17445a1402b94520d0451d402781322ffc01380870056119c04f829d243615346a1429d809e0094014802b08ce027c16d8ad31a1e33f46a18039013e013c01485971b0a1bdc3449178810f021c01582dd01fa2d52043c02b05ba1c4407c8b54804f009c07d8893004e3a2c01582db010e045c8ff809f05ba200c15a81051cf60d9429a8449027a03f46ef8ed8804f2ffc01582db010e013c01391ff0e223a2c04f82dd0866224c0778365020a486c1c14087810e03ec14e4597847e28aa14ec0871d1600ac04f8ad305ba165c449829d1cf6041415ac13d07050a76449802b013e0b6c7d3861d027a34c2043cbff013e224c0438d851c12183c69840878e223a2c4498597056a00ac04f8ad305b60b7414e8087020a0e0c75880f901de13bc307918d065e2a54344489380560b7460345978b2e2ffc01582dd100703f41d145978e2203dc219c02b05ba224c1d1429d9ede367c14e83198c1a3e9a15ac1210e21034e27f8bf4805700ac90d80d2850b156c1d1402b813e013c01580d3004a36fc56c82b5215234c414242b58ab2156c1ad412d99de376468040d381a639dc09680d305b20ad402780250052027c6c280391d62183c5958333047e165a15ac12d01a6027c6c2804f004a00a416c8eb10c1e0a16199880281a7013c014812d05b20a1404f8d3103be28bc27882fb01a632d4219876d1a8a24146978d27063234aa069c04f00520a14096809f1a62183c16c8a4f1f4e00e41148d9701a60acc76d8a2d22f2431c6884285825a0a1404f8b03009e009401482d91126420c5ca822118e10a160968263013e013c01482d9050a009415a8893210631c6401832f1f163d5a515ca2b151d2fee00d8e6a97ab1cf40084b1d9a0633741868cee8e7b0214638428183d60802096cb1d05022ffc09646f78e7a0a82096cb1d1cee2c745fd823f009e00a4012809f1b0a0a04013802b00723ac409e860f025a13bc595833305422f5437b873c97f72c741408de6963b323c5fd8caf196a1db40278025004e2c72657c2631b063f546574c8f97f6323c5ff8b03850a1db45814c8f97f6) (ReplayFast.packedGroup 6 0x3ca40fe81ff014e48bc547839d05f610cc0fa439d959235d419a436b860e155c2df8337060e0dd4233840d15a6457c25d8e9b0cb211f423f8ec9073a0b2c219836a873b13bc17d436b9f4e174c89384d506d60e7226ac119027a07240ef801b99b62ba467a8beb19ce006c84e43759c2e184a183c00f0b7e17cc07f85d110221a6c6a0840d05fa2b4c064916123da0cdc76485d305a60b6c19684330f120c1a007c60d001d0c1e26a80e71d7e0e0c159830706ea23241bc8d7083eb1db413181f517360bda2e8c5f301fe35048f683370b7e3b248128ebf0ba20cc46eb8383066210cc44245d19d7e17cc07f80f91a8247b419b85bf03be293c2e88b2e949f3afc20681bb22a247245fb8827168243ec13146198bd2179c2ab861909750cde19b8ff28cb317a42f38659149d16fe24f84a90b7e139c55c45bf8b7e113a6c4c13500d1360e8818dfe8b0316041b180be9adf03fc2f94aa5824203ac5524d6b835a009a6b3c177004e097a628c36d1cf6190a1accc5106b127de3c789f690cf219c44b8a908bfb133468145cd85da171a2d4c157037d059611091850b9a059430585fd0b51358e0878f808c0f02cc6b1862d0266108c39087071fa61d947998569214240fc3039061205a00fc22a8adb00f2376a6b1c043047a3bfa0ecc1d9046e0a526b0c1310ad208ec8044ba7804e2e9a691c5750e591c1631584cd2431146e25b851a86b30b241ac8f37066504362b485b7069e3efc38287070e1a1cc40868e129a3f19b40374c5185921446307851085ab0b54174469b8d362cba5c8cd23172231425a9cb5313d604c443d4b5382722d4a686c22d12690e761ce918c9a1302642094cf39ade35841848d6a8bf70c442fd4ce3a356391c6d54cd1a1d62e9a155c37d055512761fa8353093a10ac30a910c999b150c8b191109953068c7b34025804a018a23cc47919523622665c121171132de31987d898d323a48238924961f0adc10d8b0e987700d417345db899a37342ed8dc489ab336c6738cf717d633d457484c109a90c1e6b38da5060e363a584c3091ac50c2e61d8ccd19960c2c668407f9aee2964280807e8a63176c5848d0c890b341c2ec8d0888f311d423c8cb6875b0eb424285310b01316e6348c5a811f47cc047419d833a377a427c84f16cd31968128d8296cb2d940d9446188c2319201ac0350021184e3098f5289ab116c26a8e3b1c4d2f3e0b5844e85570c441554b6386222d8a5dcd1d518162f3a42ec12f10b92e5e49288f7099a24a25c4c127011e2b2244ac6211129296e57e8f2e90bb04d409b886a8f070c2c67146d5a2ae226a06fc0df03f236f22d3ca5b0f062e240bc8b9681bf0e842d3813b0412037c0248d2c8b4f0e841d18f2101fa0fec07c8209053e373c7fb85a7002221742d28f6f05ca12dc13146718daa19c20cec19d1771115e22b8c3d08b23382672cce5111a311a0aec15d1ecd3296164868898b32fa46cf4c31994a30c462c89e4948f291c1f68e8898b3316465240d981b2009a661c00b1a3d326616e919296bb24dc4d285431d012b9e7608b5c9387026432c418d95ce06344e1419b9986066c64c4cc399e630fc0ca8cc29d2f07344b24e918092037a747c0f103753a3643181dd10f9122e306848a9c1b3e6c7068fa49acb18a42ef4b5195262d421bbcc131aca35a41bb8da29d1718a47b94e89948e0f7c50d4d59a17225126a8c38b011d2f1609a8fc700d129761a2833b14b90c4e09b8312971b448c0e88476910702742cf42d585aa0b82350c1df19dd198e6ac8d5106f22ff20cfc6a10415064e8f090a2808b220c0228bc5032a2e32022c19f032631e2003c663000e011224cc4591fce1262743c4b90b592a161ef83ed150936061228d809cab017c7a44d6d805a3952138c4cb04e10d7e20c8d6c818303041af4d31848234c23d6c2350f591a1e151868696e313145b845a98aea16a23e7c1330f9d144e31e85129cff1a2419781f315910c0618090548a4b129c227443f8a4a10fc73f4b3d967a259268fc2cd1c950c061a4830086d7040407580ef06d531366268b911a3d3a1649388c5046a20b258acb15035d3a0e24381aa9c8339040d54e7d8dfa0d144d44e799f06059c30e8a8e8b3f055c0a9859e913b0f7c44e4e7580920042737c36d1ac9206e40d88b9047622aa735c5431381386612f8e9b02f52b5656a82e88fc7012c0b180c30fc533b60ee8a52980718c4283402b9c3200aa53bcc03068e0cec53b4c0394aa0d04519429d853a27b2279c34718050b2e16584f3065931b66368cec9cc327c40ee8a549b6f2fbc682837f19fd2a5e0908a97065d360e6f08a7d1b0529d61a3833b14e9091e0918247125933e66208d0518da33e23aecc211b8e0de46db45258a4a03bc3ae4e55838a05b21c3c3eb070d394e2198cee9ca3026430c4e4f8e02009a699c2591a652aae1a28aaa9c972b241994e458ad6390e05890e49baf10cc6eb4d659aca31d2720c0a1090d38fe0f784869c7b33848d48c4293bf277c0e44c6f98de17147ab4e3782ee0d42694cd29117607544964e2d962206ba710caaf068229e21c5c38b1ff538661a3833b14bd060e0c1817917192c9e7ab8dca805f00bc0314ad195a20722225c44b199d13be19984ef164d385e07f8aba991b46cc7408ac30fb23e424dcc54f03e626e25c9c9bd1ead))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c6306848d046200040c3423185fe38440938f6706420edc1da823111ee23cc8478c8e84630c844e382ff1ece34bc0eb8b4c81e70bfc7b384ed0a3a06d40db82650c7e0c8411489a9004e000406c8a950916113c1c980f31372271c87882dd01be10141188aec9373237447b88cf11fa1044546448b893e122a4d4c22905fe13b40da81b71ece099431f8321076e160c34389a9089e127c87888dd119e23f4847827518d526a670881270ea1099613282fe8f9306dc227432186420bfa1dbc3b70f9226a425982b29353486c3e443b7876e1f2647d81db03ae294c79089ee876f0edc3e482fe876f486c15942ff85fe3c8417f83b719e21ea447c43b783aa076c45687a905ff0bfc1db44a19faa1282464c9a70b6922fe25b8f6c85ff3e1c17f489d896e3f5228ac9ef01921bf472189a28943026431f84a10a29059612c816490f324d488e896c8bf7145c219411b9526046a182c5fb1b2a0c146d7481b89d63e2c58145c9889e06ec2e48e8e86f70dec61347d98ab62ffa0b2c57502c91f2e4f28a09099a28123c4c23f04a6230465b8822854b179c2f482a48e8712045154393889220440dd8a9b0392048461742c387260b0a17bc1db05ed1ad626085468d372ed45e985d917a11a1e568826287d335f42ec8d7e86ff37ec0e681db07d10dce3ae837f06e636ea337c967039a23b232ccb6f168a0df46e345a5813216922a3c45b0e86151a1f4c8b7222e2502118c3e9146d06861188159034118f631887ca8c4b0e0c7358246812f366c1818da8800f006457a8097000e1a4a311c40307fa472215bc557056d076609881d88bf70c342fd43e987d22a122a9c3eb0aa5184e3258e14813b02dc04e451b849a009a137c4ed0a350226044826e8be318940d945ed82ee38622e8c23516d915562e284030aa90ade12c82b68b8315d43c345718ae216ba2dfc6470b5e1b5c5af45b58482111a2c7c4b504b2290a2a9c1330b6902a60548b008a6341042c7452589621492294c0710cde154a1cec1371df20e72277c4ef0c7218bc52a44ef93da18ac4f844d59f2e1bec79e8ec082a7055c0a9802d00622c92242ccd50a621212061c0c3043d12be43c83ed113911fe04c8aea876f403c8de43b39da63c5c76c43b184b62c021bbc13b020239c40758e7486eb04ec053825b102203821b5c36b12520f9c47b436b87be104205cc2d30172365a1a7c03900d90ca62908686860f0fbc31142f785da171c7198c36856f0c1c36c42ab8c2211dc11c869e8553068c013419588b22b847c2417d878e4092095ca73244d03360ee812b06c101e60be8201055205f415b820b0a7a003c0fa91df07fa100c8e482ab0db248bc17b8b9f0eda209c70f832900f20c346b3840307fa4724007837680f3003c8d38e2f0d221ad41fe81f50ba635ec6a38c051ae6065413b8079019a0a2c70d834f1ac2248217bc52917f2348469b91a715ca01e470e42b7989e0aa41fe8403055605f40fa86d9245e003c41391c914d50aae15483fd080605f40fa800f04024724155845d18ba2f6c63f8a6b1d710aae0fa82ab02fa080400786d9245e3b2415b81b305ee0cde0f5848685ef39f46b442b7803a05dc00781f508ba053c34986cf05520ff4201817d0402472444683291cb20dda155c2a907fa100c0be82012392003c0fa845d02ee14a46278bf9225a34da154c17d001e0adc0bb82a9189e2fe46908d3f055634ea154d22f03ea1b640be8f29056e1e1c76489a90a2e01cc31b8201165217cc2ae854f14d21ac418e800f036606b4014901318de34b41db912705510ade0fa8a7b1e5207d436c922f001e0adc0058a650eda243c5aa42b7863a42ac0fa86d9245e003c7648d67175e0bdc5cf876d098622844138cd907d2197c40d417d83ea1b64917800f1d92028407f8f290c26340407d80f7151e17d40c3817d03622ebc3b6890f1899062e5648ed0801f003c235855f1d81003e00781f5031635048f68ec1087a0bf42f98e2501fe03e48b08ec90ba60adc40783b32392082215bc3631b3a10cc66183311c062e2400881ef037507d60fa82b70be603f472f80ff001e35048b091ed0b7e082c10481a9034a47240bb84a709623b041708c61020a37e449b8d9e860f18f425284af0bd90ade2af833703ea0dd423384a709720c1c2e082b71cce3ca41b58d5d0a9e113c0db81ff1aea449c8a885f10c4e16fc76485d31d820aa41d88c8d003511f68b190ba876310cc1648dca855347cc8c88e8123663e4456189370fb20aa46258328873b2174037437586ea07d419b8e4085ef243c17b437584020dae19b846703ea14bc15b85bf1d9207ec2538e9502ee06ac16e82db1cfe10cc671433788ce07d425382b71e520cdc297844f037206dc1b5800b0f0e05d21b5c01102c607da19bc1f5034a129c15b8f2919360cdc0ba800b0b3e080219bc1f508ce129c0db8e0b1372113a183c1f5056e29ba04ec09d1fb50ade0fa80fd1cbe3fe407f80f90bd20ff420183db08ce129c2e084b90a7a16fc2468ec90ba62aec83b8307089213140db82b70aca2ddc19b824116e20dac00d8ca508650dae74091b3026e22fa19bc1b70402472419b81eb043a3a0a19bc4b916ca2dc416d83b0860f07d425384670a9e113a0fac36b01ee03ec2df8337060e0dd476480ff2156155c05085f508ce12ec23f8e9b081a) (ReplayFast.packedGroup 6 0x1af43b289850c6240cc8a1897506b225f231ec9830dc236144c08e290e461d3c390876506921b444c287111162125431e860316cd1c461288cc48dc308a473b46d183b61ea445846ad92ba253413a8ec9130d1aae24690f08d37261c200896a8d0705a413146778aba153c5344655848224e21b9c4cd12d50dc61b9875d184e0dc460d4619835e2c440d9409981322c5a2fac0990c3104ae04c812a8be3026458744178132105a2e2c0990be1161604c89a08ac30264592454b8132200a043c099010d14d604c8db88a6702645b845318132214a28ac0991685140e04c8b2c8067026401944f181321c42250c0990da1122e04c8676882702642994411813217d2207c0991029102e0ee840986923b1a1dbcf7f06a6414a1bec09901ee2e7407d803285ff0bfc0d9437b9b4e36646e28c810a0633fa17fc09905fe0dec20984a511fd0dee23382ff035634040cf42ff81320dec17f8afb0d8e42940dd437b88ce0c845bd819f097602846808c9c8643026417fc4a317e90b1e04c89d8856f16141de42b586fa0dea094c1310251099609a81dd00b23ba41b041858b8a2cc2079c86300862372057c0f3015e158413284b70309099611482ff058e01741328411056e3d9c4f1840f01e602bc0fa89f1091a27bc314848b134609f42b582b513da0a7426f81b5139a16e4250853113d60e4c34b42c784ca104417f82b71ece278c20780f3015e07d424681b5139a38440e4829d030a13bc26c860f058e0c8412083b6864327bc11489f10b7209ec2b584a10a6227ac2148696856f02bc07981a5034e0c82057c265082203cc057854b13dd02be0578517030902be114841104ca02bc4f886290b060adc07982ff081214d44d1856b036a273425089eb04ae218c0978231001602841c982a713ca1a5c4f491590a2a102c074876b00ca1fe2250c257196e218a204c5170822099417f806701e627b414e8ca921d50ade132841108120adc4f7440985fe13b4163c18504b203ca15bc41104ca0bfc07984ed030a02bc4f881b5139a16e413d84f713c6103c27784d90a6a268c2b5873104ae3a3409787ac815f099420880f305fe3b240da89eb139a102413d84a1030a27b41148637238e04dc15b861d09b2183c30b84f509ee13c48b090ab1c56144c4f1853d07b627a44f78059214e396c84480e913ce1c7439482bf0d061c2c057911f07810ade20882ff01e612841328ec913d6471c4f6853513460b1c15b89ee858f09942088ec913d60bfc0798137058e055c0af90f510c6071440882b2858f15ac13284111d9227ac31b82ff036a273413d84091ece26f40e489e3224e014402e84df13d203a42de872f02261c7443182c7134e0f6c594453585fe43fc07944a189da1282132c265056b145c25b80f284cb158420880f305fe061411486551d1a04c4676863504ca09041db8fa501621f842e887ad0eea1aac35280910e42123433f876101a21e1401c853d035e08240da8bd5027e03f42f98535056a1414879426588220bfc0798561030a09041db826519da18d432a8e8d026240e43f881f5036a077429a4265891a055c2b080f30822061467686551d1a04c4114869b04ca09040d780ad076e00e405880d10cf219fc35287690d0d1a6e07984110ac2061432a8e8d19da18d40988229048206bc01c83b7016215ac06890e50cf219fc29e85430d4a1da47308d6f0d0f43e47dd87848cab03cc12b81848ac303cc2a5c25901e60bfc56f818489170904079444b8aba113a0c2c18508231ea4079418585fe06dc04c82ff01e60614190841100f239840bb844b035a44540af81610dfa06d40e28b9d041608047fa852f0e7a113c07e856108d6099432a8bed0bba2e42225c41100f2012c5ce84b10a4a2c840cf44118822107625c81ac8823057c0b081b7173a23fc10543b7934607744da4355901e152c5f8432181e60bfc1908355041608040d9852f08ce0e9e0e28a68872704fc1ff80a300210d560d580f2864303cc0d582ff01e6057c5ce42b3813204ec58642659bd228ea118ce0b153506160798183809a45aa079c18301e639dc159418381e60acc0c280f305fe08fc1298231004e361413281571ece10cc0c1426581e60edc0ed887d149a010c370423183b626d20c2c0f3056603cc1db8d85175e1e2447b40f39e42099419082ff076e160c0798231030a37441d342318b062e7c1d341858c1a090c11840f383ae0c844e3860d05fe13b41db8583026e1044079835504c610747978a3113ce11dc81f8185072510760008de10d0d0d5631f89f1082203cc19089c7076e04dc17f84ed048634c4225886318162ee420e80430f9e333426b869b13ce282c1aa846702d1104611480f2874f23dc09b863f11fa237430581b5119e09d43718a8d18d6469447883db0822423c35e9085210e28c4383834d11e60afc1d34231996a0bfa079c321076e160c17f81d7091637443568001146211dc03e823101e51ab61db85831ba201f45d880f300ce08c2245c2ff09da3e0c132860d14c908c60ab82650c7e183419083b71bc208c44e3839383ae268c88b88631e5e279c7e086ad0f8d08c647b88fd118204dc87a88231e5e23cc8538c6b0bb234fa079c2650c7e0c8417f83b70b0638447b381b7024e01740da80f3145a374411890f111ba23dc46788fd211e09d485889dd1045)) (q (ReplayFast.packedGroup 6 0xc042ab9127003601e40fa800f06023afc764816f11aa153c2ae855f03f645443a4805f04c6086c0b481bb1e2e110c5b481710bd2002c1b4919080bf0aa42e98241093a017c030867680bf1d2430c8a4900be0cd20b7c1f5001e43c457483508037029c40883d903ea003c1808ec90ba6006c2218449099213140db84cb16c2449c0b784030bd203e42b08b6900be00442c285810afe0f6418e83ad06590c760538301013a07ec580405f80be12720b7d127088607d400784570276029c40880c906022ca408082b301d60c741b48a6f06de1b1400186730d2205bc87888f11f0a317a0b7c0291c0a05ba0b5c0290171006e09d80a710220c042a7855d089e006c8558b2914ce3d9415981bb02d62a6a00dc3010a9e157422784b514e240940fa8a7b014e003c76485d3054a43c45d7801a896b07d41808a6f04ae0a940d6449d8866006a1ecc55706032afc0078ec91d7e12742f9840307fa0c047648d6f093a17cc20182090c46174c1ec8d5b20ee2b8a180c937015e40941988301235d12766b7800f056a35bc10486230209114e5348b050461105e0e2850287b330fc5f58c6d19ed0ede0f79150856b2dbc32c82b518410ec60778a4a872b03bc76c83d907f62ada1b9c4671386113a18cc13f01fe10ac1be831886c71274306860b076d0cf646188e7039a258217cc45321e22d3a161c0fd01f216942c2429996c62c246be42979c4a0d8a0cdc36122ea41c2066d13f1d92029c05c83b122e60ddc1538039009a20441ff85611602014411480cd091a0b6c2068edb03360bf4313860f07060cb45e28a0113e628144f286f91411033609d80a70172012400880751022158402883ff07b6013401c913f07622b047648299052e033409a806b0cce1d6416183831382091c0ef81d7036a1fac46c42c3867a1ebc5574297a27e3b24026829907fe00e416189ed052e23a45118a25142e26ac50283170a8618a4176856b05f20dcc03686690eca16421b9cd6d0d450b0e89f82c3015e189412381df03b60184472880d11bd0b0e064806d216e199c3ac86690eca189c1618373072a125447288e111da150c2668b1e872b281c5138a19099a305c63d879d163d0dce60a8db318f2117c04942c391ba268c4f7869721990a6602880391db6189c14c80af178a0a7446e89ef13da018424a8fe5072a325214cc05100720cec1a38297178a077c0eb81c51ece241214bc8e913f601847f290f083373b2416e8ad31db61b1c3068d82812700640498e2e82b704d48fc41418fea0502023c047056505064088b3a8137029c05c406980d2026c0a0921b0dfd0506034809b02b624dc566814120560964034415ba43601a20a0c09b00d2486c37f84b5126d026e04d883f00d20504114829912ba08b449c857502b60a5c4c3415b82b6123416189830532257404d883f028208dc4588069045a24e40cd8165129a1ed435f874f06e6142a0adc069013620fc0a0829912ba08b449c815b130e0b0c4c18639046e22c40b2894d04ea1ed42dc86bb0eb2105c29e83730bc1105e0348dd502810b0e0348141013620fc14c895d046e22c42c78536853301a4324814104520a620cdc229013620fc034819b12ba08b411b8939116215d439686e083373614370414192d605044ae819b1d7e261a0cdc19b130205044ae809b107e18b41f682c31be222c2161c71700d10a3612a922e833705044ae917700d105060cd809b107e04bc0a0828d0d761d640348647027e3b24859842d130e25ac4bf8aa31305066e04d883f130204bc0a0828d0d821c9436887fe828b440483841418282260456c8068828305044c181450d821c9404d883f025e01a472d83db23ce1a6a0a0c09b107e01a40a08f51130220144ba8059067e483c3d98039243a22c20a0c28900d218ec0a041458512026c41f812f00d20a543a081418c5e26044c381850d59026e0a2898300d2026c4c083490336128c25c84ad1162076c0a0895d0586063467a80690452168c2ce877f19ee0f6c2eb8417130d0b0e034819b0972051404d8981130622c40ed834905ba44c20a0c14100d1066e0a2898300d2026c4c08349058622c42c390f11fca093c0cd45878fee0b9a161c069009a0e141308b131d0d0516034808b8966145a034c06912ba18f40458587107d022e31e806912ba19540458043116212dc12882c31989022e31e806912ba05144c0864d01160cfc70a8974811701a44ae863d130a022c520893880d3195431e8985051204d431a8069130244fc41f87110dfe22c414a80430d7a19ec3ae8edd12fa0d6439e89748ebb04d44c286350caa0a2438886ff052a1af433d863d00d2260489f883f1162010c562920e8e7b0cec4b547119f0e18f2034c9850c6a04d431e8711107e01a436887c70e4222743d68787127101a6388883f026a0a2432a86ff11621d0472e80430d82043c33680688e230a2432a87110dfe346c4b54711917e18f2370c9810da30d144b54655845218f44c28655107e08ec37a895c8cab18f44c2865512ba08e445f88b08cab161c31ec63d12ba260c32a883f0da22604160898504721b8402688b08dc308a48b546d19d92261c4c1896b099a0d1c31e893719e919564b58985130618f44ae823b05822604368849511623b244c386850d7a04d43188347099a34d43d686548da3260c31e895d06c2) (ReplayFast.packedGroup 6 0x894223876d009d134600d85ad231646ec1058d6701fe340424281ad125d133e30791b0898318a43b185e2897b44dc2668c388907433c2418332894702bc677449d94ea294a197c689065e14b42978cca875b4304364424f849e146a19ac61d075a0cd2237c3a1053e08220e9ce651c51065609084d10fe901f67cb8ec0809f013c0e9849c809f01f47608cc117620b64693846f1a7e34f469780a9009e012c013404f815213fc6608bb1014a013c5fc8177032a313a237ccc1176211bc16e8d2088df331469f85351a5d115e0f18ede8873069c0134435950e0d1451d43f5812e30aa1f9c86310fa1fcc439439387fe10a4358860d076a0b441c9436387ea0d8a1d2c6350c5e2aba1c8cd0113bd0dae1b588f508ae248a1c4cc7d17b231ec62a8b3318e50dee34f83d1175d0c9652a834914a10c266ad8aab099a3772165c61b05471df449483ef1215084e00c86da82ab24bc49388eb121223ea0a4c04d1cd9004e23480131d8102e660f837a802702e400982cb002602e416e814902aa019c5e84155815e0c0c28e8067177905266678d05002602e416e82d71a06052425e84c105f633a20a4c45b0bb213e41b68469099e151c39f87450e8e10d429185210da61c6434a8149171e2f2c0a38391170105262ec836d1cae319c6248c7f04260e241d28c81053e0c3c1dc83f280270c9405c82dd08d22f046d68149093e36ac22d8d490bb213e41b682a3097a133c056874718261a54009815518e90a8e17d844f1b22147c35a414985ae361c1518dad1a920db405c846919de02bc6d585d908b6128c51784bb081a32c423782fb0292364426083091b4e0e246d1852108724772251c4a324362cfc12343259fe602b47f984f31b5a08241b684a702ee0b742348d491b562f0460985d90026441c63a8325022a368a0fbc1f7041113ce23484f31d8107de1b8808d239214e41b38ed31ede07da279c4b701720b2e7cb843284e3301c279833b110d02e623482d71f160b742ab854f082606e42ae80b905960f4425d40b9857a196c1389025015a02e48b383fb0a62098a2aec2d70826429421045578416080c73f80ad0579153e16b84130372429429244139f162c9a1fbcd4d0bae352a1b9c4b715dd078e20981e309da0fdc59583730c1a29943d543f7882612dc5ca8e1109020fdc78a441386e613b43ef84b70c1a19342098d2f004e2ec40338cc4882732bc3b6437389da127c0db8373040613b420984a9093e1f2229bc8331f7a20ba294c1370a5101c602b80711c9a3c8a0d0c8010d32068229ac30d015d14c609e8f648a071594047439584ea2422155cca118e9079e0ac876f0c06079a01ac0350a2d07b66d785d91b6100d625b8229011613d428180270556061c00d81ed088e2e1c10084670ac607ac68c803500223c5c7ab81531ede0e546e04513914620cc11d88ec8a0712dc11480271a02061a155c4b308d212dc013822905ae13d4790850310362bf46808ec114ca1f4c73c82ab19de2f048c981991a21140e25b822909ea2bf454744f5845239dc3b6419383262f7a0b1c0b32215030e0b180c289932cf457b8ffc86df12542b5836e898b1c1c60044b589d61c9a24ec0af1989065e0878792800f11540cb80068917207c11688bc88af0fb448e445383e20822225c1671b0111165ed8381190d110e2bb859488773544104441b802a2df2182c30519e50d762e583d506ba226a20bc0810b3d103e0ed83490c66010c11e8d631f31100e59a81d71d2d0ff60da81de876f002c24543af9bda38a2086c0570739005e00b810c86df005c7004113802e044a1b4c0171fc50c7600b8f5a8603005c39842a5802e1a0210dc0170cb905ae00b8608820f005c3c0408f802e1cba02fc05f136e30f202fc01d00322f9a00dc1f500be01e400d804d0365006e02f80790276006c0fa8ebf011e42ac0b58b6103be299c54d408f80be01e407f8b0080bf0c0402f85e70bd2100c1fe801b03ea3afc07f80f904360a9418e843b088611141d781df0b36041c3c58ba903f615ec047431d854a017c07c80ff0602179c75f836f175215841b481b7063a1fd21b4cebf054a006c0fa8a7b03bd0a96180805f0bce17a41ed8229003607d429e8ebf1d920a941b4836f08f62d845b491b31d0215947eb918f0ed21c9420d8ea3238d0dbe29a851286d30a9402f80f901fa07d410d81af0b4a004422183b703750a960fa821b035e017c07f83010bce17a420183fd036e0a9421d844509ea14c40fd91f308a50a9602f81f5001e086c18081b701f203f42d2801101fe0a94093831d985e112a152cf670b4a103c80b421b80be03f407c83010bce17a400d81f5054a054c10d81c50cee105a10dc171163217c42e2847a82d7220c4088b2902d60aca02fc1f521562d84794822900360c0429e8ebf1d92153c2ab855d03fe07ec594805f1aba33f47c881df23663a042b58257035e18cc42e8ac30072390a02fc30103f645440ff86b1165215742a781f521562d8400d8ebf1d92017c53782b303be06dc5e7405f8aae017c0ef8f57162246cc7408ac304820cd47c88433196d017e2ae85570a9e086a00dc3011d7e006c03c805f20ee409485585c30a5614542ae81ff03f62ca432d8d75043719dc341416f82de33d43c18d0682df05bc66d830f19bd05be1868ca680bf006c03c830103fe))) (q (q (ReplayFast.packedGroup 6 0x2e3460e42d3899e1c9a143c3730ffa0a1c27684d70fbe12dc0db853115660d541318b830ea10a1e0db85310a5a13b41b9846709ae12dc0ff855105a63b04594852b1c220bf4198828705c10b4e0db8531032b06542b040e18092204454c80e08313117c0c442a39d822252147c5b9051d09a67b18f98844b08d47224205845a013a086c01b021a0a8c1ed908282b7110c734410d87b604347be810d07b60ec41b5410d821a0fb40ad83db06d6081428b80ef093e12a436a851d07ad08164928b970b1602b43e882250272156c13488e703ba04d45f28c2d1a8a08a4102819284d3249427088b504d206d46a24269924a138445a858b172e02b43e882250272156c13481b511ad09a6473892503ba18bc6d086b90d5e02b42c5820903c23bac0858268844b160c47381dd026a20b44508893185a1af42ff870706a63f3c6a28c630a7a0e7a0adc10d07ce0f6c3d8815b073623920adc0ad02b60a9c48f415b899a3f2c09c8629098a02b409f8f65044a0d1c06281dd05a601440ad42d38262077461684d91f9604e4066839b05a508960668207044a207c4178135052a16e41a386b91dd61abc78044c59f9602b409c84c5054e2392262c0cd04760a9c415410d9f2e0f6c1b580ef14960432221c13d01de0d54080410d92520d14476810d125a1f444948833026e18ec21187230cd63bbc45d87210eca1a9c8ab87df027202b43438b29119638440db81690a6243b2086c10d0fa220ca086c123125223b431d8345019236fc160822916ae02b42ad820903d604340088e7911750d4e1a683531f7e24521b2c23b009d0cce11d80c485a720ac47289010d0a0d6419986bd098a244a01ac22922d600d20b8c243088d037606680dd11ce04ae026809a81bb110c40880cd13d605dc05380dd06ca13ac7a184ab0a2e004415984a9093e0184078817105a60b6c5c9832c81bb110c0bb80cd19de0cf428b8373003620440bb80a70276033406e8f8d186230cc5e180f9038a04aa221c0cd13d628740ed843f868e33ba20dc0a702762b1a204c0a706ed0fde02887ee82b709b40ad43d38eda0f36131804e874b10342be437d8e6e40921b7c3f71a9d0d5605081ff01ee03ec1be841105c2004c1734339887e0f4a189c2611d0d099625b881a818b0ce41324037818a00da08fc11f154909b631c83a4803b007420d41d98c720762133c0af1235005e1f2801684bb0d14189415598ca3d9a09cc139124e36140aa89c119de23ec0aa83471255055609c8f51124d04e613688eb04ce006c49781391172097441488fa827309b4475813904ce0554495801b125e138424d88fa84db04dc13381551256006c4978701106223ec1f684cd09361ccc62286f109ba00fc5a5426782aa24ac133801b125e27047588e770c16183c1508137036a236c11f85b9072223ec1f684cd08020ef438e871f0a7a1abc3728209062a07847fa82eb04da407c074892082ab099c00d892f02aa3c8447588fb06aa100c12e8909006a0d760538b0084bb06d412e4355826e099c00d892f11f608ac391866b1e4223ac0aa8acb006a0d3c8b54267868a23ea115c62d21d10556790801b125e23ec1a28419045223ac0aa8acb04ba06d420141cf8a9a1564534410386aa006c44081cf10c6099c13a885f036a20ec115810316a621ec1ae887d1cca48b21aac10306ba36d2115c01b110208ac2ee82668457073c431810310f6006c440835d10fa099c13a885f036a08aa133c10306ba21f40e7886310f602bc204422b8f2e20ea0e7c10310f60d7443e81cf036a151a0e7c85f003622042dc827b020621ec09b835d1b6a21f431580af243621fc73b82290886094411f88751046214424a81cf06de40fc41d84df10ee21cc16483548207040c7cb8874820708ac56c810304ce361443183f310460d7443e80af10fe125409a8c528207155c6c2886307e6208c1ae887d00362204315860309be1384439883b06b23e2c56c8877057e21fc5cf83cd1f36040c78e876884cf155c6c2886306ba21f4057822b0a9e099c27d8ad923ea21fa2a7c55706ba21f41158d8510c613fc56c887f015e47d2115cd8507e608a45cf86570456153416386d684cf0d7443e8d8510c60fcc41180af026a099c2a74557803622042a1854f95b221fa115c22904550fce1f987a910c50fce00d835d0512220443e80af07e609d442f81b5214a06e441d852500ae398c792869d045219b40d980391b110fce1ae887d015e33241f9854f0b2d151e0e9883a86bb3c841ae4443845208fc864885086bb145c7a884b310c621ec31d84b7104621fc36f86c10e4a0d748b8887286bb218c25b882310f621fc36f86bd0eca2e7c24680af093e12a422191f5208e0d7429e83db0bd5110e43f863f06bb21ec43180af0886411c2b483db095e21dc077835c89a302bc26845398a723fcc29c855b002514e656c84a320ce430444b835b0ebe0b6429c825f175d14e6833889706b60b640d9453593660d244da448b826a04bc436422b973e0abc32b42198456122c46641c58432071459d4531893e30a2291c13503ba0ae228fc3730c41146e52e8c82864f0db48268db6857318bc19382b889e7096439644d189a211ac7fc8df5209a0ddc5908b2909e60b646878cef00fa10cc27cc035009d13ce7fc8df506ee359c82687d9199e39dc00d81b30dee) (ReplayFast.packedGroup 6 0x5c40c0888f046e08ec01885c1151105c6114835d168d041e2fb85ff0a1d03d6317827922863f4c6b0856908aa2b6c23a853f0e6a37dc369872b0b661c4c271810680b705c44f2813500b608a407a80af04ae09641208103147a26c431a87d482e303d4128805b9cee03d402d81830205016e4f280f5015e04c40d08a390c76069c02d8e350d720a4c9018295147a08b44d889d702e1069e0d08a3901ea02bc03481a70f2a3e1c6ad41a781ea08ec1168a3d136212e487f405b815e06fc0ab805b1452013c4f281a101ea08ec1168a3d1362275c0b28805034d06fe4f280f5009e08ec20e8a3c834f27546ad82668343068407a84b90dae013c11689b083430d9451e419f8a7a227a0c0c22906b905c60b289d482530d0440e40f5830203d456c8103004e067c07a88f102e2279411b80af14721d0435e867b1742040c1228129136105c607a8649015e06840b88cee8343356c251419f91e20604021810283030dd407a4159815e2e9a07ac0af19de03d428b80f502b206045148171227e23c408180af00861464276806909ce12342548531034226c470482a31abd06060ac80f50c2605c670a851a81eb128c6ad8159216e331c4788d85147a040c11e8a3b0c62279407a86bd0eca450c0c08a3482b3128c0b88cc71476189c51e88f11ab6193c4f28159104e03d408186bd0eca450c51a8a3b11e206061ac878f145105c647880af02e2009c6c9810282e3192c51c864d13ca04d44788a3d0dbe1b0439286271d860f6c204416d814e0bd20acc9e507ae28f431a80af026a0a54360872502b228fc3208a391ab61f1a0acc5d3019a1942016c16d005a120a0a0d08308660bf2049c093028206a425c84b11d923e5c84180ff033d050601380cd012503d60ec80cd0205024e0498e4f035239da049c171096205646778171087a114407a82dd05b6077c0138f8b019211fc17d8c0f05fa316c09d80f9028201d4049417182e21eac0d38e9b0872093c1ae417182e2006c0ac80f505ba06040bb81a9090e39bc0cf80811aea46ba0c0c15919de03d416e81df137a46ba0b8c4b906ea009a0acc15908660b6c013804b0962129c0088f8b082606e42e4415988660d7402482db009a08a40ac840d152e026456482dd1f16188407a804d0e02077c5718d7503de2e4a0accd33009d03d62518171009a2ebc07a853508660b6c7c5818102b218840578c92830325bc1a4897081eb03d4698804e81eb128c0b8804d01ea2eba0b8c0af05ba38dc013416780b2137c29440f5815e33bc114817705ba10cc16d8f8b112a0602018c27f02e220bc0f2890d037e00c446380f50272150c2b582d1046a247c23e85b7098103d60b88031037e486c4748c8904fe05c441781e5121a04bc3b386c10e4a154c56c8924806306fc13f817103ca2434018892507d60eec47490ad0452130c0f2890d04fe00c449281bf243615d44748f8f03be02560b38d80806306fc13f8171105e04bc04a88e90c5e00c446c85b908fa03d411484c30aea3f3429e854d0ab2178c3b8877b0d5e1b0c6d081df131e3c0418e80e9123e0e4415340f584fe16e404a88e90c5e05c4417812f03ca24343b386bb0eb2178c3f5853d027209141574031812a23a40df827f02e220bc09781e5121a06d407a81df123e0f9415c80310a8632fc1228138837f09fc0b8882f03ca243410788e90c5e09d446c8357036a03d445b81df123e015c1f283e100621f6c35e86b90e0e38d40e081bf0c06055c0b18b73122d00c68b3861503d206d411484c30442088c01887430b7d0f8602b827f02e220bc0f2890d124a154c823871d045238d42d4822086af09fc10788e904ea23640b881e5121a32241ab892507d60ff48234357841e0d5c1b5cad902710d5e0b8858307a5083e13f8171105e04bc0f2890d243604e41dd88c7046a432410742d184fe05c4417812f03ca2434655823521920244153892484ff006c496417183ca2434066892505a2247c1ee8137014e1c04474801b125a0dd409c827f0dc6150c39088d90eca1e140b888c685a30b4438088e885a3033449281370276006c49680ef175e23e411587230cd618b40f2890d07d63bbc45b81b511b2204413a8b3b1d3e0fdc02e822900722d6a0f2c1e5105e029c00d8f970fa223e45d7836b05a20d5c474801b125a3e5c4928e9f159609d40ef81b511b107961ab81e501920f4c0f2813906ae23a411d8f97124a006c496846f11b206d407a81df123e0f84634446f84ea2ebc858435783ca04e47cb8925003624b4380882f015a23e423887210d4e1d941ab83bb118d0d5e2b590f9046a3eec7eb41e586ea0792168c2291601079690d88e91f2e2ebc4928137003624b447c822b0e4619ac77788b7105e02b40f2846f101e0d5c8ff828585a200420f2c55b015a08241fd81b5050a0e7c00981e51fe911be2ad8f97124a04dc00d892d11f22ebc11587210d4e245c23780b3092e326483344afa1b61ed224bc229048a156c46382090ada3c3a23ec10d11f10fce0988919160d0f5e47882391479059e0b38a8e876303341f943538c0a2b947ee8c0883a307740e88952860b3e2c24b42fd99de0c140574265896e433c13240b98a3a0a1c25b802711aa2bf425584b30452123429e81fb05a6098c6ae881319ae3b6405c885d05fa33bc19e840308fa12ba17ec4770c22)) (q (ReplayFast.packedGroup 6 0x139c28884a901ae433c18f826280bb022c02e921b03bd017602e83550182021c90d80cb00ba022c12282091fea083a060d21b01160ff2043d21b01160ff402e80330036032c1228d3303fe00142a6855b03f60b944c78de1036e145404381c91536049c59480c107920b7a065c05d048a032c13f805c8197017412d921b004e032c5dc808b0b42091c2c18031004e43ac85a80af099a362c1678dc88197378416b808b21e2069a02ec05d012b15d404a405d844615342ac921b03c6032c1ae8027011637840cc8f6721e233f43238c8b00ba2e740c140cb85720d7401381e305ca0ac406541998b5e06dc54840cb83c6032c0db886681970d7490d885d0446156c045838303c61b641238207004e14f40278199006218ac66880cb070e112c0c942b98446078c0db83ad11fd02ae05582e4844716b40f1c223057202040fe8d0103c50ae6190820a8447080410184670a9a263c1c841e38b562a6a0d0c1cd1071061e01c84cd156a141a070c10d11b9035e25b81e307e2061c25b8027096e078c1f881a1030e0b6c06b80e10bdd068607182db14b503c6078809b034103c6111851705b613ac72583d10a3e0b6c84b84a9093e2ca414180f11725068628b8223100a13ac66184b7034200cc25a8263041207ac00841a1895212dc40284eb1986009c25b81a1030d00d601a804e844713ac6618b9c83970dec23b851b2246088c2d381cb17ba0e0464b41f189ce13b440c853b03e206ea15acb79061a0c0c64f41259b92321461281251971034e0698cee855f482421942ab835e0f2a151c4b70066037c32286fe85272fa44468cdc82a3054462d429180662ee2143c3fb088509a68dc896284cf0d1c26141919ff2004a0c7c13f01de0fe40be8101015a3dd20bec10114ce167c5474173a1761c8c335826882830d7427c40e79f0e009a001c29104ce051c15885171f0e000c0198cef160202bc0138afd1f0e00d40c3890f0902054c53281728007082413381470562145c7c3820b19de02bc14380e715ca05040bc8693004e064420a86750192000c5f040e784ce051c75982b101ce063c63b838902fa316a133c51705220a8c7c38cef052600cc0f182671602009a149c51705260a1c0f142938526145c677829105463e1c00980df110a1bfa151c6f50ffa1c9c01984e70a62290410481f103e61ce2149c20b052303fc6d3818f89463e1c0868147062231ec7c3810d028e0c441ed8cef0a2e3e1c6d7810d031e05e45e3851f196509fe0198012835306a41b7426b88fe03ec07b84f084cf038c8c98d1084cb095c02740ab84b602ac07182dd032b16b4833904c8157065416e80ab1fe506262318188849f0904027422783220884113818f17d1089e6928bb68323088c11082271aee06445f4422797c6147c0494223844205e45f44221888a3172107c105041d086670783bc841f0e841c141eda336289a0f2c25920cd07465ab82750431070611689448333066484841bf812e37220d4caf903d9069e8638030805300a489241a18902115c25d41959bea16b20c1d19301c6081a0b8c215076e40720a3ccef055635a463a8cef05ba06446d4414199de063c0bb8ba5031a30cc5bf80330e962f241068215028e202c5d640998132009a08fc5c71ee2396a084c13101621f0c34340f583a2251c0ea81d1139d02e655e83670405007600e8e2e813b33bc8c98ac2810713341f686f080fb35e41be406389c2015c1a48528806700cc0fd81ff0106119c2d1806304ae17d41c5807c810707fc1bb803280c707fc019837700c6119c2d1838b03fe07ec019807d813a04ec748801080c718fc54085188067020c00d8251034a06a425b81ff03f6168c233807d05c202e407c80fd071600cc07a82d501f2006c084812700c610ec0ca878a8213203c2b040f581f2332c7b38d752342380a05cc01b02ee2ca46ba81411caa0cc47018a930c2e29b423d82730aa20c2c0b78de513a901f600d8251048212dc0ff85a308ce0b5c7f9807d1ff2154432886b10a4a2bfc299408383fe07ec2d184670172024c25d8ad51ff2047c04140b983f6168c7a88f2115fa0a1c05c82631752099411340838d62298c1d2826280cf016419f839c807731443218083056900ae01d888f038200ec44780cd150e0a24015403b80ce28140c1803100762a1c7648a8b0c5e04bc07a8647151208ec08480690fb61af43d6804f048226ea084cec9151618bc0978171036a276c13a85b905221af435c867b0d5e09ac773810915061c5404882a681eb00ec76d8a8680cf00ec6c28a86807700ec015c05b140a00ac0b881a1126e006c0da8a8b072a276a01dc02b24362a2431990bb0e4239dc097823f034d00ae21a801b151606fc502880710120334447818315b22a240158a7f03ca00ec3f28275036a276a01dc23b0c5e04d401d8067052a1af436187070eca03d20f2ca050476060c3178135100e202403489370fb61af4361867b0e0e1d941f98edd004203d20e0c701140900ae1ac802a837f361421a41a78f5a26ea0c1c1d7046e016c0c18a8703430d1456581a0830708dc0eb81351d922a2c31782950d8219b435b818314be069c085805700d23b24545813f0df6109c1988a8307b60bac76a41a7846e075c7648a8b0c5e010c5e241a180362a2a0c1c1d7026a010c40e833b00b505c61148e77140a) (ReplayFast.packedGroup 6 0x14220d0c0030341081e0018206864b000c206431f80061fea18ec0031f210c4600189368617000c8df4309800646d217ec00315850bee00191b285f3000c8c742f780063a0217ac003159d0b8e0018e9a85c3000c4b142df8006211a16dc00313f50b56001897885a7000c4c542d18006288a167c00314390aee00189ce8573000c42b42b18006285a157c00313350a8e00189528543000c4ca429f8006250214ec00310d90a5e0018a0e84df000c4b8426b80062292126c0031449088e0018aa68437000c54e4217800629520c8c0031391062e001899c8283000c55740e78006264203cc35d00f1037e68180df01ce03c67fc802881cf064406fccef061e33fa062c00300b600ac53080c50f95036e6818d050bb2333a014c0031a0633bc014843315b23e5c00d808b01b6376466985d91a15036e001849d0056150c682408b800629da014c0df090a037c67780db1a060d54014820901160aec1fd902500060cc473f82d9162238b48788bae8117000c10485d319de389418480e7072e022c046818a81cf198c2ec8d04805303e41aa84d51b0a2b647cb8359054e3b6c0668e5506620a5c3078e03065a004466582d9162a00a206fc00319de036c1aa801b03923e5c1ac82a717de0a5c67c40db8006462c2d68d0319de1344554830309aa33a206cc00313a607744f040d78006035c43840bf8006394a049c0030986133428988a6806b000c0494029817e098a001c1410a2e00cc00180f11f0e34c407380d906e6012406d80d5041202242504003806a00a4019821701be03c40018f8706aa3d4434f82270a35085e014827f006900a6174802901e23d447c3800317661a7a014c0350136085c0148010842f3c8427480eb06aa006c7c3826303d602fc00f8208841f0e4410541f79c163adc534418d81ba21aa0b1c1771c79051e307823081030204243826a818f0de4112404582ee1b7411f80450ffa0fc2022c23f02ee031c013814705c60b242198044828f0ac41578146818f08fc063857f01262164219818c82b304840fb8102824302e446e80430192056205cc1f11d9201be7c3820f03e20ec4097812100de106406e89ed13de27c431489e7042e016c00b89e907f203bc153809106720d5459c80b90dfa2e743f184c6802f18a42b48163002e1de458f870309f633ea10bcf9703e1083e0f881211f2e1a5a0ffc1b911fd048656c81f081e712942b8406f83e2106406e8103025e04fc03780af024203cc4f683591ede278c15f805909be3c4c191412183e210b410b81f081e73d440f8406f83e2106405789a301e607fc4ac805701ba3b2409f83b1025e0d64216829d041e1bf410d81210cca01ba10dc0af13de15ac09789f100ae016c8ac8d1f0ed1085e1ac829c841f15cc07984f303e107fe0f8835901e607c41d8812f04de07fc05789e3053a3cea0ffc66501e6268c13e81f1076204bc05881ff041e278c02c821b01d206d44e6420f86b207c20ffc1f113da199437389e90baa0bac2e381fe824307c41b189e913da268c13e8fcb1d9227bc4f884ef0ad616dc04784df03fd03ce46e89a303e202bc0fb810301e6195c09780b101a219e433e8e350d4a19ac0908959009e098c3ef89ed025207fe1ac89e283ef03340f8c9eb03c6128a0f3c0570195078e5a680f1238d077e15f875683af1b2c8798603109d02de1ed80111b2e02dc159803907ed07560ed889880c7075403141cd84760fca0e5c24d1a4507265558324834f000c350401f88d6007a0adc3f902b5068602e89c083330db40fb413d868612f2090c1cd03cd046624682f881db0d0417b40178c52005a06bc4cd10d9034e17583be81970d241d785ce81830d242268e2881170d9c1c68208805b430c0698bf2804b009428b802c806f1bcc0dc844e805b00b40e6802d03aa00c2017cb870e9500960458033018201740658f2106aa08245d480d7004a046409d80fd0132098c5c18217111607ac7ab8011076600da012cf2117520d54019854b167600940dd84530a61009601984e7099603c406f8519004a00bc001864b0395035e09080ef01f22a4c0448d31042a00de01b829f0545032e0ef805d027a103424680ed0a96077c3808027003634a405781df1b0a0174150808b045230640188891175e12f2060c08b04fe030479080cb1772069a065ce4f0183022c0ef827f0a2d022e73b814103bd021e11e804e805b00b404580cb21e2021c37a8a410066127c25482d30e4e04540f840878116021c0eb802d01e203044ad40cb805a032c310803501961d2c01982151a020822065c5170059021e01685170116075c0658d85010e037441c4087810e123486780d70116075c0658d8500ba100c00d866f0c5240f47b7895e810f022c0eb80cb1b0a021c093c01b12cd021e0658d850116075c09381a10d5600b402e84030c5240f4043895e824f032c89f802c81af022c0eb80cb1b0a00b406b913f1071035e045805d0806075c499823301920f32065c02d1e420cf2016c08b03be36146fd81df1b0a0174150808b0196076c423804301ae0dfc4a0833f142a25e401686aa81af0eec0ef40cb8e02077a045c08b116a017409c80cb1e4200c41a4870109ca32dc1dd88a88197077c04588b501e222bc060c33f0005022e6c281df0c2622bc001833b015d021e325805d0a2e12ac89f85191ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x208476488ed030a00c42a18017101a238c1ac88de823f038400d88ed023e056447680311cb61c8c3a78349026e061426684d3115606d446685b9015a2eac1de411f823e00c446e84cd1849047e0188e5b0e461d3c38e86e706920614318821b057e074c46f805909be047c175822311da05640c387ee844700c489388dd0b9a239210dc0311cb61c74373907111be074e00d88dd0122074c410813b0062396c391874f11da134c455806110223a4415941d3830a006c47681d30062396c390870711ba086c2668fd311c60b246c5421b857e23740e980311cb61c8c3a7871f0dca0d2447684cd09a622ac53e82eb0629074e0188e5b0e3a1b9c1a48137030a18c446f84df023e0bac46e85cd034e23940da9127119a23b41b485b9099a0adc65d418584362084097803111ba04341b588e705e21c7438581d311da13340d086f1068e086422a853d091a0614466849b09ba136c09c87a10f46187c2a0852111c20f04056906711ca08248f4824507f603bc7fa83d483a70f6409c4185830a04e40e98de311cd06160c288ed06d6088c1184185830a04e2118c1590ba600c447388e111ca0f7426684051b89088e09c81a1006223742aa85fd11d9074e01881b503a622aa10dc375027102ce1a489651072103c65b88ab048224ca01fd219079e1d4a010c135052a1af43b287070cf602cc76e91431ac207347df8799004200fc24782c50ce2388a10bcad7011507c625f85b70b76194a0efc2c90bdd06de38b805c8323006c51386fb143e0b441a481f103da0fb40c883fb1b5d066e166801083230b4437d81f10036289c50f813708021c8c3a784d312ca1c7c3ac83ed03da18dc1a48a07032227f419882eb04ba06d44e885b9060e0ef429e85db078e472a0c8c2d10df607c400d8a27143e04dc20087230e9e134c4b2871d0dce0fb40f6863706921fa43f3805909be047c191831b24320bbc23a81db036a27442dc83bd0a82151430f400985e21c7c3728efb09b6002418a40a5809a013c025812d00e6121c052828082d736a463a82ad0d1a37dc096842e80c70ae4031883482bb160c742823d10a9051e6b48a5919c214146ec4141972638fc6ba412186760b6a089c0130051040640b8ce481d300ac504903314c1036600d80d913960194556814106920d7c04582c12172289c02187a902710366032801b155a05041a4835f011604bc0748101144e1c6c09c804321422a7c0a091cd01b1040655682c1028103a6032801b155a0504045899f01d21ea47928a2681d3267c0a0834906be04e402190a100c62a7c45986aa8117019400d808b155a05041a48cee81b329e40ef8f6e811708a4032801b0536022c5108237045a24a42e089c48117022c06c801b04520a6c1268349063e04bc2e088ed1c523c3404a896681b3006c0458229053603245ab824d069238a4391866b01d1022e11b822d019208a4144808b025e18ec21187230cd604042ba80d88203006c5ab80e9869e487206cc0d900361e1c04a81e71175036600d80310b820642045c06500360722032cad900ca006c06c808b028210fc52b40d981d2019400d8d85049a10fc090408b81d2022c00d80d915b20194136813104760a5435e867b1dba086c21f8a4481d3019400d80cd04d610fc081408b81b22b646c28065019a006c1ac808b04d621c4453888904e218e43d387c5057e08bc7b7885a81170d64032801b1a06036456c80e904da022c0a0836714f21e9c3e282bf045a3dbc4e540e99b0a019400d824d024227fc089812f01be207433286e70b9a171c50d83f90e75022e1ac80d900362b641368065026208ec14a86bd0cf6022c56287ae81b32b646c280650036036406f8a5702b203a40458cee81b300e456c8d8500ca006c06c8100822734ac1264101819a295c0ac8103042e04c411d80e91466022c0cd85b10f4903a6066810306b23e5c522860100b503660328b1c814734040d540a184b2006c0d58d0105fe082a032cd8500c900b6016834b07e90196080801b06ca091c06680a301420a9c0638064814304fc05082310c1e03fc21540a3827e0ffc21480a3028d01960328112818f191c12c80f3041606dc47f406583ba006c1368363048e09e41b2826b0056088c1be823b009e06d412080d9032202bc07480b10f5a0f8c38782a5078201940634113815e40946088c250606304a080c101015e006c126836513fe044c1ed83f914361734374870d036a3bdc06c4113815e006c1b284250c8e0d8c0da80d904f6189c00d89ff00b2093426f80cd10e204bc0ae8a1b0b9a0bb42de80e90dd21bac0b581130e1a15a44d783c51dfa284a0aec60b0569040600d80cd10e204bc1b28247027e05747b389af02ae0e1c1c180ef1f920d8c2e8809102010e0e1c18364870f006c1b283f90707409419842b58a3a3b62134cb79056a2dd2096d0c70259000e001826884cf000c133438180062c8a07ac00301e90276001809c8307000c0c1402b800600aa018c00300610dfe0018b5c86fb000c245426d800609b20e4c00303910dee001853686f3000c6f7437780060ff2138c00304e1091e001824686e7000c5cb436f800617b21b3c0031c410d9600189a486bf000c1af4363800637aa1abc0030bf10d0e00184328683000c261433f80060e0a19ec003175d0ce6001846480e7000c039432d8006) (ReplayFast.packedGroup 6 0x486c4b78103081e25ca035c06d00d6002409a8067004a03340328d03099a040c11b81d900861af4360867b0cda04a44b483591dba25b2036c06b1d92002409a8067004a09bc0c580df0c5e340c066802705be08dc021829517461b0418687c080d70024033806b00da08dc11c82df06ea0aba036c06b04de0a841a28009004a1e52035c0251a060024033806b099a25bc1608229046e0d74081406b803607240d34067804a340c018801b11761334456403b80a639dc01d40598012064c32b81d10fba2d5a029c3210b56014c2248b1b041e06ea029c42100ce014c02c8d01151d019e684820a80a71084163805280b312b42b785750b322a44029c1b91a25004e009827f0972014a009c27f05ae11a416e80131ff201e48b58ec11cee3e5c00f83990aa201f41978b29068602fc04e8a690305014e02e80df0a71014619c826d06be287a020c03103ce22b201fc4cd018900ee0278017801208a400b803f03020d043b6882703ba010407b80ff1a0203ec0be8813043e15e40fe8113007501060c0822900120d040ee801b004e340c37b8093173d00fe11480ad16022e7c7cb88a104ce0d0400481dd0036340c04984cd042d005e114841b04521db471881eb050a3dba004c05107b200fc004806b002e38a438e86e70e1601040438a1b02b2291c2e689ff00c213dc02982eb1c05014e7c481b513a50106028805d00b200fe004806b063e0d5c035805100ba005c0ac8df100e20a7201ec3ed04310026035831f00a2017409b80091a06078c21187230cd6025c2e7400980da005c01e8041008601ac09b809907720c7c028805d007e01c4033829d0f222194714834901961c7c02981590dca0fb4266831500120bac03a819b14f902660368017008601c4438409780ae000a043c31f049a259c71483491a7101c61ba805080db01ac028805d00e209340ac81e300da44da038c05100ba01ac1a48e2900db1c8c335806c80d700fc167805100ba0f6451080598bfa0562028c03f00d60144097818c80a3016401f806b1406287c0288087002e06340648043088208f40548a0d0592009c5da80710ed219fc336819701a101c60c68043047a11043c782f9092a164c2ca85430ace288413b81f50d66070c5dd406b80a2005c035840f010e0144035813321e61c8c33580170342010c036406b80a218dc02c8087002e01ac03881a1032204dc5038a1907ba396c38e8f0d0dce1c2c4b2809701760264508877313a202dc4fe80610d9902de1ee8e5b0e4619ac7e14099a39a3dbc6c689fc812f005c028808700d601c40d08059140e04dc31b819114320f7472d8f0d12ca025c24884930e461d3c38e86e70e421c1c3f487e7135a09f405a8a11017a02644fe84df20e2173415f83b5243207c42814099832201847ae81df204a0cd204bc19114320f7472d87230e9e1c7438587210e0e419408389fd00c2025c4d68099016a284204ccf5d03be0cd41a680d2812f064450c80bb239a28443b986cd13a101c6028801703b612540358071240e14f411491ba80e304dc028801703b6125404381d680d7014402c801710de081c0a58495240e150c04b405980a200fc00b806b00b2125403880a9016e081c43290650132056205bc017007e0144035805900e2103c054c86b0f1e27e2038c05900d6014401f801700e222844358441009e28348e6826280e301640288017081e056402c8051002e125404c80711c0d026603583ed012f006c438407182b201ac00d80d680b300fc035885d00a2021c00b81a110de010c0ac81911432287c31b906907be1c747868ab10e16259402c89fd06620bac7c481b513a101ae0288087007e01ac50f8637014e04ec2048e91016d01ae00d87d1013600e401f82f900a2005c24a808702b200d406e8a4700d6133404b812314360bac09b8ab10eb6042c2ff83c280d700d40288017092a3722028c0e100a200e404d405180e2038401f82cf026e0b4404387c70e4619ac053813b1d2200446cb806b015203ac028809881c3021c00b829d0086009c5e04071807e0b4417c82cf010e005c0158071003609341f580e1065a0a740218f99021e1fba070c3eb02da02f401c804907ee0aca038c01b05a20a5c2b4802b007e0b3c09b824d00e240b4053813b04523a4c17a4087807e021c0f182ce810f0d1c0ac403f82b23b2400b8ad9019a00fc1ac8f9700e2021c0708a26810f13341a38daa80e30934168837d0056150c08f403f827e033456c80871d92005c090803f049a0b6c158837d053a0d041f382ed0086013c131802700e200948128b8b177e05e407c81c5173101c6176824d103a01c433282e10e1606d43df82ba807f033456c80871d92005c0c3803f01da061443840ed9d92021c56c8187007e033400b80ed13ee21a2076c1211d92021c56c8187007e005c2668d430e9a1d643188495019a03b42db83e710ca359481e854313ea27cc0568392807f289c0f68a1913fa18ac01f418783b6005a090c34702410616126878f13fd047e00b8341053a093414b80431d15021e09f83f923f606441cd83f9019a3b2400b8185010e047a0c2c355054d047e0a5887101ae0fbc6e240e190e2110450940178062047c4738ec911da038400b88e511ba13341fc8dc4802f0564018811f11ce3b2447684cd01c2005c47083ff1b89005e08f88e7019a)) (q (ReplayFast.packedGroup 6 0x9d402a40479d920084425804300ce095c072806d1289008601080471d920134037899f0d0a1af43b286a70cf608ec02180670212093c4a24047804201bc00d8046804301bc03e808312de01bc03e8083009a020434286bd051208ec17d81310c720ccc4bb8021131247343d6893e81073e5c034804d03ba04c402180670106021c11d85430c0240242b5824f127a24ec18c82a6810f01340ee8131019201bc144804300ce264c09f80ef07f20a9c5338d0106aa25cc20881b1031e0d1c266848d09921d52041c04d03ba032403782890106021c264894306c21af435f87070e9e02d44c6835912f61c144b9408780de01340ee804300ce0904043898d0116015602a8078811712bc08840878086019c120804d03ba4474718807903c209d433087b481070f9402681dd026218e411d86850a86180414786bb201201e43ac856b163e1334021887900cd020603e8996808f011c4cc407d8036011a037c04300ce12e40f2804d03ba04d41ec804300ce12e42c18069010601bc1a4808701020fac0cf877f043208a42668e73170a01f40814081810e0f64041806f009a010c033884b01020b02043c3d9010601bc0218067097209841898385029239cc0fe82728107010c0338aa101062b6442240838086019c12c8083040a010c03382590c8e03cc25c81cb113e0f640268945010e355c2668934810f09d40ff80788107010c03383d9133212e444f853d04b201340ee81350b0618e413c804f045a24fc0b280790b7209d43da884d1aaa315c35c84fb093211cc047408182ca070203ec04d05820fac1a481dd026a010c11687b70f7201f426680832086086422a84db09ba021a03ec04d1a1a0b02026c04d0036062a026c07d009a0ffc09f839b015a09bc0738f6507ce01e413a8d52809b013416f8081055e08ec027804300ce0a2402682df010201a41578543047601f4317813504820a7c058856b19561e14112901501221da43b0803904ea0a9c38486a5054606e407380b521163e8c85282d303c2055c29282aa8103010c033825900fa010c03380811a460a7a040c04d040a0b7a03ec04d05be174c0218067054201bc01e816504b2081414f404d8ba6013402380cd054101360218067009a0a7c12585d31d4a15d4150907f119201ba026c04300ce0834026807d055e08bc021826500cd01f625c82610156404c0d6406f808e160c035804300ce01bc0c5836512ce04ac425808b058101be023806b063e01e403782e104ea01f4034826f068a242411487d880fb09d42dc83eb06da04dc021806704de0d1411589090e3e08a43ac85e30a7a02841058081040501be09b80790b72011c035804300ce0d24037806907d601f412c800301722d241de853d041603fc2ed407d84ea107a037c0470086019c12c87d8808f011c037407980f2255400d804712a2361403c89550036011c4a880cd106e0a8c318894701ea08ec4a4833312960d64010894e80f301e41ec895680f32524151807912a20d2409b85830f7a1eec021806707da133412c807d0936020c10c84db09ba11543ec8069010f150430f407d836e03d203cc04300ce45dc764895704b23f2c03480cd106e251c09a80f505462524266834707de01e4498822d0162224c61686bd0d76180c2ff86a70eb2084417981e1028501e602181cb00cd01be01e899e80db08bc027404780d600f4021806712ce062c1b2834915ae212c1608229045e251405389bf008d00f602180670f52010c033812b007a2594157804300ce0b042058229099209d44aa805583d216d40618b9c807b01540358063007a0b7c1708ad7068a09ba01ec34900d6018c0368055026e174c059803d00d244cc1f58003043100f62e9804300ce02b4105806f000614f401e406d8692018c02a813715ae040c1f684cd01062b2c2c4821880c7010c0958066808f029c09d80bb008e47da02ac04300ce1ea402180670256015417e830b05c208ec02180670f8e42c4303872104ea0b4c33d86a70eca03d4084911d053d015602180670692077403187210eca0154246806b1eda0bf40598cb7035a0c743c38d0118e101ae02187a900cd018e1a48137045602ba02ac1dd069218b42e9804300ce1f1c391874f0f52015429e837f080e02b4059820a80ab010c03387a90ba6163430180031805011631685b9056e0da2021c05502ee01ac0229177051a010c0c580791332212c31b8349053608a41248d58808705dc036804305be13340bb80251a05010e0bb8025008a010c2fe812f00d645dc01282a10c5a0d141158723053619ac114881d21420b54169880f065501160bb804500c6212401280d880c701141578177004a17f404b404582ee01b4022805500fa05dc0128d03099a006c03c405582ee0152022c177008a0156380806a808b027404c8631092a024c0228845088226248e680871089011604c840f0f1a0d2409b809d062e1254049817700d6009471492070d9603040eb87210e46180c26d84dd021e015403187070e9e142c22d804510820eac19483a8813b026424a809302ee009404e840f2312059c41e409d908a1e3c4bb406382ee057411e823300c502660498177004a0b7c1508137047a05cc1a2809782ee01b2049c1771b0a01aa043c93f025e441203ec04305bd01e6021884a80e345cc081406d80d6019c1378d850e02) (ReplayFast.packedGroup 6 0x7e400e401182a603f40088bd5149100761cf808d187500460f78010800f01140168007006e07ec0fc8227001a118400e86930d9e05dc0da8cad0b4e120484c81c702e20b8c3058436808b001c01b8177001a43c472482e4806f05dc0114007801a001c04d8020800f00dc0fd802d000e06947b38251048207e4114848d036a3fd41d08105008a22340248ec907d203a2024c1f903f604141d0851b1ad100de003802d001a06ac0b080370a5e119c3e44037841600b400681ab02be2c2a003c037004200c402481f90486094c0fd800706ee01fc7fa83a10a4d012601b8021001a45aa01bc02d001a06bc0d981fb08da057c1d381f3002100b6016800d03f607e401b802517d2001c0178af30b4e0a4a003cbe9000d011e12182150079001e0068af30f3604040ce8be719c2001c0648020806f00b40fd81f902ee090412880470526129c2588037022a373c0828310808f003459b40459e9a379a016c02d004700348b580230042082c680817a805b00b4020c00d014500b600681b30416119c0d5848100320224016403981c6008a01bc089006e1ce2016c175006e002c8f74023801a00840bd825f08ce014c1714019843a1e1a006c00d08fe00341aa800d0082008401a8d0103590036022800d04ae00d4020812d00610036006804500820084699804b003600640fd811b003e045c5a84019806a0114699804100420034025802305b2068c1288141060a02bc008801b031208240a780851a5a1a2c3468df31bee0064161836521060e7c0cc8a5d0351008e00d802901e207ec00f86b116a100660de8479037e046465c80231b1500360208021008a00d41a9868d1bee11740d1800d054e409401c8269005a0064096817f037d00e602080af2352051c024400d808200840258045006a11740d18047002201d40068f67137a17ec8d7400d808200841288d33003601440258a9310ba068c69882290072003417d82fd063a0bdc1b281410532432482b80ce801b2ba40b782830019012602091a90346017c0b1817f1921011e01a8045008246a401081a31ad235ec8d38d7d194613fc0bf4045808a0334020803504160114010804b1ad6011c7348ec9009e04b40398f97088e445457d81ba808f031c2df404586ba00d410580410042011482690671cee0292022ce77006a01140208021009e04b403983370401011601a800520ce160c02080210416011402485fb008d01261ad84890b822b9c03081ce808b00d4020858306a61a346fb86930d9e0114023c16b1ad101162c191a7008a396409240459af61e7c651404182ee01040278027009200d4021d0f1004e035415982431ad901060bb8181004d00f68788021807a0eec010921b0079008602180210272010402a8047025e00c427a833d196e1f3445e88c10e3a0434266813d1a0613f40224041808601540108047025e00c40da8003004a138424d8040808700f490d803d0776011c010801b007a0154021890b02723a14018862b025e0cf41b98057036a374c001405791ee04341b9833d015a23142b580b104fa00c431588d716d6015c6b2853d0412078487c86a90d4e1d3c1808f7909be000c4818e77050e055202bc56b006218ac3bb87710d4e0da47d184e109be055c0018f671205010e09c80310c5604bc1b6854300862dac73b823f05960dcc46285df0f5a1dda021c1b5004a010a02ac01b007a011c4948021243639dc09c8031069208fc65b88ca809b06d400140479b0a00f60238ad90042002409c80310d0a1ae471a8055008e01641ff804d07b6008409c801b00c600f40da805680c7008400480310d0a1afc3a786bb0eb21af43b281dd047618e41a384cd0bca143430181b522b2234a02cd083008d015e00480310d0a1aec3ac8057021a0ccc26685e511a1015e018800911de33ac3f940559cc6000a01ec0310012077409c804700420d64479803d243e0732026c1390042002401886850d821bb40ee8047003624441ac83d3028a241a023c009003600c4023804d00aa33ac2054055815e06d4020404d867a00840048131008e043400d804d04760684018865f000604e411481b5012a0162026c031021a0bc439486c306c20022023c01b00620dcc0ea8d028083010447b402180aa04e40238021006201344168349026e06d473b801b103e20cc2dc810306f604341788d031a3a1c742a1870b06f208fc143815510563bdc4124055a436011e02a83d9040e011a02ac207001200c4026882d0692040c08680170efd01366c282071d92011e1bd8d0280870dcc681403d806200940d3812d068e004c1a840218e02008400180570f52009401880cb10590086327914700e245cc32791771d92000c012803106f620cc09c84e1068e37f4315874d0eb2056c214882b0fae1bba001c04300ce00f4870802105c2010c03380b9068e00f47648002807b011c0218067009a00f438b8047009a174c01082e10692000e0018daa809b00840358126808f008403589608043018c023802100de01f4422404780420134144804300ce3b2402a8047019a0bf44258135027e0ffc056839b1eca0ec4421807910c213341f382751e110156010806f019a2122023c069008e150c01082890086019c06682fd026a0154804856b049e20d202ac2890042011c2a1806f009a010c03382290992063c42183e50a46))) (q (q (ReplayFast.packedGroup 5 0x91412c8b58801700040058194801b016c001400b84b20174020400986ba096c000c0010452002c0048d01000d002e000800b001208a400380170082016c02c823500c60064100400b8002002c004c04100023db4004828b0029002e020800b00d2431c039400b8042002411b8206800300040274007835a00f2000c35500020104005800d03f6413405782e9055235d4003400d8002002c104801b04820824020800d035e012c69690c700f200aa006c2090022431c036802a801700340fd8001008243b42a880250482002c22e836d003a121c03a803f17f60112005c55f0aa214f4876804100023fe41c78b290d622d440058487035e003c02b815715e2016c02c807100c6017c3148e0c804b0084131802500de43c2006c00d21da000410487ed1b9e006c243801d801e0b9200dc04704c5003e0d7807d000500360078015001a00b42ec806503920072000c04f04ae013c053813b1d22026c01880250002015400d40318136340c0288cef09fe010c018407d837a1862012c1bd0049001e003815080070e9c001402f837a00ba03dc007044101e6003809e80ef06f45244071837a0d92037c169000501b6003807a80d7001c08e4069a1fe000a033cf670005018e0de831c80c306f4188405f837a0c2202dc1bd05f901660de82f680af29a400140559f16000a028c007188501260038c3c808b001c5ed4041800e310201fc00718b900e60038bd6806f001c623402d800e321a014c0070056016c01f8c848047096412d8020803f09441298020803b001c63a401b800e03341a18c74802b001c62b400d990a001e00380150045001e00d8007001a0d54148820880370054010800d0135005600a8041002a001c100401586aa001c00a80330411005600682e906aa005400e8015002600340d78007005a2ed40248036802b004c00a8dc908b200540bb80071a2e3094104904f20f9005600a8013000e08240168d5508d600a200ac007041200b422f8177002a05343478e3904b200e428080450036413400f836d00ee415a024c20908d60af432d8b2903ed01165fe8c2118260c3c218403988be05dc0038cbd17de0c9c83e4037801a2e045e68213177900a622f801302ee001c68a8c231b86084c0148d9a805b3fe407f820880532b7483e401d801a2f42003c00d000e004c014801d005a097c3808020805b00740148007002600341298bb9004100a600e802d003a008c003801d002600a402e800d008e026c131402d83fa07ec0068038803b001c009800d036607ec0fc81af042a004400e8013005a07bc61d402d9fea0dc4096802a803b001c009800d035e06cc10a801103f6) (ReplayFast.packedGroup 3 0x82a002c20100d614bc0064003800200d4001825506aa000c00f8001183200cc1048251005e0e0402690988007000401a8355000200cc009807b03ea08a4104800302ee069425384b1048204541d08c5900c2019c0144003800200cc00980030b06017401c8049006e036c2a44003800200cc001802117063062001c0010066004c03d83250486000c19f804080070e8c1d08c3520020ddc6064001800239dc000823f04a2007c8788de104a6009c1734001801200040058003001e001c7558b9c800700240088007001600046b3820b04020014010854d243a121c0258e3f000607ac03b401180160004007c0231a66)) (q (ReplayFast.packedGroup 1 0xd404d80010006014c003846706de00840d58d010006026c0008053000e119c1b780210356001402040078002000c00381ab0075001e0018203082e) (ReplayFast.packedGroup 0 0x18e770002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26864 : (runProg 6 (evenMask 217) (s26864,get4 s26864 0) p26864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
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
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h44 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R (R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94) u118 118)
  have u70 := (R (R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94) u118 118)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u6 := (R u70 Z247 70)
  have u66 := (R u86 (R u78 (R u70 Z290 70) 78) 86)
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s26864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5733,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u78 Z2390 78),(R Z7130 u104 104),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z440 65),(R Z5028 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5843,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3460⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5287,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1926,(R (R Z6275 u44 44) u108 108),Z1926,Z1926⟩,⟨Z2872,(R (R (R Z7558 u44 44) u88 88) u108 108),Z2872,Z2872⟩,Z3708⟩,⟨⟨Z975,Z5490,Z975,Z975⟩,⟨Z2156,(R (R Z6743 u44 44) u108 108),Z2156,Z2156⟩,⟨Z3068,Z7765,Z3068,Z3068⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4926,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1389,Z5749,Z1389,Z1389⟩,⟨Z2478,(R (R Z7163 u44 44) u108 108),Z2478,Z2478⟩,(R u127 Z3260 127)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5052,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5863,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2680,(R Z7355 u104 104),Z2680,Z2680⟩,Z3547⟩,⟨⟨(R u79 Z748 79),Z5305,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2001,(R Z6512 u94 94),Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R (R Z7647 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3760⟩,⟨⟨Z995,Z5587,Z995,Z995⟩,⟨(R Z2186 u108 108),(R Z6794 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3110,Z7816,Z3110,Z3110⟩,Z4209⟩⟩,⟨⟨⟨(R u8 Z153 8),Z4960,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u90 Z1422 90),(R Z5803 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2528 113),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z551 79),(R Z5238 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1786 u36 36),Z6007,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),(R Z7502 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩,⟨⟨(R u79 Z790 79),Z5440,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u8 Z2040 8),Z6608,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2971,(R (R Z7681 u44 44) u108 108),Z2971,Z2971⟩,Z3813⟩,⟨⟨(R Z1153 u21 21),Z5643,(R Z1153 u21 21),(R Z1153 u21 21)⟩,⟨Z2318,(R (R (R Z6864 u44 44) u104 104) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z7841,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4344⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4997,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1440,Z5822,Z1440,Z1440⟩,⟨(R u49 Z2549 49),(R Z7254 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3352⟩,⟨⟨(R Z614 u108 108),Z5261,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z6190 u82 82) u94 94),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z7528 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3665⟩,⟨⟨Z950,Z5460,Z950,Z950⟩,⟨Z2128,(R (R Z6675 u44 44) u108 108),Z2128,Z2128⟩,⟨(R u90 Z3011 90),(R Z7741 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3858⟩,⟨⟨Z1235,Z5706,Z1235,Z1235⟩,⟨Z2351,(R Z7061 u104 104),Z2351,Z2351⟩,Z3199,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5737,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7134,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z449 65),Z5035,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1606,Z5850,Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R (R Z7288 u82 82) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩,⟨⟨(R u15 Z731 15),Z5292,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1932,(R (R (R Z6382 u44 44) u88 88) u108 108),Z1932,Z1932⟩,⟨Z2881,(R Z7563 u88 88),Z2881,Z2881⟩,Z3722⟩,⟨⟨Z979,Z5495,Z979,Z979⟩,⟨Z2167,(R Z6754 u82 82),Z2167,Z2167⟩,⟨Z3086,(R (R Z7788 u44 44) u108 108),Z3086,Z3086⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4931,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,(R Z5789 u102 102),Z1394,Z1394⟩,⟨(R Z2503 u108 108),Z7169,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u78 Z498 78),Z5209,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5869,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2685 100),(R (R Z7365 u44 44) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3577⟩,⟨⟨(R u79 Z752 79),Z5309,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2019,(R (R Z6549 u44 44) u108 108),Z2019,Z2019⟩,⟨(R u113 Z2940 113),(R Z7660 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3764⟩,⟨⟨Z1016,Z5604,Z1016,Z1016⟩,⟨(R Z2212 u44 44),(R Z6803 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3119,(R (R (R Z7824 u44 44) u104 104) u108 108),Z3119,Z3119⟩,Z4224⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4964,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1427,(R Z5808 u102 102),Z1427,Z1427⟩,⟨(R u113 Z2534 113),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z565,Z5245,Z565,Z565⟩,⟨(R u100 Z1796 100),Z6015,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 (R u85 Z2744 85) 113),(R Z7511 u88 88),(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5445 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u8 Z2050 8),Z6619,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2991 u26 26),(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3823⟩,⟨⟨(R Z1180 u88 88),Z5651,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2327,(R Z6868 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R (R (R Z7846 u44 44) u108 108) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4428⟩⟩,⟨⟨⟨(R u8 (R Z374 u6 6) 8),Z5007,(R u8 (R Z374 u6 6) 8),(R u8 (R Z374 u6 6) 8)⟩,⟨Z1470,Z5828,Z1470,Z1470⟩,⟨(R u113 Z2570 113),(R (R Z7265 u82 82) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3394⟩,⟨⟨(R u15 Z634 15),Z5265,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6203 u82 82),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3682⟩,⟨⟨Z961,(R Z5473 u102 102),Z961,Z961⟩,⟨Z2134,(R (R Z6680 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3863⟩,⟨⟨(R u90 Z1262 90),(R Z5720 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2359,(R Z7087 u88 88),Z2359,Z2359⟩,Z3215,Z4547⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4680,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1364,Z5741,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7147 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3251 127)⟩,⟨⟨Z459,Z5040,Z459,Z459⟩,⟨Z1629,Z5855,Z1629,Z1629⟩,⟨Z2654,(R Z7310 u88 88),Z2654,Z2654⟩,Z3493⟩,⟨⟨(R u15 Z737 15),Z5297,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1941,(R (R Z6395 u88 88) u118 118),Z1941,Z1941⟩,⟨Z2885,(R (R Z7592 u44 44) u108 108),Z2885,Z2885⟩,Z3738⟩,⟨⟨Z983,Z5500,Z983,Z983⟩,⟨Z2171,(R Z6761 u82 82),Z2171,Z2171⟩,⟨(R Z3094 u44 44),(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4077⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4935,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1402,(R Z5794 u102 102),Z1402,Z1402⟩,⟨(R u49 Z2510 49),(R Z7180 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z518 15),Z5215,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1712,Z5915,Z1712,Z1712⟩,⟨(R u100 Z2689 100),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3591⟩,⟨⟨(R u15 Z764 15),Z5431,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2027 u104 104),Z6555,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7669 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3773⟩,⟨⟨(R Z1020 u82 82),(R Z5618 u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2237 u108 108),(R (R Z6824 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3123 u108 108),(R Z7829 u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4240⟩⟩,⟨⟨⟨Z300,(R Z4982 u102 102),Z300,Z300⟩,⟨(R u90 Z1431 90),(R Z5813 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2541,(R Z7234 u82 82),Z2541,Z2541⟩,Z3316⟩,⟨⟨(R Z590 u44 44),Z5250,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u100 Z1800 100),(R Z6115 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2776 u22 22),(R (R Z7518 u88 88) u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3641⟩,⟨⟨(R Z887 u22 22),Z5450,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2104,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2104,Z2104⟩,⟨(R u90 Z3001 90),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3830⟩,⟨⟨(R u8 Z1190 8),Z5661,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨Z2342,(R (R (R Z6876 u44 44) u108 108) u118 118),Z2342,Z2342⟩,⟨Z3175,(R Z7852 u118 118),Z3175,Z3175⟩,Z4464⟩⟩,⟨⟨⟨(R u8 Z378 8),Z5011,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨(R u85 Z1491 85),Z5833,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u49 Z2595 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3413⟩,⟨⟨(R u79 Z656 79),(R Z5278 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1892,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1892,Z1892⟩,⟨(R u127 Z2847 127),(R (R Z7548 u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3690⟩,⟨⟨(R Z966 u81 81),(R Z5478 u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2142,(R (R Z6686 u44 44) u108 108),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z7753 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3873⟩,⟨⟨(R u90 Z1268 90),(R Z5724 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2369,(R Z7091 u88 88),Z2369,Z2369⟩,(R (R Z3227 u94 94) u118 118),(R Z4596 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1375,Z5745,Z1375,Z1375⟩,⟨Z2454,(R Z7157 u104 104),Z2454,Z2454⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5044,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5859,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2671 u36 36),(R Z7336 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3508⟩,⟨⟨(R u79 Z744 79),Z5301,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1978,(R (R Z6430 u44 44) u108 108),Z1978,Z1978⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z7633 u94 94),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3747⟩,⟨⟨Z987,Z5505,Z987,Z987⟩,⟨Z2182,Z6771,Z2182,Z2182⟩,⟨Z3099,(R (R Z7808 u44 44) u108 108),Z3099,Z3099⟩,Z4112⟩⟩,⟨⟨⟨Z141,Z4955,Z141,Z141⟩,⟨Z1412,(R Z5798 u102 102),Z1412,Z1412⟩,⟨(R u49 Z2524 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z543 79),Z5220,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1737,(R Z5963 u82 82),Z1737,Z1737⟩,⟨(R u100 Z2693 100),(R (R (R Z7390 u44 44) u108 108) u118 118),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3614⟩,⟨⟨(R u15 Z768 15),Z5436,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2033,(R (R Z6582 u44 44) u108 108),Z2033,Z2033⟩,⟨(R u113 Z2958 113),(R Z7676 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3795⟩,⟨⟨(R u86 (R u85 Z1058 85) 86),Z5628,(R u86 (R u85 Z1058 85) 86),(R u86 (R u85 Z1058 85) 86)⟩,⟨Z2295,Z6845,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R (R Z7835 u44 44) u108 108) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4319⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),Z4989,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u90 Z1435 90),Z5817,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2545 49),(R Z7249 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3324⟩,⟨⟨Z605,Z5255,Z605,Z605⟩,⟨(R u100 Z1848 100),(R Z6163 u118 118),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2806,(R Z7523 u88 88),Z2806,Z2806⟩,Z3647⟩,⟨⟨Z922,(R Z5455 u102 102),Z922,Z922⟩,⟨Z2115,(R (R Z6656 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u90 Z3006 90),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3847⟩,⟨⟨Z1200,(R Z5677 u102 102),Z1200,Z1200⟩,⟨Z2347,(R (R Z7046 u82 82) u104 104),Z2347,Z2347⟩,Z3195,(R Z4520 u102 102)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5024 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5837,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z7275 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3432⟩,⟨⟨(R u78 (R u70 Z706 70) 78),(R Z5282 u102 102),(R u78 (R u70 Z706 70) 78),(R u78 (R u70 Z706 70) 78)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z6223 u82 82),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2859,(R (R (R Z7552 u44 44) u88 88) u108 108),Z2859,Z2859⟩,Z3697⟩,⟨⟨Z971,Z5485,Z971,Z971⟩,⟨Z2146,(R Z6695 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3878⟩,⟨⟨(R u90 Z1317 90),Z5728,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u78 Z2378 78),(R (R Z7113 u44 44) u108 108),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u63 Z3233 63),(R Z4620 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5734,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u78 Z2393 78),Z7131,(R u78 Z2393 78),(R u78 Z2393 78)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z441 65),Z5029,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5844,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3463⟩,⟨⟨(R u15 Z727 15),Z5288,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1927,(R Z6354 u88 88),Z1927,Z1927⟩,⟨Z2875,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),Z2875,Z2875⟩,Z3716⟩,⟨⟨Z976,Z5491,Z976,Z976⟩,⟨(R Z2157 u44 44),(R Z6748 u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,(R Z7766 u118 118),Z3071,Z3071⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4928 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1390,Z5750,Z1390,Z1390⟩,⟨(R Z2479 u44 44),(R (R Z7164 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u78 Z492 78),Z5054,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5864,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),(R (R Z7357 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3553⟩,⟨⟨(R u79 Z749 79),Z5306,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2002,(R (R (R Z6514 u44 44) u94 94) u108 108),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z7648,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3761⟩,⟨⟨Z1004,(R Z5599 u102 102),Z1004,Z1004⟩,⟨(R Z2188 u108 108),(R Z6796 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3112,(R (R (R Z7818 u44 44) u104 104) u108 108),Z3112,Z3112⟩,Z4211⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4961,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u90 Z1423 90),(R Z5805 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2530 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z555 79),Z5241,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1787 u36 36),(R (R Z6010 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z7505 u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩,⟨⟨(R u79 Z791 79),Z5441,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2044,(R (R Z6610 u44 44) u108 108),Z2044,Z2044⟩,⟨Z2977,(R Z7683 u118 118),Z2977,Z2977⟩,Z3814⟩,⟨⟨Z1154,Z5648,Z1154,Z1154⟩,⟨Z2319,(R Z6865 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R (R Z7843 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4356⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R Z5003 u102 102),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1445,Z5824,Z1445,Z1445⟩,⟨(R u49 Z2550 49),(R (R Z7255 u82 82) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3357⟩,⟨⟨(R Z615 u108 108),Z5262,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6194 u82 82),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2820 63),(R (R Z7529 u88 88) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3670⟩,⟨⟨Z951,Z5461,Z951,Z951⟩,⟨Z2130,(R (R Z6676 u44 44) u108 108),Z2130,Z2130⟩,⟨Z3012,(R (R Z7743 u44 44) u108 108),Z3012,Z3012⟩,Z3859⟩,⟨⟨(R Z1257 u26 26),(R Z5717 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2353,(R (R Z7063 u44 44) u108 108),Z2353,Z2353⟩,Z3200,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4664,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5738,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7135 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z450 65),Z5036,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1617,Z5851,Z1617,Z1617⟩,⟨Z2645,(R (R Z7290 u82 82) u118 118),Z2645,Z2645⟩,Z3488⟩,⟨⟨(R u15 Z732 15),Z5294,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1935,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1935,Z1935⟩,⟨Z2882,(R Z7565 u88 88),Z2882,Z2882⟩,Z3733⟩,⟨⟨Z980,Z5496,Z980,Z980⟩,⟨Z2168,(R Z6756 u82 82),Z2168,Z2168⟩,⟨Z3089,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3089,Z3089⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4932,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1399,(R Z5791 u102 102),Z1399,Z1399⟩,⟨(R Z2504 u104 104),(R Z7170 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u90 Z501 90),Z5211,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5870,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,(R Z7370 u104 104),Z2686,Z2686⟩,Z3578⟩,⟨⟨(R u79 Z754 79),Z5310,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2022,(R (R Z6550 u44 44) u108 108),Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R (R Z7662 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3765⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5605,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2214 u44 44),(R Z6805 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3120 u108 108),(R (R (R (R Z7825 u44 44) u104 104) u108 108) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4228⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4965,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1428,(R Z5810 u102 102),Z1428,Z1428⟩,⟨(R u113 Z2535 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z579,Z5246,Z579,Z579⟩,⟨(R u100 Z1797 100),(R Z6023 u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 (R u85 Z2745 85) 113),(R (R Z7512 u88 88) u94 94),(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5446,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2051 u36 36),(R Z6622 u118 118),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2992,(R (R Z7714 u94 94) u104 104),Z2992,Z2992⟩,Z3826⟩,⟨⟨Z1187,Z5652,Z1187,Z1187⟩,⟨Z2329,(R (R Z6869 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R (R Z7847 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4440⟩⟩,⟨⟨⟨(R u8 (R Z375 u6 6) 8),Z5008,(R u8 (R Z375 u6 6) 8),(R u8 (R Z375 u6 6) 8)⟩,⟨(R Z1471 u21 21),Z5830,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨(R u113 Z2575 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3395⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z5266,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1871,(R Z6211 u82 82),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R (R Z7544 u88 88) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3684⟩,⟨⟨Z962,(R Z5474 u102 102),Z962,Z962⟩,⟨Z2135,(R (R (R Z6682 u44 44) u108 108) u118 118),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z7750 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3864⟩,⟨⟨(R u90 Z1264 90),(R Z5721 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2360,(R (R Z7088 u88 88) u104 104),Z2360,Z2360⟩,(R Z3224 u118 118),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1366,Z5742,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7153 u44 44) u104 104) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5041,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1630,Z5856,Z1630,Z1630⟩,⟨Z2660,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2660,Z2660⟩,Z3495⟩,⟨⟨(R u15 Z741 15),Z5298,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1945,(R Z6398 u88 88),Z1945,Z1945⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7618 u44 44) u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3739⟩,⟨⟨Z984,Z5501,Z984,Z984⟩,⟨Z2172,(R Z6763 u82 82),Z2172,Z2172⟩,⟨(R Z3095 u44 44),(R Z7799 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4936,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1403,(R Z5795 u102 102),Z1403,Z1403⟩,⟨(R u49 Z2514 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z519 15),Z5216,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1733 u36 36),(R Z5947 u118 118),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z7381 u104 104) u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3598⟩,⟨⟨(R u15 Z765 15),Z5432,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2028 u104 104),Z6558,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7670 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3774⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z5621 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2238 u108 108),Z6826,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3125 63),(R (R Z7830 u104 104) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4244⟩⟩,⟨⟨⟨(R u15 (R u8 Z302 8) 15),Z4984,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u90 Z1432 90),(R Z5814 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2542 49),(R Z7235 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3318⟩,⟨⟨(R Z591 u44 44),Z5251,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1808,(R (R Z6150 u44 44) u108 108),Z1808,Z1808⟩,⟨(R Z2777 u22 22),(R (R Z7519 u88 88) u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3642⟩,⟨⟨(R Z888 u26 26),Z5451,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2110,(R (R (R Z6636 u44 44) u104 104) u108 108),Z2110,Z2110⟩,⟨Z3002,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3002,Z3002⟩,Z3831⟩,⟨⟨Z1191,Z5662,Z1191,Z1191⟩,⟨Z2343,(R (R Z6877 u44 44) u108 108),Z2343,Z2343⟩,Z3177,Z4468⟩⟩,⟨⟨⟨(R u8 (R Z379 u6 6) 8),(R Z5021 u102 102),(R u8 (R Z379 u6 6) 8),(R u8 (R Z379 u6 6) 8)⟩,⟨(R Z1496 u94 94),Z5834,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2596 49),(R (R Z7272 u82 82) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3417⟩,⟨⟨(R u79 Z657 79),(R Z5279 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1897,(R Z6218 u82 82),Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R (R Z7549 u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3691⟩,⟨⟨(R Z967 u81 81),(R Z5479 u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2143,(R (R Z6687 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R (R Z7754 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3874⟩,⟨⟨(R u90 Z1271 90),Z5725,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2373 u14 14),(R Z7092 u88 88),(R Z2373 u14 14),(R Z2373 u14 14)⟩,(R (R Z3228 u94 94) u118 118),(R Z4604 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4922,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1376,Z5746,Z1376,Z1376⟩,⟨(R Z2475 u44 44),(R (R Z7158 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5047,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1655 u94 94),Z5860,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2672 u36 36),(R (R Z7338 u44 44) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3536⟩,⟨⟨(R u79 Z745 79),Z5302,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1987,(R Z6444 u118 118),Z1987,Z1987⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7638 u44 44) u94 94) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3756⟩,⟨⟨Z988,Z5506,Z988,Z988⟩,⟨(R Z2183 u108 108),(R Z6772 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3101,(R (R Z7809 u44 44) u108 108),Z3101,Z3101⟩,Z4116⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4957 u102 102),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1413,(R Z5799 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2525 113),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z544 79),Z5221,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u100 Z1752 100),Z5994,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2695,(R (R Z7391 u44 44) u108 108),Z2695,Z2695⟩,Z3615⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5437,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u8 Z2034 8),(R (R Z6583 u44 44) u108 108),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2961,(R (R Z7678 u44 44) u108 108),Z2961,Z2961⟩,Z3799⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z5635,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z2300,Z6853,Z2300,Z2300⟩,⟨(R u63 Z3136 63),(R (R Z7836 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4321⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4990,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1436 90),Z5818,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2546 49),(R (R Z7250 u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3326⟩,⟨⟨Z608,Z5256,Z608,Z608⟩,⟨(R u100 Z1854 100),(R (R Z6178 u82 82) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2808 63),(R (R Z7524 u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3649⟩,⟨⟨Z940,Z5456,Z940,Z940⟩,⟨Z2116,(R Z6667 u118 118),Z2116,Z2116⟩,⟨(R u90 Z3007 90),(R (R Z7730 u94 94) u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3848⟩,⟨⟨(R u8 Z1201 8),Z5690,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2348,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2348,Z2348⟩,Z3196,Z4524⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5025 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5838,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3434⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z5283 u102 102),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R (R Z1920 u69 69) u102 102),(R (R Z6226 u82 82) u118 118),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨Z2860,(R Z7553 u88 88),Z2860,Z2860⟩,Z3701⟩,⟨⟨Z972,Z5486,Z972,Z972⟩,⟨Z2153,(R Z6703 u118 118),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3879⟩,⟨⟨(R u90 Z1318 90),Z5729,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u78 Z2381 78),(R Z7116 u118 118),(R u78 Z2381 78),(R u78 Z2381 78)⟩,(R u63 Z3234 63),Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4660,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5735,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2395 u102 102),(R (R Z7132 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z446 65),Z5032,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5846,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3464⟩,⟨⟨(R u15 Z728 15),Z5289,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,(R Z6370 u88 88),Z1929,Z1929⟩,⟨Z2878,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2878,Z2878⟩,Z3718⟩,⟨⟨Z977,Z5492,Z977,Z977⟩,⟨(R Z2160 u44 44),(R (R Z6750 u82 82) u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3073,(R Z7768 u118 118),Z3073,Z3073⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4929,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,Z5751,Z1392,Z1392⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z7165 u44 44) u108 108) u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u90 Z495 90),Z5055,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5865,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2682,Z7359,Z2682,Z2682⟩,Z3572⟩,⟨⟨(R u79 Z750 79),Z5307,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2015,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2015,Z2015⟩,⟨(R u49 Z2930 49),(R Z7650 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3762⟩,⟨⟨Z1005,Z5600,Z1005,Z1005⟩,⟨Z2189,(R (R Z6799 u88 88) u104 104),Z2189,Z2189⟩,⟨Z3115,(R (R Z7821 u104 104) u118 118),Z3115,Z3115⟩,Z4212⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4962,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u90 Z1424 90),(R Z5806 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2531 113),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z556 79),Z5243,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1788 u36 36),(R (R Z6011 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 (R u85 Z2739 85) 113),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,Z3620⟩,⟨⟨(R u79 Z794 79),Z5442,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u8 Z2045 8),(R (R Z6611 u44 44) u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2982,(R Z7685 u118 118),Z2982,Z2982⟩,Z3816⟩,⟨⟨(R u85 Z1167 85),Z5649,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z2321,(R Z6866 u104 104),Z2321,Z2321⟩,⟨(R u127 Z3154 127),(R (R (R Z7844 u44 44) u108 108) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4360⟩⟩,⟨⟨⟨(R u8 Z359 8),Z5004,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1447,Z5826,Z1447,Z1447⟩,⟨(R u49 Z2551 49),(R Z7256 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3392⟩,⟨⟨(R Z616 u108 108),Z5263,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6198 u82 82),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2826 63),(R Z7530 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3672⟩,⟨⟨Z952,Z5462,Z952,Z952⟩,⟨Z2131,(R (R Z6678 u44 44) u108 108),Z2131,Z2131⟩,⟨Z3018,Z7745,Z3018,Z3018⟩,Z3860⟩,⟨⟨(R Z1259 u26 26),(R Z5718 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2354,(R Z7083 u88 88),Z2354,Z2354⟩,Z3201,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,Z5739,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7136,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z452 65),Z5038,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1627,Z5853,Z1627,Z1627⟩,⟨Z2647,(R Z7291 u82 82),Z2647,Z2647⟩,Z3489⟩,⟨⟨(R u15 Z733 15),Z5295,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1936,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1936,Z1936⟩,⟨Z2883,(R (R Z7566 u88 88) u118 118),Z2883,Z2883⟩,Z3735⟩,⟨⟨Z981,Z5497,Z981,Z981⟩,⟨Z2169,(R (R Z6757 u82 82) u104 104),Z2169,Z2169⟩,⟨(R Z3092 u44 44),(R Z7792 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4061⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4933,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1400,(R Z5792 u102 102),Z1400,Z1400⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7176 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5213 u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5871,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2687 100),Z7374,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3579⟩,⟨⟨(R u79 Z757 79),Z5311,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2024 u104 104),(R (R Z6551 u44 44) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7665 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3767⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5606,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2229,(R Z6811 u104 104),Z2229,Z2229⟩,⟨(R Z3121 u108 108),(R (R (R Z7826 u44 44) u104 104) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4232⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4979,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1429,(R Z5811 u102 102),Z1429,Z1429⟩,⟨(R u113 Z2537 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z588 u44 44),Z5247,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u100 Z1798 100),(R Z6103 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2767,(R (R (R Z7515 u88 88) u94 94) u104 104),Z2767,Z2767⟩,Z3637⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5447,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2083,(R Z6623 u118 118),Z2083,Z2083⟩,⟨(R u90 Z2995 90),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3827⟩,⟨⟨(R u8 Z1188 8),(R Z5654 u102 102),(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨Z2338,(R (R Z6874 u44 44) u108 108),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4444⟩⟩,⟨⟨⟨(R u8 (R Z376 u6 6) 8),Z5009,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R Z1473 u21 21),Z5831,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7268 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3397⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z5267,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1873,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1873,Z1873⟩,⟨(R u127 Z2841 127),(R (R Z7546 u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3686⟩,⟨⟨(R Z964 u81 81),(R Z5475 u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2136,(R (R (R Z6683 u44 44) u108 108) u118 118),Z2136,Z2136⟩,⟨(R u63 Z3037 63),(R Z7751 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3866⟩,⟨⟨(R u90 Z1265 90),(R Z5722 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2362,(R Z7089 u88 88),Z2362,Z2362⟩,(R (R Z3225 u94 94) u118 118),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1369,Z5743,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7155 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z5042,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1631,Z5857,Z1631,Z1631⟩,⟨Z2665,(R Z7317 u88 88),Z2665,Z2665⟩,Z3496⟩,⟨⟨(R u79 Z742 79),Z5299,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1948 u6 6),(R Z6408 u94 94),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7624 u44 44) u108 108),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3745⟩,⟨⟨Z985,Z5503,Z985,Z985⟩,⟨Z2179,Z6767,Z2179,Z2179⟩,⟨(R Z3096 u44 44),(R (R Z7801 u104 104) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4953,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1404,(R Z5796 u102 102),Z1404,Z1404⟩,⟨(R u49 Z2515 49),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z531 15),Z5218,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1735 u36 36),Z5959,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2691,(R (R Z7388 u44 44) u108 108),Z2691,Z2691⟩,Z3602⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z5434 u102 102),(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨Z2029,Z6559,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z7671 u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3793⟩,⟨⟨(R u86 (R u85 Z1051 85) 86),(R Z5622 u102 102),(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,⟨(R Z2240 u108 108),(R (R (R Z6834 u44 44) u94 94) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3126 63),(R (R Z7832 u104 104) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4248⟩⟩,⟨⟨⟨(R u15 (R u8 Z305 8) 15),Z4987,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u90 Z1433 90),(R Z5815 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2543 49),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3320⟩,⟨⟨Z599,Z5252,Z599,Z599⟩,⟨Z1817,(R (R Z6151 u44 44) u108 108),Z1817,Z1817⟩,⟨(R Z2778 u22 22),(R (R (R Z7520 u88 88) u94 94) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3644⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5452,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2112,(R (R Z6654 u44 44) u108 108),Z2112,Z2112⟩,⟨Z3003,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3003,Z3003⟩,Z3832⟩,⟨⟨(R u8 Z1192 8),(R Z5673 u102 102),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z2344,Z6882,Z2344,Z2344⟩,Z3184,Z4472⟩⟩,⟨⟨⟨Z406,(R Z5022 u102 102),Z406,Z406⟩,⟨Z1504,Z5835,Z1504,Z1504⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3418⟩,⟨⟨(R u79 Z660 79),(R Z5280 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,(R Z6219 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R (R (R Z7550 u88 88) u104 104) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3694⟩,⟨⟨(R Z969 u81 81),Z5481,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2144,(R (R Z6688 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z7755,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3875⟩,⟨⟨Z1280,Z5726,Z1280,Z1280⟩,⟨Z2375,(R (R Z7093 u88 88) u118 118),Z2375,Z2375⟩,(R (R Z3229 u94 94) u118 118),(R Z4612 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4924,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1382,Z5747,Z1382,Z1382⟩,⟨(R Z2476 u44 44),Z7159,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u78 Z486 78),Z5050,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5861,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2673 u36 36),Z7340,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3542⟩,⟨⟨(R u79 Z746 79),Z5303,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,(R (R Z6474 u44 44) u108 108),Z1989,Z1989⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z7644,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,Z3758⟩,⟨⟨Z989,Z5507,Z989,Z989⟩,⟨(R Z2184 u108 108),(R (R Z6774 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3106,(R (R (R Z7810 u44 44) u108 108) u118 118),Z3106,Z3106⟩,Z4196⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4958,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1414,(R Z5800 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z545 79),Z5235,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1763 u66 66) u102 102),Z5998,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨Z2700,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5438,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z2038,(R (R Z6584 u44 44) u108 108),Z2038,Z2038⟩,⟨Z2965,(R (R Z7679 u44 44) u108 108),Z2965,Z2965⟩,Z3800⟩,⟨⟨Z1129,Z5638,Z1129,Z1129⟩,⟨Z2313,(R (R Z6858 u44 44) u108 108),Z2313,Z2313⟩,⟨(R u63 Z3140 63),(R Z7838 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4323⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4991,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1438,Z5819,Z1438,Z1438⟩,⟨(R u49 Z2547 49),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3327⟩,⟨⟨Z612,(R Z5259 u102 102),Z612,Z612⟩,⟨(R u100 Z1860 100),(R (R Z6179 u82 82) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2811 63),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3661⟩,⟨⟨Z948,Z5457,Z948,Z948⟩,⟨Z2121,(R Z6668 u118 118),Z2121,Z2121⟩,⟨(R u90 Z3009 90),(R (R Z7736 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3849⟩,⟨⟨(R u8 Z1202 8),Z5693,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2349,(R Z7054 u88 88),Z2349,Z2349⟩,Z3197,Z4528⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5026 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5839,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z7277 u82 82) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3436⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z5284 u102 102),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R (R Z1922 u69 69) u102 102),(R (R Z6227 u82 82) u118 118),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨Z2866,(R Z7556 u88 88),Z2866,Z2866⟩,Z3703⟩,⟨⟨Z973,Z5488,Z973,Z973⟩,⟨Z2154,Z6738,Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R (R (R Z7761 u44 44) u108 108) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3880⟩,⟨⟨(R u90 Z1324 90),Z5730,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u78 Z2384 78),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u63 Z3235 63),Z4636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5736,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2401,Z7133,Z2401,Z2401⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z447 65),Z5033,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5847,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩,⟨⟨(R u15 Z730 15),Z5291,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1930,(R Z6378 u88 88),Z1930,Z1930⟩,⟨Z2880,(R (R Z7562 u88 88) u118 118),Z2880,Z2880⟩,Z3719⟩,⟨⟨Z978,Z5493,Z978,Z978⟩,⟨(R Z2162 u44 44),(R Z6752 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3080,(R (R (R Z7777 u44 44) u104 104) u108 108),Z3080,Z3080⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4930,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1393,Z5752,Z1393,Z1393⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7166 u44 44) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3264⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5056,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5867,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2683 100),(R Z7360 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3575⟩,⟨⟨(R u79 Z751 79),Z5308,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2016,Z6539,Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R (R Z7655 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3763⟩,⟨⟨Z1006,Z5603,Z1006,Z1006⟩,⟨(R Z2210 u44 44),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3118 u108 108),(R (R (R Z7823 u44 44) u104 104) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨Z175,Z4963,Z175,Z175⟩,⟨Z1425,(R Z5807 u102 102),Z1425,Z1425⟩,⟨(R u113 Z2532 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z557 79),Z5244,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1789 u36 36),(R (R Z6012 u44 44) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R Z7509 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5443,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u8 Z2046 8),(R (R Z6612 u44 44) u108 108),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2990 u26 26),(R (R (R Z7692 u44 44) u94 94) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3817⟩,⟨⟨(R u85 Z1168 85),Z5650,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2326,(R (R Z6867 u104 104) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R Z7845 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4364⟩⟩,⟨⟨⟨(R u8 Z372 8),Z5005,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1454,Z5827,Z1454,Z1454⟩,⟨(R u113 Z2569 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3393⟩,⟨⟨(R Z617 u108 108),Z5264,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6202 u82 82),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R (R Z7539 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3680⟩,⟨⟨Z960,Z5463,Z960,Z960⟩,⟨Z2133,(R (R Z6679 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u63 Z3023 63),(R Z7748 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3861⟩,⟨⟨(R Z1260 u26 26),(R Z5719 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2356,(R Z7085 u88 88),Z2356,Z2356⟩,Z3209,Z4545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1343,Z5740,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7145 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨Z455,Z5039,Z455,Z455⟩,⟨Z1628,Z5854,Z1628,Z1628⟩,⟨Z2652,(R (R Z7292 u82 82) u118 118),Z2652,Z2652⟩,Z3491⟩,⟨⟨(R u15 Z735 15),Z5296,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1938,(R Z6387 u88 88),Z1938,Z1938⟩,⟨Z2884,(R (R Z7573 u44 44) u108 108),Z2884,Z2884⟩,Z3737⟩,⟨⟨Z982,Z5499,Z982,Z982⟩,⟨Z2170,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2170,Z2170⟩,⟨Z3093,(R Z7797 u104 104),Z3093,Z3093⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4934,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R Z5793 u102 102),Z1401,Z1401⟩,⟨(R u49 Z2509 49),(R Z7178 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z512,Z5214,Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5872,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2688,(R Z7375 u118 118),Z2688,Z2688⟩,Z3589⟩,⟨⟨(R u15 (R u8 Z763 8) 15),Z5312,(R u15 (R u8 Z763 8) 15),(R u15 (R u8 Z763 8) 15)⟩,⟨(R Z2025 u104 104),(R (R Z6552 u44 44) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3771⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5607,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2236 u108 108),(R Z6822 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7828 u104 104) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4236⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4980,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1430,(R Z5812 u102 102),Z1430,Z1430⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z589 u44 44),(R Z5249 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u100 Z1799 100),(R Z6114 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2775 u22 22),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3639⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5448,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2084,(R (R (R Z6634 u44 44) u104 104) u108 108),Z2084,Z2084⟩,⟨(R u90 Z2998 90),(R (R Z7717 u94 94) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3829⟩,⟨⟨Z1189,Z5660,Z1189,Z1189⟩,⟨Z2339,(R (R Z6875 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7850,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4460⟩⟩,⟨⟨⟨(R u8 (R Z377 u6 6) 8),Z5010,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨(R u85 Z1490 85),Z5832,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2594,(R Z7269 u82 82),Z2594,Z2594⟩,Z3399⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z5277 u102 102),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1874,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1874,Z1874⟩,⟨(R u127 Z2846 127),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3689⟩,⟨⟨(R Z965 u81 81),(R Z5477 u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2141,(R (R (R Z6684 u44 44) u108 108) u118 118),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3868⟩,⟨⟨(R u90 Z1267 90),(R Z5723 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2365,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2365,Z2365⟩,(R Z3226 u94 94),(R Z4592 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1371,Z5744,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7156 u104 104) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z483 u26 26),Z5043,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5858,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2670 u36 36),(R Z7319 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3498⟩,⟨⟨(R u79 Z743 79),Z5300,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z6420,Z1977,Z1977⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z7625 u44 44) u108 108) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3746⟩,⟨⟨Z986,Z5504,Z986,Z986⟩,⟨Z2180,Z6769,Z2180,Z2180⟩,⟨(R Z3097 u44 44),(R (R Z7803 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4108⟩⟩,⟨⟨⟨Z139,Z4954,Z139,Z139⟩,⟨Z1411,(R Z5797 u102 102),Z1411,Z1411⟩,⟨(R u49 Z2518 49),(R Z7185 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z539 79),Z5219,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1736 u36 36),(R Z5962 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2692 100),(R (R Z7389 u44 44) u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3613⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z5435,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨Z2032,(R Z6563 u118 118),Z2032,Z2032⟩,⟨(R u113 Z2956 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩,⟨⟨(R u86 (R u85 Z1053 85) 86),(R Z5623 u102 102),(R u86 (R u85 Z1053 85) 86),(R u86 (R u85 Z1053 85) 86)⟩,⟨Z2241,(R (R Z6843 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R (R Z7833 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4317⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),Z4988,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u90 Z1434 90),(R Z5816 u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2544 49),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3322⟩,⟨⟨Z602,Z5254,Z602,Z602⟩,⟨(R u100 Z1847 100),(R (R Z6152 u44 44) u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2779 u22 22),(R (R Z7521 u88 88) u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3645⟩,⟨⟨Z917,Z5453,Z917,Z917⟩,⟨Z2113,(R (R Z6655 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u90 Z3004 90),(R (R (R (R Z7725 u44 44) u94 94) u108 108) u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3842⟩,⟨⟨(R u8 Z1199 8),(R Z5676 u102 102),(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2345,(R (R Z7039 u82 82) u88 88),Z2345,Z2345⟩,Z3194,Z4488⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5023 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),Z5836,(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2598 49),(R (R Z7274 u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3420⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5281 u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1918 u102 102),(R Z6222 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7551 u88 88) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3696⟩,⟨⟨Z970,Z5484,Z970,Z970⟩,⟨Z2145,Z6691,Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z7758,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3876⟩,⟨⟨(R Z1287 u81 81),Z5727,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2377,(R Z7094 u88 88),Z2377,Z2377⟩,(R u63 Z3232 63),(R Z4616 u102 102)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4925,Z88,Z88⟩,⟨Z1388,Z5748,Z1388,Z1388⟩,⟨(R Z2477 u44 44),Z7162,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u90 Z488 90),Z5051,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1657 u88 88),Z5862,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2679 100),Z7354,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3546⟩,⟨⟨(R u79 Z747 79),Z5304,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1999,(R (R Z6476 u44 44) u108 108),Z1999,Z1999⟩,⟨Z2912,(R Z7645 u104 104),Z2912,Z2912⟩,Z3759⟩,⟨⟨Z990,Z5508,Z990,Z990⟩,⟨(R Z2185 u108 108),Z6776,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3108,(R Z7813 u118 118),Z3108,Z3108⟩,Z4204⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4959,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1421 90),(R Z5801 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2527 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z550 79),Z5236,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,Z5999,Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R (R Z7501 u88 88) u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3617⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5439,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u8 Z2039 8),(R Z6595 u118 118),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2966,(R (R (R Z7680 u44 44) u108 108) u118 118),Z2966,Z2966⟩,Z3810⟩,⟨⟨(R Z1150 u21 21),Z5639,(R Z1150 u21 21),(R Z1150 u21 21)⟩,⟨Z2316,Z6859,Z2316,Z2316⟩,⟨(R u127 Z3151 127),Z7839,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z4993 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1439,Z5820,Z1439,Z1439⟩,⟨(R u49 Z2548 49),(R Z7253 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3335⟩,⟨⟨(R Z613 u108 108),Z5260,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z6184 u82 82),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R Z7527 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3663⟩,⟨⟨Z949,Z5458,Z949,Z949⟩,⟨Z2122,(R (R Z6674 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u90 Z3010 90),Z7740,(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3854⟩,⟨⟨(R Z1204 u22 22),Z5694,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2350,Z7058,Z2350,Z2350⟩,Z3198,Z4532⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z5027 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5840,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3437⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5286,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1925,(R (R Z6274 u44 44) u108 108),Z1925,Z1925⟩,⟨Z2871,(R (R (R Z7557 u44 44) u88 88) u108 108),Z2871,Z2871⟩,Z3707⟩,⟨⟨Z974,Z5489,Z974,Z974⟩,⟨Z2155,(R Z6741 u104 104),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R (R Z7762 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3881⟩,⟨⟨(R u90 Z1330 90),Z5731,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u78 Z2387 78),Z7129,(R u78 Z2387 78),(R u78 Z2387 78)⟩,(R u63 Z3238 63),Z4640⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26864 ok26864)
