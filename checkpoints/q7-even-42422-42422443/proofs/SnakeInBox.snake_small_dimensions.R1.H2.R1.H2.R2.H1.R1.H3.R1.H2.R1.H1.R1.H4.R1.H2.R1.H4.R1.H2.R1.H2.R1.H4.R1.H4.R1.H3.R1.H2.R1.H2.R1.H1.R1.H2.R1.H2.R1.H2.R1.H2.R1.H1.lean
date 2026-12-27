import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s34091 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326251) (lf 103358119936036) (lf 90117)) (node (lf 57727649128487) (lf 954870336271843392) (lf 57727649128487) (lf 57727649128487)) (node (lf 869299194305118368) (lf 7084387489496965791790) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443613413) (lf 11945787428) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537279629) (lf 3391835) (lf 7305739408983605051434) (lf 10537279629)) (node (lf 129754989961386) (lf 7822194185559232315408) (lf 129754989961386) (lf 129754989961386)) (node (lf 129755929673868) (lf 13288333382) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484269) (lf 107764756545596) (lf 16980484269) (lf 16980484269))) (node (node (lf 1237015) (lf 783715955024183312) (lf 8707709977384637136946) (lf 1237015)) (node (lf 7852154917) (lf 1135002771930857496) (lf 7852154917) (lf 7852154917)) (node (lf 119311307530389) (lf 111063492804644) (lf 119311307530389) (lf 119311307530389)) (node (lf 13798700558169410289718) (lf 765688907835981836) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 270351) (lf 819747502097350696) (lf 1098987168514834502) (lf 270351)) (node (lf 103916399648923) (lf 7895981175048344272936) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 1044942872669577284) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054703804) (lf 7231925398996240449556) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597587) (lf 3424567) (lf 846777889042399268) (lf 1597587)) (node (lf 1400875) (lf 963886881576763476) (lf 1400875) (lf 1400875)) (node (lf 15369543813) (lf 9298239972726016966702) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 108862791794726) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3342697) (lf 1098976173398310960) (lf 11745222795)) (node (lf 855780147877691534) (lf 7084387473004291375120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071970524325265550) (lf 105012755988492) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 129755526299716) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988180) (lf 1080971122617221136) (lf 9002893914660080746552) (lf 10330573028832560988180)) (node (lf 31339772796967) (lf 1135023662652096536) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1098983323579875366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443580633) (lf 8117396131735627300876) (lf 16443580633) (lf 16443580633))) (node (node (lf 1564823) (lf 878301994438541356) (lf 9003002015344788996178) (lf 1564823)) (node (lf 4094124077) (lf 9297978760649094119464) (lf 4094124077) (lf 4094124077)) (node (lf 2072797) (lf 127556167467088) (lf 2072797) (lf 2072797)) (node (lf 2023615) (lf 7969840197942238478356) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 1098987168514752548) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 837748699420622864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973352517) (lf 8855365002464456196160) (lf 5973352517) (lf 5973352517)) (node (lf 7181262891) (lf 12616958000) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731948684) (lf 3309943) (lf 107757508788272) (lf 9731948684)) (node (lf 26941055115281) (lf 9298113855443775946768) (lf 26941055115281) (lf 26941055115281)) (node (lf 133605092909203) (lf 972882532268441612) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175186152) (lf 127557442535506) (lf 16175186152) (lf 16175186152))) (node (node (lf 8043618171440365453450) (lf 107215269134360) (lf 8707755018878469062716) (lf 8043618171440365453450)) (node (lf 100617327796375) (lf 7600833263271384809500) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 103360468844592) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 828743699055018004) (lf 16980599027) (lf 16980599027))) (node (node (lf 1335331) (lf 954858784151683107) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 6862972516317008347180) (lf 106115557187757) (lf 106115557187757)) (node (lf 942187) (lf 81373255860236) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 1044916484390387732) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1155085) (lf 3457359) (lf 828753594659766310) (lf 1155085)) (node (lf 59926672416805) (lf 9297861653864642740240) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 9298239990318203011150) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144620) (lf 115460666966066) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7748434236364146507923) (lf 10939293720) (lf 134148203872304) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 954855485616750616) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 945860935041040404) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 8707529812508821061644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914654638229) (lf 819744752848519196) (lf 972885277557784644) (lf 103914654638229)) (node (lf 3825541145) (lf 7822284264148849655836) (lf 3825541145) (lf 3825541145)) (node (lf 1777877) (lf 1044940128856637490) (lf 1777877) (lf 1777877)) (node (lf 114852675792889672658419772) (lf 8707628896098669903892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100617059377319) (lf 1080963977066709046) (lf 100617059377319) (lf 100617059377319)) (node (lf 532543) (lf 7822284272944942678060) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 97866467393556) (lf 1597603) (lf 1597603)) (node (lf 3490077) (lf 801731996492808228) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 5369102372) (lf 1138821)) (node (lf 57728185999397) (lf 981891934036115520) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 7600923345159537033262) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 13288128548) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988677) (lf 3539291) (lf 846770193803214890) (lf 11610988677)) (node (lf 1433647) (lf 9297933711458680799248) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 778320) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 115461338054716) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838659591) (lf 878304191582781456) (lf 1098976173398556722) (lf 5838659591)) (node (lf 7852236857) (lf 1135007169977434136) (lf 7852236857) (lf 7852236857)) (node (lf 117112149942421) (lf 120959097602084) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 801717702841729036) (lf 2023607) (lf 2023607))) (node (node (lf 778267) (lf 864783498371137576) (lf 1062960569982255178) (lf 778267)) (node (lf 138001394393243) (lf 6715398561528040243240) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567303803656110108) (lf 111063492853834) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1056891) (lf 8707664924895688933396) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 1062950674377408548) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1135023665269669972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023109831) (lf 7896134305132256542774) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161833) (lf 134151559610406) (lf 7584161833) (lf 7584161833))) (node (node (lf 13892968591) (lf 3309933) (lf 972878680487821360) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 7600923328666862616592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 105012756086796) (lf 7583965201) (lf 7583965201)) (node (lf 62129722499121) (lf 118760544075846) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1946378259) (lf 107212852920344) (lf 1044936275599687736) (lf 1946378259)) (node (lf 30239992635415) (lf 6420223628153316507676) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 891817740988891178) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135256306680024) (lf 8560172032700990390284) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 2214830105) (lf 927836092177694764) (lf 2214830105) (lf 2214830105)) (node (lf 68723570860077) (lf 9297996775047603634216) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832803997) (lf 990907373118521426) (lf 14832803997) (lf 14832803997)) (node (lf 8658067521) (lf 9002857866071852417044) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1138699) (lf 3293509) (lf 127550328799268) (lf 1138699)) (node (lf 26941055131685) (lf 963849490866044944) (lf 26941055131685) (lf 26941055131685)) (node (lf 1477229061658427460) (lf 9298113881832055013440) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 15906726059) (lf 14093533232) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3391869) (lf 1044942872669356080) (lf 1204243)) (node (lf 62125695672337) (lf 9298239956233342550032) (lf 62125695672337) (lf 62125695672337)) (node (lf 8929206032956583854226) (lf 1062954524816015372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 134154915053656) (lf 7852679251) (lf 7852679251))) (node (node (lf 51131384569877) (lf 116561319460888) (lf 1098981670956695612) (lf 51131384569877)) (node (lf 9076653869361651925142) (lf 8855211860285916020764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 972895731106496662) (lf 12818448432) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846315739) (lf 81369229459476) (lf 16846315739) (lf 16846315739))) (node (node (lf 417827) (lf 1080971124630487086) (lf 417827) (lf 417827)) (node (lf 139100906021037) (lf 7895990184446622285868) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 97865930522636) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 8117513229723985657876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 24740957888517) (lf 3227987) (lf 7305739406784581795878) (lf 24740957888517)) (node (lf 33538124849165) (lf 6862945479326081286160) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832722117) (lf 8855419057754612645974) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 134152364916786) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946361877) (lf 119857706909763) (lf 1098993765584617520) (lf 1946361877)) (node (lf 1089973376620322978) (lf 819749693805658136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327403610181) (lf 1044940126843371540) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566549) (lf 846753699786424332) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386137229) (lf 878307490923020316) (lf 8117513256112264724548) (lf 103914386137229)) (node (lf 12416639145) (lf 7896134290838605381660) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961242) (lf 972882535221231672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 846758097833033748) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100617059360903) (lf 878307492936286266) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 7822347323339725979692) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 108861583835156) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 828755793682972708) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 828760191729549348) (lf 1138823)) (node (lf 10920940896786848227366) (lf 1135014321366990912) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 15570108452) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3318163) (lf 9002857878166480322602) (lf 3154255887)) (node (lf 61026049810471) (lf 7822203192758487072784) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 14764728412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 129754989428796) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 846777890384609336) (lf 12282159239)) (node (lf 4093943829) (lf 1080969471201902616) (lf 4093943829) (lf 4093943829)) (node (lf 121510599237781) (lf 134153237332004) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 76971183046668) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319067) (lf 981891932425502760) (lf 1098993765584617552) (lf 1319067)) (node (lf 9224227824150620029082) (lf 7822203205952626606120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 990902975072010314) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 828743700665794580) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 990895278289027108) (lf 4630814725)) (node (lf 129204361732267) (lf 1080983768276009050) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035945575395639430) (lf 9298023806540972556346) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257833) (lf 107763548586026) (lf 15638257833) (lf 15638257833))) (node (node (lf 44533509398541) (lf 3408241) (lf 891816085010481200) (lf 44533509398541)) (node (lf 62125695688749) (lf 8855301925681393827856) (lf 62125695688749) (lf 62125695688749)) (node (lf 102158438002440724053245970) (lf 846753702135431180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225344864161882050265136) (lf 134153707094086) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537361555) (lf 107213926793240) (lf 9002956965054864048184) (lf 10537361555)) (node (lf 93694038668630720082395158) (lf 7822176177757792567324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 1044940128319766570) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134155989614776) (lf 1098955282677628940) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 4362346521) (lf 1080958479508570156) (lf 4362346521) (lf 4362346521)) (node (lf 8389140541) (lf 8855301938875533361192) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 1062968272133914712) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 9002893894868871446548) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5033517067) (lf 3457353) (lf 1044953867785797668) (lf 5033517067)) (node (lf 33538124898341) (lf 6198808649475800924176) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 7896161339924160348238) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 15838576688) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 3539325) (lf 1044943972181000240) (lf 10403094675)) (node (lf 62126769446929) (lf 864776894657298456) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972369477) (lf 860280997248581652) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 134155988795496) (lf 16846332147) (lf 16846332147))) (node (node (lf 85837127663781805736280084) (lf 131954482479128) (lf 8707854098070271393852) (lf 85837127663781805736280084)) (node (lf 4362543159) (lf 7822203199355556839452) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 134153237332016) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 1044916484390027284) (lf 16846119099) (lf 16846119099))) (node (node (lf 3020234789) (lf 864791194952532022) (lf 3020234789) (lf 3020234789)) (node (lf 139101174472861) (lf 7896026213243641315372) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 108861046964236) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 8707836061681529323540) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95117487743115) (lf 3424597) (lf 828755793683021866) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 7895963147455695224848) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832722061) (lf 9932890132) (lf 14832722061) (lf 14832722061)) (node (lf 15906726061) (lf 111063023042616) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670547) (lf 79169333690384) (lf 1062977062656868400) (lf 117108525670547)) (node (lf 4094107699) (lf 954857684640038936) (lf 4094107699) (lf 4094107699)) (node (lf 51132995510293) (lf 105014500835364) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 1044912086343516172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6936696433977169445004) (lf 963877533110681628) (lf 9002983993249698086980) (lf 6936696433977169445004)) (node (lf 33539064487979) (lf 8043744272225569259548) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 972882535489667132) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 945837291111579668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8486285992611741450374) (lf 963872585778118714) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 8855392013067104190508) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 118757188632596) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 93463857414180) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 97861903990820) (lf 1204363)) (node (lf 15570641062) (lf 1080977171206242382) (lf 15570641062) (lf 15570641062)) (node (lf 1613893) (lf 8043735274921919152174) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 97867675353126) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 3309923) (lf 9003074050948594499626) (lf 9731956875)) (node (lf 96218744414351) (lf 9297942718657935556624) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855776895174) (lf 16376127604) (lf 130855776895174) (lf 130855776895174)) (node (lf 16040911055) (lf 115461874925636) (lf 16040911055) (lf 16040911055))) (node (node (lf 48932092846101) (lf 963877532305375248) (lf 882806687403638840) (lf 48932092846101)) (node (lf 11363464596172407341076) (lf 981897974504865816) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 134705007206597) (lf 860290894061338662) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896633) (lf 1044912086343614476) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269911) (lf 1135014319756378152) (lf 1099005860212703312) (lf 1269911)) (node (lf 4362575931) (lf 7084369471799921393704) (lf 4362575931) (lf 4362575931)) (node (lf 139103053766813) (lf 1098989372571549770) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 9002839851673342902292) (lf 2056439) (lf 2056439)))) (node (node (node (lf 107762072780933) (lf 3408193) (lf 945863679390810148) (lf 107762072780933)) (node (lf 129205167055019) (lf 756683904919994384) (lf 129205167055019) (lf 129205167055019)) (node (lf 7047012421) (lf 9298239979323086733370) (lf 7047012421) (lf 7047012421)) (node (lf 1080992019110461608) (lf 127554758180906) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10035389090458612408334) (lf 3506545) (lf 1044938474622779440) (lf 10035389090458612408334)) (node (lf 35737416622097) (lf 8855364976076177129488) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092925651) (lf 909804096918732812) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192107241) (lf 15570108496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550627475) (lf 107214597963800) (lf 8560172059089269456956) (lf 12550627475)) (node (lf 101717107957927) (lf 6420241642551826022428) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 105015306240048) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 9003074034455920082956) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319069) (lf 837765199141748782) (lf 1319069) (lf 1319069)) (node (lf 4094009373) (lf 8855401018067335692328) (lf 4094009373) (lf 4094009373)) (node (lf 1802400) (lf 1062970471157170268) (lf 1802400) (lf 1802400)) (node (lf 3178765) (lf 909808493958610964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3293515) (lf 1062977062656868388) (lf 13624254603)) (node (lf 59927477723179) (lf 7084252365015470014480) (lf 59927477723179) (lf 59927477723179)) (node (lf 12175328513094792527882) (lf 8043744299713359953998) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930667) (lf 107764085456946) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161207443) (lf 3473791) (lf 118753162035248) (lf 14161207443)) (node (lf 3959840787) (lf 783718697226534936) (lf 3959840787) (lf 3959840787)) (node (lf 64327672045651) (lf 860290892853379092) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 6936642381429482881036) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386186389) (lf 878294296783290396) (lf 891820483728162884) (lf 103914386186389)) (node (lf 35737953558553) (lf 7084387479601361141788) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 891817741525762098) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 6936723450620822208532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 30239321546759) (lf 954863187500105782) (lf 30239321546759) (lf 30239321546759)) (node (lf 1135012671898730652) (lf 7822257251347178405932) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 9932406804) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 9003001981259928535060) (lf 3375389) (lf 3375389)))) (node (node (node (lf 86321394720901) (lf 3473751) (lf 1062942977795948586) (lf 86321394720901)) (node (lf 130304812884139) (lf 6715389541134645952528) (lf 130304812884139) (lf 130304812884139)) (node (lf 15906414733) (lf 12819300408) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091565) (lf 120958627840056) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 116558702747794) (lf 756694357259911184) (lf 828760193340211250) (lf 116558702747794)) (node (lf 4094058533) (lf 837765192095219736) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400518164) (lf 105015708942372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461525) (lf 765688905688498188) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414155484147122316) (lf 1135014318951071772) (lf 9003074065242245660740) (lf 8117414155484147122316)) (node (lf 94905178124558541550665770) (lf 6862963506918730334248) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820175514) (lf 1098983325056270396) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104664527037) (lf 1062930883168043028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 26940786663461) (lf 1135009371618508858) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228421268288176160) (lf 9298239971626505338924) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 1062942977795899428) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 107756703318052) (lf 286725)) (node (lf 57728185999399) (lf 963875884313002048) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624304800) (lf 7822257252446690033710) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 12348489764) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611021453) (lf 3440987) (lf 828755795293700138) (lf 11611021453)) (node (lf 129753983303820) (lf 7895981161854204739600) (lf 129753983303820) (lf 129753983303820)) (node (lf 129757137682572) (lf 13557555274) (lf 129757137682572) (lf 129757137682572)) (node (lf 9298240007368016167084) (lf 108864268189756) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677910023) (lf 878297594512916496) (lf 9002857882564526833714) (lf 1677910023)) (node (lf 7852154901) (lf 864791188308672536) (lf 7852154901) (lf 7852154901)) (node (lf 134705007206611) (lf 12818448420) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023667) (lf 7969759128750899150860) (lf 2023667) (lf 2023667))) (node (node (lf 778273) (lf 878301994170105896) (lf 8560262136579375169606) (lf 778273)) (node (lf 138001394393267) (lf 8043555127638289121320) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 1098986074036666436) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 7305712375291212873748) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 101160438923300) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 981901277938794580) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026937276495052932) (lf 7822284278442500816950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 11140726822) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3178861) (lf 846777889042399280) (lf 13892706443)) (node (lf 1071961176664260774) (lf 7822257235954015617040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965263) (lf 860278797688422412) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 134153572876356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028833030774806) (lf 1134996725959720976) (lf 891813886658396216) (lf 10330573028833030774806)) (node (lf 31339772796951) (lf 981902372551442456) (lf 31339772796951) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 105014769352746) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443580601) (lf 8707691942095406694412) (lf 16443580601) (lf 16443580601))) (node (node (lf 1564815) (lf 837764099630121004) (lf 9003002018643323879512) (lf 1564815)) (node (lf 4094124061) (lf 7084387486198430908456) (lf 4094124061) (lf 4094124061)) (node (lf 1810589) (lf 129755190755408) (lf 1810589) (lf 1810589)) (node (lf 1958079) (lf 8117414150532183326740) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 111056043720740) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 864770297587499024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7047094341) (lf 7896161332227578953792) (lf 7047094341) (lf 7047094341)) (node (lf 16040960235) (lf 13153894448) (lf 16040960235) (lf 16040960235))) (node (node (lf 87970662170764) (lf 3449251) (lf 945863679390810160) (lf 87970662170764)) (node (lf 62125695672361) (lf 8043744265628499492880) (lf 62125695672361) (lf 62125695672361)) (node (lf 8929206034056162730178) (lf 990896930777956364) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175169768) (lf 134154512400466) (lf 16175169768) (lf 16175169768))) (node (node (lf 1286173) (lf 113260637044760) (lf 8707773033276978577468) (lf 1286173)) (node (lf 135801968418983) (lf 7822194192156302082076) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 107764957872176) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 846758097832935444) (lf 16980599019) (lf 16980599019))) (node (node (lf 303139) (lf 954858789453594670) (lf 303139) (lf 303139)) (node (lf 106115557187741) (lf 7084333445201925619756) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 9395535884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 1062930883168305172) (lf 3408145) (lf 3408145)))) (node (node (node (lf 15944059559947) (lf 3490127) (lf 846767993437683750) (lf 15944059559947)) (node (lf 33538393350157) (lf 6346436645261274316816) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 8043744303011894837332) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314407980) (lf 118759201898546) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1220629) (lf 94568939282476) (lf 972892974139195440) (lf 1220629)) (node (lf 133602945163411) (lf 1080956277062172696) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076869) (lf 945837291984273428) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 765688905285795852) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682645) (lf 878301993364799516) (lf 1044942872669454404) (lf 121506840682645)) (node (lf 35737953443865) (lf 8855301932278463594524) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794139) (lf 1062954527366152242) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 9002776801278559600660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96218610196615) (lf 1135007172595253302) (lf 96218610196615) (lf 96218610196615)) (node (lf 516155) (lf 7896071249239915102252) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 101165002326036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 846767993437601828) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 127550328537124) (lf 1204357)) (node (lf 57728186064937) (lf 1080969474624847936) (lf 57728186064937) (lf 57728186064937)) (node (lf 581699) (lf 7822284274044454305838) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 655396) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611119757) (lf 3244381) (lf 8117414162626811232298) (lf 11611119757)) (node (lf 26941189349415) (lf 6715398548333900709904) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 14093639762) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 118759872987196) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838921751) (lf 864780748316999696) (lf 8560262125584258891826) (lf 5838921751)) (node (lf 3825508373) (lf 954865381221548056) (lf 3825508373) (lf 3825508373)) (node (lf 134704470319253) (lf 127556167467044) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 828739301008605196) (lf 16577880279) (lf 16577880279))) (node (node (lf 188431) (lf 927848736896958504) (lf 1098989367538090058) (lf 188431)) (node (lf 138001260109995) (lf 6862972514117985091624) (lf 138001260109995) (lf 138001260109995)) (node (lf 1567320846287667228) (lf 945866978798223434) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1056887) (lf 9002812830075578630164) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 1098979471933243428) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 981902377450422358) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1035945575865442498) (lf 8855392018564662329398) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282160193960349040680) (lf 11408900138) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 990893079265738800) (lf 7600842263877932630150)) (node (lf 26941189365801) (lf 7822284257551779889168) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 860285394758287372) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 120959567364166) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959660571) (lf 92369915805720) (lf 1098979471933440056) (lf 3959660571)) (node (lf 65424633258023) (lf 6862945485923151052828) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834291348) (lf 105014769614890) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135256306679992) (lf 8560181039900245147660) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 2214830097) (lf 954857689941966892) (lf 2214830097) (lf 2214830097)) (node (lf 68723570860061) (lf 7600923341861002149928) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353181) (lf 1044950569250971730) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 7748515297854340235284) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1812045835) (lf 3342661) (lf 129749620490276) (lf 1812045835)) (node (lf 33538393350187) (lf 981863889643962384) (lf 33538393350187) (lf 33538393350187)) (node (lf 1477237858288320580) (lf 8043744292016778559552) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16040943819) (lf 14496235568) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3416479) (lf 1098986069003108400) (lf 5570207763)) (node (lf 35737416572945) (lf 756690501989793816) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056095482002) (lf 1098983321835044876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896979) (lf 127558113624156) (lf 7986896979) (lf 7986896979))) (node (node (lf 51131384569869) (lf 117658683621400) (lf 7969939299124273365052) (lf 51131384569869)) (node (lf 9076653869361651826838) (lf 9297933718055750565916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068054) (lf 118760074313776) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846315707) (lf 945837291111481364) (lf 16846315707) (lf 16846315707))) (node (node (lf 1368227) (lf 1135002774548742190) (lf 1368227) (lf 1368227)) (node (lf 139100906021021) (lf 8855220876281263800364) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 101164465455116) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 9002956945263654748180) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9887652990688889487364) (lf 3277139) (lf 828753596270444582) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 7084306408210998558736) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906463941) (lf 9298140915524447191126) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 103366441533496) (lf 16175177963) (lf 16175177963))) (node (node (lf 46731190542357) (lf 131952334995523) (lf 990910671452045360) (lf 46731190542357)) (node (lf 1089971177395601554) (lf 837764092583575576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48933972254741) (lf 1044916484390510612) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798484) (lf 891789696731217932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 121506572181645) (lf 927831143905607708) (lf 9002956971651933814852) (lf 121506572181645)) (node (lf 12953526441) (lf 8043708243428550230044) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357895706) (lf 1044940129259290680) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 882786895388868628) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 127005875364007) (lf 927843788759089210) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564859) (lf 8855364991469339918380) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 111060607123476) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 846770192460890148) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 846774590507466788) (lf 1204359)) (node (lf 128105521160359) (lf 954876381639639118) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630403) (lf 7822347324439237607470) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 15838576676) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301739535) (lf 3514795) (lf 909820588586516522) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 7895990169053459496976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532717255) (lf 15570821224) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 134153036005436) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429642887) (lf 954852740864573456) (lf 8117414170323392626744) (lf 14429642887)) (node (lf 7852236837) (lf 1135012667535654936) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771141) (lf 860280998456541222) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577650871) (lf 945832893065068556) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319063) (lf 1080956280485314600) (lf 1044953867785797712) (lf 1319063)) (node (lf 9224227824150619963546) (lf 7895990182247599030312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 1044946177043005514) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 7748461254658811691028) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 1044938474622779428) (lf 10000375941)) (node (lf 102815948431499) (lf 1135026963804553306) (lf 102815948431499) (lf 102815948431499)) (node (lf 8486466157489704943750) (lf 7822347331036307374138) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145189) (lf 108863060230186) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035244966473436872716) (lf 3441009) (lf 103359462211632) (lf 10035244966473436872716)) (node (lf 35737416622121) (lf 9298023783451228373008) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020455122562727954) (lf 882810539720867852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991998988336) (lf 14093533264) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537361547) (lf 95668450738200) (lf 9002983986652628320312) (lf 10537361547)) (node (lf 93696104730989123407855654) (lf 7895963154052764991516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1044928579018416170) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 8707836057283482812428) (lf 2056315) (lf 2056315))) (node (node (lf 4362346513) (lf 1080971124496269356) (lf 4362346513) (lf 4362346513)) (node (lf 35738221912093) (lf 9298023796645367906344) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832836769) (lf 1098997069152944216) (lf 14832836769) (lf 14832836769)) (node (lf 3285391) (lf 7748524305053594992660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 3162443) (lf 1062968266563715108) (lf 9597722763)) (node (lf 24741897609229) (lf 6346382602065745772560) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081278475) (lf 8043735292514105196622) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 16375513136) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3359103) (lf 1098987168514752560) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 954848888546885656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 64327403610195) (lf 105013292957716) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 6272559594774731063308) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736280076) (lf 138549404860440) (lf 9003002003250161090620) (lf 85837127663781805736280076)) (node (lf 3825655849) (lf 8855220867485170778140) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 860288695843356722) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 1062930883167944724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88255274378863047984037892) (lf 878307492667850806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905906333) (lf 8855256905078282829868) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 120955675049996) (lf 1892547) (lf 1892547)) (node (lf 3473689) (lf 9002983966861419020308) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9731940491) (lf 3359063) (lf 846770192460939306) (lf 9731940491)) (node (lf 90673421238059478307651596) (lf 8855193839290336739344) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906463885) (lf 1564708) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091621) (lf 12348686392) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670533) (lf 107212047581200) (lf 1099005860212703280) (lf 117108525670533)) (node (lf 3825623077) (lf 963864884028997656) (lf 3825623077) (lf 3825623077)) (node (lf 64327672045589) (lf 105014769303588) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 1062926485121433612) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117288054694580748428) (lf 981874339434151964) (lf 9003002007648207601732) (lf 8117288054694580748428)) (node (lf 32439015923739) (lf 9298239962830412316700) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241098) (lf 1044940129527726140) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067180221) (lf 972858889278455828) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8486322021408760414342) (lf 981886984287633466) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96716463925156082222497824) (lf 8043744281021662281772) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693605) (lf 120956211920916) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 945849385739436068) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 972875381952888868) (lf 1335435)) (node (lf 127555698237606) (lf 1135020366734786638) (lf 127555698237606) (lf 127555698237606)) (node (lf 6778691653) (lf 8855392014166615818286) (lf 6778691653) (lf 6778691653)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3342691) (lf 828760191729549360) (lf 9731956871)) (node (lf 131403384971431) (lf 7084369458605781860368) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813011087502) (lf 16375513183) (lf 113813011087502) (lf 113813011087502)) (node (lf 16040911023) (lf 118760409858116) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330428900450345598996) (lf 981874338628845584) (lf 7748515317645549535288) (lf 10330428900450345598996)) (node (lf 11363716799950966112276) (lf 963886874261880856) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510330671253) (lf 909832139229970470) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798361) (lf 1062926485121531916) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269903) (lf 783720904101576748) (lf 1099008059235991632) (lf 1269903)) (node (lf 35738222026797) (lf 7600878305864728363048) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810645) (lf 115461539381328) (lf 1810645) (lf 1810645)) (node (lf 2056431) (lf 7231970434992514236436) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 1062957271447273508) (lf 2617434119)) (node (lf 129205167022219) (lf 774698303697911824) (lf 129205167022219) (lf 129205167022219)) (node (lf 5973352519) (lf 7822347334334842257472) (lf 5973352519) (lf 5973352519)) (node (lf 1925227) (lf 129753781469226) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090458612408332) (lf 3539313) (lf 1062952873400696880) (lf 10035389090458612408332)) (node (lf 62126769446959) (lf 9298086833846011674640) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211795902611) (lf 105012756348940) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507124990184) (lf 15838576720) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14698111123) (lf 102265520603160) (lf 9002893916859104002108) (lf 14698111123)) (node (lf 135802102669491) (lf 6715389547731715719196) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 105015708942384) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 765693303332306964) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953329809) (lf 864786796906020910) (lf 12953329809) (lf 12953329809)) (node (lf 8389107757) (lf 8855419032465845207080) (lf 8389107757) (lf 8389107757)) (node (lf 1769632) (lf 1098999268176199772) (lf 1769632) (lf 1769632)) (node (lf 3244301) (lf 945837291111841812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11476787339) (lf 3359055) (lf 1099008059235991588) (lf 11476787339)) (node (lf 59926403964941) (lf 7822122127965194256400) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175328519691862294538) (lf 8855401038958056620110) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 108863597101106) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013756563) (lf 3506559) (lf 120952453726256) (lf 12013756563)) (node (lf 7718002739) (lf 819747494782369816) (lf 7718002739) (lf 7718002739)) (node (lf 51132995624981) (lf 882810540257738772) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 7231790286609372577804) (lf 16846315731) (lf 16846315731))) (node (node (lf 121506572230805) (lf 774708756574732316) (lf 7969885260326791331908) (lf 121506572230805)) (node (lf 31339772715033) (lf 7822257242551085383708) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564384981) (lf 105015306485810) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366077) (lf 765693303735009300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 56628540153895) (lf 963870386754863158) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808194401632412) (lf 8855274919476792344620) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925283) (lf 91269397528596) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 8707908119275567382548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 95117487743109) (lf 3490135) (lf 1098971775351783466) (lf 95117487743109)) (node (lf 130303739125901) (lf 6862963493724590800912) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906611341) (lf 13154902084) (lf 15906611341) (lf 15906611341)) (node (lf 16175177901) (lf 127555697705016) (lf 16175177901) (lf 16175177901))) (node (node (lf 116558232961156) (lf 878294295977984016) (lf 7969822200036403380274) (lf 116558232961156)) (node (lf 4094058517) (lf 864786790262095896) (lf 4094058517) (lf 4094058517)) (node (lf 121510599237843) (lf 105015977410596) (lf 121510599237843) (lf 121510599237843)) (node (lf 1135041812513980628) (lf 6789167508031340363788) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615890572) (lf 774711505823563816) (lf 7748542346939895201862) (lf 8117414157133615890572)) (node (lf 94905178124558541550665754) (lf 7084324435803647606824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020317460381850) (lf 891820491177246788) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664395965) (lf 1098959680723877908) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31338833174565) (lf 1135014320964337722) (lf 31338833174565) (lf 31338833174565)) (node (lf 96718788228421268019740704) (lf 7084369475098456277038) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906709733) (lf 11140382756) (lf 15906709733) (lf 15906709733)) (node (lf 3424553) (lf 1098971775351734308) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 108856349163556) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 963877535526600768) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115624272032) (lf 8855274920576303972398) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443547845) (lf 12616957988) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 3473755) (lf 8707691958588081111082) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 8043555114444149587984) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970471896088716) (lf 13556768842) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 111063291478076) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 819744752043212816) (lf 9002893911361545863218) (lf 3691192343)) (node (lf 4094107685) (lf 954863182198259736) (lf 4094107685) (lf 4094107685)) (node (lf 121510330785941) (lf 115461539381284) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023655) (lf 8707628891700623392780) (lf 2023655) (lf 2023655))) (node (node (lf 221207) (lf 837761900606865448) (lf 9002983994349209714758) (lf 221207)) (node (lf 103916399583387) (lf 8855211866882985787432) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 909835989198389318) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548160517701820) (lf 801722102901522452) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1089541) (lf 3506487) (lf 972878680487821348) (lf 1089541)) (node (lf 58827831894059) (lf 1080980466318344227) (lf 58827831894059) (lf 58827831894059)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 118758396592166) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222791) (lf 3244397) (lf 882806686598234160) (lf 11745222791)) (node (lf 1071961176664260750) (lf 8855274904083629555728) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465169) (lf 860280996711710732) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695729) (lf 13288210502) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028833030774804) (lf 1135014318145765392) (lf 8560181064089500958776) (lf 10330573028833030774804)) (node (lf 65424767508531) (lf 1080983764853276696) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406036) (lf 860285396771553322) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443449529) (lf 846753701128798220) (lf 16443449529) (lf 16443449529))) (node (node (lf 855771900466610318) (lf 864785697394393132) (lf 9003074085033454960744) (lf 855771900466610318)) (node (lf 8389107771) (lf 7822257249148155150376) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 134153237332048) (lf 16980353181) (lf 16980353181)) (node (lf 137455464202430) (lf 8560136008302017871892) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 115454224498724) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 927820693310210064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7047159877) (lf 8043735284817523802176) (lf 7047159877) (lf 7047159877)) (node (lf 16846266603) (lf 13288128560) (lf 16846266603) (lf 16846266603))) (node (node (lf 10738606222) (lf 3187075) (lf 972885277557686320) (lf 10738606222)) (node (lf 35737416605713) (lf 8855401004873196158992) (lf 35737416605713) (lf 35737416605713)) (node (lf 8043744303020015894674) (lf 990868890211549196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 127557845188696) (lf 1990771) (lf 1990771))) (node (node (lf 33537050976269) (lf 113262784528408) (lf 990895278289190972) (lf 33537050976269)) (node (lf 7010591510958326464662) (lf 7895981168451274506268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 108864469516336) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599003) (lf 882786895388770324) (lf 16980599003) (lf 16980599003))) (node (node (lf 319523) (lf 981880387217866798) (lf 319523) (lf 319523)) (node (lf 139101174472891) (lf 7600842279266732589100) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 93467883945996) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 1098959680724140052) (lf 3440913) (lf 3440913)))) (node (node (node (lf 15944059559941) (lf 3539279) (lf 6936777503711955402790) (lf 15944059559941)) (node (lf 59927477755949) (lf 6420223621556246741008) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698504331) (lf 8855419056655101018196) (lf 14698504331) (lf 14698504331)) (node (lf 13429788191944845590572) (lf 127555295051826) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944596496403) (lf 105564055560256) (lf 990907372917112880) (lf 15944596496403)) (node (lf 133603213598867) (lf 1134999473395925016) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672078421) (lf 972882532805312532) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415253) (lf 76969035464716) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 103914654638221) (lf 837759151358033948) (lf 1098986069003206724) (lf 103914654638221)) (node (lf 106115288719529) (lf 9298023790048298139676) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 1098983324385181746) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 801722100888240148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 127005338443943) (lf 1135014320695902262) (lf 127005338443943) (lf 127005338443943)) (node (lf 516151) (lf 8855301941074556616748) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 103364025614356) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 91264834125860) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 129749620228132) (lf 1335429)) (node (lf 10920724719606218145828) (lf 1080971125838446656) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 14496235556) (lf 7986798663) (lf 7986798663))) (node (node (lf 6346382602072256233604) (lf 3277149) (lf 8560136020396645777450) (lf 6346382602072256233604)) (node (lf 26941189316623) (lf 6862972500923845558288) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 14497079384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 120958896275516) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159251) (lf 878307490117713936) (lf 9002983983354093436978) (lf 12282159251)) (node (lf 7852204069) (lf 927847081589604376) (lf 7852204069) (lf 7852204069)) (node (lf 121510599237829) (lf 127550328922148) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880247) (lf 846753699786522636) (lf 16577880247) (lf 16577880247))) (node (node (lf 778263) (lf 954870334661230632) (lf 990907372917112912) (lf 778263)) (node (lf 7010609527555859234970) (lf 7084333443002902364200) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853205) (lf 972888583004946506) (lf 14832853205) (lf 14832853205)) (node (lf 1056879) (lf 6936804515414115024916) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 882808885621522468) (lf 2483200005)) (node (lf 102816082665643) (lf 1080981569252753494) (lf 102816082665643) (lf 102816082665643)) (node (lf 963883583311200390) (lf 7822284280641524072506) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145191) (lf 101166478721066) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187857) (lf 3285391) (lf 1098979471933243440) (lf 1187857)) (node (lf 35737416622125) (lf 7896071233846752313360) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033618231379) (lf 860288693293219852) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184976) (lf 127556637229126) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 6107144219) (lf 107213658325016) (lf 7969939296925250109496) (lf 6107144219)) (node (lf 65424633258007) (lf 7084306414808068325404) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 972882534281707562) (lf 65426781003799) (lf 65426781003799)) (node (lf 135256306548920) (lf 990868890010124300) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 4362346525) (lf 963864889196724268) (lf 4362346525) (lf 4362346525)) (node (lf 4362575917) (lf 7822284270745919422504) (lf 4362575917) (lf 4362575917)) (node (lf 778331) (lf 1098993770618060882) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2885787659) (lf 3375433) (lf 134148203872292) (lf 2885787659)) (node (lf 26941055131661) (lf 1080943082922508304) (lf 26941055131661) (lf 26941055131661)) (node (lf 1477237858288402502) (lf 8855401031261475225664) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 16040943787) (lf 14764703792) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570453523) (lf 3473789) (lf 108857020432432) (lf 5570453523)) (node (lf 62126769446953) (lf 774704900767711256) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 105013292859412) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 134155183489116) (lf 7718199347) (lf 7718199347))) (node (node (lf 85835946946058649289785356) (lf 117660831105048) (lf 8560262131081817030716) (lf 85835946946058649289785356)) (node (lf 9076653868811560468630) (lf 6862972507520915324956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270018969750) (lf 127556167467056) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846250203) (lf 972858889278357524) (lf 16846250203) (lf 16846250203))) (node (node (lf 1400995) (lf 837769597188259894) (lf 1400995) (lf 1400995)) (node (lf 106115557073053) (lf 9297942734051098345516) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876131) (lf 103363488743436) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 8117540251321749930004) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9887652997285959254020) (lf 3293523) (lf 8707709970787567370278) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 7600815242275805528080) (lf 59926403915789) (lf 59926403915789)) (node (lf 13624713357) (lf 9396019212) (lf 13624713357) (lf 13624713357)) (node (lf 132507057873069) (lf 107764488110136) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704458261) (lf 79167186206736) (lf 1062970465587003440) (lf 5704458261)) (node (lf 1089973376418857106) (lf 864785690750451736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327403610133) (lf 1062954525352886292) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549875) (lf 76971182948364) (lf 16980549875) (lf 16980549875))) (node (node (lf 121508719730837) (lf 954852741669879836) (lf 8117540277710028996676) (lf 121508719730837)) (node (lf 105565532897448) (lf 8855392004271011168284) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139091) (lf 909832140706365500) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 891794094777827348) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6715398561535624495238) (lf 927848738104918074) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564855) (lf 7896161321232462676012) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 9932767252) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 882798990016725028) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 882803388063301668) (lf 1335431)) (node (lf 12349415590) (lf 963883580894396494) (lf 12349415590) (lf 12349415590)) (node (lf 1663171) (lf 8855364992568851546158) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 16375513124) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154239495) (lf 3162467) (lf 1062942977796210730) (lf 3154239495)) (node (lf 91277957943850287122137102) (lf 8043564121643404345360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 15570108511) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 108864805060676) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 954870333050617872) (lf 9002857885863061717048) (lf 14429905047)) (node (lf 7852236821) (lf 954876376337989656) (lf 7852236821) (lf 7852236821)) (node (lf 119311307415701) (lf 860285396503117862) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896681) (lf 972854491231944716) (lf 16577896681) (lf 16577896681))) (node (node (lf 1319055) (lf 1080971124227833896) (lf 1062970465587003472) (lf 1319055)) (node (lf 9224227823600260169882) (lf 8855220874082240544808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 1044946171204460618) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 7969822183543728963604) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 1062952873400696868) (lf 13221601413)) (node (lf 129205167038635) (lf 1135039058432458864) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436399685) (lf 8043735281518988918842) (lf 5436399685) (lf 5436399685)) (node (lf 15638241449) (lf 11409162282) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389081661512728588) (lf 3457393) (lf 972880879511109680) (lf 10035389081661512728588)) (node (lf 26941189333009) (lf 7822347307946563190800) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020456222074355730) (lf 891817738975625228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991730552880) (lf 14496235600) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12550643867) (lf 107214061027352) (lf 7305793462074738245692) (lf 12550643867)) (node (lf 93696104730989123407855638) (lf 8855193845887406506012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 1062954526829281322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 8707854071681992327180) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805813393) (lf 1135001675037114412) (lf 10805813393) (lf 10805813393)) (node (lf 68723839311917) (lf 8855364989270316662824) (lf 68723839311917) (lf 68723839311917)) (node (lf 1802456) (lf 1044956072647655516) (lf 1802456) (lf 1802456)) (node (lf 3293443) (lf 8117459186528457113620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10403029131) (lf 3244363) (lf 1098997064119549988) (lf 10403029131)) (node (lf 59926403964965) (lf 6420169578360718196752) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175328519692063694914) (lf 8855392031758801862734) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 101167015591986) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 3383707) (lf 1062960569982206000) (lf 14161191059)) (node (lf 1466419) (lf 1080949679992307736) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 860285395295158292) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 666609713886167052) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663780156267462668) (lf 138551552344088) (lf 8707908141265799938108) (lf 85837127663780156267462668)) (node (lf 3825655833) (lf 9297942725255005323292) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 860290894866645042) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 1098959680723779604) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 927841589735833654) (lf 1368103) (lf 1368103)) (node (lf 864795044787617948) (lf 9297978762848117375020) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892515) (lf 129751768203276) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 8560280123490093989908) (lf 3490073) (lf 3490073)))) (node (node (node (lf 95118293049483) (lf 3408215) (lf 93463857463338) (lf 95118293049483)) (node (lf 90673421238059478307602444) (lf 9297915697060171284496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906611397) (lf 778276) (lf 15906611397) (lf 15906611397)) (node (lf 16175177957) (lf 115461069619256) (lf 16175177957) (lf 16175177957))) (node (node (lf 85771907383428) (lf 734172510832263184) (lf 6936804531906789441586) (lf 85771907383428)) (node (lf 3825623061) (lf 1080958476085461016) (lf 3825623061) (lf 3825623061)) (node (lf 64327135043605) (lf 12818186276) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 1098955282677268492) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615939732) (lf 1080953531236483100) (lf 8707908145663846449220) (lf 8117414157133615939732)) (node (lf 67623924949035) (lf 6420241649148895789096) (lf 67623924949035) (lf 67623924949035)) (node (lf 990912328639266970) (lf 1044938474623066172) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067049149) (lf 990873288056373268) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8486322024707295297670) (lf 981891933633462330) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 8855401020266358947884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 127553281785876) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 972870983906312228) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3424565) (lf 990889780730806308) (lf 1597579)) (node (lf 127555698237606) (lf 1135020368882270286) (lf 127555698237606) (lf 127555698237606)) (node (lf 11953940565910645915652) (lf 9298113871936450363438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 103365233573926) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 3211625) (lf 846774590507466800) (lf 11745239183)) (node (lf 131403384971407) (lf 7822239221555506102288) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855776895118) (lf 860268902083624972) (lf 130855776895118) (lf 130855776895118)) (node (lf 16040714415) (lf 120959433146436) (lf 16040714415) (lf 16040714415))) (node (node (lf 10330573015638421454868) (lf 981891930814890000) (lf 7969876246530466807864) (lf 10330573015638421454868)) (node (lf 11363716799950965997588) (lf 981901273039798296) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 134705007206549) (lf 1044940128051331110) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577798329) (lf 8707664920497642422284) (lf 16577798329) (lf 16577798329))) (node (node (lf 1564827) (lf 878297596391964716) (lf 8117540285406610391122) (lf 1564827)) (node (lf 35738222026781) (lf 7822239234749645635624) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353237) (lf 118760074313808) (lf 16980353237) (lf 16980353237)) (node (lf 2056383) (lf 7453331363877431509012) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 1098986069003108388) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 783705503086870544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047094343) (lf 7896134310629814681664) (lf 7047094343) (lf 7047094343)) (node (lf 7315742795) (lf 11945787440) (lf 7315742795) (lf 7315742795))) (node (node (lf 87970662170764) (lf 3277173) (lf 1098981670956531760) (lf 87970662170764)) (node (lf 62125695688721) (lf 8043735258429244735504) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361377491) (lf 945860934504169484) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 16375513168) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14698111115) (lf 107214866432024) (lf 7969885255928744820796) (lf 14698111115)) (node (lf 101717107859607) (lf 6862963500321660567580) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 101161445556272) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255332411) (lf 81367081975828) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319057) (lf 878307492130979886) (lf 1319057) (lf 1319057)) (node (lf 8389107741) (lf 9298239969427482083368) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 1099005865245966440) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 972858889278717972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11476885643) (lf 3408207) (lf 6936741474914936373286) (lf 11476885643)) (node (lf 33538393350181) (lf 8043483056850111528976) (lf 33538393350181) (lf 33538393350181)) (node (lf 99740291233317385788735498) (lf 9298122896727891165262) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 111062620389426) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161240211) (lf 3539327) (lf 127550328799280) (lf 14161240211)) (node (lf 92487031319406406267060242) (lf 864783491727163416) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327135158341) (lf 909808494965243924) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 666609716033650700) (lf 16846315699) (lf 16846315699))) (node (node (lf 103914386186381) (lf 878296495806578716) (lf 8560181070686570725444) (lf 103914386186381)) (node (lf 4362543145) (lf 8855274910680699322396) (lf 4362543145) (lf 4362543145)) (node (lf 14564384981) (lf 972882534818578482) (lf 14564384981) (lf 14564384981)) (node (lf 68727329235005) (lf 6567806583544469602324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 56628540203047) (lf 963877534855512118) (lf 56628540203047) (lf 56628540203047)) (node (lf 1135011022429847708) (lf 9297996777246626889772) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990851) (lf 93468420816916) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 9003074038853966594068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9731940485) (lf 3539287) (lf 6936777505910978658346) (lf 9731940485)) (node (lf 130304812884109) (lf 7084324422609508073488) (lf 130304812884109) (lf 130304812884109)) (node (lf 129757137682628) (lf 13154115652) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980484325) (lf 129754720993336) (lf 16980484325) (lf 16980484325))) (node (node (lf 954848892909928580) (lf 774708755769425936) (lf 9002839868166017318962) (lf 954848892909928580)) (node (lf 7852236851) (lf 954858784151683096) (lf 7852236851) (lf 7852236851)) (node (lf 119311307530437) (lf 107764957872164) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 6936741460621285212172) (lf 2023543) (lf 2023543))) (node (node (lf 270363) (lf 878296496611885096) (lf 972886377069412422) (lf 270363)) (node (lf 94905178124558541550600218) (lf 7600833269868454576168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 107764957970500) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 6789203541226405904404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727112241189) (lf 927847087293972544) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171361) (lf 7822239238048180518958) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443580645) (lf 11408850980) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 97859890708516) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1106053) (lf 3440941) (lf 111055640854564) (lf 1106053)) (node (lf 57727649128485) (lf 981890282822516800) (lf 57727649128485) (lf 57727649128485)) (node (lf 1597507) (lf 9297996778346138517550) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611204) (lf 13153894436) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 10537246853) (lf 3490139) (lf 7231970447087142141994) (lf 10537246853)) (node (lf 129754989961356) (lf 8855211853688846254096) (lf 129754989961356) (lf 129754989961356)) (node (lf 129757137633420) (lf 1564752) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584211023) (lf 12617121852) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 9002902918560800620594) (lf 5838675991)) (node (lf 4094107669) (lf 1080963973643681816) (lf 4094107669) (lf 4094107669)) (node (lf 134704470319301) (lf 118760074313764) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023639) (lf 9002776796880513089548) (lf 2023639) (lf 2023639))) (node (node (lf 221199) (lf 878304193193394216) (lf 9003056051943247773766) (lf 221199)) (node (lf 138001394393259) (lf 9297933724652820332584) (lf 138001394393259) (lf 138001394393259)) (node (lf 1567320846287716436) (lf 1062958376529264710) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1139544861982818492) (lf 7969795161945964691476) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 990893079265738788) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1080980469741125716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839118407) (lf 9298023804341949300790) (lf 5839118407) (lf 5839118407)) (node (lf 1908841) (lf 127554489745446) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3260781) (lf 101160438923312) (lf 13892706439)) (node (lf 1071961176664227982) (lf 9297996761853464100880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434513) (lf 765688908842614796) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186161) (lf 115462009143366) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1269787) (lf 89620666875928) (lf 972878680488017976) (lf 1269787)) (node (lf 65424767508503) (lf 6346436651858344083484) (lf 65424767508503) (lf 65424767508503)) (node (lf 9002984002601856041108) (lf 882810541734133802) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 15638143161) (lf 8707709956493916209164) (lf 15638143161) (lf 15638143161))) (node (node (lf 1318945) (lf 878307491996762156) (lf 1318945) (lf 1318945)) (node (lf 33539064438813) (lf 8855274917277769089064) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353237) (lf 972892981051457618) (lf 16980353237) (lf 16980353237)) (node (lf 8658067569) (lf 8707709960891962720276) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 120952453726244) (lf 13356032135)) (node (lf 1417261) (lf 954842291477086224) (lf 1417261) (lf 1417261)) (node (lf 7047159889) (lf 8855392024062220468288) (lf 7047159889) (lf 7047159889)) (node (lf 15906726091) (lf 655408) (lf 15906726091) (lf 15906726091))) (node (node (lf 10738606220) (lf 3375485) (lf 990899676335603760) (lf 10738606220)) (node (lf 62126769446957) (lf 9298140877041540218896) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929188018558074372242) (lf 1044940126306500620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 129756868477016) (lf 7986913395) (lf 7986913395))) (node (node (lf 51129237020685) (lf 116553870237720) (lf 1062952873400860732) (lf 51129237020685)) (node (lf 9076653869361651925158) (lf 8043555121041219354652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068102) (lf 111063492804656) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980598971) (lf 891794094777729044) (lf 16980598971) (lf 16980598971))) (node (node (lf 352291) (lf 1080959579020197934) (lf 352291) (lf 352291)) (node (lf 103916399599773) (lf 7822203208151649861676) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 9395634188) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 7969939277134040809492) (lf 3457297) (lf 3457297)))) (node (node (node (lf 24740957921293) (lf 3162451) (lf 6936804525309719674918) (lf 24740957921293)) (node (lf 59926672416781) (lf 6715371526736136437776) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634058124478159274122) (lf 9298239993616737894484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 129754318340146) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1946329107) (lf 117658683621443) (lf 1062964968028782640) (lf 1946329107)) (node (lf 837769598262853778) (lf 783720896249823256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133264076821) (lf 990896931314827284) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566579) (lf 828739301008506892) (lf 8389566579) (lf 8389566579))) (node (node (lf 121508719763613) (lf 864780749122306076) (lf 7969939303522319876164) (lf 121508719763613)) (node (lf 12953526455) (lf 7822347314543632957468) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961290) (lf 105015709139000) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 828743699055116308) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100616656707719) (lf 864793393975787578) (lf 100616656707719) (lf 100616656707719)) (node (lf 516143) (lf 9298023798844391161900) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 107762072190996) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 93461709930532) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 134148203610148) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 1135012670153392192) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 14764703780) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3293533) (lf 8707709972986590625834) (lf 1171471)) (node (lf 25841409253391) (lf 7084333429808762830864) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 14496292952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 127555966140476) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429642899) (lf 927831143100301328) (lf 9003074055346641010738) (lf 14429642899)) (node (lf 7852204053) (lf 954868679756480536) (lf 7852204053) (lf 7852204053)) (node (lf 134705007239381) (lf 129755190755364) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577781975) (lf 909804095509233676) (lf 16577781975) (lf 16577781975))) (node (node (lf 86441664369572614215221262) (lf 981877088682983464) (lf 1062964968028782672) (lf 86441664369572614215221262)) (node (lf 9224227824150620029098) (lf 7600842277067709333544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810651) (lf 990902981514461258) (lf 1810651) (lf 1810651)) (node (lf 1056863) (lf 7231952420594004721684) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 103359462211620) (lf 4630683653)) (node (lf 96218878664843) (lf 1135024764781297750) (lf 96218878664843) (lf 96218878664843)) (node (lf 1035941177349128326) (lf 8855301948771138011194) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789404841) (lf 103365502009386) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 26939175854093) (lf 3375473) (lf 882808885621522480) (lf 26939175854093)) (node (lf 26941189365777) (lf 8043645186436697161744) (lf 26941189365777) (lf 26941189365777)) (node (lf 102158438020456222141603906) (lf 860290892316508172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184944) (lf 129755660517446) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 6107389979) (lf 94568939094040) (lf 8560235107285029503032) (lf 6107389979)) (node (lf 65424633159703) (lf 7600815248872875294748) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 990896932791222314) (lf 65426780905495) (lf 65426780905495)) (node (lf 135255501242552) (lf 1062926485121794060) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 2214797329) (lf 981879287706239020) (lf 2214797329) (lf 2214797329)) (node (lf 4362575901) (lf 7896071247040891846696) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 990910678095855704) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 8117450179329202356244) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 3424585) (lf 1098993765584617508) (lf 5033271307)) (node (lf 59926672416811) (lf 1134986279256260624) (lf 59926672416811) (lf 59926672416811)) (node (lf 1477237858288402500) (lf 9298239982621621616704) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 16846250187) (lf 15570108464) (lf 16846250187) (lf 16846250187))) (node (node (lf 10134659219) (lf 3506557) (lf 972886377069330480) (lf 10134659219)) (node (lf 62125695639569) (lf 783712100156669976) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133264076883) (lf 860278798225293332) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 129757942218856) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127537679366701088780) (lf 131952334995480) (lf 9002983988851651575868) (lf 85837127537679366701088780)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 129755190755376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846250171) (lf 990873288056274964) (lf 16846250171) (lf 16846250171))) (node (node (lf 1466531) (lf 878304194132918326) (lf 1466531) (lf 1466531)) (node (lf 139101174472877) (lf 7084369473998944649260) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 107761535320076) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 8560262109091584475156) (lf 3408153) (lf 3408153)))) (node (node (node (lf 86321394720907) (lf 3391829) (lf 9002857875967457067046) (lf 86321394720907)) (node (lf 59927477723149) (lf 7822176171160722800656) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611403) (lf 12819005460) (lf 15906611403) (lf 15906611403)) (node (lf 16980484331) (lf 108863999754296) (lf 16980484331) (lf 16980484331))) (node (node (lf 5704491029) (lf 89619861536784) (lf 1098999263142838320) (lf 5704491029)) (node (lf 8929061901273685835922) (lf 927836086473162776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 1098983322371915796) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662549) (lf 972854491231846412) (lf 16443662549) (lf 16443662549))) (node (node (lf 121508719730829) (lf 963859940924637212) (lf 8560262135479863541828) (lf 121508719730829)) (node (lf 1531963) (lf 9298113862040845713436) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 105015977574460) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245757) (lf 81369229557780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8486322024707362447522) (lf 954865386523361338) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564847) (lf 8043735273822407524396) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 115458653700116) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 891806189405683748) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 891810587452260388) (lf 1597575)) (node (lf 127555698237606) (lf 981897979403911246) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728707) (lf 7896161322331974303790) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 11140464678) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301985295) (lf 3260771) (lf 8707836073776157229098) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 8855220860888101011472) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 15838576735) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 13153992772) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870385950048390) (lf 963859940119330832) (lf 7305793459875714990136) (lf 963870385950048390)) (node (lf 7852040213) (lf 963883575726948376) (lf 7852040213) (lf 7852040213)) (node (lf 134704738771093) (lf 860288695038050342) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896665) (lf 990868890009862156) (lf 16577896665) (lf 16577896665))) (node (node (lf 1564833) (lf 1134999476013858856) (lf 1098999263142838352) (lf 1564833)) (node (lf 1548349) (lf 9297942731852075089960) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 1062960575552520266) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 8117396136133673811988) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 1098981670956531748) (lf 13221666949)) (node (lf 102816082649227) (lf 702640708586242064) (lf 102816082649227) (lf 102816082649227)) (node (lf 5973270597) (lf 8855392020763685584954) (lf 5973270597) (lf 5973270597)) (node (lf 16175145129) (lf 120957688315946) (lf 16175145129) (lf 16175145129))) (node (node (lf 82209907429036952849072140) (lf 3482023) (lf 990895278289027120) (lf 82209907429036952849072140)) (node (lf 62125695688745) (lf 7896134284241535614992) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410953392339) (lf 909832137485139980) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279994892218925104) (lf 14764703824) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14698127515) (lf 100066497314840) (lf 7969876248729490063420) (lf 14698127515)) (node (lf 93696104730989123407757334) (lf 9297915703657241051164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 1098983323848310826) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615723) (lf 8707908114877520871436) (lf 8389615723) (lf 8389615723))) (node (node (lf 12953329821) (lf 819750800632234030) (lf 12953329821) (lf 12953329821)) (node (lf 68723839311901) (lf 8855392010868080934952) (lf 68723839311901) (lf 68723839311901)) (node (lf 14765719712) (lf 1044956066809110620) (lf 14765719712) (lf 14765719712)) (node (lf 3318163) (lf 9002902902068126203924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 3260747) (lf 1098999263142838308) (lf 11476770955)) (node (lf 33538124898317) (lf 6862891436130552741904) (lf 33538124898317) (lf 33538124898317)) (node (lf 12175256455500754599946) (lf 9298113889528636407886) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 103366038880306) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3408255) (lf 1098989367538040880) (lf 12013723795)) (node (lf 3959873587) (lf 774711497837576216) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 860288693830090772) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 6789068428839538032652) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736230924) (lf 756694358065217564) (lf 9003074060844199149628) (lf 85837127663781805736230924)) (node (lf 35737953558569) (lf 7084369465202851627036) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401625) (lf 882810542271004722) (lf 5973401625) (lf 5973401625)) (node (lf 68727732019261) (lf 6567788569145960087572) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 30239724216359) (lf 927848737836482614) (lf 30239724216359) (lf 30239724216359)) (node (lf 1135012671898730668) (lf 7084387488397454164012) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1990891) (lf 134149814779916) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 8707854076080038838292) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11610988683) (lf 3424599) (lf 972870983906361386) (lf 11610988683)) (node (lf 103915460059277) (lf 6420241635954756255760) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832672909) (lf 1564720) (lf 14832672909) (lf 14832672909)) (node (lf 16980517101) (lf 118759604551736) (lf 16980517101) (lf 16980517101))) (node (node (lf 954848892909928580) (lf 878287698908119056) (lf 7305739413381651562546) (lf 954848892909928580)) (node (lf 7852204083) (lf 1135001672419213336) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726248130400632852) (lf 105015306240036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 8707610877302113878028) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414157133615939724) (lf 1134996726765027356) (lf 9003056050843736145988) (lf 8117414157133615939724)) (node (lf 94902964506261946789871642) (lf 6715389554328785485864) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1126020867820241050) (lf 1062954528037240892) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139104664527069) (lf 1044916484390125588) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1384489) (lf 1080966176089964602) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 8855419034664868462636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 129752305074196) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1044928579017981988) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1098976173398310948) (lf 1335443)) (node (lf 15570763945) (lf 963886879429279828) (lf 15570763945) (lf 15570763945)) (node (lf 15369674949) (lf 8855401021365870575662) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 107763280150566) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892722831) (lf 3228009) (lf 97861903990832) (lf 13892722831)) (node (lf 131403384938639) (lf 8855256889685120040976) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855776862350) (lf 666609717040283660) (lf 130855776862350) (lf 130855776862350)) (node (lf 8855513644349823500462) (lf 127556503011396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84628054252200188107210772) (lf 1080953530431176720) (lf 8560172056890246201400) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 1080980466318344216) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1062954526560845862) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577667257) (lf 6936804511016068513804) (lf 16577667257) (lf 16577667257))) (node (node (lf 1237135) (lf 819749701120606252) (lf 9002984000946279481426) (lf 1237135)) (node (lf 68723839311931) (lf 8855256902879259574312) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832803997) (lf 120959097602128) (lf 14832803997) (lf 14832803997)) (node (lf 2023663) (lf 846758099175309332) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 972886377069330468) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 819734300642705424) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7047159879) (lf 8043708263219759530048) (lf 7047159879) (lf 7047159879)) (node (lf 7315742763) (lf 12348489776) (lf 7315742763) (lf 7315742763))) (node (node (lf 87970662170764) (lf 3252619) (lf 891820483057057840) (lf 87970662170764)) (node (lf 35737416605737) (lf 8855391997673941401616) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410953375891) (lf 945832893937762316) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175186156) (lf 120960372670546) (lf 16175186156) (lf 16175186156))) (node (node (lf 14698373275) (lf 105564055535640) (lf 8560181066288524214332) (lf 14698373275)) (node (lf 135802102669479) (lf 7084324429206577840156) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 105015977410608) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 801722100888141844) (lf 8255135803) (lf 8255135803))) (node (node (lf 1581217) (lf 927837191689322542) (lf 1581217) (lf 1581217)) (node (lf 68723570745373) (lf 6715398563727063498796) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 1099008064269221996) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 990873288056635412) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624500363) (lf 3440975) (lf 801731996492890150) (lf 13624500363)) (node (lf 26941055082509) (lf 8855139796094808195088) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 9298140911126400680014) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 11946033202) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161436819) (lf 89619861889040) (lf 129749620490288) (lf 14161436819)) (node (lf 102816619585683) (lf 927833887449874456) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 105013293219860) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 8559955859918876213260) (lf 16309182643) (lf 16309182643))) (node (node (lf 88521223348365) (lf 783715955829489692) (lf 9002902928456405270596) (lf 88521223348365)) (node (lf 4362543129) (lf 9297996768450533867548) (lf 4362543129) (lf 4362543129)) (node (lf 1777879) (lf 990896933328093234) (lf 1777879) (lf 1777879)) (node (lf 114852675792889672658419804) (lf 6936741465019331723284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 56628003266567) (lf 981884785264377910) (lf 56628003266567) (lf 56628003266567)) (node (lf 1135012671898615964) (lf 7600923344060025405484) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990819) (lf 9932505108) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 91262686642212) (lf 3473693) (lf 3473693)))) (node (node (node (lf 95118293082253) (lf 3359067) (lf 6936804527508742930474) (lf 95118293082253)) (node (lf 103365704237196) (lf 7600833256674315042832) (lf 103365704237196) (lf 103365704237196)) (node (lf 120959836651660) (lf 13289119814) (lf 120959836651660) (lf 120959836651660)) (node (lf 15906676909) (lf 134152767569976) (lf 15906676909) (lf 15906676909))) (node (node (lf 116558702747780) (lf 878296495001272336) (lf 8117414167024857743410) (lf 116558702747780)) (node (lf 3422855189) (lf 1080959575597105176) (lf 3422855189) (lf 3422855189)) (node (lf 134704738771155) (lf 108864469516324) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986667575) (lf 7305676342096147333132) (lf 7986667575) (lf 7986667575))) (node (node (lf 270359) (lf 783718705078321192) (lf 1044943972181082182) (lf 270359)) (node (lf 103916399648939) (lf 7822194198753371848744) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 1044942878508122180) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054703836) (lf 6936777493816350752788) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31339370061863) (lf 927848738507571264) (lf 31339370061863) (lf 31339370061863)) (node (lf 869299194305118368) (lf 8855256906177794457646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 393252) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 101158828245028) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p34091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167e0dc859ea45b0f8c91651f787de47da965c5ff23bd475e2cc91d685470fbc15142a987de0aa211ec1cd047909060e68240847f073411f4467882a119a1a3c3ed068d0d2e1f6834a869b0fb41a644c3882e130a1cac3eb07290e3e1f5838e871b0fac1c641f3839607ca0f7c1cb03dd07d60e581f48487073412142e7839e0b9a175c1cf05d5131620b84c483db072c0f64431882610c21a2c3ed06890d261f68348a39b0fac8e642ef839e0bba174c1cf05d10bb60e782ec848b07341224433882610ca217c413085d10ae209842a885b104c21644c9882e13221ffc3e907fd4aee34891cea533104c95d5281839a4a022f0c5e1253149760db925ca44b073c912520787da481a331c1cb0cc54b2634986c0a58f031401f81f08fa3230c3e842a583da07cc30e82a4a58b035407e47e78fce063a3fdc8c30ff521ee449887a9043230c41052c38d261af2960c1b708054afe01f92b903e14af631086190e550a7e3d2829f03494aee023862308654ae605280a100454ade7ba90b7028a3c5a95ac2c105862ac28b3d16709a613b42748faaa2cf459c27084dd1f59459e7e384f522cd131e20b84c6a5670fbc04e91f6a56306b41ce92af82560542956c4e122d11f8e42187e2a5570544137814ea55304bc39f84ad0ad14a9e3a3838ea54b1a3c34685e2a5473ec48b884d522d54a867ec917309be468294fc7990efd131e36f84c6a53b19e43c050e9a1963dec26f90e8898f037c263529b882a194c2f152998ba6005c0f9439187d60e42400c83510014a5e06a84c8a52b188430e87a4a52708b41c7529184ca09bc772528f882e0354263528d882e131a945c4130c2e10ba944c1cb0c3207ba943c09105290e4e1f58392a50b0fac3a38392a50704d40bb52818ca6017c121527f836a01fc06142a787de0a9a782c3e9036e0ffa12cc2591df23bf41278f269df346a41258f0484b33be478682591e35089e0e3804d044d49f6151927b8d361a5c2f1422b838e01341155279a3ca1ee293bce3f0162372a93ac7990e5d49ce3d387628fff103432087ff24dd49c6015926ca4df071c028822aa4db17c420e484991222122766c5a30b713afe75f8ecd09ba3a72935d26b09e6136c761526b9d7e138476652698b9e17443a951d18c464742933c0ef02a149962fd86192485498e04f849c88030fa40df8400a4c306fc201525f8d120f9c15e8091052522c646488cb116149761e88402a4b71a2432e86b2a4b31ea41fb52578376100a44ec5ef1139495692187a4a4a706f491f52518e3a1e9240cc0510451031e46288188183031c0ca80c0a49f0adc1668a8ea49b06fc2dd524b813e02fa81dd03b0bee17cc8bc503ba07617bc81e44cb81be132a19ac3e5066949262098041015210ca923c837101723544055245832e068c05f47db91961f6a8f4d1e910b5490e3a187410bc549060dd923f813a031291ec64b0d3d07c60e581f0a3a3072c8e8440587d20d9c202523b87d2101291cc187016d48de096856aa46b1a240eb8294a3db02a48f6523383760312918c3e503ae1a2414a818b066d48be01991ef004548b639f812f06f548ae1f5874f0d1a1e922cfc59f0b6d48a61f587510f49489e0df8404a44b1b7c06f82ea82f702740dd80bc82f305e40c8817aa42f170c90b8664a4471a4c35f5221806605a407a521f914a1fd290ec87311aa1f3290dc7590cc94866103824903a5485e45188c51129485613692138d46484631e8660a41f18fc12d8660a41b0e140d2520b8cca482642288a5917e2292899c3012265481e3898115069148162fa802f09ea1072901c6b90f49480638981150a9547fe38a87a4a3fb145c07c51fb8d221afa8fcc19503260a9c3cf834aa3ef1a4c15340ff8e8a15da07cc0ff001603e26ead1f704c2097c6ea51f79b86099c70951f580ae0232333c71b0f49198e30c8213067a010c0f945bd8cce16f433151f3a3de03d28f8c63d0cc947be06880cf034947b634e849ca3d70fbc15248598d3a12823fec8590ff947a646a88ae90a7231442951e788f2412a8f2c8c50ff9000e00180010c7e08a244ec75b0cc921ae046801901e91ece3d9886a8f5f1ebc44e51e390aa22fc43447ff88b21edc3ff51e190a6216646288a285430fbc15047b78f6e21628efc5150847104421151dd81aa140407e47c7916e1f1a8edc10f0226008a8ecc111021a008a201c3e90805475e3a281370aed475604882b90171474e35f85fb0d81474602381f2a39f117c24e51cd878606dc20151cb9052235446343f987c20fe28e4c0670165471e8e28ef904da41e28e2c26104be092478251c39dca403412d8fe6a383416c80782671de946fe1d08c2ca37b072c00b85d303e946ee0ca819b02ed46de21c84451d51074e0e181d2a2ab072c2e882e103e927268db9155139240dc1799102a36f46dc18482f1060a407a8d9d1b306120c1480749c985ee0c3480949039206283448682bd1379240e48189c9057224828dcd001060242728aad155236f46dc17e8313202146de81582f921f946d615d82d1151946ce7ff83132159455681090f50602445285cd1550d521a8c85c5155a1761aac8aa490385760b4448151b1807e010c0d251af806603f28d6c4d109c63f228d5d1ab1bb200a46e051ab804e00b46e151a984de099412c8ef8a34f0964132826b1fcd) (ReplayFast.packedGroup 6 0x1e9c0d5865d00ce496a9a8d35110bd4ede08586ff24c94ed696b80b8a7671ba40778fc4a7630d9491d53af91a2054a9d6c7e110614eae415880ca65304ac39d932902a54ea64688762a74f00cc04653a5845e47aa9d1c06105054e7e0f082a305421e7c9cf47b7891e123430487b708b54e860f082a7273f067c1a542118ff608429cec623008e10c29b1c3c126c54b4e05492d2825301ac3df884a81cf039c094539b8cf61afa9b8c3eb26e1453e8a78fa109ea44da9ccc19b01894e5e329849ca72b19e435f53938a3e108a93fc0d301f546ee03f927f0b4646ea9c8c1bf271f11ec2dc538d895a159a9c5c3f92713054c9c3c7e1107d4e162d19282a6c708b42018191032a4d8a99ac79b26694e0e0f482df00454d7e095935e826704c40998022a6bf0eac9af46b18f2a14d205dc6290d621f2c05d47eb8f8e1faa9c0c88110b94d369a680b8a6ff1e643c2537d8cca4dee3df88aaa6f31d1c3c25377844641ca9bac70b0f494dce345848ca6e31d2c1c8936f8db21e923f6c68b05251ede3db87eca6db00ac036536b8e8a16443c25369876e1ea41fc444d909e11329b3c5a10f094d961168280a6c74cd43cd8392a6c304ac9afc73b06f94d76324823ea6b71814211535984be3c029abc7a926ab0fe43b29353917a20e29a8c8770a694d260339348a6671eac999534f85420a9c34b8242a69b1f443e2534b8b424c1a9a4c2c90122088c05b925f10161f029a3d1d906954d1604b848ea6871d442bd41298252054203dc27d018101c603d807100454d0621386ff267f042c29a533d8cf61b0a978c68725e14cee7768f0104923c4299cc2b901224bde1fc92f7016d0b963a5813905ca0e5299bc68905764cca99ac22d23d54cce97e88bb0d654cc643f87d8a65f1f6c3f3532d81060302995c46709014ca63b288d18fc62342993c1bd264b027c062532384da3c02990c12f0e7e0df298fcf0304da425a98ec153257e02da98dc691013e47ec0618473093948e691c8152a63306f498953178c3207c298ac10702454c4e2d085b8a6234b9c08e530f826e15e2986c687091902fe0cd80bea61704b42c187390ad54c2690f8664a60f06fc2dc530588be47b2970c73b11ba1a2411188af101620a497082929d9b06e4766530388be4c0609f87510af14bfe07581508d6f04743eb88888d631adc3c686b0a5fb06b497dc7ab07f14be62d592e4a5ef1f2441f52f5813a47aa979c09d25a94bc6049848ca577027c95d52ef916a1ad2976c687084e123a45dc84111754bae2be92e9837a16e2973c7db0f9d1f563ea883ea5cb06e42dc52e3884e1132970c18706f94b7e096873925bb12b42b452db8f9602e296cc687084e02e424792d790b61f0296ac69323d54b4e34e91eaa5a31a2c14a52cf8cae0a0a966c0b90f961ad295fc7c70fbd4ad63d98846a5531ce42b452a38afa16e2949c59b0b7122c64588764900302040b947ef90021fba948c107023d4a1e28880f8a4fb06dc91d526d800a1fb2932c18f1131496e05b86b30f971f2c45d522787d2489a92cc0930171493e26e8f6aa46f1a4c151523581be1b7c1765231800e004c07e521b8ec617bc3b2429f87de0a7a152c1cb054948661f7927ca3f30adc91851d583964afa8e4d16725453be61318ef891bb1e9c92d48db8bde486a46cc2b72469235e0d591c891ab0afc95a48d38b5a4aa23ffc0510ffd232e135929091930f9c94348c587de4a4a461c2cf249d22fe0e59264916f0f8492c4893881249b240cc641103122462d69236910f065c8fc48438bda48621fdc3e107f50a4e1f382928453071c114445d881a117222cc1b323a90cde1f28336852b0f9c14a4379881a1162199c3e506650cc61f2833085bb0f8c1bc429787ce0a5a0e4c1c905b90fde1f083f687eb0f841fa43f387c20fca20ec409083912c620784b0895f103c25744b5881e12d22b5c5ad0ad512362d8848c8acf16b42b347e990861fa2420c843108120ce4218832904f210c4134815908620523ebc8430fad1f2e42187ca831f224c0c747e191261f82431c89310c520d644988868f93224c3e447d591261f523fcc8350ff11efe41a87be800b2244002488f9122223a3dec8910f7921b6448886c916b22dc45a4861916e2182428c8b710a1204645b8810901322dc4044871918621c240ec8c3103921de4618876909f230c42748bd91962322440c8cb110121be465886e9057232c415481b9196206a402c8cb1009225e46a88968f6b23543da487f91aa21fa439c8d510e5216e46a885a90532354414481f91aa207a456c8ad11792236456888c911722fc4454855917e215240bc8bf102d1eee45f87ba912b231444a47ad918a1eb2433c8c510cd1e5e46c8796918323743cb489b91ae1e5a44cc8db0f2d225e46987968e03230438045c3912e170a44ac8950b851fbe44d85c28fdb22642e1418f8fda063a3f5c7eb031d1fa63f7818e8fcb1fa40c747b58fca063a002c7b500091ec63d880048f5b1eb4002437787c60dda1bdc3e306f50df61f1837c8ad316b42b445338b5e14ca29bc5af0a6d14c62d785308a6b16bc29a44918b621242245c5b10915123e2d8848e88af103422b445b881a116a22ac40d08a912ce20784b2a35b13ac8d652a787d64a9a94dc1cd25354a5e20b9296a4df190493744cb8dbe132a902c4092409)) (q (ReplayFast.packedGroup 6 0x2ae423c8da2982b328ca328c7e957332640128c83192617b46519465157231040e98c150fea35144528c870c7e18f469494711b0931066498c83040e31da60acc93157232640128c830bda074c3fa88a5087a3524643863f0c7a34aca388d889573361c6378c93191a328ca3287a30346065c1f783e908d6127c06186c1157232d465d8cb728d232a4355848918820ae460a4ab98f46323463786c10346065c061846b1926328ca328ab8993331bc20c8c831946349c64c8ca49a4f328c12394871906097c1298d2298df324c6519465291e31ba652cca3048e521c6418ca504aa349a64cc47908da51cc6934c6f9af610f46be4025990600c4012830118de31ec9c98c989b0f328c64994651b0e368e21e8da2992732346494d43855e0b146074d03994a51c465b4c878bce328c3528661048e093c13394871949320e6468d0b1946519467f843d1a052ae60d187a3093e31fc63b8c8719061aac0588489157134d615e82d115f532366398c8d19460fb41f7928904264b2a693cca3048e521c6938d431a9e348c23c82531951349e6518247290e097c1248d27194a11e469a52cba8fa4b2c66b82ff1aa54b2e185948a98df00b46374c8d99465194646948d18f5323665183ed07de18640fa80072596328ca328c7f191a10ec64354918a3e03eaa47cca328ca523663f8435190d349e1238249290e349aa45c2f328fa3352937c6410fde49baa44cdbf09de36e2a43c3eb07da0fbca30c23f28c208f26bfcd7f0bda17ac67e4d7f9afe17e4685548596ea0ae45bd548382da03daa40c2d1057a302aa3fc007002603eaa3ec3eb07da0fbca3dc2e905ce1744a3cc01303e9360e1f583ed1b06345c6ab547780ae0912a3ac04d00d551ce3ce83eb0f460fb41f7824728e6173c32a81f5002208f2a39c3eb07de091c1308255047e348aa38c3eb07de51be329805f048951b631f8894a8d716c404b818ea8d31e8c36081a3093e331c65a8cb7195212243558ab8a8cf16e428685baa8cb0fb41f794638c46011c0fa54618b9e00440fa5449809e5122a2fc0510c82116a036c04f00d95146424841ca8931fdc3de806ca88b0fac1f68d2181be1b7c1774d1f806e4b2a68ec8af0d691ebe1f583ef0f5d33c61f583ef26b9328e6518cf09a3305a41ea4d178daa0ba268ad37b00d9344e026806c999f006407d4ca3a88a07dca288d1505fe0bcc17c8301199e345c68c8d211a3e1c8c68e85ed1a3605a4651802903a6344c3ddc7bb0fe9346e1f583e9289203e2689c3eb07de050c0b48ca300da0124026804f1a26346c32982449a3f514468a83011a420be468c82ff199e0fac1f4824707aa0f5c0b487791a3d517601b9392a8b717fc211545982d646ba3f9c77d07b11ebe02b823c8b7f1fcc3d787f5114a17b413086a50cc216fc315528f8a724a3aa2bc53928ab185c218545381aa03ea9c9c605272551461f583ed05d24f2c36a8ccf062e348268fcd1f04da328aa27c75502860f62a26c0370845512e3bc83d6a88f1b4c94b544599e2511468a83ed07d20bcca2354498dea0f62a23c36d1a2d51161f583ed05d24f2c36a8ccf1a420c5c6785443876222daa20c3e30e76225aa1fc7ab03660b4497b543d8ba210bc260543b839a072c15144c18982153aa1cc6370d794dbe36e936ea86f1cec3b254359f2244ac18b9022a74b008c95c93a4a86706ac0a946f18de21be493d5431a3d60a9c11881e50bc550be34484a9057a1ad2a16c1bd0b754dce04b9372a85704fc3a88576a8531bd439654278132026c011542582561cec1bd54238b421a041e48784a8431c441a6541f837216daa0ec3cd0805506e37f810b066d50660dd941786d648eaa0ad1cd269d4d861df822326c1504e1df83ab17b54ca61d59328a45f38fc73d82071c0543c645a87de9e33015c0e6922e9de33bc4136826720153bc678c82611de13cde82c90f104be3cdaa08c65d0ed1503e08a854e81bb04140838bd081b3037406c81a4a81b1ce42bf9272a81706c41d887a928130d7c1fb540787d604d40d254058b2616e2a01c74b0e9e474c2f1539784821a549cb5401810203029ffc69d0152127a9fec25319e94fee8008f0d04a641ca9dec10b27794fe61cd932184464c829fbc16123dd4fd69e589c8a7e70df41fc93f1905620e29f7c05727db192412053eb8482016c02b80c2a7d3088c1cd827310062024405883d05261e341fc53e787a61a040458286a7cb06cc92f87ab101620dc1fd53e3825a160493353ab8e7e4eaa91cc1ab0f921f8491c53e1814a07a415347eb8fd602da9e9c1ab01d24d3409247e5896e152a057c12b07c606ac9f0814d015e4f4c3f253e18fba4f4e3e8811a82774f4c09d82e6a7831a749e053df8542067c1a653d3a44a4f4c17453dd8ca2090a9edc0e9035205429ecc7390ec94f5e9d68150a7ab0c0472953d38dba15da941c4a91c8d05d604583c7250504c62d4813101e24f4c0ba808b07ad4f4e09880f102e54f4616b922ca79f0b5c1bd53c782164f1a9e6c31b10361f3a9e5c0d305cd4f2608a854ca78f16bc1f186ff05ae0cd441388c08d63216c43986b1091d4f1695c82a6a787105c20a8574a78302a415353ab8446497c9d5837ca77f04d40ba53bd8dfe0cd2232d1ed25024b4a09ec465027a15e29ddc01301e94ee637480ef1fb14b9e973814ca4b7) (ReplayFast.packedGroup 6 0xba26d6c16d01f1368e0e385e728d9367e17583949b370d7c6c4c11f0faa0fda6c3c3d301f1361600c80fc9b0720744164d7d8cee0f7a6bdc0d301e935e62f681d29acb19241214d638c06108a6adc6490d0535662b284b29aaf1b546aac0d305d91ec63d8885506f1354e31e88690f662154423845b0002224a6a2c6050a265132695c5d105d5070e12d81c29a53017c3298466915b1b5417646eb915a1baa693d3530ec13496340877e992700c464947ed812e1fb268dd2ef107934469a987628997105c26545a58b4a507a682c751027e0e4a681c7a90e724d52679c63d194b17c46524cef8396085a673c0d909fe4a3205fc191017d336e66d83010606376266dcde1062e3802661c5d103e532f6027806a86f3013c31e8378995b18fc12d822a99470ce41754c418e26503a2e1c5f900621e740ce8cab05f20bcc6578cad193a1c946618cc109c6328c65e850b288e15e42288d0319b231042fc80310b86074c12a8cc899b30fb41f481f706d9328e27185f90062328c66c84b3256a107266cc2f9195e0bcc65685c3199217e401880250aca340c12a81d303fa1c8c66345c38bf200c401285c3048e32a466bc1f903a5328e2718c40993b0fac1f4816d19b1305601885f90839170e1f583e92895076e2e1884303b6355c17f8cda83b7328c2e18843182a32ac17f8c9c83b307140ec81db24d933569b487b5106d305660a8cd719aa13c427a8d5f19e6359266bcc1505fe335c673830119e633ba66bc4ef09c633bc672872505e6335a67fc1ad2715305667e8c1519a233f417f8d2499fb09dc3d74c1599fa305466a83171ac933f660a830105fe33ba60ac5f900620fac1f48c1519aa107442587f919fe091c12a83d70ef233b260accfd05fe0fac1f48c151ac512ce06684b299ff17e4018802503a60bcc0fe8cd70e4633a267ec25505fe17e40188025083a212c3fc81d3061607f46a987231ac133ce1f583e902de33663bd83d889671b342594ca38b86210c6518d5505fe336244cd46b113133363bb8cb58c021bea651c5c310860be41888cd497df18fc33245c3908633f45f785c319f233dc67d82fd1a221c946838cfd0e4611146854c35876e2f722e1c84319ee33f45f78cf9196a341406686cd1942328c1f583e90b861ebc1eb83d519e605a40b78ccd19fe30d46874cff805e328c3ce86570be21dfc20e88491a51170e67b8bef19f232d46508ca307d60fa42e18ccd19fe022c1ec4cff805e32846958d27109233fa2e1c27d19460fac1f4803302d20f6468d87551a1e17c467b8d050d9a1e743d086e10efe4a1c688840903420fb43d083e90a960db407a8021003e004c39486eb0c6218d445685c30bc532d6650879d07d60fa465a8ccd006605a406a83d507b203f413e850b0a0a1dfa65acca1194632d46948d2b86063442694c8a907d60fa469387af07ae33cc3aa87791a1e17c431f8665049e33d2693c8a907d60fa4123827d04ee343c67985f10c7e022c1ec87550cc932d60178ca107d60fa442483031a2233fc1eb827d196933fe3bc8cb59126343a651ccb51946341265bcccd09ea3442651c4cd07d60fa46518d0902de0f643bd8d1109ea333406a91ae996b134426e8d070e4a34425f7cca107d60fa45f78cb5196e33fc68284df199a05a41ec4cff996e32d41f583e919460f640b78d08996f32dc67b4cb599ee32d465bc2f119f532d667b8cb51a0a328c684877b05ee3442651c4f109c633346838033194532d626e84d71a221dec6844ca382d2477263fc565096530563bc827d07ad2fbe67b8ca117de3334012832107d60fb41f783e905e20bdc67d8d1102d20f641ea827719e633d414586f517f92fbe17a8cf69087210c60a8bef1941170e01281c50c76173c2e184310c2233fa61ac47b08e6342468080510c82159425991e308b52fbea228cfd07d60fb41f783e905ce4f2c1748019199a175c36a82451a2233cc63f8bef07b20f5c0b7827d194634243ac8d0e97df34446828cfd199a137c3ce83eb07de0fa43aa8ca307aa05bc8eb8d090a521dfc2398d010aca30d460c822317dd328e123827d1a1e18fc64ccc991152199263fcd11199a0c5467d4c15908630542fa8cfc982b210c1f583ed1a2e3442421c2d5108617e42fb8d829087210c6418c1518fe328c60a8c83108631fc18b8c9c98ff31fc65a8317191a36f265ac317006251140128cb5083a212c42387f9111a323465b81f91aa132ee31f8660996f0fac1f481d30622091c6bc83d507ae050c0b787550b1636ea65ac4eb09be369c3908dac994b1074904866098ff0fac1f682e9288a33846468cef09ba334c2eb8c7f19a200c401281f90492324a651cc8d199532664249204992731040e94c8d87d60fb468b4c8780320b9a641c3eb07da4f2a63fc3eb07de51da637c1d50429210e1f583ed27963054421844319bd210e60a8031288a0fac1f683ef062e0b9c17480190bae1b541228d371b5a137c62088431aa13106a2887f6982b0b541f583ed2796360c18b8cda91b709b40e941c38c7e236a012c025194651940e1947d1ab12ae690f86608387324c21e8ca3004a51f46ad40259906324c2f681c3004a31bc64c8ab9006a11b423b8c150816182462081d30fe21fd44528c7f087a36246cf863d23e222543ac86cd1b4a366c3028507084531fe6498c1518de))) (q (q (ReplayFast.packedGroup 6 0x546a7edcfdb29b153ee3cd94faaa331a74a8c534f8d3a1e8c2a094a3002202949a74fdb8d561aa47ed54d99f861a947e05181aa224604a6c952d8c6a087aa6cd4d9244e2f92a6ccb8515ea0d8c7015181aa221be48c094d90bfe17f41fe87271c2a381c70684e925262fc2a6cc36b170a17141b38bd329b22f2c0f781d71bf5536634e8b851c2208046fd91d12a594606a6c86350df25444a6c8be506d208640ea8397069e171c2e286852a5e1a7c5e581f5230200fc0238a872a62181439294e8aa63181c060846d093554be10c869d03c6528ca96cbeb2a5a3842a6cd51117ca1be45c282cb05662a1c5e5869d2a5e17fc39394e929b24a2c0f491d0aa5f54445f28b8506da0acc5e5869d17d638441008dfb03d2528ca96ce09084e10fc5fa855f1c1954ae1af8b7aaa53539ca7f81e106aa0d7c5e7552786fe51a2a92cb7f059e2a02a91c15d01195456a8a82b7059e29daa79c03329e55486393924caa3f2b9c15b8ad6aa3b4824449551b808a4d3e9a7920d05415466a51842b00220294a50934f070a0a82a8bc33d03e5545653182bd16e9544ea2883deaa23384c3548e0aa9d3383470384371c115366a6f809d0d3a1e7c9458011008a4d3c1bf834d06d94166a6c94e920b1536635294d8889b113442f550f95da0aec573484d884e4b8c29a88731099541ea838b7caa1b0d641ad8b7aa9eb06f42e385c524a653d2a85c38500ba4d3aa84c3850485541e2138b80aa0b28ec1678ad6aa0706540b291f505412f4608381050abe2f42a80c4270a6953fe57682d1147553f6a7e82bb059a2dd2a7ecb7b056e2f0aa7dc5a10efd53e654082d117c153de0cf80bca9eb031404f869ea9a306ec91d4d9f8f36539c0f0829b29a21dfc0b7808d07aa006402a8d9ea9a30a6c3cd879f07ae0f7c09a816529a20a7aa79c16910d553c600c808ca9df169c3bf54d1a9a20e52a73d4e7057a0aec53e54e797860b4453b54dd97ce52361688a88a6cf1ba42b08b7e8df34d9c70994dd0bfa40cc13294e7291a2f949608b49077a2fe437c8bf101f203bc7a8548d8bfa523481954ed81da2d0aa73d4e729b953ae1678a52a9cf17f4a7454dd8f361e04702826529ba2fe43ad8e14a9bb49843cd87811c0a539c3ad826529b953a63549048a9cf1aa482654e5858a0b045d854e3a9c629f41668a62a9c70b3c1688b7aa9bb2f9c15d82d1075e537454494d5169553865c382cf1511537e04e82a0a9bb0ec45e6548d876252345fc54db85722f2aa6cc6ab2095535e14d869e97bb535c1d8839917b9535e5eb83a517cd535604e81b5018952de2e485c70b8a1e6ca5b833905d6004c09c81f505360e4aa69cb3905762cfaa68c0d705d5504e04f944aa6cf4d9c7098e0504ca1aaca469412a99f1a74a5154cda99a09941318ef2a99b3ba41339034a98f171c2e294c6a9972ecc1df8b2ca9930b2c5f25367a05e4d9c132904aa6cf1e6c9b3904b0d4a40bca09cbf928260ec41de8be5239a2d22a09cbf917b6504c1cf92c117c9531e14d81f1298b004412054b78f360e3c1c8829b00ba0902a46c79b26cd504e5a4941317f150c6254948ca4df103493753a5a8764e92a01d27b28614fa615693e8a7071e6ca0152f7839e4e0a05dc2cf017548560d992f6a30306cc8c045c39086170a79bc5f3242916fe10385be9de33bc479b54118f4e504299bc7ab266d4b861d492e0a67306cc99c53b98b0a4ee2a59d4b72965236e01488da98ff136c63f54c380561072a60c5f123e1484e2f39212a8d70f9ca3553e585a24f92976c4a325d94b7e2c092de91bb0ac446e48d987ce2362114c25b0451461e088918689831c2c260542587565092947c501251d508e3a39422a80b06e4a025369835a4da2a5fc1bf252549c62049270a97b06ec2dc4819838e20629f7c27b27dd511e28594468b3f15842cf54bba97652f44fc839d12ed52f61cf83b712c952ee4f38a0f0756259aa5cc25d04924222a5bc2b5055e25eaa5ad4b5055a0acc4bd54b593120aac4d254b391f20aac47e446387ae0f7c09a8394841748bc102820b1c2108a6026863f0451028e23180a309354f2638993c8a963184c30a87a4a83b06dca0e54af80ae014c8f554ad8d8652ae23c80c0a9530c2c1878e149d831e7c3cd86e125493a9e760843d1d4d529e022842c9d533aa421a8e9aa87b004c087943ca94b192c23354a38c3610baa50c7a30f3e044c2a69247808206928c3c1e70695124604b868b0921460615c83f3248e2322884c0fb02e532ce8848cb31d2e10f474f510999663a52883d107087210d48cc5107a30e110c8c04fb79f6e0bfc18b91089f6f3f141808f849f073e0c18082ff1f6d3e0e7c18317220d32ce6598eb908723a92659c443086a3ab22e1c5c31965527e01281f918ed52769b782eca937027c0d254998362047a4a6c1cb0826188c921494b929625342f15497835a06cc0d88a36a92b222c4345493a92603bc0748b0ea9272b440768b60a91f0b5c18d548d812620fc3e480b8a9173efc8238317232d51f61e79256a8ef1a542f154738b1e117c2dc8191032a15e43cd849ca8e3024c2538687091d51b60df85b6a8d3015c12154518f361dfaa25c1bd018531fe0658c7ea81f05a402b8277274d4e4e16780b8a7171b54651535581a603f2977c00708454b2e0b493a6a3c7015c12051d78672) (ReplayFast.packedGroup 6 0x4d9e40f8336a69f06b41db88b6a303220441c510faa2653f45c24f89805251d479cc7bb03a5399e6fb82ff1ccd3c8e09693af27b13bde074811a99b7336c778cdf905fe39a253dcef11be90b7698c83de82ff53d40bf415582aa05f40ab4237805a074a0bfc6f905ba08dc0fc817f04c2471412f94c71ded05fea64922702fe08dc0fc820514f62d24a648a8729c61a745f592610b622bd4074839703560d9c5e98105023602bc3e687cf17b6207c45e83c5066e506c1988bf90f161e445fa83010abe2ed43b14a7b840a532496091cd24ba2fe457a8bdb072e2a1c0d783670b3e2f4c5f8810505ae1ba407693cd023505fe11b94c902fe29ec9134bb58afa51b253dc2cf058607e4a7582052a0a498453d836714f129ee1cb81a901d2041408d87cd0f9e207c45e833128360cdc18082d715061e4453d83c529c249cc2be85830b0a2a1454084b7285505fe11b82c3059e081ca6485c9239a06dc91d817f0bfa0d9c5da4ef185fe39925daca7b14f20ba416b8e6482ff08dc16194c924ba538416781b7247647342e48bb4824b04940bf8120976b29ec1b3859f14f20ba454082d70dd239a211bd4e329923ce47c48ef1170a097413091c504be38a4a63950b046e48ec7918887230108de302829d0f460ff40d28101069e1a745da85b1166a29cc3cd8ae301d202bc7708ba701f2142c11b851d0aee52942424ef19e7217f4887826104be3bc43558f2ea21f3e2479c94e30d3a53245be922714c6024c2d894eb14c62b5c0748ad7069e06ac1b3872516ee51b41f2810502361f342c787b5025a2e0a84cc18502a13e2679c94c9036e48ec7b0c5a321313ce6a6492272a2a3ce47b08b849e7309848e2825f1f120dfc79c83011e393d867b0951529d62b5c07494e30d3a2df42d88a6329920ff41cb834f06ce2ddc08280af16f20f14a7093671bf24a4c07c4f61aa2a53241e18f89170a5324a8a83c31ec23e262e485c704c2471412f82431e72006418082ed1e393d86a8a94c907860f4434294e116f21e9c39d8f6102da507c1a783670abe2ddc9e38b809ec35324a8a83d129c22b5c1e185c916f20d9c2cf8b7705d22dfc16b86e901da3e2a714c25d04c2097c79342dda992489c37c94e329925454a7982dd040e07e471485fd1f1207447b08b49221e2bd27c4c5fd03f2081ca7982c31f1253aca82910f81d237d27c4c5fd1ec30ff42e2815d1c4e1e6c3cf91c1053d38a616e81f9040e538ca8a94c929e63d840e88e2916922a1c0d5834f06ce2f4c57a810501d2046c6fc87cd0602207c1984e29a9e617240ae83c307fa0d9c1748cdb1c513d8616e81f9040e5454a7194c90b920b0c1678f8929d60ff4a798f612a0a03a46fc8df51bb6336c1c0934e9f1353241e18f609c533b449a78e289ec329eca79836714f20ba416b8cdb1cd10b76a8a94c929e63e2416e8b8504c209247b08b3515c603a46fb4f618b8e0f0ca3493971ec10b767c485fd0dc65454a6494f30b8e443c130824905920b741648a392a4e53aa16ec39707a20f0c53a946914d21e9c7b0873b05fe1d848e582dca21f3e24a8a94f3221e5414a7585fd2a4d552e2ad946caa4f03a47ed510f82de4266392941e9f135454a7985c721323e245c25099aa2a53cca8a85c72a963e2613082491f120c5c17f90992a4e443a7c4cfdd1ec20c04a34837f1f11552eaa5951529c6532434e8b7d0b6253ac53183fd072e0d3c1b38b772a0a041407480af16f20f14a708df926cf4d9c2dd554baa2a05bc98394c8aa2b4984a6454ebaa2a0b0ca75551594a20b2459354e3a9b254545c28a87056a2f2aa64c8d529c62e14a648a86aa934a6492482a0aa8f10bc05282a0a99f544402394ceaa7f0b1c1648aaaaa73093c7f45017a0220c0c7a046f98df2489c80b5181973e0d5457150178df2460480b82152a7254fc6a1cd43058e0b241588a8eaa7b010c0f9504183fe37ea80bd18129ea2352779d53d1de53d1e8208f470606405aaa2c0552a455396a3483c323e95366a6c82c905620b0c53248d5a9ca235416382c914d5550e04e944aaa83412c1338eecaa7f171c06091e32a6d54ee2ca877eaa63383470584411c0d544ea8982c705620b0c5c65517827e0e5237cd4f50df1544ea988bb1055a2e52a88c04703e1540e6fd82011c21470602195168df3460437c91c12a254d3e3cd879f0cc60a7a8e0d511238254ec109924d0bfe17146a1869d29d24a2c9a780072a063752a9dc5ff2a2247042e294e529b20ff4a74836723a24d3aa89c6f92302544c1b586f92302544c10c95112a72350aa89d51123824934a7253978dee2b8c0768bb69de73fe41268ef2a3831c9ca8983fd0b8e17143d191c106ca0864a9d869f03ea001c0088043007e4e5c0d28e132a4654f6133824f1dc554d666d8e14a383544c1fe953529b21a7470593070e4a181c286953d157e11dc98991c10dd22b22a9ec2c1094a2ed2a89d5351a865394a9d85fd2a263b3498983deaa770864a9cc29b2a6f384c1278dfcaa6b1c9c82c55338f3653baa89c1b90b66544a8dbcec5236e3a6aa85c19b2a160a82a8cc13f026e0f72a6cd4d914e60aac54b54d9855e0b045ca4541808a15042184d439a862ac41568a96a69f54649a794d8aa630afc1558c0ea9cb539446a8a72aa5f1cec9e3551ba3321a948cd54d98d3a1e8c21992490022)) (q (ReplayFast.packedGroup 6 0x2fd41b48627020e2f4c37f84a50aae213225cc79f097116963498827150e2fc457a88270d2629b4a938be503663f4434e8beb01da0d7c85c8bf5020e155408f87cd0fa221cc41d944317f216945a48d890f16540285cc8270d2629b4a938be50f3e3f4406189b1136649ec1af80ed03661a745f580930d3656a45e981052172156408f50b987c21e7c5f585b10f9a1f443da883b28862fe42d28b49025a2fdc25e959ea07f2d241db8bf89fa31a74349882717d6024c342855115ea06bc2af8bf5094a109c083848f10be1f44076811c97a316843c1482797a256c45e8856114da549c34b869b0d3a030c3cf952d2b461bbc396834f06d212e4a7f90b901ba10acad286ff0aae109ca80903f230a21f4180882727792f465e88551285a3f42579caf10aa62bca7e8ca6d2a4e53fc536952717a21564a7c4bd1a4a62f427d0c35f1b112f46536952729fe3b347d085a10b6a3e84061869b0d2e29b4a9395a30dda16843cd87830d3a4f34a96879f0abe2f4439380f929da0f547c883552a5242e4170834697a31a143cf872b069e0da485c8bd126a229f452987ab1b113e86061869b0d2e29b4a9395a31fa2537439187210daa0f7c07c94ed1f0e3e541788fa0a9bb29b4a9394dd29f20f7c07c94ed0dd23ea41d895b3877a2cfa7e8c6930d2e030c34180f929da3f6a7e7cfd10d4a3f3aad8c59b25d156be2cd94bca6a30b44049935117c556b608595009b1306c46c455ab83c20da410a44b98aba12e2ad4c1e106d2554a6c4c0e9075e3622ad3c1e1043156965f182d11505568eac582d12b4326944d385e2897312e4acfc54b0a8e044c217559d882e104c2a3559b839e105c36f85e2a7630d949d881e1110d566649789310bc5565e2c785b894db1a4c536925329915496181901a94db490453655058da61ca2536c69301861a6c31c869d0d0a541491381bf069e4a4c1b395250ab229b4894855f2b2e2a1c5f58bf517a612940499350ab2f0b3c53f8a8310f229e2536d2932a4a15645c28a6d16ee21e45c095958abe16eaac9c5610dde1ca2ac8c1cd0396537aac7d4ed15e203bc566558da3b61532ac5c8ff11fa178aa82d50515e95496a928bf0ab130acc5e3558795020ad45bf55598a9a55642a3519380b609028bed17d23260ab41558bb2a327304415f8b96a2fb2f345c382b317cd45868c99161087245f2ac2c0ed1661560e04b935182164d42ac0c76311a323440a84fdd8dd23f72abfc10517314d4621386ff26a155f64108334a9b7536ca05515f8482016c05e51299c1a081c7625123840e07e47135119a252448c21c9118a20f441c8bb843d22bd471656b82b315cd3bce8e28ef2aaf703ac0aa530f826e165c2bc45998b324c3aabccbdf05722f12abbcbcd05722f9aabacae705722bb2ab9c37f047d521633a86c294ef5214ab98a77057e0aac5474a7794fa0acc53b5573a90a298c53282ad14d55216a4282c105960ad45e15485a90a0b141578b8caae304541a6556f8dd23f12061c0c30cea18cc361556d94760ad4573551faa3e0b0c1588ad8aad7042c29955658efa4c1aa82d50505860b2451c4fb79f6e2cd2a9ac0e901da2db2a76c0e929d9443e3cf8fe986ce1caa77acffb049a3bd27dbcb490582297a536ca6d05922df277dcfb7209a3d24773c3032031336e66d953482ff05fc77382491df505fe12f824d1fd1030e887817f0c0617ec2e295650186538c34e81bf0b76157cab4c42b1965559e1b39226aacb443c0bf85fb2a29399670883011cc9558e2c785b48aef06442bb5561aac22c429a8d351091d55861628a4caabf12b4299555da43a048aaadc59d0a5555362cd85b4a9cf350ca7340c382fe171c2e280c30d3e0274aa65559821e132243cc105084e1bfc29a887910fa21843eb92ed0302048aaa6d44b29eb11ec97440c3837a027c9c780c2a2cb441c8b2510fa21e53d4a64552f9d72081c70554fd83320d32a6dc7d52931531e082811e9f071e9ca974f479f063d1a973c1a925ce047a9b3d3670f994e5e2c88578a21f05fc2fd8603221e08640f1869d294632ca887d4f52107350ca738a8729b62f9278ed10f2a2653f45f282b3179538a65768ae705762bd26cfc0db03491be6145908282ff53d437c817f1b3e171ca63869d2a9a09848e2825f1a8638a411f8241239a0dfc00480191e3a03d49cb554daa9a2a1c34e955797960ae4aaad52717c9531e6cf8dd502fe18d4a635553822a0d2aaa8c55f0e5d531e0bf8d9f2aa255345438beb094a171c2e2869f051205fc0fb86f90bca087c10c829b298e236c3f88e3523ca08a2a63c36b298d5546aa68a8717d6129475d554d8c6a5532aa7c5111b595536a8a8dd50c6a539c34e93cd1d761a9475c552d97be0b4453f4d9f82fe367ca93c36b244d000e0018664aa2b0dac10f54e188ee4c1a330c63f0cc2000e45188ab23ca1fe400181d29b3f05fc37c8d9f049209846a194e10c6a0862a70c29b1c75367e0bf8d9f17ca2a1c15c8bcb2a5a2a1c03094c78d3a2fac5f28af5069e129404981b30d0a02d43e287c10fa2216c2478425084e2fd4a638eb5024a156c0768bf0a98f1e7c2a8854d296f064c2dd4d9f82fe54b46cf817ea79b12a42518a7ea1732f3c1688a789b3f539c34e85c90f3618d410c81e3294632cc30280351b3e1e04a5b8bdd21723a1a9cbc2ff1dc1) (q (ReplayFast.packedGroup 6 0x579e5558abf05762a42af2c3cf24c157367c690f505fe4082ae5d5cb15652fee5fd82d12b99578e3408784abc303b437484f6abbf034ca9455dd85762952aedc0df09915766705830d1d792fee5fd8c24abaf2d8c608c2bd169d2a7e62782bd18212a2e54d8a8b153d2fee15e8bfaabab03a46f655d387620ebc53045298b3614a2ae8c1910b71573e48f82bb1215573615c8bfe95170aec54555cb95320aec56455c9837216ea626c4111d512b166268ac515253136ae482bd05723132ae4cc0d05a2307a562caad05762b1269ad5c91a6a290c15d8a3cab932c4452682b915fd571e06a8520ab8b0b5c85c55c38f46367e06b8d9eab831eac1fb55bf80ba568aadec5d50bb61a7aaddc61b086556e6adc86ab0d4a3aeaadcceb90d523b3aadac6d505d556b604f849aaa6f54dc61783a316c512ee25d854aab533a3c2228e80ab4719341224ea99d523ad2ad0c61b0855564e0de85b6a1fb0bec87e558d989e2d8c1d58c2eab1344547c6830321e9560eace958caaf30e641d783b116bd539e0c994e6aaef0a0c14383c7048955b60e6828282af0ebcac1938702ad555e833828b20fd4e260d683af2712560aa9bc3af07322d72a87d505057654361d783b116a954161d783b116e553de3d1879b27bd01561ca83d880a7015402981a48703036c1c082e6a9d7010421754db80160b9aa5cc64d048138eea9b824904c238ea9f5c05d03494f7e94a81f4a733098484751cb83224e628e2c0d501e94596010801f05ca4a92894c1152b360d32840d4b9205e092c7f85069839a073c503951713cd3ede0c994f69f67472ca1b4bdf8cee53ea5e5c10106992f260c89312978b1684a364bbf849e3faa53fc29b110d26ce3cd878108f61e0a3ebc8fb05922652090c1cd0396073c9ef40dda9d63eda025c0dd2b62037402581212a4e18dc3cf95930fad037602581210c6e037497486c3133b11ec060485f895a3eca25cc3af27c5037625c804b0242549c31b868f0d221a143cf94d32b021f5c076855910be2f2406e81070e561bb4abb899d06be536a4cecbc317be29f443ec4a5035e112206ecbc9069e0da48b280dd0362562408f86ff0f9a21cca80957914fd217e3cf855f2a0a567a3ebc04b0d1e1a34061899d2b41048609095b10242012c34786910972217c8e28aed285a1f5ca68485f8242012c34786910d1a12e43cf885f29a2543c2ac942d037a157c96393eb2b5210ac4d98bbf10fa54341b18bce90fb21f41598bdf179e109c0eb9068977f2dec5ba8b772a0e0d64834828b210126ce0de94e7069521f60838bc3178a2efc0d886ff02464874ad6485f8242012c3478691285a1f5e2af8727085656d239ac7790df504860258691097229dc0df92930e6a29dc91383672b460d3c0df9261136603b42ac81250f9a21cc090855f1be236b42db4121aada1bfcad68a7f16fa0ad45e2404baaae56c40258af517e2555c0908be510be4c9c5e98359020a2fc42ac8beb285a157c5fa86ff2b5a21f43eb9401293203ac5a4485f80962bd4aab81bd264a2f2a224c427020e15649a2885f0fa2213c43b811d0892137c2984bcb80962fc425c81211e3a0da40de959517ea2fac213879f230e528c5f2835f1cdd048625c804b1796030ca689419069e0d9c5c28bd303ae03b4082855902421f3440f941b17ea157c89495b78c2618e2aabc04b0972538caab8a8697c700542174bc997c62a0c15c8bc8ab6b52b465955a997c62e041598bc8a2cb2f7c53e84a522c929fe53f95ad1505560e0d683af07ed45965e18bdf17c6560c5e75107a20e4592ad2c4791965568e5df8b77056a29e2ac5c1cb042956265df82b914f1561e2e885d70d3d426607483af035242641fb499d8d1e1a3425c80c32b16267415c899a933b1a3c34684b90186562c95282b91339543ea878b7eab032f845e382b9150155deabb8a88aaeb03ac0d883b70b0a22dc84cc83b107e1f443f09098aadb2a0c5c082b51791153ea51854eaa5b064c2a5551f875e0e6459e411186920d1c08881f0aa1f56245f054e7833e0312a69d57514754f5e418837aa6a30e8c05752678322100a8c2c5852b0126ceac38bc68e6b55b456b404b8972012ca8784b91366012ca0c951e809726ccad889b3263226cca0084b9009626cc9938a6d094612e40258d89230a534c075873494db539c5ef481b8abe4f2239ac3bd01f20f7c7cf44f982560e8c933404b936612e4a0c804b28024f5a025d4d128320d9ca968a6d01d206a408281bb080653441a78559023e012c3e6878b0f4e207c19a935105ae0f1427c404b81d206a408281bb08060e5ca68834f023e1f343e7881f0fb6206c43788bd00964c649a844f9ab462de2025d3e30dd216149398769063a13e40aa80e702a21e4439a87370cb600a4204804b066e0764974858f1705568e15b8bc094db56c4536552d977e0adc5bb5529806603d2a7cc6430d05539e15d8bc4a9bb16a40bc54778396073c1a354438c9a478a84cd099023d4f5e59382b716714d465c382b71799226e2d792df0e72220444d518597ce0aec5e650b9a84a0eac09593d69fa30aec59c4d89978e0aec5f04a6d978e0adc5bf49b38d4212e4a73952729c5209e04b92ec8b4b1a64a3b44b9a4a61a4c41380c314da169457a8693150e26c44d9927b0d3a2fac34d879f0ac21bbc25c872d0e52) (ReplayFast.packedGroup 6 0x381c21c8e088e1f1c3c2a6569f870e4f7280acf4506064052b48c69323ee5a441515699ad324932b4ed36f05d15a6e79e83031ff95a663939226ad2f0a8c8f580a503e55a5600880a103e647dab49c6db0dae1e92b48c0a104855a3e945861729d6011c8fb568d8c3207ca9d6c2d727595a2e36886cf0f495a260d583bf00ce054ab43c74707295a161da83f8ad070b2c0d984a501714b4604b92d09ad335a40d2521d8d16075c464453381d6155408f921d0a650cde3c58336ad0319e4361567f8e0a1c0c2f147cb89521eac22c87cb285d59f62128534acf71a1c25386b2a59b06cc04987ab0d0e129c96656798b3a16d2b3bc2d12c1d59d634886c0ace706bc09156718faa583ab37c6ed0e51150e2a18045086159b6383854cacd700d4a2d55e78b9e175c2648013085d2e56b358e4a94cb29945ca8a7305722ec2a40d4812bcd59ae72784451c85191e3238466acd310acad096678c3e1e92af1d5e309092e362418d6308fd29965c682d1057629925c6cb8d057a29aab32d39d054e1a74ad056638366540ab30c41508221212b2fc1b307f11eee3dd8d12aa7f06cc3d5943107f146fe36984c295032a04a9f82d1058a2fc2540ca8115552f668df83ad07322f628dfd1bf17c12a0655f82c7150154fe5f0953f188d2f8e2ea8be2ac6b1744a7550efac6a431c87784f51ee959762e285cf0d05596e253943eacb310c4020849cacaf0f4c3408786acab0f3492b56538c8a1a0ab28c79b0d79593e2d38786aa971674aa5564d80c20a12b25d3f30d7959263cd86bea7e718cc316924282fb0ab41cd82230f561a240be82930302061c9f9417d901a202c415883706fa05f497d56478fda4dcc4318812ac7718dc360562d8c2e18e28e3c64524a144960a3814b1ed1447e20991c6a017402c804843d200944665968bb307562e8a5b9c39f16e5445e88c9117223e10d489252e185624b828d4cef323512fb63268becac2b05acb1d560d8cae5832af8c1af2be14e5e3a29396a68b1a2c9a2543d8e1650f246dc5f311b516663a28598aaa71c4caa955118c465442260c10f0981533e30e94cea6471ae4b1651c78c36178a8e1d1632c2946a68e1931f238e094c78d517f8c2642562ff86389e5f4c8c84a8f2f04a6412a2b7c56f0281458e8d490971dd2095477e509784da425a894d129240145668bf9159087e458a8bfc445086e45fab22c437088a11048bf56438c261a7ab20d1c922ce13ac2688fcaac7f4a0423f56378faa0fca844c2532111354eb1b8d531ea958de26e84f51e9543a601780311e913dc6b1b8f7121d158d6b1a8f7b09de3daab1ac4f309e2432a829c2b3059a306a799d0531e6542569919094a9af18740f746af8d5e583a3f7c6410fde2062891d1232c6946868d0960e97db1874a6b4af395e6155c2ac8beca64758fc12a9322ac7f3bb412d8ff0a63f470c12a91c6a12f096c1378feaa0a74c7c7fa825b1ddd3cce84b8f3304a6414a45dd5a91d151abe45d86aeaa07468497d526d89de10728d0c8bb249d3f2626a84e72341134e27684e509a63f22898cbdb17c93fee1288dc49fe73fec7f684dd1fe500f601e926ca247448ca81512197222eb415d8bb69c4f3e3c7cc84dd1f2537ee23b877e841317b48d2420383fa38446fd82031c0507f60fe820903f6389a0fec1fd1cf5413e30e81f083fb07f470d4ec39d8613d426f91309d874484270911a9d333a646f38def09ba37e274cce9909ea137c7614e999d46138474c4d5389be413a259cd53096558f63518e50ac7700cc28292c4ac6b393cb1a8dfeac73393c1048dfeac6f43a427084f5218558d60fe8e16a07340e47a284e1207958ce7288dff04aa38aab18ce431c8e10d4722562f9c8e1104721562d8c2658ae2fd8638ac53391c72784431c85589ea7391cb018a526ca755617873a585aa50c42b2946584cb0f856f294158967188e39088638d2b11ce8f1d02110c743531f84aa4c7ab10c29b297148f6249923cac3f528cb098013099158761369308abb71b7caed5619805a379a9bec63f04b601349be806aac1b17c481d55419c5a095470151a7aa820984797825f2a814376804826d1e2141e683c9618a1a33bcc02550c9a1ba5834864843521a1437686090cd0872437283cd1a720f20944806561b84ae46a483c5619a0e642ec12a90009a371eac68d92fcac2f04ac67f5117a232110c21e9116ac2b3c9c847825320692f6e5ed8b4907362d72b09c79f0c36567cad056119f9213747d7560f8f560fea927c7ab0d653dc69278f70ac1b10f422190be8d5f1eac357560b91764bea5edc3b3073a2f6a7c4c2531f1158261168135078e0e4ab03c739025a160c2b448d191a21d92b02c08328954eb61d1922d275a4f8aaf6c81d291d575e52b8ab2a04b409417f90faaa1f2a7ca8783bd2bad56fe3d1864d048a56fc02d81a4953f57b41688a9eac07168424356018a7a045aaffc10526a157f616b818f10625092afdc67b2ad957e60e6827eabef0ef455955e3a8de0a0a9c2c3d30f3616acaf152ff83724e127d9c58525fd295e52b8a5907562a825fdcfb326bd2a2e5fd8a8aabeb0e8c1d28b6482af03a40ab4a57873e0edc52b55f38d561aa48d255eb86223f12a40d4812bd6311aaf8c1b103522962af7c34f244d57b654f82b9184157ae15c8c1aabd306a4ae2c0e92b89))))) (q (q (q (ReplayFast.packedGroup 6 0x2c969bd8d1296470d54545403d838a00f258cc6f50e512c5e57180e916692b1eaf6882c958715fc4694ab78b024f8c99888d2913b064c91d47938e0e151a3c7c88110e912be37b86ef0bc506361f7869b0f4906266e48dd70602370a064d2a50d8101262d785ad0b62032402481890abe31620c4c0490abe163c98380490aa203242d8818d0f1e16bc61e8ecd162e3e845b441838c2e10aa024d5630092227406487930b6216b40c481830f1e16d428c8c53249a30fc37185a10b46317c5b584af1631229e2c885b490a34ebc3b145b38b36564a214c3671e0903262d9859b019210a42d685af28e6318a064c55f28e616cc55b85bb0b36064c0568429009216b442886910192229a55bc5b300922adc28c850f11392ade21485ad0abe50b4a398abc8b6716cc557c55f0b6916ce2da84290b5a16bca39856118c5055e1af8156885351cc21444af876e16ca214c4290b5a16bc5918559191e16b421485af1646012437187930312060c3c787250e422abc5618ecd26322dc463585b3072e0edc2574aaf8852012437187930b5a06240c1878f0b5e12a46348ecd0d221aec5b8867718d619ec2d983bf17e510a621481952b29229e38380490a961324005935b11391b3e91d83d88b6716149d48fb28853157c024947308521e7c2d986d3114d16ce3cf8695099a0124aac889d0c0a108c006911e88531334024849d093e0324214889d082a1814211800d0b650326b4586d30d9e06842a540498092558c06444bd897a1c2cacf489d991e110463e40c9809216b40c48183031a16bc926889d0192312c63585bb037255345918b7118c6156407583b726223eca52ec5bb0e0e54b2064c70700920324453d4b70a952276024888b8b4216d2434c5bb10af064cb3640c980925534024942d009216d442b8049019216c42d685bb032e222c4348b19113a314a434c69110d1222e02485a10b4616b4428888b164a22762ac8c8e9117012492685ad0b5e12a45638ac3155e297452587070ab21cb41a7957490d3105cb49849f093a130c264842908c2007c2f14857809217960ca85ba8b6711842f144b5827e4d0a225c5950ae5012625a85b10b5e157c2b0844b0b660124a398c508b6721542d885af28e63172024c44b280a15842af84b50aa201240648c9b0b6216bc42b8191032606542d981bf0af215d42f287990f36131c393849d06922c5c5b48c3d18520d64aba4857ab2e112e2b0855f193616b42d78c63089616843748c6a90ab1644ae8939690a32af42548c648c2b1d243a685e28b0f1a4424e44b5896a32442d785b10c2a117c2af8a15096a10542b092e918a2501455b8b690952161462d8c5d17be161a3d9c09f093d185625a855f089517966db84ef09e63604a268cea8b0f19dcb25877e889715440248c9b0b6216b40c1818d0b5e31642c38c6925ca5aac3488b71084a16e40cb8b230ac2318c075811d0fa6214422584dd09de36a42c4d6930985161e2d685af25d212a456144b58b6216b42d7855f08e211bc2c78c59096a31a42549413158512d62d685af0b6247ec62c44af8802312a22bc0091b09115630a870b0bc5012622b8049095e326c064850d084600dc638831718e9012622b8c910192326c02484cd08a9012664d85e900921a8c3ac8c8b256a223445385bd190a31d4236826d18d912be2238c8e8093110c0248c7c88af110c63e4049888e325c23c847508d6323c0648049099a326c648845589e61152024c0c9193601246368457292a321222bc857111a32442d68589028e1156a268c70809316b428a84fd009221a42578cbf1b52362c6719495028e215c4468588809316c42d685af10aa222c25a8cc51972327c2c4845708aa05240248ca7196209e49f68d6523da4c042ad8c58896b222c42a85ad292a3644b5a8cdc88bb00d421144558b6216b4028864108b9108614494628193326c64a8603192e17fc6408d0d0c0617242e385e5083e108406484691b6e161c6d5831728a633aa064cd950c7a115442b88530f662234451889d1aea03246d584b51b6e120c3ac92b523e213cc123825519d634cc94b930128d112d6b5b92c4819316b42d786c90b0e12bc25a8db709c20324a418cea9903320435185e518ea321422a8c8b10a61d644518c911e6e11dc6364c8b8c7a11548f0865e9903111c21e96bd0b8a172420f8c811916117cb5f4c8b8856323c29c8c8aad7f323c645853909855af62c3846919215ae63838728a58b0c5c96256b7862e0c4c675816d1ae94b169628cea913b09ac44e53098c7e4c22aefc1692bbd325664a8c9aa92b16c42d696b6a56b16b4b5d44af8b5a16bc36484ae992b4ad463e84431929161e2d685af0d9213642c39495095d161e2d6875909b2161a95acc7d088210d4b5c8c8f0b9217142d68c75190200c495a8c8b251e14e4638843109ea48140098847251a223427d96bb19214ad62d685af09ba1b2495a8892ad771d642c356b98bf6325a95ad2b5095d11562d885ad0c7a1152b5bc04f08ad5ad60a38588acaf16acb2b445b8c7a116a66bc5f919ad1fbe0e387eead671bb437985a4ad630fb438487a4ad5f1a4cb1d56a3808e5a8ab56c6330c5a178ab55c6910b725aa60ca849e9deb3bd412f82491e0d40568d881f49f03405418b83011f015a9e34996990d815a969b791d6ad47188c21756a19c22) (ReplayFast.packedGroup 6 0x19861ce92fc896704ac1d5815285b3160c79141df8b8e175c37d406d80da29d41688bb280db0b341678ab28007077c6d88d0705b235c40018cc119fa34b40128d9d1a9609542f981f905161aa433040039a96077c6d88d0704da00a4001802507d60fbc0fc88db0fe21fdc8f287bd0fe634b4a37806d1b19077e0cb81df0b6d000e16c8d7107d60fa40a183d907aa000c3408db080070fa416c8d7107d6050c1ea824707b21d5401284b31a0e17cc3328cc119fa34b46a5828b03f2000a332cd070be61ee41f483eb05b235c40a183d9096636bc1ea82470eaa06840d18197033a0fb40a3866519ca22ac9e587f91aba236c1798cd91ad1200e28f80f88f730fa416c8d7107d6050c1ec877b0f711fce145822889670fac1f7863f0c7a34b4a378d8c85b312cc16c8ce505f632346ae47bbaaf257d45ac44b385b2339418a8db283bf077c23a8c7a85b3341c1f583ed27960be46ae41df83be36c420c82d90f76330425981da8f77077c6d882d916d634b43dc87791a0e00c401283eb07d2094c1ec81431a961eec66b42d99a0e0b646ae82f91ae11ee64018db28af313bca6144b387d60fa413e8d18881305b43f942d987d60fb46468db3062e4f2c67241df87d60fb44018db303be345c6ae41df9a0e077c030841903b612cc6968255006217c40d083eb0346065c0ce83e905f20bcc6b88d6902d20f6466c87552612074a0efc4b31a5a18fc2f88409004a3304015825b009a0b640a18d1303be1ee216cc4b31a5a330468382f91ae2013412d802b0c7e17c420480250af2077e8f28cad0452071416d82d9112a077c3d6457987d60fa44518bef0eaa0f62259c4b31ae20be468344b387de0faca3788031b66195c20c8cfd096615e43bd848489670fbc1f5946f19fa12cc0cb819d0b4605ca2bcc3eb07d20f62259cd8d100636cc3ce819d193a15e46d794471b4e159426b84b29007341c1f583ed062e0c0467293cb1ab90dde9f883768ff74dbc1774701813a512c373d2e908f61afa25ac4cd01f243ba002c0050e010cce16884a72a050aae04e9604852f47bc07d42758f5204b42c18cfe841f024cb2d41d983660b4404993b528e104e60e88dfe817706fc05d941715c102ee09c8a4701762c7c7668ad32d4e2bf415a809103b22bc414b88d683b304e405d8b1f037e07dc52396a715fa0ad41f48403244e10141e08b051616075c16b8e171c7a535cb5240bb9d9a2b4c09c8a470356251c05d8af1037e09d41558b0b0256505c57082cf24c2489c2028397079e0d3c5828b2105ae1e9c39d9425105a20c441487fb10421f8446393bd16361c1c2af85b70afa48e40a880e7286e486c3b1806300ca196437183170dce1ca40ec8627041d0cc63c8837a855702ec1988af0817704e45238ecd15a6019c0d5934b1642197413a81bf282e02ec57042978f861f6c09c8a471d9a2b4c0df9307262615f42c7829716410a961578091016d0a5e58e812d2d1109d609c84a9148d09c61e78400841b0c0c8074139a8322b84138822103760fa41068b2128fa2bc40e88275163e0b0c09c809d29be101492b82a5160a0f14009829705ce3ff209cd41915c20834590947d15e207447668ad3077209c411081bb15fa088c58583c5250a4a9c1ff813906ce0bac58285d103ae07bc7f14275a8fa2bc4138822124ae4bcc1e28afd04462c2a106c1bb041a2bc492b83c1080a2c2c58282d71d9a2b4c1de812b0e760dec41488c715e24bac1388221010609d458f87a7259e50da13ac0830cf60a0a106d41915c209c411081bb03a209d458f94d125e60aac202834f15fa2c140eb8333162a4b4440787fb04190cce0dd931a84eb506457081d11d9a2b4c1de81bb0cba0b0ca688367160a0ccc466880904ea018440181d7100d0cce582834f15c20b0c32e87a71d9a2b4c1de92eb04e208840dd83e9286e1d949ec8b0b0f221ccc58e813f072a0b549128c85096a2bf40eb833310462044968845f1629201e161865d118e2334405880925a209d458a8061249509c60dd840504e10a5e0dd82d7052e2c2a138c27126322c8214bc3c5080509c61388af1160a06ec7668ad32832495c91d8ae107820d3c585935f05ae20b4417882110220a5c041880382f62bf2198c3c124c109c61988b1f04e20b0c6454271960a0cc458f941915c219747668ad3077e1e9c0dd835303a209c44038803101220844058829119a4d7c58592eb0eca1e448fc8afd08063b3456983bf0f4e197497593d9163a06ec91d80f915c20744123875507d231d4a8c8c8506fe5a6a63acae11d9a2b4c1df8c7528221c945da4331a8320cc45788ae103a22b841988af1191e2c149208afd03ae3f7c3cad4d725121b02198d4d1069e495c5828ecd15a60f04585935f05ae20b44178821102250645708c81052f075c198833303161e5414b4c8fa4820aae57e82ab191750645704c85813a537c8f581a50d3654f2640d6a715f931f62e285d10df531d6161900e98db08f402d93ea98d707ec71f4c6986ce318e384872e98bf06ac9a44c5d9d86389a62dc6370d85316631886350bc5170e2e18ca08c8f11fc323848698a33e0488282ff1f61312e2f885eb0bea469261fd11d225a137c7ca4c3da7925444aa94c298e120d225f9d2a50d792ae62f98ab911b52dc600c800901e92dae13c8cf096d3449476a81491e19)) (q (ReplayFast.packedGroup 6 0x44ec0d488f28af71974a1b4407882a105c399873b0e7e249448e83cf24ce15ea14fc521053e5a9c490900d1222172c2e98413037e51b42af9417123223ec31c84270c523ab214fc521080e49740db941724fa3e541f785dd002e17642e9829f0d2650748e687532d2207cc19fc33f0f490a7ea0e8f950b96176420884150d061f5c24285dd003a176400792610786548c3a9829e8faf172c2ec8683082a105c4ca8999132225f43eb865d21aa439c2b290ec8ebf06dca0b4407880e14822f0c0210822003c20b86e4880f25e400e800f011a1784a9381ab26c6091c030900d0512177401085d9080e4984b53946d04ee0f3c3af81410ea60a7c4c58987132a266425988d08bc3549cb5385e092f3104420a847e8bc325642e585d3244e0d9c31c85e1224523462b0898c853f005c2e585d3244e06fc31c912303e6470414f475f882a105c9e1857303361e6c8f546ad9ff6370a2bfd057203a0bdc813429f867e0a7a291c5b105ae25e4010800f12aa03d408280e906aa4d447b24521a01a104420a8417121a27fc3af879b0d26283488282c9134e23442b98a090afe25a429084850cae1a0450887a70e72160c1de86ad0ec9148620b84150ebe1e6c4688573141215fc4b4890d0d26441450682c9134e148c50885830e721e9c030812d035610441de913b10a2280437185610a41148e030896903561a4c80689ff012600842088417284627a489685612a52148a2bfc41111a21d7c3498415141a243488282c9134e022c2428657270a2844a0f857f0ac22802468c75f0d2624348828a0d201a27fc25385a30b42166c4b491250822105446884809d3b22243f1911c91234c349c0889098831c1cace49d393a63104502475f8ebe243446692230ad31684508858f14121ce47668969025a166c500857d0042104400786570cf611ec4d383bf00ce5a243ec87e110fe233c2b4876701ee138426e8eda919b3b3400e8411001e105423e847f0cf602323afc90d223e44122bfca0d0f4e40344ff8411082e23344b4903d14121ce42bf8ebf0d5a1b8c3af48cd941a1e9c80689ff082a105c1de85850d5a1d949ec901e8d5b1a1c48684a70822233c4668863116a51c435684391d3944ee07786e9230944b64b4900d13fe2834500812b07c616c42098417074603bc0a687d910b61ed49768101140a44a62af85488dcb03d429144b3875604ac39d83e30f4e1a1c25380930b621614259932910a21f6432d86e4a23f283480689ff094e104420a911f08fa12042d185a10b3644944b446e59052216c44b86e526be4c34a38860d0fdd44965008a110bba00842e594590df64eca88fca0d0592269c468847b04f647ac829c1950b71234650682c9134e1a0450887a70cae414c208841508fe15f42c785a30b3628244b48a01025a1ce41de88d101d6250288ecfb31281407e399901ea20b2434506900d13fe129c049905301721f0442d92ed140a43be383855f2b3942861d59436a0a706bc4a0444b882a105c3a2844aa07b165c7ca500d8d3a403280fc573141140362098415015212827cdc69109313e5609b93c290b302a442c4f8b915a48d406d80fe9f030d9c2004f4d86ce1c241a4819308093cde2e285d10c5a2fca791c709068e4af408844c38db6130a78dd1d127813be659f82cb14a5389e895904d060a45226ebcfa7206a0c5c8ab4dc99b920c4c3dc4dc99b923d5417e8f3e9b930bec18a901e9b6f1dc43d24db38c0235726d8c1bb080936beb4984c8871354641c492689b5751bc242444d889a4d126d4c651070e09126d3c56d0ea5251e7c089469b3b0d7c1aa8b989b2b190c32287a49b23262447c82b912fd363656c82bd1471325e64b84029b171c4c8944d85906a159a6a5cd4b059e0b345214d818da61bea6bacfd31e9a0c047c3467f8cfe19c42f14c4f95920b2c6274d71859a2aaa6aed27b0bc619248f54ad5aa6a03bc56a4c399aba2b8a5b9c6430c924bd25aed58d16e62d741db8c3896e70e745b94d69ad3e1e9252fca5f05722d4a67ec6ff020e557499f481981be48023feccbb0ffa2062583cb0706aa33f26aeca4d05962c426a5ca3915ba0b445714d33821e32e2696c6d3099112ee38384ba9a331e7c3974d0d8dda1bcc2f14d07879a3c1267ec35116211186230849c99d747441534ce3957e338c5db4ce5a29e33947cd84e91f51339627584ed2275338e1658c4699bb0b3c1688bac99b30ef46184c258f360a8a583cb0706be3092662cfb109ca3eba660c61f0e0e10ca591cb231a6932fe384834c99731c1c2a54cb1a0a6302c15b8c46994f329c15a82b31555329e60582cb1521327e15391f71937030ca7c4c8b8c92322a64ac0b128e92ac613c93ec9157175c45548c391862ac464a4c97832a0a9a558c2b505662ac264aca970596303a648c28700ae0a02587c0bb161d323e3cf86c09917359411f805b054d3216324827b0d05089e93c8226990348d49034c75813a0a9a2c3c09f0b0d314633b86be9643192413d9468963b157ca164b1b8cee4b0a12cc39704b23be4b0d48cb872e232c12e94cc9197232c80682691e352c2e389957095a7428417f8f7a928f314481e48ab84624862411c6332cfd203e0f99289007e47aa404c6050df5201e1808313062e3dfa3dcc7b905fe0c4488147b99f520be47c5466583c20a9a22dd1e108b5) (q (ReplayFast.packedGroup 6 0x266c2c18739126603d49ed80e90fc2233ca5f87669297166c2b085248ecf272c2ef81cf0b9a07344e186fb0dd2252c7aa82550ecd256609f89588ed31da43c487668d63109c358499587220e3432891e293231c5c3d246258f3e1ca220ac7050c490bbe8b391c905de10524c6c7a91a220fd24c5cea91307260c22084371d49261e007874b0e9e5ab24c1ce9508763a5a4becb69256d25e67929145028e3e7a4acc1cf039a1d441ca4951835a06ac485493991862992498cce319ba24c249ac4a705a20b3c5d549319ae229ba496d49707e524a66a58c3892133a0421c8e8e91ff003c37786f7280523cea1896768ebf06c4b3894988e030ef439c913a882710d47a3441186d618dc10b401783ae386a007c00f0e02005c208841319661c9c73685d38ba639ba2eec2772d3d176631b821e8ba710d473945cbaa8239f2010c67b0501007637f8958802f005c20884132c61005e484834f0bba172c2ec85d30042005c00e94d1080223cc49a8929056a0abc4a8892d2b3218dc1e0821d11fe46f2010c75f00422424165892c8ebf1d7c48488f28ebf2424010875f125a0acc49a475f8042242414f892d059a2542010c021121224c416382ad12a25abc49a402192120d3c00785dd0b961c040108351126a24e415d870912a225f431b856112f10086484834f0bba00841a8893903c21d7c47b497d8c6e1caa4bcd6810df525c66358e1692d30f840968cd492130d7c48449638e120d2a484c34f121125761e18f048f1f25643c78ac292b312b4ab54955907e1f2422c494b9e763d741808f62924b0f0c468417f82fe41c47ff82531e15226696d942e816b1f0405a46e587564aba20bc68b1131003e2a88413082e003c2a48193124a16da2a9d57d10590cce26a916881ef1a1c199400f924a1544a0f89250aa20084208800f082e1b942a989710bb2174c2e585dd129624940108411001e105c51080f701d646b47d785e1899e3eaa2a9c9250aa225542f0855292ab24942a8941e9293111c8ae4945884e4d124a0c28705060f04122493d8f560aec35a492985a20af400b8934924b24942cd85538aae154c4a44925924a154462049258b3628842ee85cb0bb2174c2ac894a92430edc9ed938728152476384872c923307e470c4915835a04b40a8490d8e721ea43b14909a44e0072481c9031e06097c83b49038492094c78a48f78e120d1a468c1350719233689e84392299217e8b084350886460a413c5f919251ffe2cf86fa8fcf44cc87d475f85da08b49cf4701882631322b4ce0d03f23892290c5f903a5112e3cc872c882b3f4c26f919e84cf099c030814f8cae4c7a00ec01d029e4c64508401d829e284400e8411001e105422585690a420234340847c8a43053c97c8a108897053c50885a12cc2112c486814f14221a044d3806725f225a2225c14f1422112c50480170a42240c20a84170e023c3c2b28f128e0315a400b852112063c5a2b4c14f0b422842290c14f1422168446642ef8aa259020a7c14f1d9a25a20a7c143002e26f42098415029e28348778a050a4228042c2856914120bbc96f890d110a2184ad6882713fd15a60a18521140243bc5028021001e104ca39858f13fe250407b80eb084e3ed2290c5610b361782177c12d0b5a06ac00b89bd01221a243d383e70826105420b92df095a226c44288811d3a1f9c4088861075614bc92f947122f60efc3ff414f802e26f41f384110826105420b82ef13fe25042d880970352148448688cd0afa163c2b4859b14121204500812d00c203ac0a787d910fe1ed496f810513a514864a082ef13fe050c010800f0826105c974942d2b62163c2af8a0101ee282450280eb084e217a177c413082a3e6a09cc08304fd005e00b809d053e581409c429f8d261c0209cc017053e04e492083df134e10544b48a11077a40344ff85cb0bb2104c50686830cba45048a18489228d0a7ea6a801682734c6400bc521053e0bbc09c85a3002d148e40387b8807b18f401e40178bba0c7c01082eb002e174ca9381f3244e2564007802101ea448c214c72319b5101e0d7939282730bbc290829f027224a493e8367127104e609c93b10ebe258a09cc523080e04e44ac8983036e101209cc36108520b0409c44298bba00844ae89a106ce10a4701816d0786378c17687d785fe3952291c5dd00424d8c1768f4d283a258a177c521053e101c2be900d0bba0084209841703561f5c468936311ee0bbc176852311fe275c4e785b101260e9407483e3025605443ec87b50202041c89489dc8a473d344f242ef91ee23449b18407201a00842ee831f05de050c4848a1d0a4627ea484c1ab0afa24244f685b101260ef4488812d0b1e27d2488c10507ca4cbc9ed4909835615f4ae248f7880e403447b8093128923de4689363080e23dc49c88ff8bba008447dc2ed1e9923de80688fb26c623dc095893c91f716c44a248f7a6c60f940d58955127a57f42ee85cb0bb2174c20984170202042c894894a91a35a9c0a1801d001e02342e585d90822105434184808faf168414f4407ad4e101c3eb85a311ed1f5e47f9261003a17640078143011a1f5c49283c50efa090c8d447d7801e050c47f89210bba00842e585d90eaa19742cd8683122a03f437d80ef1fb9101e93083972d4e2484a0e9363079e23dc48489250256101c3d3859b122a) (ReplayFast.packedGroup 6 0x1ccc4d5895924c226344c7835306da419a4c7c1cf039a0e3409a89591312263c4ab87a9035a0b62490c27512424d5a4ddc1cf039a0e340c892a2931b0084a5a89a512f626bc4ad83570b060c044c649ab839e072c0e6838f071a1e64a7e499ba0ba3f8c12a906c92db00840e581cd04460ea482e495f86d61002492c12b2275248632b964c922f25940338906920317342ea863891e702344d048e980c2270a473c8e713460ee44b248e787420e8c4ad48d38396448a44dc08b2ad91ffe34191a886eb0dd4194832b24c91faeb4383d48fc7406481182f51e911e3e4858907073a23d2353c39f134515fe0d988f28a9f153c4ad839d1345153e1cd83b312c914be4d28a0f0752279a259c59b07cb15842da437b8bbe17343ff40f7836603da090c39f2cbd008601081cb039a0a8409085a320a5048601081cd03960a840ca85b900425644a1d81cb2782073491b82a1011e06543cf81212526073c0cd879b072a067c34285df003e005400d800d0afa16ec2a893130b1e13241bd878f1136153c030808d08f6091c140839707ca287c51789f111ce25bc2598a2c87cb0084a1d81cb039a48dc15081950f3e048494981cf03361e6c1ca86850a5e27cc1f289648a5f091c2d880212876072c0e692370542023c0ca879f02424a4c34283e30afe25dc51a89e3146606ac09584a70a5e1bfc085873f0fd61a9c932457f87c616c4010943b0f3e04840e681cb0542023c34292370e7615fc5118a2712da276409787a703564eda2bfc02128761e7c09081cb039a48dc2bf88e912e628c4259c1ab096515fe469857f025e22244b087e32865226e4918905120e246c489857f122d1e3e50d89d5142628544f5857f142d153e2a7878f12c225944b9896d0afe25da3c7c78f13e60f964e689ef13ee27e41f286ff0f4e226a3c7c5cd0bb607343c786570d0609fc1cb852f13c228c451a857f144d14be0d5852f14522adc519452f82560f8c0d585b10e761e9c85088cf118e218c0c788970a5e51c23c7c1cd235255b44d789b5133e26ac2bfc6ff0f1d153e50f8a2f13e225bc5168a2b0e720eac3d3812b035644ea1bdc79f0a9d0086010855111160dea010c92512be15fc1bd89210042266c98c890100ce26ec4e384a91e2126ee1bd9319120216844908021133600542e685d5039a003433b96031e5e3ccc21184a50ab626fc21896aa924b4be41bd457f86f62484010899b0afe26ec0e682c71de619dc4e3437b9d9a272c492837a92430dec010857f1d9a2714490895907b52716010800d00363b3498c808c9243272c4e28ecd1242257a4e9d0891e4925fe17f814c86f725fc010899b039a26841bd907913a609249cc49d3839a2efc81a49a1839a26844d389b99dd209347f549a78492097c77e49a1839a4fea4bfc021133615fc1d689ba86f70dec766895e86f7008400d800d028653d40464021839a0dec4bf802085b30734140827f0cae018416c497f9342272c4e98ecd12be26dc4dc812b06f619ec1cb857f137606b4ab68061010624044ee897f05960fcc41f87e1134e05324eec37b13af19ec62d49a19d9a1d544d049c38cae55b24d0c9cb124b257c2bf83d9124225644e247b98fb620e41f9437b924a1ee41bd965712bd24ce0e7915320620c0487f437b934e15fc4dd83af035a271c3d589d307ee20dc41487b9136e26e4095893306f61ccc4d049b7839e07341e492a6926715fc4dd83af035a271c3d589d307ee20fc3f081cf03964ac416b857d136e26843cc834d0202064c2db89330aa23e824d0c57f13760ebc0d689c70f56274c1fb883f0fc24ac42be87b9124a34923dcc9250afe26ec4e589c312be0edc4d0883f106e1f844148921138a25644dc83d9284a275c07183030f7124862bf89bb025a160c490893293af15fc4dd83b7035a04ac0a680612bf1274e2bf89bb06be24ca4e1c08b13a620e445e89cb133226e44e3873b0afe26ec1cf801f001a06e42cf89c30dd2503493989c50afa04dc88449d39342272a4e7c08b2bf1249649289cb0dc615fc4dd85df039e17340e586fb0762167c2b0895f134220dc41c8829117a26f44e289590b1a26e42db942505ae064c65f89b6937b160c48649a18afe26eca0589329333073c0e683c711a124964e3899912be22741e48779137204ac2bf89bb124a1eac49989a100c255b24d0c57f137606b4074814d0fb620e4a04499987a62272492c57f1376073c0e68397254e0e644dc489d839a1a0414048078396418a3b3c367039e072c44e83448aff201c3b389b907460e942bf89ca8273073409c48078ece26e40e7880712be26641b3836b124a26dc4cd82d7079a395a4ccc80724fa257a492c97f03a21d9c4dc81cf06ce26dc16b8e008aff49744af4335861a15fa198c3310669201e0a1801f001a24cc07a87671372073c0e5880706ce0dac4db897f05ae03a479f8f5703f23d92403c1cf039623dc4db835505ae03a47be457b8f4e15ea3b3c1cf039a24944af85df0b9a1d9c953838d139606440cd83bd100e26843dc86fb1332269e07489328f73073c3dc90369333073c0e689250ece4a9c1c68191033626844e5895f077a25644e28583133126861f4800d23e526662cd8fa2900f257c1de81cf003e003449980f501d2201c7a14767839e0734492895f12b22714096801f001a0e5c1e283c11396)))) (q (q (ReplayFast.packedGroup 6 0x776139812126d607745188293044b16843c341dd84e608940958329041e0772149c1210dea089409581ab0b5a07744f093ad144d0896090936b039e073495389f713e616b409681dc841f008415c8d4083bb06ac194802105724bec41f809107ce063c196802105721a240d5832925f620dc40588c901220a4c42087ab039e073409092a70eaa0f9c0e0893b126e23841118225041e07741ba88c12026440439e82ac865b0484082810713b6157c4454273815a0a3c0e781cd02424a9c4f3801b001a023413989a486534984194839d074e0a3c4d24329839e073409092a724c2279c147854e855b17cc90b428f913a0482139c3a71341048600d800d0242091c1478ecd11e64bac139428d80420ab4157890a84e700840909261065a0a344f382ad04e60a3c2d190b6851b0a3c0908021039a088c845828d06e6423a146c1cd02420a3c01082231fd609841c74273865a0a3c090926100420734139896712ca0ab49bb427386520cb4147828d0242498401081cd04e6279c111812b26c23fac8458831105e20a43f08811118e5a242bd890b14164aec4fe87ed04c2269c23d908e84e70ca4147828d024200841569369106e20e44058829100a4d8413983f504aa163c81843f582420084156828d26d220e445e83f5051e0a343b486e312650fd60908021055a073483c8121051e0dce23d89a084e70ca4196828f0242091c01085cd0bb6073484587ed13d60dcc84782730d064aec48b4373865a0a34090824700360734006865d22c627dc04684710b0d0ca6196828f051a04849308021039a15ac297926102420a34147832d0ad600840e683f513ce088c4b6908b065211ec1b9456b8042259c4b98965055a1ce411193f9025e05f4418882f105225d441a8811106e15ac3f6813908a2161c4b5452f940e27cc3d482ad04462fecb0b826d1fd50fd6096828f051a048401081cd0f520ab40d68cff212e340a1c7c65720f10cb60e6828f0242072c194832d13360dce1478121039a0dcc7f5908f04c241e21b9c021024207341459078865b073c0e6838d065706449c74329851e2684090428f851a04841239261039e07341da83bf0a5e23444b3428d824249840e781cd141e0a341cd83b313f223444bb428d824200849308a0f055a07341468997051e075c4f189ab26ee27e2147c1210042498450782ad100d0a360908021039e073414689f9044641f416b8328851b04840109261141e0ab40e69073051a0d3c9308a0f0242008415681cf039a0e3409a8977035a0fcc41f8959146616b44d589e3024e49845078977035a00841f3801f039600344a980f5020a03a40c7828f1eb10a36090802124c2283c15681cf039a0cac11189f912b20e344d581351466049c4f189770b5a06b41a8828d107e0fca195c1cf0396073482e907d20fe0c84194c3f513c50b662c193da85231ccc39c873b20d10a3601083e7039e072c0e6835121ea419c83f8329051e063a107c837101620fc1f3809103662324197818e82731ea4b2f936911e904860908139041e26d416c81cb07620a34148872304310b6609c820f136a1ea4090802107ce073c0e58cef0c4e24bc0d888f70c6e267c4d883590d120aecb0782d90d5e418469e909b106e1d5c1958896841f048409c820f2b150b6601081cb039a555c851420f803e003410789cf12ee0ebc07a895301d20cb2148c021039607341b9420fabf2022c107428d852200840e781cb039a0e3a107c34f07620a340d687a905b20a440e682812bf200840e781cb041e0e3e8dc83011fd60a2c7f1420fa69e20e445e87a90cae083c3b0432d8042072c0e68f691ebe0a2c7ac428d87620a443d4834f039a0a0432b95f906d2258414682d7116e259441c8959117a25cc4dd93d8851b06cc0d888ef00fe249a107c061039e0734399873b071e27cc041867b28e6241c4fb820f13d504e60909261039e073450789a52bf204e419689e712b20e344d58999140e049c4e885ad0d4e49844b38021003e072c006893f01ea06a407489111ed20a347ac46a78b06022c4b343f5839e072c1fa432da4c2073c0e5832d13a20fd61b488f686e742f4837828b21210cb616b82918042073c0e581cd20fa42741459064827349844d2898d24c226945078999077a259a090d2611242048450789e7074a49844c481cb1c82387401081cd051607e47f54121852204e401081210566248493085df0b9a176c0e585d5136a268c35387a920c6350480081fb07ea20fc41b89c303625662148c02102420acc4909261052226d44d188fd0d4e1ea40d9965f1a822712148c02105664984afc8e41011652ea090c92124c200841f38289039e072c0e6899712f626144df87a90272364447c90631a8241cc84e8091036604841488373107e20dc0c7944102020cb437e834d13011a9e35389a4938b20fc41b89c380420f9c0e781cb039a418c839909d03ae0a441478373133e51040c786fd179526fe4cb839f130926364e794ba924324844cb89ab13c6073c0e6838d026a25dc01081d724c2283c15981cb075e418a490c1cf039a0e3409a9261124226341d88966931f00ac689498d877a24869308021124226340eb898f12f524860e781cd071a04d41c787331356256401089d1133e277c4c08961056606b42c18920931b072c7f181cf20ca07341c68135071e) (ReplayFast.packedGroup 6 0x16c4096889108a60014a38806527b624fa032c7a700421a24090839707ce1f643f0880b10fe225c467925f2552183490d803b8d96071a002c12d00420244090839707ce070442e886510c21f6c44088150fd21e5c073815325520a5401d860f065e0194365852d00091d9601087a702420e5c4aa965e8b33268c4ac89ae855f04841cb802113fa283c1e583d313ce269411196470fda1144406859910564c84503403d80360084144801501563b3451695bd123e2864157803d051e1b1e15a922706d6264a01eca35123e25d40d585b1004202441f385df003e006c2ed803d07d206fc36389f702561d9451881410ea60694080818f10622624b5889e08ecb06fc1f48a350bbe1734006858f28da158437d8a27052e4ee2363c1ab024200844ac83c1146226c4096858300ce5a2495f82a4807b28d448f89750356008434585b111d604841cb83e707b2282c4ac87a9027228c499c883f106e20e439c858300c601943f0883510c6202c45e88970ec61d94073921b26164d14968860f0d8e00f2157ca2d123e3b344ba81ab143204841cb8021003600344a7808d13620abc03382a50f821f1c405883d0fda088c4fb83c5141609cc1f98ee506163b524a7ca2d1d9a04841e7828f1416247c0108121072e253c1af8955125928b676681cf145a2994139909f20120bfc7b74a6594ca006c00689d7011a048401081cd12da23f402582b90d7e55944d24a6580420a240908e470e7a0f3c5328d910566242a4bfd687024e3b944bf8f08945b3b345164a6580420a2415a8d9094bb12cc37d4a2d8b9a177c51686fb0ac200542ea842f0b6a14644c54a2fa36e3ca421b8f2a945b073c1398efa9457202c12d87ec9453129450c4a23a5c2241a39ac6010e6920062cb8137100128862fe86fa943f17ec3414045808a491a50ec067058a485250ac05f0ca60902508c79b130e1aea400c1b51001283656393d0860740dc1819012924b1cec4924a09aa2247b4b51486d90da22a2502c79f0e5502d604981070d6202d2284c58d0ab616dc0c987e481ab00dc06a850901f528063698507251927fe30c81cb0bfa27ee8ff968b13f319442f149f58c36599a007c00f1ab927ce0078db293df003c686467f801e19fa4f6c00f1e6d27a600793c49047003c41148ab801e22aa4f2c00f18b112be00784ae8c2b003c30a4455801e11524f1c00f17e5032600780c88267003c09949df801e4fca4eec00f2cfd276e007934693b3003cb5949d5801e5ab22d2c00f0b49273e0078ec08de3003c37849cd801e4e924e5c00f284d271e0079402938b003c78c49c3801e49ea4dfc00f270526f600792f680e3003c03849bb801e47524d5c00f2549269e0079218917f003c45f49a1801e49524cfc00f2485266e00791d89333003c8ed4023801e008a2f1c00f0bc526361db934f26a61da24c4c3a527a120862c9946c866320ec41b882110520cc24b6c96d04924d624b6cff1049a3bb24b0c6a919e524f676983171e0d24ee3ac85bc92670a6c14190d0841b08347fe49218e46234a48bc58f297924463cd86c091e7073c0e58cbe83bb06cc0ee457f85a215fa473c2d12a7d23861db89bc91931a2449e48c7872e37220ecc4a703b109d61db8274913b07e463544bd8ba212f243cc03119ad201e16892cc900b024cb4147b5856a4872290c0310a4112ee2ae84ba8f1f527c63945798bea15e23c6c1b32ced1d862af8a5c8eaf1c0cb37473da9660082357d4b50041177602b85dc8d4f0124644465f801e0a2401092b88b5f186ca5044498d1611222bdc55710f115ae0d48fb282af06c40ab454f86be4262297c27729c912e63698ce6838f071c93743f589da3f221c7c3992be90dd633b960286e706b425c432da5a65522194c9711bfd0ab62f8865e852704bc9d5428f80420a3c15c82bd14150a3eae7802083bb0ae41fd412183ba4be409041dd82424c6414981dd0036003414788f312b50a4e0e781cd02424a9c0ee896511ce0e64af2896683bb0a3c0ee4273803e003407a420f81d223ba0eec1dd039e073409092a700360034930820f11fa1e3c479420fa63204820eed261065202b40e781cd02424a9c00d800d051e0234149828f03ba09cc19482ad025a16b401082b9035602441f3832d0f6a063c1078837102620c44cf965f07e648b43c6832111910cb60e781cb065a267c58589ad020e24ba196c105125d0ab6056801b001a091c046832c83bb07741398329015a006c006828f011a0484156832d135e19dc9b5432d8356008404881cd00ce458c9f442ad8242073c0e692a7052726844d1420f80420ae404883e7039e072c15641dd804209cc15c83290356024409081cf039a4a9c1f381cb03ba2c2c149820f13ee28b409585af065a0ab63da883705590cb60e781cb161628b4083894e841f073c0e58b0b00420ae40d580910242073495383e70bbe007c97d8837041e0cb43da8127025627cc3a2859101fe1e0c94684ff114d0cb60e781cb06590a4e0e781cb03ba008413982b9065206ac04883e70b5a04b414992fb107e063c196c101197d0a4e01082b9039e072c14982ad87e60d3c47b4293839e073409092a713ee008441b882927f20a3c4d841dd83ba195c010827305720ca4149868909524cca149c0ad055a0ca414942ad80360034147808c8527048434089a11361)) (q (ReplayFast.packedGroup 6 0x132444587610e42108c21890c8807b127424c81950b76157c218401b8242177c8fd84b30e6900160108289002a006c055800500c600f403241399bfe4f5471e40658bbe073c00a85cd0baa003421784a513fa0fa40df94bf26960a5c21186fb0826251a01ec063007a00145148ecd00c604e4032800500420ae400f800d0cf6129425980fd142603bc0e78f3d1eca1b0c17983011ece1c8c569406580c60194002413987e204840e781cd07be0f545e4968680cb12944b5406380c600f448f81cb0822018c010890f000a04840e780150036176c0e585d511f2019448389590782119c47e873d03a2401c7ef848903ae40144828b0b086501960e388f90042073c0e581d705ae417c48c8fe080c73b3448580651246243c0908397004223d44a8806311fa0f6c14689590272246c41b858304ea28ac681406391ea2544032892312161ea4090839702fa018c4ac891b0e7204b489d859b122505f647a895112160194491803d123e006c2ed867b00c62564233891b0e72160c096817d00c2120a0bec7a902420e5c0e7938910a20d3c371833480cb019448980e78ac259e2032c03d123e19dc26680150b9a006c2ed85d5001a1684445842f084632cc23e84670e8a1c843bf403d800a12a4251890e80772fbc8f0945e800b039c03280210076024401e82bd000a1a24090839702fa259c4bb9663287e195c32e80612ada256a0bec06506f6073c00f800d19b604062cf80fa81cf0194002803d024200840738a1b12d60f341e189a925c227aa073c065004200f401d800505121a84ade801b002a02ac073812107860f340df803d0d4200842e685d5282e18e4469899712f64b844c240e7837e008404882bd0d1204844bb87a701ce0f04080817d10b622bc35a8629282e255a0bec58f28da4bb42af896e820325dc4b2873b037e16c41f4802107ce177c00f801b0bb625cc3a98141025e1e940d286fd0202105c0d7892681cf1a842e6801b0bb60734006808d0ffe256a032c0210076024401e82bd000a0a2435095bd02420e5c03283e907a20f3c1e2896b12b62594149822312e6591c92f87450b22114440987a528da15cc431853b25da25ba032c0210076024401e82bd000a1a240908397039a01944b589fd07a6598ca1f82671351019601d803d000a04841cb806511ce259a032c755004200f415e8121072e239c157403b800a00f43508121004223d4487803b12460f441e583d3051e0abc48388fd044605f4b2387330e7e1144987891a80771a84032828f007501960908021079a0f0c51188fc807700843448121072e242c01d88fd0cba540c0d888ee8077242c0108689007620f445a924f0cae226a01dd40b11dd00160108289007a1a84ade86890036005405580050076243c483809700ca039c49187a7041e0a3c0e0420f804206fc3b3890505ae509441794171022236447c41c78ece24120e0c12b0042025c2d88121072e073c0e5895112160fe441f883728d6202ca208101052a1bf4197834d1209039e47e812b11be050c01086890d4204841cb81cf03821d541e7828f12a2242c1398d1b0f564cdc1fc820f0bce20fc41b87e110c6202c0a69373268a1fb4320860926fa485c01482db1e7d019609580210d1204841cb82b125c2088c49196470fda1144406880b105620dc457837d0cc21e24399873f12161acc48d83e9037e195c2c885730f4a51b43bf853b097100ee032803d000a00ec07381c70356008404882bd052226a42d0946d01721f0442d92ed0abe26b2148c0150baa10bc1f481ab0042024414486a12b7a177c0338c5f054a27ac3e0885b25da27c4aa587070abe1e943a29558838f00844d28c5f13cd039e010809102420e5c3d58a1d11ce26a201dc12100ca0f3c010803d057a00140a181cf002a072c2ea803b13ce27f413980e71eca0b5c4e88b0b0866280c0a9c4271ed9039e074893e8077008404882bd0d1204841cb803a80cb06ac0108091007a0af40028121072e01940738a1b13d6489c3d3834f124a284c2cd894328da15449e940e780420af40a1801f001a039c9139527132e248407a815312a5039ea9380e682a7073c074814f9ef63d941808f3c81cf1a8407389851202234a073c0210f4e024415e86890ece039c46986270d6a22e445787c91016101c3da893681cf050c00f800d01ea073c4c0892b05ae03a47b24065800a050c031c3d9024100eeb3188e9287d001601e8121072e001401d8063078226dc50788e71435018e01e8005007604841cb8063135226d41e288e71349018e01e8005007606ac01082bd12b204841cb8067054a1f0c3ed8063146604b40a680e912a5018e00d8143001a02340908397039e07344bf403b82861a8409083970042006c0e6800d12460f241e2808d11fa0a3c485814f266d001601e87a712b20dbc010868902420e5c01d80e7057a02440d5925b1352238c2cc85b1025a1ce42c1931d1122018c0029471125e01949ed40e78f4e04841cb8021123623f439c85830cba22c446e403b807a1e9c4ac836f00421a243508121072e0f9c12383c1051e2544073890f1236242c2d88097025a1ce42c18d0307f2224432d883f106e20d4431880b112e4aa49a287ed0c1a00ea073c95902420e5c0738583140e239c50b40e7804202443d3895906de1a2409083970eca23944fe8a070522) (q (ReplayFast.packedGroup 6 0x255c4a84131923e11e412e8972810f1e64395400f923e0974127896f0bf6186413189671c0a093c34983ef0c320484133968b26de5a4c48f8677295e17ec23c825d048e092c4ba92c1001e021c0cd8195007e0a6401193711fe604c45ec4975923e093c34994af048e4e9c463426392de247c23c825d049e0fbc12382630ae6199ca9849739c16381c2218e1092df247c23c824f12db11cc8f6896bad4632ca007c69302424b540078b21026a4dc24b3c121013a003c34992f323964dc459042638242030c3218262928723a47a4493f8f3e030c32194f913de1caa495d4cb07660ed459b49258f361c843c1491987de246248fc25d12852466b4589f2865717ec324896684bb097449f824f1232247c4958925065625968fb8195271d0cae2fd8b210d26192409086190bc60cac9b84955a22a0c5c7c6491f923219241278121048e247c04e895512a225942fd896792b21a0a4a8c12112a1259612e895508f2588a4acc3ef053618644934955849e550c48f486590ca45224a7c2071d1d247e48c864904ba093c123892b08f2253cb1185fb0d06247c10a8955054e255e0ca931292ab1c8c4d94951993e0a9c33e89c30dda26ca4a7c9190c92093c1f78121048e0a6c49285fb0c3224de341892793ba2682492c92b08f20974b114921842a1c9c445491fa646325c46a491984ba249a131d4f90c3a27bc4d9424f848e2464492824f04c60fa492b84032582064449094cd123e510c8f18057047a47d4915899500160cec4304921924a247c9f78942923f249449b8e0484c7093c492824704c653344a8824b04ca3fe41bd91e284c7249413193ef126e25421c8c121123d098e127894f124a091c13183911242030453b4937849637f2127c919049e255492b8936849f253c4928919048e5334127824b04ca3fe46878956849f2494a66894f1232091c67d9035049e3fac4abd44323c619449284955924a2544125895527de37f24aac2470182420a4a9d68b0bc5253e492894f12a209947094951924a3812131c9b90496098c771494f924a253c9f7847921022544221903304963fda4a8d02d04963fb24a7c925128738141318dc2924b249412e893f84c23a42492c25d124a03049f78926924b098412e8e9124c2249249bc36b29b12496492824904ba24641238a772106084c71789218d724fb43248c8b00ba2482492c92b04c2097449b892b04c2092412e8925211d24ae12e825f1b99246e19c94629233246448d8e04923324ac48d8261123224de9f78e909233030448c43918c3204849f686490bf6004402e823f0bc645543a58390925f0c3c81b492b9236381448d8927849238ba492d08d08f2421c2219080923f26fc1c9491b849609746fe82471232246c9f6805b27de512a48cc9190bb2247a491c72f0e6218044ee4921824218bc2fd93710bc5247e2008d429237099412e8e129233091c2008a7691cb034c011420d91ca0832489c6050a0e3602487c90f01da03bc51b490f948e03a452d490b933e1dfa483c47725d12416185830f201d24062eb82e884770b7c11d802291fb469c86e90de91f306740cb817291eb18bc13348ef8f3e1afa417d047208641147f8904d0aca20ba475c6d513c923a6185830f2099239618b8ad291a7097c46948e3a43e24ea469c0b100523ce446948df861a3f1246ec6a91275234e0148cbc917f3cf41868f7a8c7b09b431e8ab8916b12bc244437b8d1a0dea458d3ed048252e42e788af8d7e18e244dc9cf0d7d225615c8b9291234cec030896d2012094c83a4865862e3e7a430d36f05d52176327846690a30a444d0482f8bde1d6401d482b856a0b2c606481587d6261c3d248138d9231fa406c55716891ffe18883131ef51fa63d2877f07d60f623dccd75062e0bfc88647b58f6a0c2c1798f848f6b3e4417f90f88f2f0bfc18590fa8ecf45648b04587ac4e58c2291d1fb08e6161a181c52306063d0a3b2c4a30d6234723b1c42b097a34a239fd29b0c92120239ec5fb2c591b2e72982071da11b1e1bf92348d6716442db46618b4216da320c0df0dbe328a308c6110c823f2c2778faa8c83135c26c8fb08c2358447ec460faa22518c306c369240d177e3848fe88bb706b41af8ef68b9b09e4ab945b18536568a2ccc1a5026647ca2b9c5fb117e594a29dc3e91e9a5ac49b789f88993383470181191bb112e61a7820b2c710dce0d683af0f720dca244c9dd0e59114e022842e882f072c3b5866f252a178a209c55f2d71104650a9300880f1a8c90743d1a43e48421e5c5d10b9218e21bec61111290dee33586be866b146c6d642938c020a4a197cd3501da520216cc00727750ac651f835114850abe30b8432854b0a1c141823507b10a5e040808b21050a5630c8638852719243bc82790d0502ae0d880aa8523169c37a929e851f132436987410f0502d60d780b4851b1ba42c2876284e71bfcab542678cd619d42f142238cde19f44ee41c7aa224f220b2c27702ca47d200dd21b038d001600281cf003e003400d8cda841f18dc10c41c786f2478490841c1862e3df20bec7452a750406383872c8157041c6cd4063825a0b6200dc10101e900160108063000a0a3c00d82bd0d8d006e1478021123e0adc05588f8800b006c00240ab86d6562a032cfcd235a3eba031c0050bbe007c00a85cd0baa0034a3984b30df6) (ReplayFast.packedGroup 6 0x6eca42807300fa472c48886c1018a0e548b2809b039e008a48cc00f052e091c6be43c3aa6a2b5458f4297852e02344b294d9145a02344b2829729b2003c51883c312320234123821928c227da519cc81240128c6046896529b2087c14b8a31001e0ff49894a31811a2594a6c8297145a02344b294d9043e25940468247001e0f74a6c829707fa28c448c829707d2023400782191de60e141c384529463003c12383dd048e5974007829707fa0234a6c891907d2086480a838513ed259606089199232023414b8965145a536248cc29703760fa448c8477297928b61b2821e92cb2594a70829693a301142184965811a27444b294d8942746c40f649d1852e06ec1f489199232023412389732c4e09242e791e32c49259610c946312310a5e0468d43052e0302428cd2b085d0a5e14b808d2a2608644288369043d2546124962490a3075401281cb011a091ca318919006a11e471d91e32886173c2e388510845246604696a112ca09249f78950852f091c0468297001d114e94a9014852f0a5c1ef42e58eea1e92050d487032a464c2e79014811b028471d808d048e02841728a13001e4b4c1f78773145a289c34d89d107fa2464a8584532b4a27da48cc0a11231284e5188a1285cb0b94518c0a1246e28c448cc91908f227de4fb825f049a37f2172c0a105ca38ea518c0a11c750b9604682e50142091c5118c9b23d628be0ca8404945b003c3bc85de945708e43d24a29801e091c5118773144f0fbc15191eb007e281a511d65d19365a5a164c03f03e50b0e16482c105862932327d017205505769e0842e814305740508dd48a5f157c022842c82bb288c00785dd02ba10141b38a7f2d6105765118a29033e0574123800f144e015c965950b0c9e00d48fa852f0cbe0f0c92e85d705d203844898cda8c9f05740078a29014a4f042ee83ef0c9e32ca514c15d048e003c513950b00ae288c1f7941523ea001c00581bf249a06942af811682bb003c51180a1011a0fbc123829923a2289c0ae803512c905768fa816502b9289e9208a2282bb0f0c0ae9469034a173ca9e4a23942602849614a1d86da3462509c247011a532498c82e493a31a6c4e842e5848e023417294c891f700dc8ef4265848e0f7a050c00f11f61de43b9824713261924046828900420fbc33b867d14260f146b280110032028450e879f04ca270c312910f07fa0b9c0d296010dc12876144802107de1e9415382390c4207ca509c8fb011a091c33b9319299123ee9648a13011a091c6ad80c30b9259741f7800f143a0f0c6b28c8b0022006447d81f2943b091c6ad80c3001e0f741c39227130a4932164ca3905922b8a507ca0f1471286e14c834c94331a4c144802107de285e4ee87a49427003c12383df011a4b24a6a94c8941f0d645334a0b86b22e82503d29503e5280e775824d1fdd27f6278861093f3184427a92a093ef37141248dc293e71d2c2f1408d811a2c6c04696a713e11ee66ba87b92a4a41524f8c00f048e27ae76683de93cf175c12149e18d260a2401083ef0ce6249a4e8c28900421a5c4dfc9ef140926e63a785e2936f0fbc4fa9248932b37dc08c8ec68b2b34a42ca848681b30364946496d89ea13cc8b6471189d613b427391728c9f27d421744399bea379c21c8de884731c4438685e2811b0234913836b0119062614480210d361a5c257862482df193c3d2408d8312375410c81e303c2079410f896d03120fbc007808d02de38ec14d85dd130a507a046c28900420fbc007824707be0f543a3808d1c7626fc11c408d87aa0f7c3a3803508ee2654aa2808d0efe5a1c00c86ed05d526a612382dd001d25b69208219031238ec10f800f048e25b46ea8081132b17741ef83ef053624f46fd496d8432078c10f818907de003c48c89bf12ca4e746ea85dd130a24f4b5c4965ad4209844b24239847224f43038926927b1c643d242e5848e26a40074189843e0dac10c81e303ca087c1448021001e091c0c4860308f22654060824b12da270ca7c87570efa1de497c931308d612cc2af8ef507aa06449cb8a8101f20b9426280ed127925b6144802107de24dc8f58645032a26142dd418987de003c4df896d136e2464007824703120f5a48cd2d32d4626e20c4c9bf05120084007829906fe24644b9825f031126de3b989b6937f0a6c34e94a313735a841248950936f26143d28707273a5a848db825f145e10fc6e849b58cfa26520bfc24f02fd26be64582a2935b19242f149a9a9aa0f7a4d1c0ff0c8d240e4818eef049a3fd24cbc77d07bd24f649e8f4b09b23d3a49ec24904be24f24cac28900420fbc324829b126d264e1c2805d1ac92626a9a8ad50175261638f87a493031b743a9497fa9d60a9a4bdce871d0610d47404977832e068c0624975818a068cb13450d8a1a120a4b7cb63074e30ba4b5c96b227210fc89a496b886e111489f49659d9e3a8421c8eae92a338c471984391c7124fe7478e87087a3a0a48fc9dd0e5524264848e82858f12744b5425d84ba3c92132c69b127d098e384872a84bb02c4743424f960e092c16382c906aa2a6a125c24b058e5582125ca4305922c42099c1d5004a06944cd9014826307cc099899b0349003e007825d1c260994702400f849e003c48f8965026217ec007891f08f2097412782472a62092c15194f90e4226ca125c5fb1ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c64766808d17c60fc40fb816525664ba4a1695b10aa21e543938e3f056645f459c8ae72aea2f1a3cac08d0d861b0402584752c5105960e5879525e61a4c9118b732592474c4d4816497c70d8c1ab8ae887570eac5eb4bd9873a30d25e5c79b0f092da621e8eb096bf041c5af4b65884e3a925afc1230d621f32588c3b1075e2d2a46fc8df1d0d2ac62a8942c8fd71fac1ef41fb804a31e40fd8c7294531b544d549f396f62b5c1ac8b7693e350ac263825e92cb07540f788d5804a4a521c8c9f513a1071e0e38b0a84cb097c8b284c4811b235433b80c111aa003c23c963111aa0304132808d12ce4fbc4b289772396495c30b9627072206d41cd49678bf64acc30c896692cb09944a4c00f1c81217e170836c8b87170c0ed452397660d6c61342658a462354123867704ca1b0492080c12886217a25cc4b9245d217e04089648ecf1d9c4a4885f22b610f48b74949ac8a10ec4a4452391aa003c12385fb0d72030423c80810cee19ac29183dd13522f8cb1849a993ba20524cad0cd218210dc86c426581820204132494387d60692132c94304c92566220843b217d250e33b88d4924304844f78780920739cc73684431cf523a675d8eaf087a3b3a286c50d0845235646a800f1bfd232e4658e0a91ab23540078e5091bf3a0c21d8e8a91ab095412380c1001e1afc91194431c55232e706843b1c11224601b84230a36120a1d4c1cd0c6618b438d866713e60e9e328823e87370e9c1cd8b5907522d9236fc3ed0bc608e49b781108d5f372c701826d1cf91ab60078ca91a9e09b467a425984b2470a330c00f2c650e6e1cd83b516bd0e9e1d983bf074e30c2046c6c3011a030229dcf69062e42f223fc00f1a46094467a4457875a0ee41dd8b648583003c16086ad04d2095c7f340c3848e33c406142c1801e4fea130c00f11964004786826d217505fe8628435219d030e0078d2327fa32a2046c479001e58a2039c02f1e79003e0468073018609840bf94d911aa003c1608367264628a2160c00f02fe01cc130808d01862354a6c923b032a4c8c8f5400f82fe01cc1308247001e023406194d907de17ec00286491ab627744d44249928623a446f417faa4e0b04130808d018601cc1238d4302fe084c39382a30542326c0ca866082ff09840398d4305824e7c0bf80c3001e091c130808d00e6350c1f782150ae60b0496996a30492199c2fd800513861c8423c84b31d9a2a0422b8e990dbe336a22bc45725950926061847f0492240c21d889088ff11e44c542c184c2023406185fb00e6001400782470c92356c160895912410b069ae83c521050986160800f04c20ff404687270b750b169b789d48587567c0cf849c8583489c13042bf84720d2214bc823240509864f880c2849f285423f424b88f616d202ec05d2a11059612196910c325a52061cdd504960a5c0618e3b001e01cc046872707de17749288693249a2352061c29707de091c046824b00e6003c127923b02ca0afc1308e3b0e36177406187a4857f015c71d4261849601cc007808d052e093c91d81650586091c965826082cb065400286330c5a1a4c96a91f70a760594003968c849f0a5c1f78247011a092c039800f2992093c34994af259609844ca8e3a852f091c046824b00e6003c53b82970e3a1abc71d4297849601cc123922714ed093e12782c505822b72127c07314860afc51c424b811a092c39183691baa01cc007824729e6336c5c98e3a849737549138b69048e003c046807307de08540f08b1104962f2c558824f052d2f2e123800f011a01cc5b486350c62001413092cb02d252bc22b869711692f262c7932a977f1204243858f1a512e4e1bf82e90bae51a25b4cb1100e6091ca939082963730547014135826a0f5a55bcab704292c4631b808c945b17ec1f494d10e3a36543418773296218e2039c07301811abe1f480570d5d26a63b993230f4922c62fd85cc8d5f510c6b4407380e60234195c727285901cea6880731352091c357808d001e22c404e85fb16e64c8c15392f50bba286419548b180e6488c04689a9013a091c061800f25ea177445840c3818656da458c08d07de0a9c3338619212a28b21bdc62d102a26841ed40739352544c04082470d5e0234007837b104601cc35c8677102a0f6a039c9a92a26023412380730c6622c471d4ad3ab5e03e24d4d41913512b1e07680ef159d26e62fa85f92c1a416a3a5c3950e9626e2561c7111fb12ade30c90149563177402b96210ccd26562ee866684c3132413089951cf929fe3cf872c935350044d44a658e961d3c4f248199032481a518c6170e1d27ce1f587a5245627ca516d53104c23b1c75084411d75280e3a5839493ef39b44a8c4411ce524669068c6c8ea3277439445cd9b2a1a0a12fc7512a2d0926501824904be3bfa14bc297210a0924814429784c254e2046c2970d8628b448c808d0b9a180414b824714ee001406485d112a211d49834951852e02343608691001e32cc4b9842f0492004455896248b9b023448c8247145a29dc2ef829707d2001400786750cd62774395872907fa17344fb847912a225ca2e6c99327da17348c98a31002200640d287a5022e14f44e74a35a40e4e72516d515145928c61c3823e945b0a5c4f8c67713e124660608081052e1b0c06082970cee0a5c48c808d27de003c123896587ba) (ReplayFast.packedGroup 6 0x20468d988111b2242f2432d4c91c7d0ca6194895910ca4102719d2771ce508e611c834a8c3f554c21594a70c3e0d2a715c69d1c5538c638384309c5f3ad476284431d3538ae05482a8901f18644074e25912212022b7c011002615bc0224e1d8bfe0a5270dc1112511371e7288dff04da371a70cd3012bb5385e326865123fd05060a080449bfb59ec8f494709bef003cb424dd58362583a6e8c3132221099e382826695b7352c56d4dc9a2560c048114dc5a3624c5a6e1c71513425a2c5104db38da21db45104549a40247442a385490c4254f261ec4371cdd1c3e2fe8294822730f40f6951103de044c3874db19cf21d6473e4d9d8bfe58b2133c70304cd366e04e91928727036c1c9495592aa40826c8c30d200133be6cf82ec86bb0d746774811a366428a2f0c5a509310cce40887d280cb46b403284e70bc101968d6833300c936367d68fc709ae3f32561cac30e21217624384810ae22172649c5d7192535d66ba84309b030c4caf54d7da46a0c0a6a9c4f52099231e6a990388cbb19749ec4303918e0c0a2cac595090135d693489f49ae31dac5154cf38d3a56ea5edc4770b7127f603c8f1d009631d24b7c6a31ef118466798f3c8b332f6c4b79130867b072c19e859883af075c30884f313f935a607680aa9acf0db4384872895b72b6c1a88adc9abb32fc2574d4b86c236726a1c6011b2a1dac3414cdd83d61052581c28319ba0a1a4a1d5b50daa036c06b894305d122fe45f8fff1ece0c5c856435d86c20d74576435386c20d741a98b029a83243c16789889a7b163c9744d2b9b1a2b8a693c68105060a1c1e4946e9a4b1b5437d464b9ffe3d9c17f909a82df192c0b7494188d6250225fc4bf1971347602592f51e39344636a8cb49a1b2174a5296b099ff03a4092490583a23cf245fc905117d33ce18a900e99df54ac56b4ce78ede2f22671d6b1140d337611683d88a7714ec8004cd98de6268266bc49b09324ffc0ca819f2b7d335660682ec998b3dbc18b90e0997f1944326893c997b0d741b08b0e841b0fb43848d94829f08340a74a2b87da28aa584d1451e5a05147df435786c60d5c5844cb19e364ffa505ca0b0a45328e969928110b12f8e0d2829912c527ce5f189f28e7f173c2e3873e9937173c2e3863897c72f8c5e7835b15d93256658912097931e643944b9b9792121a56fcadf17360d645d54c938b921a0a5c4c2bd1711322664482b7059e2a62644cac9056a3082640c5a5093d31fe4e182a6939b4f844e647ef8c121fba63cc4750b6931b611c89da97274804aed81c6865b5444311832c8ec717443b1423b839a08ea20bc67d082d101e2f38406851b0ef414640b5894a02d243ec68b10f92586007896091ff317c47f4969835a25a2299c1a90a6525c61d6951e88af115c4b8496d89da25b24f0c66913c123d613b8b9281430a640504049809223d24f4d43b13d122ae2e388aa938f003c83c49a798be271a46bcc5f134d1b7600788d685a7003c169417f8dba05fa133c04904cd31ae25392f090f3003c43c499384f2264a25dc10f09750126024800498bf564400248d583aa23524b4c5ad12d131661de913a989b06c46cd4533820e14ca3fec5f10ff92b562668ad4849b093464a4ab984da2ae23f7c40d0fdd190e32191c6988358bc725404b801e012a61cc31106263e62561c4e315851c4661c8711198930e68b6917109e63eb226acc391f1e135488d4ac389d22b0a61cc4d109d63e4a61acca718691cfe2eb873e986b30d45d64249849250d261aca6f05722e42613c12b27b50d161a4947713350afe15f81cb068930561418c0d048927f626d89fd22d53036141837f050d0b160e786b905892fee4d596b097e70d141a581cf0471276ea3b89da8a975a4c2a54b7387920912589c9ef0e592c4665e937b2421148e2918b129417282c5724ab186d60f624fcc2e7287a0ba24ccd38702a926563d48d27116d0e3e1c78cd88f2b518c10c46f99332152a1d4c12113be1c8c94e429f93da1af434689ef0c49075e95089f9255a1842024c049010657ea046d579223101e69968049a6320a7c0248b730c6e1e52024c99529a201e4046804917e618dc5bd8ad703ae2c4435f41d797e618dc046807915ae2ac45ba899529a22dec02486b903ae2ddc1ac8d67214e449c83583a90df12fce4ca821700922654a688079011a2dec56b86c11623012c1af90a680932654a688079011a012458891fb18b61afc5bd8ad7170e2dd45be804b0362025c974942d0abe3b342c78b81164e2e0c08389689623023458886c1009652b4b144b1180f2023431b8b1103ae2dda588c637011a01e456b8ab1132a53445bd81b106b250b40de855f264a2e04a838cfc95cf075401291cb23611e5697481bd053e4b1c30c8794841b038c106499586562dca4b8cb112b662f9a4b3d5c305cd25664328e0291e75a8421c83111211227634994d690cb25c444e82051c351b9e4ee87510ed61e920bfc38305d105964ca895902fd01e60b283ed011a01e4347804b037a0304483858680f31b9c060406f80de01e4011437b90ca40ba0ebc62d0c6636c438483ed0d72365406094e708f211cc04088f306f627544b3936f0dbe0d343938a09131505965b98165065653420b2c1f716e605949598ae7011a2bb45e18bcf06b6075ca1687271c352dce3ca92e895cf)) (q (ReplayFast.packedGroup 6 0x25e2036c06d189e2ef2270cf0b231a13847df4f0b9f8a464426d91969e133f348d184e1233939267298e4d09b23922771c39112d711d4301944d0a2a16d2466c96b119a44da6bac38f045a3b92411c46f0b69152e07b8ac10a96208c2c18ee31ae933061f582e6991308bc32f4391a65a0e424fcce2f28c51eee18b843887230e443dd872718811eee1c887bb13f209e4393872306d20dac4c58e2f0b6a12cc6d68cc092cf084c14a439193f209e4b148cb31c5e056c49c83e907820ff41e68367191205fc1c0896707213c162b080f890af215c2db4c89a49a158439280f919b52e5e6448b97177a0af453a49f99e0a1eec10987270e460da41b58c41131616d4ae484b308f603e413f8cc1045a4f040c1928b13f20b641814cc1a902330466d4f05a4c23c14b1496230d023b347724f079d7a3a8c2218ed0953f2a7cae54e2fa5a638ba782ccb302c63c0e2af8effacca0294054842c9c5f38bcb5185c52a8d3bf675183011cb13bde12e8e409deb07e47054cd7a8de335a76ec14902963b72779d5c70a553856891833919b51b2e3658e149ddf29d452893b914dd3bae80a82189c1f051c0a58fa48cbf197c1504795840e383a1b2c3650f292e265c48b9e9dd306e42d181749dcb543c6d94ee385a22db2762c02f1bb13b060e681e50536249a0adc21906d2518a042c15b246101d603a808500453afe19c947a9d534e7490094629d3f0e645954b5d985a0e8c5b045398a72131a046cb5d011a01b41678a569c5f4b4cb5188d72c6a0a826d3c45f24d1314e10c836920292af626790c281ef314c55e8c4501ee31926c0d52f1c8d333e66780fb1336034c1a641639c5e058c6c084451d2d36060b18eb88f771c9c39e898a871f1eecabc838e894354440f694d7007e128234fc69f0f49259eb4e89f9092e259a0b1c441088e3a7a0adc16302b60692667c009199d1a7e46a869e8ee31dc436d8da69aeb2db45b081b3234134464cf878298af2db45b08a5b01ee2d9a261c745098531265b684a914b52b066248c6718ae03dc56042fd9c2a0bf47004c5d85d2561cb4e437b98ba0dea660d22505dd31766c0904d062a3d225abc3e907de29dc69d4adf802235920a0cd750022004c0a04a2994520c3c17b8f7e94533ea417a9102941f267c3c049a98a22121a12ec25d01623732495d51d0b79246600594f086af381c21a8e0883ff464c48c40b583fe19ec05a42ad8e0e554205ac1ff1d9a19dc91383df03fe19d403c8005016a19ac48f84b30cee0ab468888f6855b07fc05a92270cee3b34156821d06ad0ed674e8b3e86af27cc1ab9623076a0efc4958ad106b62d5a44ac42d19825542411cb61188a160c624454b94b62af42c18ac0855b02d4481426589de1d6415641ff8d8602d610a80b503fe489c35c8079000a19ac4118c5c83ff02d491385fb0d7201e4002867b0cd626a44d78ec0816b47ec31b88950abe1afcad080b51d7e012cb1840b59d9a47ec31b88950abe1afcad0922304ca1c6c3908551244e01e403080b51d52012c51440b5ac6207fc4578a0f15be02d42a54c5d8c6e0d4c1f688f712c6043471042658c6e489c9118ec51d7e489c31b88950e42488c76286bf29f63b342af86330ac203e477182771dca3174263826507b13b9603c8c351c7d3b8e31b88950e423b6e7018e6b1da70c4c73f4ec580f23b0653b8e3e9d7f47ec5df82829d5f265c73b4e318e0a38c2754c0770112276a750c76f13213a7656683591675388603c8005102a5272514c6bf23f658c4a5182d9117d283e5078a6a83ff58c451481ff1c4610d47104e3b886a3ac26e3cdf109ea3b22156c2ad112536ceae995f714b1329631f8ca497671d1c1ea4a3185fa0c547be4a0b97460e945d942ada4120ab244ac8950d85248e47b8352912b282c44a48af924628e244ac24b112a29fc9cd489589662254316863300f2001445783ed11ee1b544d58dc2915f489c1a94895912a18cc4fb800723f64a2c45749f78966108a44ac9f71ced152e44a8bae88ab28c42f184550a95364673f8de309c239d261ece7f062e378a56ccad9061a0bdc7004ad99cd20bcc70a4235846a178a514ce4303fe387a505c63300f200144f6922311de1afc944811114521cb24cbcc3d1cd9248e56e82b915b108161028e0a91c717fca2648658be6238c0e944618862060c020846086a70d4c56d435dacb2060a125c35d049621921aec35d0496326c4458a1e84970d7403c8005124601e4002835d049617ec3169323244e16ec0ca81971b2247ac53b8e3f13e6083436f435d86ba346435e8865a44e092c63189f3285a21921aec24b244e265c2ff835d0c7218641948b85285a53249418a6286bb1afc125922700960d7471f4997932e489ca1694c91881265e35f804b188122be73b8e73087639ba125c8af18f2003c5ca88af04964c8c913942d0b7657242da8005032e265c6c88e3a932f265c16048af915e148c0078dc6915f22bc750451d8a3a36cc8ff48afa44e3a742ff852304c2282c3968a7f0e0a22ba505d5c90b6a1dec1ef452388ee16d21abc52306ae282a750c00f17293a760078c408a8b151406c461fad46187a74ac7770b69248e33589229b93372487c4e3b8bf619246ad89dd0e5a350ca5889ee9c7310c4b3294c493f707344fd4d918c9218cc316882313f61cb24acc61713a1) (q (ReplayFast.packedGroup 6 0x26d616b948f1b065092493c5fb124d15de2c9941e8a13163425b85090b6e1e642bb49b38052074a4d8c04b2c51269659f857f14a523d60078ef9164d16ce7048e10867f4f0434e833e80af015c47a85b30e4e0304040847b08f254a477980f891eb0304a0c80570066020c04080f501f20b6425d8eef2c9e115c47a872728aa237a47ac219273a24fa2d9c0c100ae020456980810106015c98c80f907be115c2d985152c451d5e1e6828688a7194412040578656015a1b2c0790a7a03a47144303934a0aec4d8405781820204181836900ae020c10c89b306ca114ca318cb288a701e40f292f5136a3c4a1b2c47908ee1e1a02bc303010650641ea874706d2086446a805711ea0d943ab862505d64bd4a3c436586d2015c47a82190606020ca0c83d50e8e2614025836513f243221b2c4791bf5015e181808328320f543a382190396472cb4380572c4226143d282230efe11dc0b1430386ca495c10c830306d2020c1b2807924a6388c48d965d1a210d96181808307be086419c81bb2482114a181c30301060f7c9208365120e32ca711c1bd24a6388a30dc61b24792da6765843d1d55253e5b48ed089c3253c2704f1f8ab6576a3ddd6a10f76441a758ce4f087e39125ebc79b0bba4bd24b8d03f17c914f60078eb1167d0e864b883a117ad036629e80d89e370eac5f34e29801e01e4714403b8aca00ea77ac457117536260078d889dd716ac0bb4e23a3963baa61fcef51c45135626a8c3e9e3317ccb0e88da9e2f42c485784372169254e3028cbf12a53c564fa84309e2704843038a0e9e231d1c3c049cd85362732787d4ab0721326631f8c989e1b0d5c6e48ad91cfe39b4180843521ed3726aec8dc89e172fc42518be89a3b01e468e4ab7956e087a758cfd1169136266c48bf0937326e481d40238396011c0114d11996624fc23b878708ad2ece3bf8bb30f0d312e0908d1081b71b5406d45e9989617a48bb85ef22e917a62f385e922f132662f78c9885fb0bf417c83131cd139960b1945513151f8e7f88fe5051640223dac7b50fc50a4614894289c57445cb50830d220d2f5e5eb83a3167d0aa69ce82a91c5656826a1c7991a8538367328e0c8f2b1e547654e659d623992706cec91e1638348284f0b9c120c047314e659cca3b42758c43f1c12396c1808eb09c1b0c04885417b87d202fc0bd8a12920330344808c149c13383421f8e088b17051c2c54f019da237d418b8e109ddf0f7c1ea85a70e8e1dfa5c5cba717160af45344eed8ade10ca771c3fd03493b760c580b29c3f390c70381f91c3d11fe23f8d3e8ccb012c33290829db307849e04d759bbe35d47294cc18096420c1f787a490c333044304ed7801e5602759c3011cad3a9e0ac80f4936f26dc1534e37801e2ce415a8b2695a3525c5684e279d92398c1808e0c840b391c1028e7299c313ac2688ce09bef19ec1c84dd393de27740c64dd1806603ea66ec8d503e931fe1038dd898bf19ec07b4c39962a2c7c2538a4698630c546aa89c886af0d5c7054bdda7ea0c52561c551158500fe42c803e80cb1544032469b8d363372530cc5f18fd27b65308bdc8ee319143b846ad8f5237da25fc10f097d030e06186ac8143066c05045d58baa27b2455cc5f115528a63268a2891cb073c47249ad839a26b24d8c00500f226c25afd323124d28b6a0c8a2c8ecb1a1c3b24131839604c22c3c9770b0d2d662ab8b5e962f06ac98e48eb839e23aa099c1cb026504f69808745027a3592584cbe7291a2fe2560d0b31e22052c86d45398a0214e2553c9d30296052476b43a1877225c41d08b5894c30eb41d083bb186103c607980f100450e4e175839305d125e64bc8b0893a73e3488981471e3d095e08c8dec81b70bac17480db2509094612b825113a528a614e919284d30784aa9425184d2094478042579dda3fc412b902e8e1b1744386811092ab270c8f5492f857a2a8218ac315145225544978f4292ab0c241838f54862b255461c902b062a3d0252bca571c4e0c24186902e94af389c6e8902294530c2c182830d1f511fbe73f8e6d09ba39d23aeca292b111a7e6cf82e68a97575c52b8aa7073a2982113c2271d15093626c84e52295089e2238e8e81ef0e443018ee30eba1a0423580f708ea16d42dc87270e3e15842af8195032e06e42118d9507b2001c113824d04fa053c1c1869f2246086477784a9162e377a13ec49d09361a64218424d92720da410c8cdb02fe4f7a113ccc5153e0cbcab7948081ef0e44771875d04f21a04235827d072e001430182470cae0d3c14492d31c5e11d42598ecd0b6a16e421183d90e4e157c0ca800b06de47ac4e19301098a1a14362854b01ee1fbc80583171bbd03de8d58ea7044e03dc26c8ac0844f38dc6e982270499152e75b8eb30a9613647854e199c3248d26bac3171bfd253e78584f309b23eea3aecee307223044340846b08f205e42da87270ac209fc4a7897d0eba14ec6d984a92a0a2d8a4a7c1791aea09741bd890f1e863b647d28f9d129e17b44694c5783ca0862608c47507212dbe1688c108ebb1d7485944a1a3a221642504ac19d4e136c6fc445382fe0e0422940f798ae03dc2c18ac08ebb3dbc87090db0eba13cc5b74cc5998a4022627cabf09462ad23aed0e10eba436a01fc499093600fca7b47efa1e641ec80790d321ae17b43f749799dba) (ReplayFast.packedGroup 6 0x36120eec1412bde037459c8091035e0504091801703b22d1408385572ce61f343e988730f8e02e424a924d260e2d04287947316862d1c8df87250e4212b4897843d0a61050606e8b3903b22d140838153167e0504529835f04d20aa4b3987cd0fa221cc41d85352a0207742128b410f52127c4ab8b4a85530764406426986be037459c81d9168a0504529878b03ba20ec3e88181820e155cb39414180f22d240ec8b450aae56c409181d9168a041ca76835f0ebd048e06e8b3902462cfc29e82b91c21048e06e952716722c9c71b82b71c45005e06e8b390246294c03c8b49002e14f415b8180802f048c52981530282005c04396b104d206f40608bdb120509a659d8e9d06b62cfc0c0d419164d005e0a0812314a607645a284b31686155406e81810e121c6c00b8e7728320ed20c0c12314a605042598b4301ba07640c08b27002e3c8c26383611b22238c3f74017964e2ce459d928906b6005a0c0c07916922d145a1855528322cfc0d881811d3a37543ea931483032cfc318863516862d140a9895b07da5ac44d08a650c2a2d2c59e83db168e16241cf84ad1d1105061a7812314a607645a284b31686155406e8b3902a6060498a81410f9a125443f92e9168215f498c849324c506061a78079169206040d88b3f28320d9c59394ed1676049419988d882830d3c0918a5300f22d240ec8b4509662d0c2aa80dd1672054c98a84490fa22d0441d87b3285a583c2128727167e33f42ef8b3a824707645a284b31686155406e8b39020e06bc048812302820d3c1348b492ce612a49a642698966050413481530d8109a639380dd024607645a28b430aaa392a0a0c0dd02462ce404881af015a07645a284b316861554083815310fa2d040a096730fa61f1c05c84a9169251cc1338b470c6e12b45ab85891ce905062598b4301ba2ce40ec8b4510fa2d040a9895b04d212a45a4947304ce18dc319862d164e092c1b1835b03f6199c38d8b3f1676267c4c381bf0dbe05040b7849884cf1cac13386ba84d312cc5a180dd167207645a2887d1682048c04881af0aaa041c0a980b90f8a1f44427811d04d2113c31380872d622cec74e835b167e549c59342699686054c27a84df28e636942c4919082472ce415c8e372a4e2cfa06ec0dd167e0d7c0ec8b450aae09a40918a5301ba2cfc08381532ce61f4441d878d2c762d22134c12314a6037459f81b103b22d140838b2711ea0d8c2ab96730f9a1f4c3e888730f8e20ec40283fb16821e2cb3e93fe8247037459f81b103b22d1403c8b4904d22c9c1b182cd1baa20ec3e881070aae048a134c0dd167e07645a2810702a631d40f081d516763a742ab86ff2836209443d9501091d0376b538b49037e0fbc0ec8153282e2c9c22c8b41015209a452980dd080218a425493ff239e3ae4989895902820e1415440dd81ba2d240ec8b4508be155c725445f964e158439380f929da18a46fa426987de50b4a688269130911660df9417164e5a9c5a481d9168a116452994d1069e0d9c2bd8b3a88b307645a281af059e024c25392d884d350640de94d1013a49841b382a717ae05ea0ecc55f03b250b452941d988be2d242af870702a612a42dd924d0b6a1d840ca8197167e15f425587a505a20764399856d16822d1c24e84510ace221444487c7108211646ea8b39069e3a74134824a83b307642bf842510363a7222fc95b02a6157c38385bb0b6a1d840cb96930f4a117c3b886be88bf205450887290a0633320a9c7a302a62b3424a8b410d221a645a484a914a606f4a168b1d2b624ba404f93191a7a117c2a88b45168615f45a58b470936041c256842513a214c4093887511024aa224ac4a50946388a0a9c69502a6123e9938b4082a72b3424a855f168a15440a98627091e2d240258685020e360c426884f0f1622cc35a4695959a12542af8b45020e15440258a53035e1a545a087cb8126496435887c08d2b294c24a81530e4e189c2478b490d3a2ce43e59227167d12560a98627159a123c5a4942d14a606bc24a869d16721f2c9268b3e892b294c5a4804b0d0a2d044039259167e1f24a3688b90d6a16843d38b4a82a7123c5a4879f10d21a545a081530e5e0d3c438849502a72b3443486951682012c3d1879b0abe15845a2966902a521a6434869916821e8c3cd89f5159a012c441855f0ac22d140a9d4ed01f2054a441c8690d322d042478b490f3e1cbc1a7849510e3166cac9946d134912565668b430ab21252434c8690ac22b3402594ed01f23dba434cacd0f3e256c39484af29da03e45a185591f79123e025868500f21a443498a5316822ce40498acd035e49643e0885b128a123c5a284250abe21a224ac04b29da03e47b944939d562d2a22fc6911692012c22f92e92506294a22fcacd092a1a7459c86911692012c23885a116961e9c22f86272896294c2548091035e226222fc5a11696117c5a384690afa12cc5a18acd0ab2124c76587671106157c4388b45095a5782765c4b3168611a42d087671696157c5a28eab88a2117c5a387392719388e5a48e1180f2294a4f3c0330181007e006801f01f5232617382e90032279a1a3d477068e1b542f146438c86287a15dc2bb2c162322704c2791ab52c4e111866f162524de02589369bf742947ff90ab215a13bc4134d838aae4b8a688d0cb104e403a569c3cf192d)))) (q (q (ReplayFast.packedGroup 6 0x1b7c0ed495587d6065c0ce83e902e20e3a372c1ab241e08a4656898f17de16143d386e521e250ba4a7ccd1062e34da4a2cdbf062e33b23e9ca192aed1db63b688d48a93186470d414b829618d431885a71895052e2d387830ac22f220a4c1491f4e3b840a58fd6865b152419644f380f22b8a0a4c4f30292051479a44f39e4e051c8a844db9d163b243ad8ec687eb1f4c1fa84f309b6467a49bc71112da2b0c27891a2924f1e343604925ac521cf4b18491f828a34fa404cedf1eee3f540078e0f002d102e4048dec86fb102c1be4807900e382a48ec07905ce0e0462e80d7293523d61b4817f13092366699920105d5233e91f92c6918b00dca4841538b02054a2a2c1930a89147664e851c91731b7c4e245098ab614220f6c1f30ba2072c2e2895503d922ce629821e867b0fb419e48b18bfa370a44cc079145922561f78ec0803f007c667415b82b6087a444d28b1129118630b8460910b0fbc5f14545833e1512032c0651b1922062fe89fa90eb18046b8484f93de1dfa324c5610b6d01fe0da807f017e0f4c77544c59d62392a09ec13d0abe213a09ec67d0c92073443a879b098a374c09e44c590ea28a402584c50b42213c32493ef04822854008827d17da04f497c86790cae0a4c8fe9261043225f48918b2f166a29445968b33084e1eac6fe48758cfa33c432481cd10ea4d743a38a1690eb04f433e8649039a1dac6e946479232191a265cf1f099521c60d481ab035a290a09ec4c50b4219f497c884f19e219e432481cd26264c1c0ca88750f06247c4ee856108262614660887111020dfc0c689c31c721b8409e846b2191220e4a78ebc910319249f7824110d7285443548758b421d1c259887090d313646f744c5909e157c2d0867d25f2213c67886790c92073443487790ee652c438d89370ac2199c4d6887106fe1b8409e846b142a1a740c19630827b04f4262800b12322e32438cb2125023594435c009171921a698981950b4219f46788649039a249449385d10c2e1864a588c810e8e26bc434484f9116213a434ccf10c9207349ae96430e8e52c4493484f8c92287c6ad860302c519e69298678909b2c84b1f4841954e274c79081451f2d19e69f780c083ff192413c8b6b03fd0e9e32481cd0bf619e431b86b919e22d7c14b86190e8e26bc1d34825aaca1002407d6a3042d20360d883af2c6e176a404cdf50886379a403c02d1bd91ffe1438b7305051f566db85b887ff24e41c883fe8fa70fd4784478d8e4e0122307c2f31cd114fe2af966c856f05e415b447f99be0c5c6d24431801e11fa1a4c179002d011e30080470c4610c429f842f28ca072c6ca85e30da21b549ba869d0c1d036636980d88593067c1a482c88ee300cc2cf886a89af135c55e90c489af135c27190e28ed32e245334765a6fe2f2c4d0475f96c62dbc52c472b98522c8a385c7990f3e264236fc1970b76065c2b080f902d616e236dc02503aa347c35bc72701691ad663780248d2b145407c466b8ab255d2317c5132cd5184630884f109d643aa308cf7309c63dd22bfc519101115ee2be890d1775114e908804f1a29016e02d8a2908a649422b8c4750d8515b638d88b08acf31f495e40d181a23a9a2a3ce7f0602395229ec0e92b0914ee08393108a6b0d9c48e4455a66a23121aec061050d0cce08381a90b02054c07586b6858749d468c8ce2809316d402483330c5e1ae4237847506ba262a024c5b50666115435c85fb00f20014024866b08de5a4c38582c30a8d0cce63c833313150a5e03c8005052d14c6b468adf101d137e21d8e4488ab065c2dd433380f219ec19983e907de29dc63b43338bf6092c38e87230d7201e400292511b2a0ccc36d88230587185c1ae82c308a912b625c86190651126e302851308b912561098e1c8927147c93f448f806e145493f44738c02594ca7c893c88bf27f453b43858a761ffc308411b80960e14a7194c90236117a22ccecd058f493494393068237192450f83852992538c02582c7135e448c08d42c7992659744d686030c92287c1c294c929c6012c14c845902364a041634459a9c60a641f794c90972470493081bf132606921c2c04b018211cc23c83850c924fbc50f809d058e31d21c2c0c12722347208dc00f070a473400b8b870cae489c56b80e9077a01e453181ab069e0d9c5bb810508b2046c3e788bd0ed21ba4a5f8b7e88b315f4983438580960e1422c94e308bf47ac5178a2288b34e440604385870a06ec920864927de457a1c2d26129c659743248a1f192626b430083852782327c1f4838706fe489c02594eb130a38321c2d4e307d20a649308385244e4704771444fa3a238aa224ca3121fa3e6221ec1210c6218d450740b3836602ca1fdc77f07f61d0c3a089e487f7021c3bf43b5805251244d9435b9a264dec5f7433393aa2f2215bc2c112fa005a154c3df1de909a610f824a82774894a15813a83bb30fc72341d981ee594a0a9c12d25b905060ea80250396336200bc0171599048e38493a081bb0e0c1ee401783ba294c06e9319002d03760ee95b114a5005e0ee8a5300f22d245a587a70282048c06e8b3903b22d140838b430aaa005c5a0809728322c9c3148764802f2d0c0ee8a5300f22d240a0801703b22d140a99263285a4ba42be845107d21b8c0a98725132210043998571072e49cc5a388cf095a) (ReplayFast.packedGroup 6 0x80612a8cba83ff13bc6fc4109860a0bc41838f3e81974da441c88bd107e20d43f088370f5206b41f085ad1a061ce448a930b2c0e238490d8027081a013c90886c901962c44451885310ce0de4258809312d214b408488970f5a1a2c4e041fb80f230d44eb8ed683b7050c1af80e9133224b20dbc4a5095231520d1c4a5187506860d581550fba1f7c3e887c71dba04720cec0290be60d6a050cb3500ce2e1204ecf531e7a1a947a84099845a0e340cd845480fb000c03c819d048e19846cd809d1936068403c82470cc2366c0ce8c9b033e02841098c29013a091c3308d9b0132028411e809b00f9068602d821480fb01f411d419d801e37fc12386611b36171c2e7809d013208f40e6800f013e067c0ca819b0b0e1174a758035098a23a44e5851509fa09ac070837f127d065e0db836c817702ec0b8c0ef15950136206804f0f61009643895f115a1000e001804d032e519a001c1710346065c1f783e9033a000c0628938800700940ea80030431067600187a30d81000e001807902e21e8c9cd819c800705c401281d50346065c1f783e9018a34d449c9481042a1564393800282e3102467a8c831a720134a2e83011aa1013663b81db02e20fbc1f581a128de01340128201001e31ec2f581fb0cf21114001872503fe33246878d97076a209c4a28143250e52220ffc04d004a0804007860b18f617ac0ff41fb809a0fbc1f581a128de0094100800f0c1631ec2f581fb03ff1a9431588a1113e1fe445288790dc907ee0d0802503aa0fac3d181fb1bee322a0fdc04d0c4e0fbc1f581a128de0094100800f18f617ac3d183e90d7a33246878d9721060ed44138287090a03bc2668dad19d906860268627004a07541f783e902e2086422f8df7050505c60268627004a07541f783e9043a02d4922893881870e8c550404d818601340b881a11a62076c66383ef07d651bc6c9878f1a1635fc4698da0834306840fd81db07de0faca3781ff1ada32bc63d878f19f617e44698d6e83ff07fc143868112a907fe922802503aa065c1f782870db60ffc1c8821483f7068413f81db80c2255a0d0c977033b0fbc01281d507d2068422f4171809a030c63d83eb07de34fc691946f1a8e05c49ae87af047e353c654863b0be209bc1f583e90f1e33d41da8f19076e0eaa0b8c1710dbe06746fb8286833b34fc0b88d3b19060bc469c417182e237dc1ae81da82e3091c0b881ff03b505c61f783eb28de351c63d81db19ea07ec2fc83b4809b013411080c3004a07541f58197033a0fbc1f481db086201840b8827f002e07fc145845f17822f0c1ce8d73248a068631b9082809b068411080c318f60fac1f486df0f1e10c413f82591a9a34fc67a8ca91a9e1b6c2fc85211f1201343fb87bd26da050c2cc84a91a91096636f802507d6065c0ce83ef07d20a2c5e08bc304b20e741cf80171dd62f3212cc6df07de0fa46b98d77248a1b6c84141a18cae030c11083210dbe096414280e318f600941f583ef0f1e0fb41458bc10342210c6578371195506861f583ef004a0a2c5e083e9178617c401585c3034233ec1cf835a87db195c061822104b231ec67a85c319510c8632b8221018631ec0cb819d0502076c4e3806102e2005c0d081ff923e334a0d0c02507d60fbc1f4828b0fe62f0c5e091e5073a1fc443c8cfa81872564061851d0342065c1f783e903b6018492286b50f4207fc33d88c307221a043f48321288a0fb4294948087db076c63d841b196e253c7c480b108fd0c861f783e9153e0fb454588c303b601840078c7b07d6065c3678321028623e42fc88270dd20ed42378d988fd31e8435a867b191a076c0309245000a003c63d83ed07de0fa449c88c315160e441908671104e1c844f280030da633823d0c6b503b601841f583ef050651bc0ed879d80c21202372d2111a011ad60ed8061248a0fbc1f490830f4600940ea963b08bd1476061840999a610246468d51062e33d2204cd3905fe33d2061c9590a3a0fbc0cb81a10d6a353c0ff8d230dbe32a463d8cf50bf21e3c01580c303a61fdc3de898f02861b6c6418d3907d60fa41ea83d908120bcc1c887791bf51ad663d89590a3a33d42fc878f0dbe32a401580c303a61fd445280e307d60fbc1f485c31a4651bc6a383b5289e53022e1c5f90056074c3fb884924e21fd445287bd0fe247947c486e5131d147636f879d07d60fbc1f4851d0b8615f435a86db0efe578c1eb46db8db6012235ac6df248a0fa43d0879d1982170c2be83eb07de1ad41c895e28d6b0fa436f924507de1ad449c4321804a33dc1908cf88b87147436f8c830b8632ac65083011995170e28e8c830b8610246848dbb0602357a204c3eb07d210222e1cc7b0a3a1e3c00786df1372170c639800f104e13346d645c38f3a0fac3d187a107de0fa43f4877f1a12050c1eb83b5050651bc6c7451d801e1b7c63d802507d61e8c1f7851d0b86256c68488790fe21fdc8f287bd12da36e43f98dab1a5d25b60d083eb032e0fbc1f481ff0ef234bc1ec8143131d256e63d878f001e256c413872307da0fa467c86b506a5256e63d84e30e42000a4accc7b1a9a003c4ac8c831ac2256c64e8db51a161e3c41384e300061c941798d6a92b7342c6de895919060c046b049599a1633a44ac8dbd191a0bfc6b049599a160c5c67441498292005a2e1c5c312af)) (q (ReplayFast.packedGroup 6 0x16e120823928322e440dd805b2caa2f1c00781d1080a100c8e68bfd0f1e300c16b8ffc80b70904587823928322e441b08079183606ec160806129a2101420180bd1f6e2ff40bd809f0136448c60987270e3a4a2c343854d182e016ca3e83c1183a3e0c601405b847206ec20194d104822f1c44c805b23510b061208b0f16a203a407c8239283237041208b0f16a203a407c8b9101062f1c0078904855714842cc4241a48208e660582ab17c250045b080f929260ee416e8de484370e8c61341eb911607ac07fc72101fd080e31785b481ff08e4a1181eb083e4c6400292f90b424d2c37a86ed28ba11742118009001622b412082ad1402222c38582c102de16e40c8819501fe119c4ec8c810cc2136c4a6821b0406248c4208b2b165a0e64ae642c18d021684241424183d61c9444542398b4208e40f585b50e42168433b9319000a1b04b28868f0d1a213a11cc88b03d61c940f585a10472126c2da423983d6517412082390ef21dbc97c888b0a26136c02591a92b1e377a121c8d519ba178c4e18654848307ac11c876f1116136c11c888b03d6107c98c864d0ede00141da80091ba6090211cc1eb083e168411c813d0f0a1d0c3a3824300120ed414884228473107c98c800525f216849a583e5073a1e1433784790b720b040c98195002e08541948239051e2b0453189f324ed0e761f281eb083e4c6400292f90b424d2c3cd85c70e8e1d144cf82a3138e420c00b8215049612b42898b7f16f22dec5c1839d0f410f960f59319000a16841f2878511aa19bc4f743e583d6107c98c80050b424d2c2e3899f0c320f9401b8035043e532414243e5883e4c64002899f0c3209a41da81ea851f012c8f5908283d707ac266841f0846002c265828f0d02508c0be83e4851f132c0f584cd083e1684211800b25f24d2c5d9846b0cee04f42dc885503220a3caed87ea899707ac26685a125f203e426c43f589960fd42698df88c9f2294909447f945621821f2d2f90b424d2c23f828f29f61a041ea41c18c9e3bc418081c08453228c8f282291c5907ae20f9319000a4be42d0934b07ca039c22e84230012002c33e87870efe514448587430e8e11341ea9313032650840f587fe8cfb039c97c80f90f590f962d083e50cfa107c98c800525f216849a5845d01f2108c00487ad0f0e1dfc48587430e8e05fc1ea87ff029e24c43188c568f5b107c21180070cfa16849a593190d0211ac54085b50b72157c0ca827d0bba331233ecbdf18a117760db8c4e89b349ac6fc88691be5132e1fa8f091bf213647e3441f8cfa1684302877f0f0e107c2ee84cb09051e9697c80f88f470ce40bf44cb8cfa1684302877f0f0e107c2ee934b0e8e4be41ea817d1a4e34a43d193fe883f4d2c33e85a10c0a1e1c3bf874725f20f542ff948528a205f420f9319050611b42da85b9032a47ac24e80f90c0a17fc26589390432087c75f8cda8997181426580f91bbe243c0db8e46899703e466d84cb1c911e8e2ff860508263bfa3d0c581216d16f60748de488b7116c2de4003800623d23c7c0031239036600180d880b7000c02d470b80061c2a2b6c0030ad91d9600187d48dcf000c3b2452f800614ba239c00308e5190e0018642852f000c14b42c380060b0a02bc00300ad1b960018f14867f000c19f46df80062ada36dc00312a51b3e0018d5c8d3f000c34f46b580063bb2042c00301091a2e00188b28ccf000c710466180063a822c4c0030b11151600185448c77000c6e2462b800622c2305c00319dd15be001856e8bf3000c44045eb8006385a2e7c0031b3d173600185cc8b8f000c6a145c3800632fa0b7c00302dd0b1600182c48b5b000c37342e580060b922ccc003140d161e001893c8a5b000c4c245298006284a290c003236104c60018130808b000c022451d800627fa278c00313e9136e00189908977000cb4e44b18006365223fc0031b5d117e001866688ab000c3fd444d80065272029c00300a510c6001968a8837000cb34441780064052206c0032961102600193f687ff000c92843ed800626821f5c00323fd0b8e00191f2856b000c3d241a5800606920d1c6c300f218dc91191fb07da0fac17187270e4657242da81a3148629642d084b315662aac2ac80eb09b636b46f841a3894a2c3460484b3056a068c2ac8e4a87db1b0c3138637244618cc31691fb0d7e0fb4346964907fe27dc0048035006e23f40ee8b7b15ba1f4caea8b2c87ff18dc3168633016a1c9c4c5818307df362c1b643ed80f22274a8881f11036001c4fb83ed07de2eac5b28bae87df58c415a882b1d4a109c60443ed951e2aa45568983084e1132171c079000a1b0c31986bf13561a348fd862d244618dc47783eb065222742a481f10daa566c17180070e5a27dc2b080fb1d32068c55543eb94d612945d543e998ca319c623827516d90f86001829b13fd07fe27881fe876b144c9ad43ab861a37e21cfc1af01710e6e0018416871b0e6c00b8bd91e35095e12b8eb486f3058cb16898a86e306a4a63435d8b6e166c2d180f8869300241a4435b8e5e18d445a434980323222190c55d0e0e1f92178c2d51e990a2e00582df06890a16130897d069102661c7809908ad09fe27484eb1bf109ae00185fb0e2a18c46ca89ef0b9909667458e83086e3a0211ec3cb14c224e2011d39d0976008a11dc0b51271) (q (ReplayFast.packedGroup 6 0x298c39385610abe59d45bf8b8110fa2df20f6c05d0271074609c926126960f7209cc13900f2494c78e4139a99229dc181804b0d8218b491189e10092249c22f89870c8a26bc2328531058a5a3c6148ecd03260f6c1c685b908ea25ea00ec555003903760e8829e8147028c19495212245028e93081f700ba028c93e923b0972092c0ca872101ba22fa051c1f724c20ff40f680a300ba04e20f6c17f07020aaa051c1f723a2017439180a282f71c642a686ed0de6270a06ec2d916e21664b4f81ec81471c94262405d83ee05ec0519123059e082c06e84b924c2474402583fd00ba328c3d994e280bb12841e2805d25a607bc294838912c90176329805d070e0aaa06ec20b0096028c38485df06ce3d347c096b10a9a49f406e420b8146100c1b3820a880705ec0fb80a3224612842b48403079e23541e08da6880705ec051912303ee47442b486992d52100a2b4c1f70146448c0bd8cb103dd0b3e051967502f5028e913876502f607dc1b382cf1962028a167c92723f5028e0fb8c9b059e0f2ca71800502f615a42ff8d9d0bc2028c23689408ecb012c0bd869d0d221e7c0fb917f079615a420083290782413c2a4801305d915a60fb83670e4e4a2470f81dd088215a2265c71502de132a167c17b013e48ca0bdc76502f65a6436142c7858e0eac61e42c79c0652a46ec417b8f625074163922702f61c9c16787cb03f337640fc8dda8f975a8c24a8436859f0b3c3d8941d297e2622167d22702f61c8c0fb83cb06ce1ec416787cb24ae0f041748cda8f97489c3d8941d0f96243a0bdc7b1283a1f4c0bd94bf1a820e720bdd123244e0d9c3d881f70376020c0bd47d38f62507416347cba4c20ff494947b1a44e0d9c025924d260e4984392852d2a9e05fc66d476583ee1ec43e5804b0236489c92681bf0e3e1d923e5c7b1244e1ef660893068f6319ec0258927244d1ebe71d8ea28f5b258c1a947a1820e557a3b6c107035e1db2053ca6524e900f624e80a700791e3e4ef845e8edb12943e5403981f200e22d5c76d18f903f697c80fc8aff147c01b86d526aa16ac2bf477b801e237215bc3df056d1ade35b8c408ee32fb414147118f261b4caac470d8a7a2b2c0778ae089cf18447b584e7218907ee0fd8b3088b7115c1ef95a88003000422d470b87b230341ef4437886e37c20a4c00f050e05e40a4467d90ce204a1e8c3d1046d1156606845487570c2c1d544379bce10dc6f446618ee224648d744618bea49b200ac015000e17fc30b842314fe040423088b4859b2dbcaee40c3872e11f419d9537059e0b34061447da9924d9449c433b86762cb41d18ba286770ebc74f42df80320b7c12241cf86760d0c10a40598ef201643bd92e880b307ac02c877b090d016636a92f90cfa0f2448c82eb0ede073c02c86f317f5016637986610dea1b5497c867d07922464175837f0ef61dbc0e796b113b2270c23e80591a1a186c40d89f08cc31bd433046a79c86209c6ff468f91aa07c233ec1eb0daa0bb400c877b1f160ba40e7847d0ede5ac44ec8d0c8ce7102c4b983112c4519a603c800513550086144802113851986302845c83f71a9c0fd465d8d4e4992057c6a7015d063e353818e8b5b1a9c460454d8ede0ad2039c54d00e6400a2a6c031005a3daa1a2c8e50689148694c89b686070084007830283ff2b0c388893703fe3f32278c6930e1a535c05a42c988f20b2226cc36910c10b26164867b13621b02269c33912c90b2603c80050c6e18b402486b908f21c9c38d881509622c8416280b5059247ac2a444cb8bfa10c42f144ad8c0219bc27885e288d710344f744678e42012220fc5c707cb53e426d43ad8b2604dc0dc81728753157c08040c3818629621a8cc9512620a2402d41fb81d22e94aff8b9c818b2bf4062800f178e0d440fd8b91186a50745a880f901d20e7663f8df483f7031402d952703f652021a8c0c500b60604a9380c5001e2f1c02d8181283a2d441a88c1d077a03e457e80e91bca0f046018a91172232f46388de3015e0d9c0828bfc86a3016c0628181001e2f1c5488271079e0dac1d48b91059e306a0c0cc350c6e5202062cafd018a06041af8c0a83030314a938cbd1721032e0c5839e818b031460580cb0302016c548809315fa06bc5ac8c1705bb157c926418180b6129454840cb818a302c0df8afd00b62a44609934b28e630742dd8ecd260e30642af8b510afa04b460b81810f9e1f6cb448bc71c8e12a460d86912735031602d8a9115fa06bc1f880c507e620ec41f87d10f9220d40c08c170abe032c92c8c130abe5724445947316a21d8460e8c19058312acb0340cb80b62a4425484a51826222c065424187220a1a11cc9e524e9074633986690b59032e60e8c0b1836016c5488ecd28e607ec5a88c1904ea160c03380ca818b0ec41d78c1d25f22d4204dc451260101f603e80c480b7494c02d408f86be0d44582407f875e0eb400b405b8136016c1f8807900fe362460d8afd03620d7cae0883f10c6023a04dc07f072e016c1f880791b120ebc8dd8b5080ff074404d8bc700b608e45a8807f0762307211cc1d1075e016a0e8c05b15fa06c403c8c1b25f620fc431809b178e023e03c8c1b285a020cb02855f2826023c60b92ed1825026e02d807918361eac57e81b101364bec41c88bd25d234f498c857d1832197460e409b875a) (ReplayFast.packedGroup 6 0x1c8c02b40dd817e046c01b821f0432037492980570e4a142c754876681bb02fc0798459006e03742a8967908b5037608d821f06d208640ea834f001e02fc079801708b200dc00680e3059e0bf4154804b01ba2c6426a86fd06e204149b342fd8ac202fa167c51d03a2158410540bf88b2012c08d800f0016038c167834f017e15cc39280f925f21624296873305fa14745768a3b15e22bdca1c81b30dd20ec432b899485fb012c08d84d906d208640ea8551069e003c2c681b10a862f54082811f0f9a0bf440f833718991636007854317cd162608d86370992150c28e4573ab9203e205fc2cf023600cc05f925300ae03e40da92f918fa1c8c34542cf859e046c10f8637042a116401b8033000e030484181e11cca262c2b4c40307510b3e01980c10236087c10a863708b2012c01b8033001a002484182cf08be4b4c2b9885c8a971c1439743a78c6218aa15fcbb307bd0a5e30286d50cd101be736829700de372c1648e7d057e09dc7358e03074e3b4a15fce2d052e01bc6e58e6d0be2091c3508cbb115221241d382bf16350e9e39089511ced0afe7368e7f0fde13bc27a8e792c2a378a14bc637023638fa037c06f0cf64e8a037c079000a018403784011cd60a1c33683a71c660a5c4c3854a80df02d403082790f3a489c13c806f0c6e017c32985692512305415f85fd00e915a6349822d272a0f622a3c6ef0b4a0faa2a1cecd015b003c00b80e9077a046c3aa952707be379407c80ad2b6203a41de8a7d06be4d3c3d4883f0fc2018c5428509150609762ab80aa815b2dc43aa83df015a4e9c12e454181d2005a26ac00f09aa29e228ec00f29fe2bd227dc5c313dd06ee0dd9226859f0b3c9ee845e89ab2f3c1688bd28993003c58441bba65a06ea262c05d1bbd128609593ce83770d9c05181bb283201e45c2811b264e2df42518e46837703042508679037601f2250c1bb094201f48d444a1818211e4007807928322492142c2870509124e6f295cd06160bd4809445d8daa016437d4417806e124a042c51b2899010627d928f0ba21504a2b804101090d96390821e84af095c73943418ed60ad2184c0490d721e3a183d58f01f2378a0ccc309060e37e208bc1ef0529043e3b1929a81c3038408780130032002c0e587210e2a100cac180bd817a39da070c10f00de17f4009968d0c3207d400581cb08461c5437783e10a0e12bc25084b102de270c0cd865501c2299468b410f917e043c009968d03ee002c08b81338bfe27da08bc00f1c06209c736410f821e378c09985ff022d04ce08784cd1bc6002c21181179d86037c0e0410f802617f4266861903ea002c03781cb021e270c08b8721080613541f5966d0c2a162208bc5fd0845043e26685fd00161b4c211872109a902f6a2a899680df01bc33181930682010c0cf85cf022e157c17586d912861cb2037c10f0e42043c2fe84c50326067c03780bd0c6e198c0cc861906ca505c22e84c91bc6192c812851d0266163420b8d35022a1782099c19f032606640058019084623fc099451d8cc6043c1b284c91bc6265c81244c98cc6033c4628eae88bb13140c9810f0c6e067c331806f06ca505c05e845d0c9642a406788c5132d1176025851d051d0d96021861928aa150c9008402821f198c03ac5471c0501be331806f0382033c2b4406f8cc601bc0678de3001618640c9819f03320064099810f0bfa1c849ce84a1204a11744cb4071921e524c16883c280df131431b80430cc6067c0c981990c32072ca0b807100ea192c025862b094201bc20b40759ba24884a9488b90dea23444f68e6a80df378c325866500de0d92038c4c5032618dc30c94170e42010c3318199039601c403a95291bc6192c2c68d35082e132408a87970bc3155c562458d8e4217f4021819f03c2269c08b84030da61e4a2b4c1c124422722298c6190d2658ac49944c5898a198c70144c5898a186402181f30682198c29885690fae378a2b4c619008607cc08693170cc63744390820b07c2092cb1582828a631864262804303e60d0433181a50381131630c804303e60d04331854700864c5c0cf84a18bfa0f84377802123d5069676680f882b305640b081a488cb157cae4441180623b12017c02f005a381a12fc7af1d7905d62cb825f02ea1042226d53501f23792202c28702360a12201d46307c227e21eeccc51fb64164352831723350f1615a838308990e26009928c870f0c441898df887030c343074303a7fe335a167ca6508bd0aae9ce82148117022c141420ba59207be024922283a3003ca694139812202e496b9372825f2c9465d411b801e012c09c81ef0d42017456b812f037e489c9308405069e0e5c5bb810503a247341e2801702362e1c0d480e9023e1f3c3ed8063170648a438f871d0b6e3f3c2c68dac83a304e402e800f037e10145bb9261072e489c1a78ad700962de425d82d703a24be42cf8b8716fe03b43748a0d1cd22e0c3928820825f04e402e800f0aa2092c1b38b7704162de456b81bf24c216dc1cb857d05562e0c09793d110621f849ed95c9002d0aae2c986b307b9082e09c805d001e15441258ad703de012c8e68017035203a40df92610b6e0f145c387a704162e0c914858d0e322dfc07c829f8dd237e2105cb87025a1ce462c859b16fd07be09c924d001e07b409c8b852d4e2dd49138ad700f2))))) (q (q (q (ReplayFast.packedGroup 6 0xbc61e780e907822e9c5de81bf067e29cc0d585b70afa57a485c82f1173d0cfe19f81bb17610cfea168561176e06f427985b91d9a13fc989858f166a2ef45dd812d067d0cce2819368864358f472741e9800e00440f489da859b0b343af430fa79a028a166c2cd14bd0c1e8da8c0505722a92160c00d24fd09162eb82e1048909d608d8e4084731c942da42098e921d3411c41a982561cec32e41718d4a003c05641538be608220a5c53d02e104fe215842d0ba20e2208ac60110ea1a0a051c0a317ea2bd408380ad1d9a005c08a934b08b22f9208acbf915ea028c5fa80ad002e04545f2897102962fdca398d3d027d052e3d480ad15ea06a41fc8839117a20fc41a87e1107621dc0518bf5025a160c47084492c0e05443718bf10956038c4a5411582962fdc08a94bf17e1052e57a80a317ea02b448b9473027f2a1c1be8bea822b2bd40518bf50e720cca051caf508ca005c0d4813f17f2028c5f28971022a2f4c1ac814b0cd62fc20a5c153015a4da441f883504ea160c681930b00c2195c2288342822b04fc5fc8017015a028c5f29369107e20d408a82c10aba0c840a542c1827e028c4b883df0899028e91383670146489a0a9c50917ed028e1b580a2829748041608bf68147028c5c2413f827e156cb3c413f802e02b45f8813f17a60d549a58be506e6157c4538bf6827f04fc03f934b17c904fe9a5844d0e262fc400b81a9015a2f941ea835f07e61d1c1b9883f056a2fdc4318685027e4e5c2289319150e51cc5f58093094a1232056c11b015a2bd41b487092a4e012c9d09083163a2fd42ab8be506be150c73b8bf90ac24be418340ad82360c3c97c80ad24c22f9457a807f089a1bd40a540ad823655541cb830f25f2005c056834f00960fc40d683d50e8e0ad428e857d0b3a16445f88bf701de24543ec87db10fe20e41fb878902a61c1c5fa451d815a012c28bc52d0b690c3e5fc854315e902b657a830f244e2f945e98359060e145c5fa83a90dea02b45fc4517a44e2f941ac85570ac239da187caf525f2150c5fc42f59c8e0a0c08d41c183820bd4186830e833306643ae450b93ba1cba05dc53d0175068603381a08a0b2b1c0624503a3024c2a224c1530f22112227fd32d023513ee72882071c25057e0b5815f0b7113ae2ec824a84cf281413344d9a80e1a7a0b4c28102d20a0a26bd34b17650e061c087e689a3134428e44a187461282031c3bd00c5074626881d0889315543d0437d8aae1db2100c5f3040107160e2837c8333066422444d580625862145c0190515036627f80d889a3494c714437583d60dd20f6c1f703d9120e36b8544818b016c062445b9c2a12e222cc35f10190cce2aa8332889f0d3c49143ff839a1b6a06cc19f01b10dc60e686ce861f0bdc1878f3e85eb37e473482f503810d0e2cd8482867f4da41db93870ad501f603e80c0866f217c501425192f205e41288016860b0f5c97c83d485fb17dc2f9919a859f193c3fa42a59cee13ac6f142918a0634b213cc30b060a379212cc4d721ca43ac26890c6841b1c9cb14420b946a23da0e3d5c9116a03e2080c4b3034903c6326865107fd02fe5348ba305a22e9a05ec19f1435003601b800d017a37dc019800d017e02f401b8009000e0a1c243954f02da4934141828701e23034116810102c639941098b0a8203071c73240f18e7e121c1ec82450b2a1dd419f400da44e003405f80370066002c00380f1020202d41a1820b262e14c4333420b82021b0c33d80bc820303c401980c1001a02f401b8939020232cc48189731c5e0c341168d571e0d040600680bd0066002c1e58cd51aaa17ec116829511ad03c601980c1001a02fc01b8007240e03c449c8e651dfe32cc3908f0c81e302f433d80bd00660a1c0068037000e02d42ea81f10416553c243400d843e085430c80bf001a03c4080870901f208342b0835a820302f40198287017e08540f08009050636a410f80f10c32003431a80f92d62158432688b4817f02fc05e80371bee040413c8219017e549c05e803700660034143828301e203e42b0825903ca2c0c27d8ce729dd09e605f8101017a00dc00686370e4618d4318871d072203c407c82792a660fb213cc0f9017e02f401b8033020218dc12083910e3a1c8ca93800d15621c2c1528a6513ca1b842828486817f0404a9380bd006600340038215043e186431a81f501e203e405f8561160619c445a4259a8c61d9a080c101244e00dc05e8df7020202f4019875701f2158405e8033050e04041fe835c82030db412c8101052224e2080c0bd006604041418231045a0a1c13c800d059e03c41ec42cf8ede1bcc6e94279801602f40198101050608b4173835300e909660808037000e0db405a889d2d1a1af2080c36d000e00dc08080b523a25a341a98037222d040601b80bd0722001c12c968d03e6474408087670b8a1744310861d0682145c37d4259852224e401b80bd07220ca412c8e2f05464c8c56d911684b30a4449c8037017a0e4419480f1045a09e419d8bdd04b21cf48fe88ba84b32424390825885234cb405e40f1801a002400380f103490406b46844e817f02fc3d240dd8462225205fc0bd0ac21a0414840bd806e0034003811b0096116405f80dd0c6e279c28e86350c62150c26486f50552267c26a83ff08be04041aa80bc85531c2431a83ec81e7) (ReplayFast.packedGroup 6 0x2541ba86b90e42514423b80b50e4e025603c800513be18b4319804906ea18dc35f86910d1a27bc244884f124211dc35b898b023656841e783ee810301e400289df07d5016e1e49378809b3b340df9417009a312400d8b31197a18a49268e730e4e3ae2026c3f1161e03a4913926106d603e402d804d14dd016e1b3836b069e03e41f88b0f009a377c08d83c103f501360e38dde80373b3400d805b003a0f0c07c84c48037016c00e804d188e006c58f405b8102028c7668b6d0772013455f806703562c7c1e1809500d2016c1aa8c4718564ec406280910dba1f143e187d10fb605540a6857d030a51b42a8811c812b3b3404080a316da0ee458f844d009a2afc033800f007a0dac62381db0afa08e415f40818102549c623408180b63b340408c6700d22c7c7668b6d06d203e41e18c2b075e07646f283c9186d02067668b6d269e20ec3e88b1f01020da461581050bb50206766806981f20f0c6f1404d83764cb4026405b86be2c7a026c06925f201a40da8081009a04dc2cb817700b60a246c480a3163e311c0d88c670d5a0f5c41b880b107e218c41d881d036a020409b859702ee0e5c40080e300b60a2458f8175260650ac98082d518aa0354228835f06321fb4248937304a610d46e74069809a028c58f8c470362016c1448b6d2632319c356883710524d8461b8069142a163c9804069809a016c0518b6d2632319c6238b1f03621ab441b882926c230dc1ef8d04809b500498c8c6516da04b462380a30766016c1448d89163e06c41f38a2518ce0fa435683330b0601a441f88371a061f84405825b25561fb4072804d020602540c7401b86c63b345b680b3003608343e3883d269d006e1b18abf059606cc033820d0f520edc9a7883f107220d445e880518aa51cc63283330b061ce400d80f681670d8c55f82cb036602cc3e3883d075e0fca059cabf059602cc0c58458841b2afc633806717e21a0403085a103d6121a0ecc12b06be06b41d7810505ae0cc41fb87890f16154c25041c780ba0d420b2c54d07b103de19996070aca340a064d049062e466201ececd007a19ec01e8677019203dc01e8637136258ea064c03d01ee18dc647891100f2001430184792c764b2406484b1009611d498385b511f60adca5c823f0012004421183b5041e13f48aa86e080ab0a4c02a403d807a2674974803d807a059413a839082cb059401e87251d290596239803d807a180c0f58475260e317c0ec94f90a2d00f607b836b072200f44459313032a04f4147820c807b0e44b2e8165038e5724209862507be115c01e842b119900f6411803c82cb0e442b68ecd07be059209ac3df037204d20b2c4572c4503de07b868101ee059408d81eb124903de0b280f708e603dc0b2864302360b2438f85cd0c062492164d24d1acd03de0b2839101ee09d623a823881ef059416e87bd01ed059613a84750cf6046c0b2811b2c5109d633d8ecd0cea19dc16e8005260e16e40c882c90f1a244496484d311aa1a3c00893ed0e9609d2164d3070cf63b3433b82c904eb0f6c1c68274859316e40ca91f7032216d498386750cf60b7400287270ac20b24064833710d64fb218ec7951c990b7603c8f0f05b90bc61d0874708ad0b760608479023601e449241658f1a1cf43938164851b0ef42de426b8e861d044f2808682e703e44878de2826b16a40b9813529b9071e02486428133184427390c680f718dc1358715096201ec00289e50da21c8439185fd0132382447592272b9216ec1ec8191072901ee31b85fd04d61c542e6807b013318dc2fe826b0e2a1734996826b0e2a12c409086310e421c8c2fe895f11d657240e38c790c6e124c04c8ee5188109ae31b86810ef20484135410f8c2e043a022c045092e10ca0d0c7090696064c2dc417da3363cc4826863d2315049600e8ecd2a4249342b080f901764c1c2b8840a8143046c6ef8e3d05fe37fa00ec17d034200745d880a1166a168c00e8bb1024a05f42598bb701422cd4374946d0e4a3a4c1e6811b1ca5049657184b3176e04945cf835501422cd40768de312ba2e9c9e5816d85ae395200ec17d15c612cc5db8125173e04141aa80ed07e21ea40a18c4d06da2cd42a88de3283e15f40b6801c824b12cc5db8ae302fa0a34ab38bb102862cd4a05883b0fa20d7c07682dd0aa204920a1c35f0dd203b4a05883b103a0c7441c88bd107e1f843d48585131a050cabd42dd95c605f4ab38bb1281620e445e828d09662edc374941f0aee15ea146c17d03430ef41d283bb166a2e9c7748b84803b05f457184b3176e0cfc53981af116e20e445e883b10ee444c2c98bbb121a1b8c1d4801d177105f657184b3176e2ef497c8b3501d603e40be811b1bbd05f62598ae3176e15645de84b325f203e45718bb7166a03ac0d08bb106be378c340828d07920b742c08bbb02fa1c946f842dd977a4be459a8ba7025606845718bb106be0a341cb93db0fba1f4467f428d83422ec45de92f9166a2b8c25983af089906865de92f901422cd20a1c28d0e6e2ae2050d34b05e2028c5de83bf02360cfc53994bf176e03bc2c280a128da2b8c2a881a081430bc45de94bf176e161405183bf02860cfc53980a101de05543ec887f0b1e2eec96f82dd17710bc69308ae307822e9c1e78bbd067e29cc0d580e905e215442b0855f176e2ee42c2853b09f1)) (q (ReplayFast.packedGroup 6 0xa243f1951106ad00ae0e883171d7a1c8c185802a82fb074407280490d42043c74b811708d205f418b8e0a840348441009092848b19f4451410f83a21064087420f8bda083a119c0492445043e02492230c6e08cc944810f016908ce119810f8e4e18cc31b804923f60bd4240810f131508ce384863301ca18dc02480b504664c5c00880130cce0bd41228668846718dc05a8f232511077612b88ae81cb18dc723811b00f2001402482f5050e039436a85eb13a90396391804911de03940ee87b4842f015c72341d180921b0a0e3c04918b5068601e8777038e358c02a800b0daa0e6c0d082ea838f19bc0508cb28243006432340a18ef204843b5846a809302842da8049038e11d465940a18cf6071c0e88cb303a2085c02a82970141085e36081d1807a18dc390811b03a2347c45f41d18c6e046cb1881c7842e071c0e8803d2d46187c05a8d63000e002c4288054838f07440e382730141085e0e881c7007a085c28996a30169085e0e382170e4218040e88677007a32d463e8d25085e1b0400383b509e1085e0e3872103a200f440741d183a218dc0da41d18d2259d40e3803d08be1914162820b23a2015405a41c780924cf40e3803d0495071e02481c72cea5a8a0e3c03d0092085a084c1eb0966180c02a8d2508ea071c2da40a1807a099a02ac03d12d60704050810909261de423a81d10e6a1b4498385b91d9a064402a41d192d600f40e0851318f10286301803d0142012447d8721038106ee08087b482a7042424940a18142035403c80050c0651744e786c0821304246f1831105f64042050c03d03824cf43608d1906ca0282079d17f0c4903662fb8152810724041418233190d015e92980c100f2003c041811b0096028c0dd81d100ae03cc15b87b301b2128c15f810104ad0afe02b8083001e01e405181bb00960adc3d980d90946046c07987211b920924aef8a56856f015c30b809f837a25d202bc083056e046c10c96a3013e012c24e846d02c6087c08d872500ad0ade041800f00f2028c65984792b710aa61168c252c11041608280af81d20e8c057427f84fe3a8c6f384ed1d350a7e78384f5081509fe13f8dc685270f641c78de484eb2bec0748b4e84e715740c1411186a61e7c088861d089d097e1e48f1084a73f3c7b9424f85be335211fc7070e2108ee3ac831c847313ec76742358096391a10ec03d0e61083e2f3904a83bb0cd468f85b483972c0c1ef41979a3e238c28d85b4822f3a5c08b81dd040a36040fb80d50cc618640e587230bfe00f401b8197113638720cbc0d3067235ec4dd819709b1045e10781f71d2e360410281dd0bfe1c9c08b420f841e36041028ded0e46084e18b8ebc841f07dc7a4820f209208140ee87232512413419c8ee6841f189c6c0420d848a08d41764203aa2208ea0d2d1cb247e1b7a0ccce470236012cb1d413f807a489a00ac0151c621cb206cc00f14d9019626681a480b7133402d80d9040606640eb405ba10604fc54f868101da24e40f5805b0b6e01940ed81930ab248d47c382d715160da46144203827e2a7c49c87210e4a07ac2af821d273a32ca0ccc13f03d62a7a09fc0ed12721ba46fc813f0b6903662af84c7158a12aca408d3503324be406c82cd0dfa120c299834f0e550666080832f290224e454f86e91bf204fe3908725043d03668418101065e001426182b501b215f434081eb28a22764390813f0871036697c8025020212ac2a8832f290234d42af8ac5098e041c0cc811f069e2c8c614819301b207020ccd2f9059a24e484187cd0f9e21cc3ed886f04e6086c27b8a8b03b61b8c1b483c9033107ee6908d3305cd076e1838c01125e0c1c61741cda7de093a0e3c03d058e180c47d41b5807a087a064c0c91f81062e076829e830b32f4570835f175905de4a3827f0f7105d6ab68619126602cc1f6415585de149c026414d82be54a209bd01b05ee4152094c7230055040e31887150e461c840e685eb06b503de23b820281cb18dc3918721016a07bc2a440ad9e7a209c7b5402f805e3d12037c9391c8d01ae6f382ff1cb100ae390806b005616d2035c06b0936148a035c1031ce5013e35480ac805700ac23a80e4805738fc0078e331ce6372c736802b00d6378c03786a10d5239f423781371ce239fc0278129240901be081806e80d738fc7398e6d00d639f435480f700dd01ae71f8e731b9639b4015800f1c6611bc738804f00d61efc425814d0d4204dc73f85f5083a110421a87ef1cee010473741378bf604da0a6c5fb1ce601bc233813780f61c841bc406f9cfe01bc6f183171c0501be0378e6d088210d473b8e6f008214443f7801a80df3b3403741039cda03de39084411ced039671f8e731cfa1aa40078e331b9617fc2348e251ce2378c0138b110be6380a059c5fb0165037638492888167186404a81cb016617fc70e8495121610f423b83c905060374a37889101ca0aa453f85b100121432072d47b19b502ce072939d0166084c1d440e58166084c12f898b06ae072c9f383fb061a0c5c9438de2816702cc9ce94cf14121c1c07282e5155d03963c38471050d02ce04a83cb13161c9c05983c904be0d5c786830d062e35546f140b384be0d5c189897a812b025430c80b301ca01e400286330b42242a072c079000a27bc3468080816701e40028308812b01e400280950f1e) (q (ReplayFast.packedGroup 6 0x58ac1178231045a0a6413b816b057e38740598b03008607043058167090d010e006815902c2010c09841a3812a046c30c962b24c20fcc648828107c20606618831513922f74381800d03d223920b5c0950795049616e82d11659025602492230d860254092805d03460acc16582971d9a12cc0f682a506ca0d8c335412580921a840b581a3024a489a0b5c0490d8612cc766809524460fc415c8391030205ac16e85590b0a1ea42a742b9857200ac02484a5244647ec5c741f1803a0d6c16881f125f201b41d8801d0f560b442a8855f0ac20bd46b4835083e315840b9414d85ba0b3416f812b0f5606b41fb82d706ed013e069814c80671c9c31b8d1f016a07c40198ecd244635ec02741f18c6e347c05a8619089a1afc349947f03e1113668f89a8882325bc723402f882213540174449a9262d746f2417785de48d40bb406fabe6546a002c00513c5014e029806e8243014c090420d800a0832158c05305610556029815483b7014c0ed405b80a6016a220c0050a1505ce0298172809b014c026426b800a09aa104c005041110f60298660822b001408a430f80a60c3a1d3c005074d02fe02980be886b00142a3443380a61322053c005014d10b60298c3880e3014c038442b800a132a1fdc053281d05ee002817a8187014c06143f380a611f2121c00504850606029818087df001423f428f80a60a3a1f6c00509590fa602985dc804b014c012423d80a608f21f3c0530ed101b6029806c87b7001437343d7800a2c4a1eac0531645088e0028222879b014c5c543bf80a633021ddc053153d0ece0298d2a874b014c5cb43a1800a1d42046c05301190e5602989188723014c457438f80a636ca1c6c00518d90e2600286f886f300144df437580a6243a1b9c05321050d960298ca686b7014c4944359800a19fa1abc00513c90d2e00284ae868b001430a4343800a277219fc00513b10cde0298a808667014c49c433180a65202197c0531a690cae00285a4863b00143784319800a266a186c053148d0c260298a4c860f014c54642fd80a623c217dc05311d90bd60298a7085bf014c53342dd80a62942166c05314d50b260298a3a858b014c52042bf800a178a15bc05315290a960298a54852f014c54c427380a62a3a136c053157509960298a44849b014c527423780a62ad2113c05314b5085e0298a9c8427014c555420580a62a8a100c053147107be0298a9283db014c51e41bd80a629220d2c053147d05ae0298a7481fb014c54d40c180a628da04fc0531591021e0298a9680fb014c521407980a6292a002c0530009007e384801e80af253415a4053a5d20304029805708ee58a2029c32b01fa014c311809e80a705ac04380530e36087a029c16b265a03040de85b908f6015c4838b1d2b62021c07e821700f2087ca7381a5264e2b9c03e872100a630a478584c71ee200cc1a2416bab26030423b898a810f03f40de91cb247e233c294863b0c3a56c42dc85ab010d03f607e94e712c503f610a80c100ae06f42dc932d08f6489c03e89f31c7d037647792230a91013e06e85488063381474381ef009e3a0401882011d2203f473587231d2605ac7468461108a22943bd8e4082d707bc07e8e6b0e463a4c0b58eb304023a446e6820510961fe446d8e41050e07b2102c1ef009e3a0474382011d2203f473587231d260c5c6f28dcd088249c44bd8e8b09ba14e4744416b83de013c7408e8704023a4407e8e6b0e463a4c2388e8500620c5c6f2803302d608144b08e40840b13a426e8e8b23ba3a22100c03d1cd603f60278e8103de3a1c1868e930e421104745404f840203f46e681ef1d0e09b40278e9301820812027c6570e421c8c720828709d6013a102c205062e3792102c65701fa0a1c0f786e3006e03f46e6826d0cae0814109964f0a363a343ac8ef71511084e9aa8eb2840b347cae440fd88f23a444a48e871c821aa42f981ef08ee11b47468e85242222a444782051d261c8c73580fd06163792102c3171bca347c06a824d1d121594b5d41ef840a3a1cb118227093607bc7494205840a588c0848286840b0744747962302123a440b88e408407074400e420182123a420f7c317060237942478e5681fb381401b85ff05e60c3472b8e930daa034c28f80fd0df5077604a81d0833301248fd417d8aaa4a4209cc4691ce1023e0478b0f06aa308a043c0872d61043e116860a81cb114409c402b83de043c0cc81ef03a2012462d8101005601e439180e50c5e10040be4199820200ac0e88199048e3a5c0ee882703de1c8c3908279054907be080802b06f50776024904b005607440248c5b00f2077439187210802391c0f7820329d1077674b81010332091c35081dd209a08043ad90e912550806015902e83bb3a5c0808d531e9105f672381ef03b9043e0e88723040900ae70581d100560394087821302f900ae0248ebb0402382c0cc827700563adc71a803103a2066412386a10c7e329413284e31d7a1c8475a4201805616d408b8e97033209dc01581d1048e0124390966b08da13f40be8201105e412a100c199048e012435082fd046e1fc43fa8867114a08048c4919b232a204c8c7417d809206640808807022e00ac12386a11f7e3d247e188651bf100ae01581011bd900ae024819918b6091c350817d04ee11dc2388e970056412c8218ff10ffa) (ReplayFast.packedGroup 6 0xbc00f80230ece011402a8623065a0dc407c4055812a00e4021803d004601140618719005e007c3b3800d02360d241c48055031248c4679405582360a8c116816500610116017801f0ece015401786251792007c3b393c12d624742011c00d0236011434e93c125a602a411780f90046127a022c043007200bc00f836d05b24804157898a807300bc00f8043012a046ca0e80390e461c7493083fd00e2184c0558155001a2dc406882e30712011404640ab80e21a7401c8613008649841fe8723012a046c9b1941d005e007c04e80ab011a02bc02681ff0ade4a2a057c4b70d6a14aa055c0710d3a010c01c926107fa00bc04a83cb2526587c046409d801a4712038c04306ce00e4038808d805e007c021926107fa017408d941d06ba4a4c05d843680e3474430b93c112fd00e6021836702364d8ca0e802f003e1d9c8e888ab2782015438c8071011a0ad421882a70546325c5698753033e09dc25f87e5007227a2046c043005e007c3b3836723a24f0402a81892c261b4c3b391d1278251b40df85ae80e300bc00f8eff0ecd01563948bc90c4a1c1c290402f823600bca0e809500861c7c392856106da0d6c97c806d007a046c1a8818b001a0b040af816901f602f42048286805f010c3928727003e3c14017855d1dfe1eea017c04300aa046c9b18095003e0174782802f003a1c9c39285df07e200f42f4834f0512003c02680bb1bf2027437481d3070e1fd46f28817079e0b4c5728ba11752041459b4055812a015400e81251e0a02541ad809500861c9c00f8f030ac20d44075843880ab010c1b680430e4e1c94782845a803f010c02a801f00e2023439387250d2a116a046c095008601541b3808d09660d42046c071003e010c02a8367012a0d6c384803d0236133407680f9073a07e439185b5031611dc0ba806c80e3007c021805506ce025497c859f00da0d4437495c90e4e1c94365401f808601541b3809506b61c2401e811b03d601b4038859f03720d44ae4872503160034247801f28fe05a405e833c80e307ac04a801d008601541b3835b011a15442ab807124024f244898d9d0825023604a804300aa0d9c1ad801d024a03a408d81eb007a2c0c2368061004a030c03687a7069e023440d885900e2041c055811f25ce0b345d587cd030e24d4358408d9b3a3c0c01e8d671006094a02ac0550bfe023404a95b6811b025402180550bfe259c02180550e4e17941534071975e0b4417a405580e20152045c6cb047608e2038c043007a025408d941d00ba007492686951fb6158405d405586da010e08d808b015e010c038808d0dee144c05f808d00e202bc289850700aa480477f408d808602bc045811b00e21bbc37b802109b6023463480be811b010c05780710dde1bdc01084db011602346318352811b010c05780710dde1bdc01084db011639dc73684451cf501c602a80af012a01c41ad835101da02346f1800d24fe03e4a3f80fb25f2033c63e8c2923a20572046c07100aa010c04583530e1207a4631855f0dc901c602a808b247606547818d1918d233aa02ac08b1966010c057808d00e201542cc80070769015604a808b008602bc0468717031a136c34b84b9003a0d2c1bc86051a4a3d34614835b06a2043402a80ed118a3f6a05fcd190e5e289c1188342811b02bc04587670c0a3464038811b011a146405f8231088102fe8f581950c91023630284230a96001c63181f280e302bc045811b115601c422086050ecd01c604a80af0086046c45587170ac206340388605068e489c1ad835106a603b46a28de280e3489c08d80af012a0d6c0388d4b0f5a113c443819f0daa043c15040718116445a021c0af0116046c3cd86d1008622ac1538195033e48ec0388415057e1eb4302911680e3022c93a804327821e6c153819b032a14ba021c08b24ea15840218071015e1b44045811b2d461bec3028101017e341c04640bf812a0d6c1a880ed0871023636884b90df6181407c870d0871010e08d92d3046208b405786d100e21d4c11780a901160234a0e859f012a01b42b38043006212e41d88a0a8087046c13b804307590236913811b25a608b40388095011a0f640184071811649d43cd8799015e025408d92f904e2050437986f5129a47f41ad80710d36352c6f140af82020b1a052c2e705d2004c661408ba44e046c04588ab012a0294057879f0c2602fc2fe834706960d4c07c80711bc502fe057813114fd02be04a835b014a022c08d82a3054e0884116819f12c61eb4194801d067602fc092814d015e0b44abf4131814a3c1416340a5812a046c04582a906b602941b08adb0f5a113c4438130814b06e404a811b01160aa405288f712c604c60cf83cb0c150296098809525f201b408d808b05524f040ac82a305421a1430980a5085e0ca400e80bf03e205843d3873b17320b9c17493c709822eba0b0c09502c10566098811b01160aa404a81590652058605f81f102da2e620acc69f053a12ea098c1310236022c1548a7f05460a9c0cd8195033e22141a9809507960ba403a4131811602542fe823d033e1eb4094408ba44e022c04a870e8117040408d80950c3258ac098828302b201dc0454159812a046c05982948117025408d86192c56068c098808b03820a0c1ec8089137a5a3400983cb05d5022e045811a826302540d1811b0c32)))) (q (q (ReplayFast.packedGroup 6 0x1bb437981eb0132007c02d8767043e0864010871900ad018604c805b80b60cba029d2f90dea03e2026c0d7009a136c445404d8dea013437686f30656008433480c500360cc4029857d00c2084c61d8b0f0122129c03387c110b601a4212837d1886157c42b4067809a0e7c10940618dea013497c80530afa009437986ed0656006406b878500b20e5c01086690662006c062879f0f560fe441b880b00c2089c11b830d25a21fb41af81d5044205cc39285b70322064cb43834d040a076410b40618dea013497c80530afa009407c86f30dda0cac00c80d70f0a0e5c334802100ce031400d80910afa07ac0db82bb287e189c0308147090a186c21c40678de61bb4195801901ae014c2be8785072e1bd4334801b25f201fa029c08100a61bd402686ed0de600843348331003603141958067042630ec0d58091094e034405b8b170f8204ac096885b185a311463585910135034637a86ed0de619a400d804d00ce084c1958c3b094e02040d580210662031400c80610b4207ac072848480cf020402986f5009a1bb437980210cd20cc400d80c506564be40d692fd107e20dc3f0880b00ce08dc3f6822101f20dd46f281512562016409396870409019e04080530dea1bb4379866900360134010833125fa20fc3f087ab06560344033923902ae10b2033c06717d2508c619821b1629034697e81ad2861020602986f5009a1bb4379866900360cac97c822716c201fe4738b6680a71bd402692f900a62d84068942300fd014e37a804d0dda1bcc33492f9075e0ee45ae942300a5001637686f30cd2020400240d78e8e1dbc37a804d25f2035c0688030809b077402640d781f21122068c399075e2d6a067c6050a261bea061c049027902fe1b48122800b012400240b38bfa02ca05ec049190902ee02486ba8157189c1ee40a182f2202204ec25b025d01d656c8074812b09540ce408f8bfa10d2034c0c5268a30ea02ac1910ae9014e0268be0808f014c023803d0085014e023801900e20124390809d0d3a04fc0da8052808f00f49138ecd00e20154390810919661804024803d0ac2011c38b81df18fa04041a389030816025404740559d9a042400c8071007a15842af80f900aa12a41c7817306ea0eac0178df905263794384826305ee0a2c2fd8e01078a0b84195405581f2012401e801b00d20f0c1d58df905ee380426388c6803300640248055021201c42b08ecd0abe04040558721014102ae1f480951bf21ba404fc0ab013e129463040ab8952128c136409595aa12a41ba4055a5f2042403885a10d024c4c0c88055087a03e45b8850113450156989819500aa00f441286810092070418a8095051e22fa02ac03d25f2042403886010ef21ddc3b585b9032647f434081530daa0fb4337839b015601545f9831d039a036a04ac77d06fe07ac4264019803200f404a8043015f18043bc80ba8033006405e86030bf602bc0248c932cba025405f82eb002610bc65940bf817a180c2fd803d0c3e32ca05ec0bd00e202fc47d837a817f02bc0248c93012a594c6ad8393007a01c430f856d1965006605780950b4202fc3a0874705da355400c8d6504a24be41ca40bf8f0602f6057809500e2012436a85c7017a0fb402a8513046a02ae05e866f25f202ac02485c70c0204541f7813b024102f602485c70c020f9403840bb80e2158469240af82020254038803d14ae1c8436a86730a261a0465a40ab80e21b542878ccc8153158403840a198fa55a204ac03d037501560d0805480e304fc05085fb008a01c4024803d015629fc39683a90e061c144d680af001e0dcc04a8af3015102be050803d008a0ea4024872d0e0a58ac15585fb0e0626b422580ab027e01c41eb95c90212118c22b8f168157011401e872d0e061c141ac40a99cee0e0409b40a1843a011602286810092028403d962b096631f2050c03d1a32027621884b3196902568f58195252501c6038809505d61b64ada803d0e5902560389225007a002c06980950142493410f80e100f6252c6b1809c8143025400980712d1a00f4161409d85de023a04ac10902c6035c0098071244a00f404a8eaf1972515204ac071012a49341a94095807a0852038c03d18c600f42fd87090e5a12c436a80a114b901762d4852480ab0124300841e808b00f4125807b04d1010e080824880731a74a7b402f85620d7c1aa80fc80473f6c2088f76803f025400f8333244e025400f811b066601741d9802f01d20d3c1b383e700461b8c01c8397079e0f041d289b5079900e604a801f24c20cca011c101012a007c199805d07660d9c1f3803d005e046c01c83cf0782008c1d283cd176a57a201cc095003e046c199805d076600bc074828d1bca0e941d1825f079900be04a801f0666017400e811b283a2ca415e82dc8047025400f833300ba0ecc08d83cf074a062c2b0804c803f007c01795c8803f00e400f8043012a046c022802300e20152046c6d10e9e0afa038c17b0481008e08d8043007201140118055807a2c0a011c055004600bc00f80950072046c1e4955b02ee0d4202ac045003e010c04a82410235011601c8043007a0254061802f003e010c08d80450e4600c413b8e2f0ecd011601c8095004600bc00f8043007a011467283510a4e0fcc6be4045823609dc044827f06a2149c66d864101be197a011c09d0086) (ReplayFast.packedGroup 6 0x41348cd83d11bf100d601a842301a2007423c8605020200ec82c8023062e546a01dc01d020211b423b801b09c2386477d401d806a04cc01d81eb0936010423b93070132007423c815b017900ee00e821908f211dc236849b03d647b4b5180bd0075007623c8477093601040f59307020201b4061808b0039030eaf980c320b103462b0966a81870c5c01140bd91d2220c3ac8b68810b003c0134033849e0a0a013c033004e37fc0808725006e377a013c0851c8e58a40848321004d00ce72380850066393a042c0bd0e4e02f46208e4701a202942ff87230b7616d40c9808506d204cc0039455197248940a740bd9c8e02f462085bb096616d40c9945b0b1e001c00580c328aa034626f8e4a81870ea41488cb8817b040439088be8013002418740bb801203ca05bc00903b5006e004801a803b002400e40b5801205c2051c009014502ce00484d08163002421940a980121dc2052c0091b3901b6004806c813f002424a409d80120f5204dc009077d026600483ba812b002414a409180120f2a044c009160d021e00483728103002419b407f80122fb203bc009066101d6004832e80e7002431c407180120c22034c009181d019e0048afe80c3002460f405f8012021a02dc0091809015e0048b5280a700245ff404980123082022cf6101f21c94391851f02c501060808d748077002404f4037862e394a019c4471c9500ae13082870066005c1de8037070a03e4015926108ad00de004926108660bc43c04033850e4be493092ff13d900ae97c85a7269602a45d94015800a00f401580150166011200ac02b007a0114019802b079e007c04480770792091c2ff80148067039c6c3402b87a6039c07c83c9006600ac00f814e8067039c1e9808908460f3c00f80770792091c07c8015807a39443aa89b900e60db43848319069a48d47b886a71ca6387c20e8015108e1704375402b86720292014c1b9277d00562f8920b1125004600484330a861342004c19900220744393804900661c8400483150e4e489c76681dd002a012414183de801300443939227009200cc39081c709663b340ee8015177e516c004831507b20dfc11980dd065236a4033845e8023071c008801f1c9500462a885b50b1e071caa6924d0056111c21d801112224b2405d8ead08362e4c50e4011838e007c01585510022060c26f40118b76064c2da858f2a9a0054024853f0ec24a2caf38007002204cc5cd4015802a074439385b508ee31040e3801e802b071c00a85b5046611dc05a8113273a262a00ac561002a00d4b35935b04cd00562af81c7003e02d49ce9630801b39cc0068e6d021239f400a80408033179c16781d2802b003473681290bfe005402b82c7006e01d4069837f1aaa4f2c2eb80192502017ca3789cd071900660948019058e003473681090bfe224200cc129002a015c1fd82c6802b006473c800d1cda042473e8e2d1c06172c2f980151b9600a46f1846d1ce2014c0948e7f01aa36c401d8e7480a700347368109008239f2014c00d1cda042473e805301c60b1a00ac00d1cda042473e8e030be638b400c8e79005200546f18147012a02746d886a31cfe04a473d40159c0600a40068e6d021239f42f985cb1c5a18fc02b8397003239e402d86271a3e04a473b8e7f1b6213940e1937d1e32228c45480b10602479444780d5002a08acb5d8e751cde48b436481c5042220b202dce03001a39b408485cb1cfa38b431f8e7b0d46101c55c88a3045207dc0fe91e505120354a88822b1cea39bc1b7840f0c12368c36282db1aaa395202bcedb001a39b40848e7d00a704a4020ce7b0d46009e10f84b9040500660068e6d021239f400c84770252372c73d85e70d4601046f1802700a600c4137814508a604e2029c00d1cda006428c860508ba39540208de305fe380a020c00d1cda010419a80308083003473680190afe395417c8e02803300640068e6d006e146c93f8074803300646f1800d1cda042473e8e7f0bde372c01384691ce238fc719800f0d522c4200cc00d08ee39b2006c0411cfa00342d08046801b003402080471cf9003602b8e7f1cf213bc3aa92f90032372c2bc8847111a162c6f18e030602395406980f5001a38fa00cc0411cfa015c73f8e7909de01c400c80411cfa012471f922700a617ec02d92d30ac20cc202dc27b018602f2020c0610832010402d8e031cfe0c4c01895df00e9010620c804080c310646f18e0300b60c5c73f405b8252240a02bc12900a739ec2218e728083372c32b8e030d5e010400f8e3e808339b40fb88db104e1fdc4248903025239fc3f792050af213a46f18e791cee01042e9404d8ab20472022c1eb0c0d00860108005007a0892010c021000a09ac5e8402183d600849308561003e00142d092f90f0e12d401e81851c7d008600280712c9e001497c801f01f20e12002c6f50de601342d080530e4201140028bcb0f0a0f6c1d387450c2e007c11f84c304b2238cb358404800b014c02b86ed0de61c542a680210e4200142d0804d0dea4be40f580f900c1015e0298723244d014e0298bc500a61c94913405380ae1c5c0298019067e0d02029c0570e4a087c25c80530b421bb437986f525f2016c3c284db00b20084033c70d0222378a02dc0570e4a087c25c8053009a1bd497c876f0e8e0cec0a58de480af014c00285a1009a)) (q (ReplayFast.packedGroup 6 0x10e0808033003e010c3918038808700cc00f8219123623ca01cc387006100ce00f810104f20032004c7210011007e0808043003e00e4391803300f9010e00f80390e4600cc10c87a30e4608649c580130672190436a858711b233746798766807300d401d801f0daa0164057821f042a17f451083570e2a040c0b78039273e078c0bf82428073007c02c86d5043e288426681f7010a00cc413804300ea3dac18590a48067007c392801f0e42087c01a401f807200cc0428d7504fe209c0fb801e8087003474d81191bcd000e025800280730b1c6ba8039040e1c9c7804039858e021401988270e4e0a7a019cde7062e3a8a012c287050a052405a80a0802300549308010803b00540084005800a244a00dc52507ea006a00bc06f062e3f6a005c03b0202005c005806904e612a46f64017803a005c07680c4803b002c57d40178016167c13a400b9d9a002c00e82d103660054a8692fb107620fc3e887c9002e12a42598acf0a0a013406240178086002c00e82d103660054a8692fb107e1f243f0801701de16140a88187095202e200ec01707e2005403b802503620d7ca05883b0fa20074152859f08ca03140f780ed02f90076a05883f0fc20d7c00587ab01d2018c15b866b018a142412e81ee802f005400b800b07e20a5c04c81b325f612a441d883f16021f443e48ecd16aa12cc0194017872e0084766950c8017002c00a80488017017c0d9801d006a019c0058057002e0e5c1e3803906be502c41d87d1103a167c06280ed0dd205f418d948f00c20b543068052802f002c02b859f018a002c02b806700a203b437480172b91014606280670eaa0fc404580ed06be378c03290a280170edc033800b0286010e25980c4807f0da45194039802a00ec60380391d9a2d3201cc0b71802016c1839369107620fc3e887c9095212cc57c803380f2031200bc725020237e2005c1f7006900260808314800f001c0138015001249340084007800e002c39182150069002e004801714fe112c0cb81c102665ac40058860802f065c66d80390012065c00b966b0a4a009c9128369003d005e01c803d002e00240cb85ff050e0a0c60680f10d8e00cc292809108460da4a6d40398e3a00f400b819708ee00e41b48cdb181a0b9c0058132807300240cb80a50176336c465838711be0b9400481970bfe01cc05d840d078a0e0c00580df07b20174211403385da0ba491a800b0846149423b85a70b520a1c0e58032802f4934004c7270e42001c0cb8215003e22fa003c007273a157c04f8009000e0ea49ce4009800e4e74b5185ff012a027c201820b24021b54283832b2bb608241f540078bfe027c04a8007032e1c840e08315001200040848283002a489c4f540098e4218641bf830300a201fc22f4007813e18640cb8007002e00e42fc842b093200247238257007d00262ff809500f6021400480f7050500fe2ff809503c2027c91380748073005c9e485ff012a079c00385ff0072025403d85b50b7603dc234819504fa02a201cc04b004d005e0038085002e00e401f8009046900e63cd85ff0072023c977403f8bfe025403d80430151005e2ff8095000e01ec04f861907d617e4215800d014e00fc00b8283008712ccb354017800a065c04f8085014600247238257016600945748aef15ee2bac91d927d08021a1c04987a7034e005c1cb806c800f027c042809b000e4ffc0048042800f027c2ff80950136021c30c81f5000e04ca043ca7f0a6a02fc04380268137027c0cb81c10bfe025404d81cf0e59026e04f8a7f032e070408484b3026659ac0058454812f03640e9408b80920ec40344077852e0ec41394047802a011a032c06500ed01f600f8b9480f303ac026407185fe398a026c1af0196013202ac2ff1cbd01461358651068a2602012cecd0182014403c812d00e200ec03e80250f5612cc18680150e020932028c08b00a201c4a3984a304c9014601d8ecd0182005412683bd00e201540f686890ac60bec17e807d004a01d49b49337057620fc41b865b0cb2218c40588290b1e51cc13280970fda4dcc228805126021edc16282db2849015602a801504990156038947304ca1a1c2c7809b1d9a0304055803b00fa0edc68d86270c52080402a850908260ab418680450b0a0dd47ba40aba8e6163c00f80550abe16dc25e8193032a269c29f86352d46086202ac03b00fa01c4a3982650d0e163c04d8ecd018206f4ad581a500aa20fc017934e80ab042c37f842710f6218c9a0853709161544255845100aa16da04dc07109464c14132408b810a0b22036c73b02560f8c0368327064a063c9eb406d8e760f8c2d6806d10660c8ca12406d835606a201dc1bf24760dac01ac01f004d005607385a1155e4be407c81eb0b4200d400a80050efe130c0eb401583d6168401a8487004200ec13b92f901f24c4c0ca934b000a51448f58077018a22fc728801b048e03e43aa834f002a07dc0568d1106ea524c18b93e51932400a01dc5a1006a4be400284d6806b00849a592f90d021dcc3bc80e701f2088c04d8d74801f021400780a2803b0214051400f8d5658f2000c01d1c8e106400e811708da11dc23c800f01a200d4289851509fa032410780ab0076522c20c811708da11e40368fb91e923f0c7dd875910ca1594000406d88da0c5c8f39043208a091449d403ba316) (q (ReplayFast.packedGroup 5 0x336a005c16300030024392872700160004080803d050e08640218cda80170024393801680130034a93821f0026002402382810022002c01280210429002600980470502087c0048c910c6a18c410a802b0556108410588190045004e00f821f00260854014802a8027011c0038013003609dc5df401f843e00b400f802f25060222016c6350c621c248c3802b05562224105855f075200fc22e808d011d00ae003898b02021c8416340298ad20aaa005d36500150096025800a8007000c2d9402385120832010c3e10015007e144809c80373b6400540198512056a00bc00312e50056001953080274e7c0054011845e002a007c29b00150016116800a800700d408080290202000c2148017000a003c022804c801f004c002c0030062001400780451dfa1114713400f800a00c4012844500290016080803d000a003c00d4005806200ac008847708da09dc00285ed0c4e00f4042801905fe008c00f8015004237746f98deb1976133c4368d58803302140fb8003003e378472e801b005a0062008c02b0c4e086401e82830022079414d83fe802302140fb91ab1af21fd445287f1018e00c401580050c4e08642f6803d00660bfc00f80151bbe008435292110d9a03346f5946f06de072418f9463087e0042019c08503ee46ac6bc8003003e16fc71e403182021c94015c00319b500a60148003001a0c2c6f0402985e60bfc6f14025800601aa010c0031bde0bfc730401f8006399a00dc00300aa37b200bc00314f5005600180711be1004e001803106220be46f04011800637a417f8e5a800700d40018011000e5452001c03500060044003821f04320ce400a804f007211dc9c58d17002600a41ca4013a716004c19c8d17007a0a049b2838b29ee161a00ac0030022001c10f803d010a0a1c00a8605082e008428c8285004a05e42a080b2802b02140088007043e00f40018287014600ac7478101070a1a946eb40038022001c10f803d043219040808015000601040008477002e006a00ac7a30672001c36a8605006601649c586fb0b0e004c0c48cdc80070044003821f04320ce401e81f7010a46ac04b87f123ca000c182801f06de00dc0598015026a02c40c580808007000c0088007043e086419c803d01060a0c606823123ae17241d04003810a0044003821f007a07dc8d580970fe2479410c833900860c1400f836f000600de72880371eb632b476a404386721e8c01e808305060a6c296403381fe033a00fc37f1191004601a803300a21c8c022803d0086007cad38d1726ca00440244051803e01360808038809706044084043808600d2024ce410622377a010c0211a49) (ReplayFast.packedGroup 1 0x1d8001003a009a000c0350202000400180070029000e0008003001600040048369043200644fc939d0c46001400781fb07fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34091 : (runProg 6 (evenMask 217) (s34091,get4 s34091 0) p34091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h36 h68 h76 h82 h88 h90 h100 h102 h104 h112 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34091 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R (R Z7204 u82 82) u88 88),(R u1 Z4 1)⟩,⟨Z977,Z4528,Z977,Z977⟩,⟨(R Z1655 u128 128),Z5443,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u113 Z2572 113),(R (R (R Z6751 u4 4) u68 68) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3735,Z7425,(R u102 Z288 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4792,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5995 u4 4) u68 68),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2799 102),(R (R Z6829 u4 4) u68 68),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z512,Z3990,Z7586,Z512⟩,⟨(R u26 Z1297 26),(R Z4965 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2166,(R Z6202 u82 82),Z2166,Z2166⟩,⟨(R Z3042 u60 60),(R Z6939 u104 104),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u15 Z728 15),Z4202,(R Z7781 u104 104),(R u15 Z728 15)⟩,⟨Z1479,Z5202,Z1479,Z1479⟩,⟨Z2355,Z6559,Z2355,Z2355⟩,⟨(R Z3225 u128 128),Z7097,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7227 u82 82),(R u65 Z32 65)⟩,⟨Z1023,Z4652,Z1023,Z1023⟩,⟨(R u102 Z1757 102),Z5507,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2635 113),(R (R Z6770 u4 4) u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3800,(R Z7500 u88 88),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),Z4838,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2029 u111 111),(R Z6034 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,(R (R Z6846 u4 4) u68 68),Z2859,Z2859⟩⟩,⟨⟨(R Z589 u4 4),Z4040,Z7651,(R Z589 u4 4)⟩,⟨Z1343,(R Z5041 u76 76),Z1343,Z1343⟩,⟨Z2183,Z6290,Z2183,Z2183⟩,⟨(R u124 Z3111 124),Z6978,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4264,Z7839,(R u79 Z752 79)⟩,⟨(R u26 Z1505 26),Z5246,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6642 u104 104),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 Z3259 127),Z7123,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R Z7264 u82 82),(R u65 Z127 65)⟩,⟨Z1072,(R Z4739 u76 76),Z1072,Z1072⟩,⟨(R u36 Z1829 36),Z5729,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2719 49),(R (R (R Z6795 u4 4) u68 68) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3856,(R (R Z7524 u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1194,Z4888,Z1194,Z1194⟩,⟨Z2125,Z6082,Z2125,Z2125⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R Z6871 u4 4) u68 68),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z669,(R Z4080 u76 76),Z7703,Z669⟩,⟨Z1381,Z5080,Z1381,Z1381⟩,⟨Z2224,(R Z6359 u88 88),Z2224,Z2224⟩,⟨(R u127 Z3151 127),(R Z7041 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z811,Z4341,Z811,Z811⟩,⟨Z1528,Z5315,Z1528,Z1528⟩,⟨(R u49 Z2518 49),(R (R Z6713 u4 4) u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R Z7155 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z247,Z3684,(R Z7308 u88 88),Z247⟩,⟨Z1089,Z4767,Z1089,Z1089⟩,⟨(R u102 Z1900 102),Z5836,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2776 u38 38),(R (R Z6812 u4 4) u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z455,(R Z3899 u76 76),(R (R Z7551 u88 88) u104 104),Z455⟩,⟨Z1274,(R Z4930 u76 76),Z1274,Z1274⟩,⟨Z2146,Z6146,Z2146,Z2146⟩,⟨Z2961,Z6899,Z2961,Z2961⟩⟩,⟨⟨Z709,Z4138,(R Z7749 u104 104),Z709⟩,⟨(R u26 Z1408 26),Z5141,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6438,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3199,Z7080,Z3199,Z3199⟩⟩,⟨⟨Z948,Z4458,Z948,Z948⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5366,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z6735 u4 4) u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3456,(R Z7175 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z20 65)⟩,⟨Z985,Z4536,Z985,Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5456,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z6755 u4 4) u68 68) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3741,(R Z7437 u104 104),(R u102 Z292 102)⟩,⟨Z1129,Z4798,Z1129,Z1129⟩,⟨Z1978,(R (R (R Z6003 u4 4) u68 68) u104 104),Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R (R Z6833 u4 4) u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4004,(R Z7617 u104 104),(R u15 Z530 15)⟩,⟨(R u26 Z1301 26),(R Z4990 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2171,(R Z6218 u82 82),Z2171,Z2171⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6946 u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4210,(R Z7801 u104 104),(R u15 Z734 15)⟩,⟨Z1483,Z5209,Z1483,Z1483⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6602 u104 104),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3232 63),Z7105,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7236 u82 82),(R u1 Z41 1)⟩,⟨Z1046,Z4670,Z1046,Z1046⟩,⟨Z1808,Z5626,Z1808,Z1808⟩,⟨(R u36 Z2666 36),(R (R Z6778 u4 4) u68 68),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3816,(R Z7507 u88 88),(R u79 Z346 79)⟩,⟨Z1181,Z4851,Z1181,Z1181⟩,⟨(R u36 Z2049 36),(R Z6046 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2875,(R (R Z6851 u4 4) u68 68),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z619 15),(R Z4052 u76 76),(R Z7670 u104 104),(R u15 Z619 15)⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨Z2187,Z6314,Z2187,Z2187⟩,⟨(R (R u124 Z3118 124) u128 128),Z6998,(R (R u124 Z3118 124) u128 128),(R (R u124 Z3118 124) u128 128)⟩⟩,⟨⟨(R u15 Z759 15),Z4282,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1509,Z5257,Z1509,Z1509⟩,⟨(R u102 Z2392 102),Z6659,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3268 63),Z7127,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z194,Z3639,(R (R Z7275 u82 82) u104 104),Z194⟩,⟨Z1077,(R Z4745 u76 76),Z1077,Z1077⟩,⟨(R u36 (R Z1840 u4 4) 36),Z5737,(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u113 Z2733 113),(R (R (R Z6800 u4 4) u68 68) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z406,Z3874,(R Z7528 u88 88),Z406⟩,⟨Z1198,Z4902,Z1198,Z1198⟩,⟨Z2134,Z6094,Z2134,Z2134⟩,⟨(R u49 Z2920 49),(R (R Z6877 u4 4) u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z690,(R Z4096 u76 76),(R Z7717 u104 104),Z690⟩,⟨Z1390,Z5085,Z1390,Z1390⟩,⟨(R Z2237 u111 111),(R (R Z6374 u88 88) u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3162 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4360,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1535,Z5321,Z1535,Z1535⟩,⟨(R u113 Z2527 113),(R (R Z6718 u4 4) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z7159,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z264,Z3701,Z7334,Z264⟩,⟨Z1093,Z4772,Z1093,Z1093⟩,⟨(R u102 Z1955 102),Z5854,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,(R (R Z6817 u4 4) u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u26 Z471 26),Z3955,(R Z7556 u88 88),(R u26 Z471 26)⟩,⟨(R Z1283 u90 90),(R Z4939 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2150,Z6158,Z2150,Z2150⟩,⟨(R u26 Z2984 26),(R Z6906 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z714,Z4148,Z7755,Z714⟩,⟨(R u124 Z1429 124),Z5166,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2318,Z6474,Z2318,Z2318⟩,⟨Z3203,(R Z7084 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z960,Z4472,Z960,Z960⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5390,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z6739 u4 4) u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,(R Z7190 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7215 u82 82),(R u65 Z24 65)⟩,⟨(R Z995 u4 4),Z4552,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5463,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R (R (R Z6761 u4 4) u68 68) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,Z7443,(R u15 Z308 15)⟩,⟨Z1142,Z4806,Z1142,Z1142⟩,⟨Z2003,(R (R Z6015 u4 4) u68 68),Z2003,Z2003⟩,⟨(R u127 Z2840 127),(R (R Z6837 u4 4) u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4020,(R Z7636 u104 104),(R u79 Z555 79)⟩,⟨(R u26 Z1305 26),(R Z5009 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2175,(R Z6230 u82 82),Z2175,Z2175⟩,⟨(R u127 Z3062 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4236,(R Z7822 u104 104),(R u79 Z742 79)⟩,⟨Z1496,Z5215,Z1496,Z1496⟩,⟨(R u112 Z2377 112),Z6615,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3237 63),(R Z7111 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7244 u82 82),(R u1 Z45 1)⟩,⟨Z1053,Z4698,Z1053,Z1053⟩,⟨(R Z1815 u100 100),Z5662,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2682 124),(R (R Z6783 u4 4) u68 68),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z369,Z3827,(R Z7513 u88 88),Z369⟩,⟨Z1186,Z4856,Z1186,Z1186⟩,⟨Z2107,Z6059,Z2107,Z2107⟩,⟨Z2882,(R (R Z6855 u4 4) u68 68),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z645 79),(R Z4060 u76 76),Z7677,(R u79 Z645 79)⟩,⟨Z1362,Z5066,Z1362,Z1362⟩,⟨Z2211,Z6338,Z2211,Z2211⟩,⟨(R (R u124 Z3123 124) u128 128),(R Z7021 u104 104),(R (R u124 Z3123 124) u128 128),(R (R u124 Z3123 124) u128 128)⟩⟩,⟨⟨(R u15 Z764 15),Z4302,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u26 Z1513 26),Z5265,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6682,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3321,Z7136,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3656,(R Z7284 u82 82),(R u1 Z213 1)⟩,⟨Z1081,Z4751,Z1081,Z1081⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R (R (R Z6804 u4 4) u68 68) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R Z7536 u88 88),(R u65 Z437 65)⟩,⟨Z1202,(R Z4910 u76 76),Z1202,Z1202⟩,⟨Z2138,Z6110,Z2138,Z2138⟩,⟨(R u113 Z2943 113),(R (R Z6882 u4 4) u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z694,(R Z4112 u76 76),Z7728,Z694⟩,⟨(R u26 Z1395 26),Z5095,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2242,(R Z6398 u88 88),Z2242,Z2242⟩,⟨(R u127 Z3166 127),(R Z7050 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z875 26),Z4426,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1542,Z5346,Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R (R Z6722 u4 4) u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7165,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z276,Z3710,(R Z7399 u88 88),Z276⟩,⟨Z1098,Z4778,Z1098,Z1098⟩,⟨(R u102 Z1959 102),(R (R Z5959 u4 4) u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2789 102),(R (R Z6821 u4 4) u68 68),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z492,(R Z3975 u76 76),(R Z7564 u88 88),Z492⟩,⟨(R u26 Z1289 26),(R Z4945 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2154,(R Z6170 u82 82),Z2154,Z2154⟩,⟨Z2997,(R Z6914 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z718,Z4168,Z7762,Z718⟩,⟨Z1452,Z5178,Z1452,Z1452⟩,⟨Z2329,Z6514,Z2329,Z2329⟩,⟨Z3211,(R Z7089 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z966,Z4490,Z966,Z966⟩,⟨Z1606,Z5400,Z1606,Z1606⟩,⟨(R u49 Z2547 49),(R (R Z6743 u4 4) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R (R Z7195 u82 82) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,(R (R Z7220 u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4638,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R (R Z6766 u4 4) u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,Z7488,(R u79 Z328 79)⟩,⟨Z1167,Z4812,Z1167,Z1167⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6026 u4 4) u68 68),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z2849 127),(R (R Z6842 u4 4) u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z581,Z4028,(R Z7645 u104 104),Z581⟩,⟨(R u26 Z1309 26),(R Z5031 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2179,Z6250,Z2179,Z2179⟩,⟨(R u124 Z3101 124),(R Z6956 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z747 79),Z4252,(R Z7831 u104 104),(R u79 Z747 79)⟩,⟨(R u26 Z1501 26),Z5236,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2384,Z6626,Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z7117,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3615,(R Z7251 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1064,(R Z4734 u76 76),Z1064,Z1064⟩,⟨(R u36 Z1821 36),Z5706,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2696 u100 100),(R (R Z6790 u4 4) u68 68),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z378 u4 4),Z3831,(R Z7519 u88 88),(R Z378 u4 4)⟩,⟨Z1190,Z4880,Z1190,Z1190⟩,⟨Z2112,Z6071,Z2112,Z2112⟩,⟨Z2886,(R (R (R Z6866 u4 4) u68 68) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z656 79),(R Z4072 u76 76),Z7694,(R u79 Z656 79)⟩,⟨Z1369,Z5073,Z1369,Z1369⟩,⟨Z2217,(R Z6350 u88 88),Z2217,Z2217⟩,⟨(R u63 Z3127 63),Z7036,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4322,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u26 Z1517 26),Z5300,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z6694,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,⟨Z3372,(R Z7145 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3668,(R Z7290 u82 82),(R u65 Z227 65)⟩,⟨Z1085,Z4757,Z1085,Z1085⟩,⟨(R Z1894 u38 38),Z5823,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2755,(R (R Z6808 u4 4) u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R (R Z7547 u88 88) u104 104),(R u65 Z447 65)⟩,⟨(R u26 Z1241 26),(R Z4922 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2142,Z6126,Z2142,Z2142⟩,⟨(R u113 Z2953 113),Z6890,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z703,Z4124,(R Z7734 u104 104),Z703⟩,⟨Z1400,Z5127,Z1400,Z1400⟩,⟨(R u36 Z2257 36),Z6414,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3194,Z7057,Z3194,Z3194⟩⟩,⟨⟨Z925,Z4442,Z925,Z925⟩,⟨(R Z1549 u90 90),Z5356,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2535 113),(R (R (R Z6731 u4 4) u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,Z7169,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z284,Z3721,(R Z7409 u88 88),Z284⟩,⟨Z1111,Z4786,Z1111,Z1111⟩,⟨(R u102 Z1969 102),(R (R Z5982 u4 4) u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2794,(R (R Z6825 u4 4) u68 68),Z2794,Z2794⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3982,(R Z7571 u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1293 26),(R Z4954 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2162,(R Z6186 u82 82),Z2162,Z2162⟩,⟨Z3008,(R Z6932 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z722,Z4188,Z7768,Z722⟩,⟨Z1469,Z5196,Z1469,Z1469⟩,⟨(R Z2345 u111 111),Z6530,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3221,(R Z7093 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z971,Z4510,Z971,Z971⟩,⟨Z1630,Z5416,Z1630,Z1630⟩,⟨(R u49 Z2551 49),(R (R Z6747 u4 4) u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R Z7200 u82 82),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R (R Z7205 u82 82) u88 88),(R u1 Z6 1)⟩,⟨Z979,Z4530,Z979,Z979⟩,⟨(R (R Z1656 u88 88) u128 128),Z5447,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2573 113),(R (R (R Z6752 u4 4) u68 68) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3737,(R Z7427 u104 104),(R u102 Z289 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4793,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5998 u4 4) u68 68),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2801,(R (R Z6830 u4 4) u68 68),Z2801,Z2801⟩⟩,⟨⟨(R u15 Z517 15),Z3992,Z7587,(R u15 Z517 15)⟩,⟨(R u26 Z1298 26),(R Z4980 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2168,(R (R Z6206 u82 82) u104 104),Z2168,Z2168⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6941,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4204,Z7788,(R u15 Z730 15)⟩,⟨Z1480,Z5203,Z1480,Z1480⟩,⟨Z2358,Z6566,Z2358,Z2358⟩,⟨(R Z3226 u128 128),Z7098,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R (R Z7231 u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z1025,Z4654,Z1025,Z1025⟩,⟨(R Z1762 u100 100),Z5601,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2636 113),(R (R (R Z6772 u4 4) u68 68) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3810,(R Z7501 u88 88),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),Z4842,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2036 36),Z6038,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2871,(R (R Z6847 u4 4) u68 68),Z2871,Z2871⟩⟩,⟨⟨(R Z590 u4 4),Z4046,(R Z7653 u104 104),(R Z590 u4 4)⟩,⟨Z1344,(R Z5042 u76 76),Z1344,Z1344⟩,⟨Z2184,(R Z6294 u88 88),Z2184,Z2184⟩,⟨(R u124 Z3112 124),Z6980,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z754 79),Z4266,Z7845,(R u79 Z754 79)⟩,⟨(R u26 Z1506 26),Z5247,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6646 u104 104),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3261 127),Z7124,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R (R Z7265 u82 82) u104 104),(R u65 Z128 65)⟩,⟨Z1074,(R Z4740 u76 76),Z1074,Z1074⟩,⟨(R u36 Z1830 36),Z5732,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z6796 u4 4) u68 68) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3861,(R Z7525 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1195,Z4889,Z1195,Z1195⟩,⟨Z2130,Z6086,Z2130,Z2130⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R Z6873 u4 4) u68 68),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z671,(R Z4090 u76 76),Z7710,Z671⟩,⟨Z1382,Z5081,Z1382,Z1382⟩,⟨Z2230,(R Z6362 u88 88),Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R Z7042 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4342,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1529,Z5316,Z1529,Z1529⟩,⟨(R u49 Z2524 49),(R (R (R Z6714 u4 4) u68 68) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R Z7156 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z249,Z3686,(R Z7309 u88 88),Z249⟩,⟨Z1090,Z4768,Z1090,Z1090⟩,⟨(R u102 Z1901 102),Z5838,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2777 u38 38),(R (R Z6813 u4 4) u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z459,Z3911,(R Z7552 u88 88),Z459⟩,⟨Z1277,(R Z4934 u76 76),Z1277,Z1277⟩,⟨Z2147,Z6147,Z2147,Z2147⟩,⟨Z2965,(R Z6902 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z710,Z4140,(R Z7751 u104 104),Z710⟩,⟨Z1411,Z5145,Z1411,Z1411⟩,⟨Z2295,Z6442,Z2295,Z2295⟩,⟨Z3200,Z7081,Z3200,Z3200⟩⟩,⟨⟨Z949,Z4466,Z949,Z949⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5367,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6736 u4 4) u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7177 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R (R Z7212 u82 82) u88 88),(R u65 Z21 65)⟩,⟨Z988,Z4542,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z6757 u4 4) u68 68) u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3745,Z7440,(R u102 Z293 102)⟩,⟨Z1130,Z4800,Z1130,Z1130⟩,⟨Z1998,(R (R Z6007 u4 4) u68 68),Z1998,Z1998⟩,⟨(R u63 Z2826 63),(R (R Z6834 u4 4) u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4006,Z7624,(R u15 Z531 15)⟩,⟨(R u26 Z1302 26),(R Z4995 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2172,(R Z6222 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3056 127),(R Z6947 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4224,(R Z7802 u104 104),(R u15 Z735 15)⟩,⟨Z1491,Z5210,Z1491,Z1491⟩,⟨(R (R Z2374 u38 38) u48 48),Z6607,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3233 63),Z7106,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7237 u82 82),(R u1 Z42 1)⟩,⟨Z1048,Z4674,Z1048,Z1048⟩,⟨(R Z1812 u100 100),Z5635,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2669 u60 60),(R (R (R Z6779 u4 4) u68 68) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z349,Z3817,(R Z7508 u88 88),Z349⟩,⟨Z1183,Z4852,Z1183,Z1183⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨Z2878,(R (R Z6852 u4 4) u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z621 15),(R Z4054 u76 76),(R Z7672 u104 104),(R u15 Z621 15)⟩,⟨Z1356,Z5061,Z1356,Z1356⟩,⟨Z2188,(R Z6322 u104 104),Z2188,Z2188⟩,⟨(R (R u124 Z3119 124) u128 128),Z7006,(R (R u124 Z3119 124) u128 128),(R (R u124 Z3119 124) u128 128)⟩⟩,⟨⟨(R u15 Z760 15),Z4286,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1510,Z5260,Z1510,Z1510⟩,⟨(R u102 Z2394 102),Z6663,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3273 63),Z7131,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3641,(R (R Z7276 u82 82) u104 104),(R u1 Z199 1)⟩,⟨Z1078,(R Z4746 u76 76),Z1078,Z1078⟩,⟨(R u36 (R Z1842 u4 4) 36),Z5738,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R u113 Z2738 113),(R (R (R Z6801 u4 4) u68 68) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R Z7530 u88 88),(R u1 Z415 1)⟩,⟨Z1199,(R Z4904 u76 76),Z1199,Z1199⟩,⟨Z2135,Z6098,Z2135,Z2135⟩,⟨(R u49 Z2926 49),(R (R Z6878 u4 4) u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z691,(R Z4098 u76 76),Z7718,Z691⟩,⟨Z1392,Z5087,Z1392,Z1392⟩,⟨(R Z2238 u111 111),(R Z6382 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3163 127),(R Z7047 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4366,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1536,Z5324,Z1536,Z1536⟩,⟨(R u113 Z2528 113),(R (R Z6719 u4 4) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,Z7162,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3703,(R Z7336 u104 104),(R Z270 u38 38)⟩,⟨Z1094,Z4773,Z1094,Z1094⟩,⟨(R u102 Z1956 102),Z5856,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2782 102),(R (R Z6818 u4 4) u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z472,Z3963,(R Z7557 u88 88),Z472⟩,⟨(R Z1285 u90 90),(R Z4940 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2151,Z6159,Z2151,Z2151⟩,⟨(R Z2986 u60 60),(R Z6908 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z715,Z4158,Z7758,Z715⟩,⟨(R u124 Z1438 124),Z5167,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2319,Z6482,Z2319,Z2319⟩,⟨Z3208,(R Z7085 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z961,Z4482,Z961,Z961⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5394,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6740 u4 4) u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R Z7191 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R Z7216 u82 82),(R u65 Z25 65)⟩,⟨Z1005,Z4622,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5481,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R (R (R Z6762 u4 4) u68 68) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R Z7461 u104 104),(R u15 Z309 15)⟩,⟨Z1153,Z4807,Z1153,Z1153⟩,⟨Z2015,(R (R Z6018 u4 4) u68 68),Z2015,Z2015⟩,⟨(R u127 Z2841 127),(R (R Z6838 u4 4) u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4022,Z7639,(R u79 Z556 79)⟩,⟨(R u26 Z1306 26),(R Z5011 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2176,Z6234,Z2176,Z2176⟩,⟨(R u127 Z3063 127),(R Z6953 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4242,(R Z7824 u104 104),(R u79 Z743 79)⟩,⟨Z1497,Z5216,Z1497,Z1497⟩,⟨(R u112 Z2378 112),Z6618,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3239 63),Z7112,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7245 u82 82),(R u65 Z66 65)⟩,⟨Z1057,Z4706,Z1057,Z1057⟩,⟨Z1817,Z5680,Z1817,Z1817⟩,⟨(R u124 Z2684 124),(R (R Z6784 u4 4) u68 68),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R Z374 u4 4),Z3828,(R (R Z7515 u88 88) u104 104),(R Z374 u4 4)⟩,⟨Z1187,Z4858,Z1187,Z1187⟩,⟨Z2108,Z6062,Z2108,Z2108⟩,⟨Z2883,(R (R (R Z6863 u4 4) u68 68) u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z646 79),(R Z4062 u76 76),Z7681,(R u79 Z646 79)⟩,⟨Z1363,Z5067,Z1363,Z1363⟩,⟨Z2212,Z6339,Z2212,Z2212⟩,⟨Z3124,Z7029,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z766 15),Z4304,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1514,Z5267,Z1514,Z1514⟩,⟨(R u112 Z2493 112),Z6686,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3324,Z7139,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3661,(R Z7285 u82 82),(R u65 Z221 65)⟩,⟨Z1082,Z4752,Z1082,Z1082⟩,⟨Z1886,Z5818,Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R (R (R Z6805 u4 4) u68 68) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7538 u88 88),(R u65 Z440 65)⟩,⟨Z1203,(R Z4914 u76 76),Z1203,Z1203⟩,⟨Z2139,(R Z6114 u88 88),Z2139,Z2139⟩,⟨(R u113 Z2946 113),Z6886,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z695,(R Z4118 u76 76),Z7729,Z695⟩,⟨(R u26 Z1396 26),Z5099,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u36 Z2244 36),Z6402,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3175,(R Z7051 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z887,Z4428,Z887,Z887⟩,⟨Z1546,Z5349,Z1546,Z1546⟩,⟨(R u113 Z2532 113),(R (R Z6727 u4 4) u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3436,Z7166,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z3716,(R Z7400 u88 88),(R u102 Z277 102)⟩,⟨Z1100,Z4781,Z1100,Z1100⟩,⟨(R u102 Z1960 102),(R (R (R Z5962 u4 4) u68 68) u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2790,(R (R (R Z6822 u4 4) u68 68) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z503,(R Z3976 u76 76),(R Z7565 u88 88),Z503⟩,⟨(R u26 Z1290 26),(R Z4946 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2155,(R Z6174 u82 82),Z2155,Z2155⟩,⟨(R u124 Z3002 124),(R Z6915 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z719,Z4170,Z7765,Z719⟩,⟨Z1464,Z5191,Z1464,Z1464⟩,⟨(R Z2342 u111 111),Z6522,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3212,(R Z7090 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z967,Z4494,Z967,Z967⟩,⟨Z1627,Z5403,Z1627,Z1627⟩,⟨(R u49 Z2548 49),(R (R Z6744 u4 4) u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,(R Z7196 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7222 u82 82),(R u65 Z29 65)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4646,(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R u36 Z1726 36),Z5491,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2632 113),(R (R Z6767 u4 4) u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R Z7489 u88 88),(R u79 Z331 79)⟩,⟨Z1168,Z4827,Z1168,Z1168⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6027 u4 4) u68 68),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z2850 127),(R (R Z6843 u4 4) u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z586 u4 4),Z4030,Z7646,(R Z586 u4 4)⟩,⟨(R u26 Z1311 26),(R Z5036 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2180,Z6262,Z2180,Z2180⟩,⟨(R u124 Z3105 124),(R Z6957 u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4254,(R Z7832 u104 104),(R u79 Z748 79)⟩,⟨Z1502,Z5239,Z1502,Z1502⟩,⟨(R u112 (R u102 Z2385 102) 112),(R Z6630 u104 104),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R u127 Z3254 127),Z7118,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R Z7255 u82 82),(R u1 Z102 1)⟩,⟨Z1069,(R Z4735 u76 76),Z1069,Z1069⟩,⟨(R u36 Z1823 36),Z5725,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2700,(R (R Z6791 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R Z379 u4 4),Z3832,(R Z7520 u88 88),(R Z379 u4 4)⟩,⟨Z1191,Z4882,Z1191,Z1191⟩,⟨Z2113,(R Z6074 u104 104),Z2113,Z2113⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R (R Z6867 u4 4) u68 68) u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4074 u76 76),Z7696,(R u79 Z657 79)⟩,⟨Z1371,Z5075,Z1371,Z1371⟩,⟨Z2218,(R Z6354 u88 88),Z2218,Z2218⟩,⟨(R u63 Z3128 63),(R Z7038 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4326,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u26 Z1518 26),Z5304,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z6698,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,⟨Z3375,(R Z7152 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3680,(R Z7292 u82 82),(R u65 Z232 65)⟩,⟨Z1086,Z4761,Z1086,Z1086⟩,⟨(R Z1896 u38 38),Z5825,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,(R (R Z6809 u4 4) u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R (R Z7548 u88 88) u104 104),(R u65 Z449 65)⟩,⟨(R u26 Z1242 26),(R Z4924 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2143,Z6130,Z2143,Z2143⟩,⟨(R u113 Z2955 113),Z6891,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z704,Z4126,Z7736,Z704⟩,⟨Z1402,Z5131,Z1402,Z1402⟩,⟨(R u112 Z2269 112),(R Z6422 u104 104),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3195,(R Z7068 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z926,Z4446,Z926,Z926⟩,⟨Z1550,Z5360,Z1550,Z1550⟩,⟨(R u113 Z2536 113),(R (R Z6732 u4 4) u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,Z7170,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z285,Z3722,(R Z7410 u88 88),Z285⟩,⟨Z1112,Z4787,Z1112,Z1112⟩,⟨(R u102 Z1970 102),(R (R Z5990 u4 4) u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2795 102),(R (R Z6826 u4 4) u68 68),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3984,Z7573,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1294 26),(R Z4955 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2163,(R Z6190 u82 82),Z2163,Z2163⟩,⟨(R Z3016 u90 90),Z6934,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z723,Z4190,Z7770,Z723⟩,⟨Z1470,Z5197,Z1470,Z1470⟩,⟨(R Z2347 u111 111),Z6534,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3222,(R Z7094 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z972,Z4512,Z972,Z972⟩,⟨Z1631,Z5432,Z1631,Z1631⟩,⟨(R u113 Z2568 113),(R (R (R Z6748 u4 4) u68 68) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3510,(R Z7201 u82 82),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R (R Z7206 u82 82) u88 88),(R u1 Z18 1)⟩,⟨Z981,Z4532,Z981,Z981⟩,⟨(R (R Z1657 u88 88) u128 128),Z5451,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2575 113),(R (R (R Z6753 u4 4) u68 68) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z290,Z3738,Z7432,Z290⟩,⟨(R Z1126 u88 88),Z4794,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u102 Z1975 102),(R (R Z5999 u4 4) u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2806,(R (R Z6831 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z518 15),Z3998,Z7596,(R u15 Z518 15)⟩,⟨(R u26 Z1299 26),(R Z4984 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2169,(R Z6210 u82 82),Z2169,Z2169⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6944,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4206,Z7790,(R u15 Z731 15)⟩,⟨Z1481,Z5205,Z1481,Z1481⟩,⟨Z2367,Z6570,Z2367,Z2367⟩,⟨(R Z3227 u128 128),(R Z7100 u104 104),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z7233 u82 82),Z35⟩,⟨Z1038,Z4661,Z1038,Z1038⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨Z2645,(R (R Z6774 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R Z7502 u88 88),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),Z4846,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2037 36),Z6042,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2872,(R (R (R Z6849 u4 4) u68 68) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R Z591 u4 4),Z4048,Z7657,(R Z591 u4 4)⟩,⟨Z1345,(R Z5048 u76 76),Z1345,Z1345⟩,⟨Z2185,Z6298,Z2185,Z2185⟩,⟨(R u124 Z3113 124),(R Z6985 u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4270,Z7852,(R (R u79 Z757 79) u111 111)⟩,⟨(R u26 Z1507 26),Z5251,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u112 Z2390 112),(R Z6650 u104 104),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z7125,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R (R Z7272 u82 82) u104 104),(R u65 Z129 65)⟩,⟨Z1075,(R Z4743 u76 76),Z1075,Z1075⟩,⟨(R u36 Z1832 36),Z5733,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2731 113),(R (R (R Z6797 u4 4) u68 68) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3866,(R Z7526 u88 88),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1196,Z4891,Z1196,Z1196⟩,⟨Z2131,Z6087,Z2131,Z2131⟩,⟨Z2912,(R (R Z6875 u4 4) u68 68),Z2912,Z2912⟩⟩,⟨⟨Z688,(R Z4092 u76 76),(R Z7714 u104 104),Z688⟩,⟨Z1388,Z5082,Z1388,Z1388⟩,⟨Z2231,(R Z6366 u88 88),Z2231,Z2231⟩,⟨(R u127 Z3153 127),(R Z7043 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4350,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1530,Z5319,Z1530,Z1530⟩,⟨(R u113 Z2525 113),(R (R Z6716 u4 4) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z7157 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z258,Z3688,Z7321,Z258⟩,⟨Z1091,Z4769,Z1091,Z1091⟩,⟨(R u102 Z1906 102),Z5844,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2778 u38 38),(R (R Z6815 u4 4) u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z460,Z3931,(R Z7553 u88 88),Z460⟩,⟨Z1280,(R Z4936 u76 76),Z1280,Z1280⟩,⟨Z2148,Z6150,Z2148,Z2148⟩,⟨Z2971,(R (R Z6903 u82 82) u88 88),Z2971,Z2971⟩⟩,⟨⟨Z711,Z4142,(R Z7753 u104 104),Z711⟩,⟨Z1425,Z5147,Z1425,Z1425⟩,⟨Z2300,Z6446,Z2300,Z2300⟩,⟨Z3201,(R Z7082 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z950,Z4468,Z950,Z950⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5370,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R (R Z6737 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3460,(R (R Z7181 u82 82) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R (R Z7213 u82 82) u88 88),(R u65 Z22 65)⟩,⟨(R Z991 u4 4),Z4544,(R Z991 u4 4),(R Z991 u4 4)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),(R (R (R Z6759 u4 4) u68 68) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z294,Z3746,Z7441,Z294⟩,⟨Z1135,Z4801,Z1135,Z1135⟩,⟨Z2001,(R (R Z6010 u4 4) u68 68),Z2001,Z2001⟩,⟨(R u127 Z2834 127),(R (R Z6835 u4 4) u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4008,Z7626,(R u79 Z550 79)⟩,⟨(R u26 Z1303 26),(R Z5004 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2173,(R Z6223 u82 82),Z2173,Z2173⟩,⟨(R u127 Z3057 127),(R Z6948 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4228,(R Z7819 u104 104),(R u15 Z737 15)⟩,⟨Z1494,Z5211,Z1494,Z1494⟩,⟨(R u112 Z2375 112),Z6610,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3234 63),Z7107,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7238 u82 82),(R u1 Z43 1)⟩,⟨Z1051,Z4682,Z1051,Z1051⟩,⟨(R Z1813 u100 100),Z5656,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 Z2678 124),(R (R Z6781 u4 4) u68 68),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z353,Z3823,(R Z7511 u88 88),Z353⟩,⟨Z1184,Z4853,Z1184,Z1184⟩,⟨Z2084,Z6054,Z2084,Z2084⟩,⟨Z2880,(R (R Z6853 u4 4) u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z622 15),(R Z4056 u76 76),Z7673,(R u15 Z622 15)⟩,⟨Z1357,Z5062,Z1357,Z1357⟩,⟨Z2205,Z6330,Z2205,Z2205⟩,⟨(R (R u124 Z3120 124) u128 128),(R Z7018 u104 104),(R (R u124 Z3120 124) u128 128),(R (R u124 Z3120 124) u128 128)⟩⟩,⟨⟨(R u15 Z761 15),Z4290,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u26 Z1511 26),Z5261,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6670,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3652,(R (R Z7277 u82 82) u104 104),(R u1 Z200 1)⟩,⟨Z1079,(R Z4748 u76 76),Z1079,Z1079⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5740,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u113 Z2739 113),(R (R (R Z6802 u4 4) u68 68) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3877,(R (R Z7532 u88 88) u104 104),(R u1 Z426 1)⟩,⟨Z1200,(R Z4905 u76 76),Z1200,Z1200⟩,⟨Z2136,(R Z6102 u82 82),Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R (R Z6880 u4 4) u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z692,(R Z4100 u76 76),Z7724,Z692⟩,⟨Z1393,Z5090,Z1393,Z1393⟩,⟨(R Z2240 u111 111),(R Z6390 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3164 127),(R Z7048 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4422,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1540,Z5326,Z1540,Z1540⟩,⟨(R u113 Z2529 113),(R (R Z6720 u4 4) u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,Z7163,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3704,Z7351,(R Z272 u38 38)⟩,⟨Z1095,Z4776,Z1095,Z1095⟩,⟨(R u102 Z1957 102),(R (R Z5955 u4 4) u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2783,(R (R Z6819 u4 4) u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u26 Z475 26),(R Z3973 u76 76),(R Z7562 u88 88),(R u26 Z475 26)⟩,⟨(R Z1286 u90 90),(R Z4941 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2152,Z6162,Z2152,Z2152⟩,⟨(R u124 Z2992 124),(R (R Z6910 u82 82) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z716,Z4162,Z7759,Z716⟩,⟨(R (R Z1441 u76 76) u90 90),Z5175,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2327,Z6502,Z2327,Z2327⟩,⟨Z3209,(R Z7086 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z964,Z4484,Z964,Z964⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5397,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R (R (R Z6741 u4 4) u68 68) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R Z7192 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R Z7217 u82 82),(R u65 Z26 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4626,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5485,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R (R (R Z6763 u4 4) u68 68) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3765,(R Z7472 u104 104),(R u15 Z317 15)⟩,⟨Z1154,Z4808,Z1154,Z1154⟩,⟨Z2019,(R (R Z6019 u4 4) u68 68),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z6839 u4 4) u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4024,Z7642,(R u79 Z557 79)⟩,⟨(R u26 Z1307 26),(R Z5029 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2177,Z6242,Z2177,Z2177⟩,⟨(R u124 Z3099 124),(R Z6954 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z744 79),Z4244,(R Z7828 u104 104),(R u79 Z744 79)⟩,⟨Z1499,Z5219,Z1499,Z1499⟩,⟨(R u102 Z2382 102),Z6619,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),Z7113,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7246 u82 82),(R u65 Z68 65)⟩,⟨Z1058,Z4726,Z1058,Z1058⟩,⟨(R u36 Z1819 36),Z5688,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u124 Z2688 124),(R (R (R Z6786 u4 4) u68 68) u104 104),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R Z375 u4 4),Z3829,(R Z7517 u88 88),(R Z375 u4 4)⟩,⟨Z1188,Z4876,Z1188,Z1188⟩,⟨Z2109,Z6066,Z2109,Z2109⟩,⟨Z2884,(R (R (R Z6864 u4 4) u68 68) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z647 79),(R Z4064 u76 76),Z7688,(R u79 Z647 79)⟩,⟨Z1364,Z5070,Z1364,Z1364⟩,⟨Z2214,Z6342,Z2214,Z2214⟩,⟨(R u63 Z3125 63),Z7032,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4310,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1515,Z5289,Z1515,Z1515⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z6690,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨Z3325,Z7141,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3665,(R Z7286 u82 82),(R u65 Z225 65)⟩,⟨Z1083,Z4753,Z1083,Z1083⟩,⟨(R Z1892 u38 38),Z5820,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,(R (R Z6806 u4 4) u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7544 u88 88),(R u65 Z441 65)⟩,⟨Z1235,(R Z4918 u76 76),Z1235,Z1235⟩,⟨Z2140,Z6118,Z2140,Z2140⟩,⟨(R u113 Z2947 113),(R Z6887 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z696,(R Z4120 u76 76),Z7730,Z696⟩,⟨(R u26 Z1397 26),Z5101,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2246,Z6406,Z2246,Z2246⟩,⟨Z3177,(R Z7052 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z917,Z4438,Z917,Z917⟩,⟨(R Z1547 u90 90),Z5351,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2533 113),(R (R Z6729 u4 4) u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,Z7167,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z281,Z3718,(R (R Z7404 u88 88) u104 104),Z281⟩,⟨Z1102,Z4783,Z1102,Z1102⟩,⟨(R u102 Z1967 102),(R (R (R Z5963 u4 4) u68 68) u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2791 102),(R (R Z6823 u4 4) u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3978,Z7567,(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1291 26),(R Z4949 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2156,(R (R Z6178 u82 82) u88 88),Z2156,Z2156⟩,⟨(R u124 Z3003 124),(R Z6916 u82 82),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z720,Z4178,Z7766,Z720⟩,⟨Z1465,Z5193,Z1465,Z1465⟩,⟨(R Z2343 u111 111),Z6523,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3213,(R Z7091 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z969,Z4496,Z969,Z969⟩,⟨Z1628,Z5405,Z1628,Z1628⟩,⟨(R u49 Z2549 49),(R (R Z6745 u4 4) u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R Z7197 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7223 u82 82),(R u65 Z30 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4648,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1737 u38 38),Z5493,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z6768 u4 4) u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R Z7490 u88 88),(R u79 Z334 79)⟩,⟨Z1171,Z4831,Z1171,Z1171⟩,⟨(R (R Z2027 u104 104) u111 111),Z6030,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z2852 127),(R (R Z6844 u4 4) u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z587 u4 4),Z4032,Z7647,(R Z587 u4 4)⟩,⟨(R u26 Z1314 26),(R Z5037 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2181,Z6282,Z2181,Z2181⟩,⟨(R u124 Z3106 124),Z6969,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4256,Z7833,(R u79 Z749 79)⟩,⟨Z1503,Z5240,Z1503,Z1503⟩,⟨(R u112 Z2386 112),(R Z6634 u104 104),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3256 127),Z7120,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R Z7256 u82 82),(R u1 Z104 1)⟩,⟨Z1070,(R Z4736 u76 76),Z1070,Z1070⟩,⟨(R u36 Z1824 36),Z5726,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2706 49),(R (R (R Z6793 u4 4) u68 68) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3847,(R Z7521 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1192,Z4884,Z1192,Z1192⟩,⟨Z2121,Z6078,Z2121,Z2121⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R (R Z6868 u4 4) u68 68) u104 104),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4076 u76 76),Z7700,(R u79 Z659 79)⟩,⟨Z1375,Z5076,Z1375,Z1375⟩,⟨Z2219,(R Z6355 u88 88),Z2219,Z2219⟩,⟨(R u63 Z3137 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4328,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u26 Z1519 26),Z5311,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2510 49),Z6706,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z7153 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3682,Z7296,(R u65 Z237 65)⟩,⟨Z1087,Z4763,Z1087,Z1087⟩,⟨Z1897,Z5827,Z1897,Z1897⟩,⟨Z2768,(R (R Z6810 u4 4) u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R (R Z7549 u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1261,(R Z4926 u76 76),Z1261,Z1261⟩,⟨Z2144,Z6139,Z2144,Z2144⟩,⟨(R u113 Z2956 113),(R Z6894 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z705,Z4128,Z7738,Z705⟩,⟨(R u26 Z1405 26),Z5135,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u124 Z2271 124),Z6430,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3196,Z7069,Z3196,Z3196⟩⟩,⟨⟨Z935,Z4448,Z935,Z935⟩,⟨(R Z1551 u90 90),Z5362,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z6733 u4 4) u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,Z7172,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u102 Z286 102),Z3724,Z7412,(R u102 Z286 102)⟩,⟨Z1122,Z4788,Z1122,Z1122⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5991 u4 4) u68 68),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2796 102),(R (R Z6827 u4 4) u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z510 u90 90),Z3986,Z7577,(R Z510 u90 90)⟩,⟨(R u26 Z1295 26),(R Z4959 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2164,(R Z6194 u82 82),Z2164,Z2164⟩,⟨Z3018,Z6935,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z726 15),Z4192,(R Z7777 u104 104),(R u15 Z726 15)⟩,⟨Z1471,Z5200,Z1471,Z1471⟩,⟨Z2348,(R Z6542 u104 104),Z2348,Z2348⟩,⟨Z3223,Z7095,Z3223,Z3223⟩⟩,⟨⟨Z974,Z4522,Z974,Z974⟩,⟨Z1644,Z5436,Z1644,Z1644⟩,⟨(R u113 Z2569 113),(R (R (R Z6749 u4 4) u68 68) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,(R (R Z7202 u82 82) u88 88),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R (R Z7207 u82 82) u88 88),(R u65 Z19 65)⟩,⟨Z983,Z4534,Z983,Z983⟩,⟨Z1659,Z5453,Z1659,Z1659⟩,⟨(R Z2593 u82 82),(R (R (R Z6754 u4 4) u68 68) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u102 Z291 102),Z3739,Z7434,(R u102 Z291 102)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4796,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z6002 u4 4) u68 68) u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z6832 u4 4) u68 68) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4002,Z7604,(R u15 Z519 15)⟩,⟨(R u26 Z1300 26),(R Z4988 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2170,(R Z6214 u82 82),Z2170,Z2170⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6945,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4208,Z7795,(R u15 Z732 15)⟩,⟨Z1482,Z5207,Z1482,Z1482⟩,⟨(R (R Z2369 u38 38) u48 48),Z6594,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R Z3229 u128 128),Z7102,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7234 u82 82),(R u1 Z40 1)⟩,⟨Z1044,Z4662,Z1044,Z1044⟩,⟨(R u36 Z1770 36),Z5607,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2647,(R (R Z6776 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z344 79),Z3814,(R (R Z7505 u88 88) u104 104),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),Z4848,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2040,Z6043,Z2040,Z2040⟩,⟨Z2874,(R (R Z6850 u4 4) u68 68),Z2874,Z2874⟩⟩,⟨⟨Z618,(R Z4050 u76 76),(R Z7668 u104 104),Z618⟩,⟨Z1351,Z5057,Z1351,Z1351⟩,⟨Z2186,Z6310,Z2186,Z2186⟩,⟨(R u124 Z3117 124),Z6990,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z758,Z4272,Z758,Z758⟩,⟨Z1508,Z5255,Z1508,Z1508⟩,⟨(R u102 Z2391 102),Z6654,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3266 63),Z7126,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R (R Z7274 u82 82) u104 104),(R u65 Z130 65)⟩,⟨Z1076,(R Z4744 u76 76),Z1076,Z1076⟩,⟨(R u36 Z1835 36),Z5735,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2732 113),(R (R (R (R Z6799 u4 4) u68 68) u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3873,(R Z7527 u88 88),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1197,Z4897,Z1197,Z1197⟩,⟨Z2133,Z6090,Z2133,Z2133⟩,⟨(R u49 Z2914 49),(R (R Z6876 u4 4) u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z689,(R Z4095 u76 76),(R Z7716 u104 104),Z689⟩,⟨Z1389,Z5083,Z1389,Z1389⟩,⟨(R Z2236 u111 111),(R Z6370 u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3154 127),(R Z7044 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4358,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1534,Z5320,Z1534,Z1534⟩,⟨(R u113 Z2526 113),(R (R (R Z6717 u4 4) u68 68) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7158,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z261,Z3697,Z7332,Z261⟩,⟨Z1092,Z4771,Z1092,Z1092⟩,⟨Z1923,Z5851,Z1923,Z1923⟩,⟨(R Z2779 u38 38),(R (R Z6816 u4 4) u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u26 Z465 26),Z3951,(R Z7555 u88 88),(R u26 Z465 26)⟩,⟨(R Z1282 u90 90),(R Z4937 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2149,Z6154,Z2149,Z2149⟩,⟨(R u26 Z2972 26),(R Z6905 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z713,Z4146,Z7754,Z713⟩,⟨(R u124 Z1427 124),Z5165,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2316,(R Z6466 u104 104),Z2316,Z2316⟩,⟨Z3202,(R Z7083 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z951,Z4470,Z951,Z951⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5372,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6738 u4 4) u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,(R (R Z7188 u82 82) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R (R Z7214 u82 82) u88 88),(R u65 Z23 65)⟩,⟨Z992,Z4550,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5461,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R (R (R Z6760 u4 4) u68 68) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z300,Z3747,Z7442,Z300⟩,⟨Z1141,Z4802,Z1141,Z1141⟩,⟨Z2002,(R (R Z6011 u4 4) u68 68),Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R (R Z6836 u4 4) u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4018,Z7632,(R u79 Z551 79)⟩,⟨(R u26 Z1304 26),(R Z5005 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2174,(R Z6226 u82 82),Z2174,Z2174⟩,⟨(R u127 Z3061 127),(R Z6951 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4234,(R Z7821 u104 104),(R u15 Z741 15)⟩,⟨Z1495,Z5214,Z1495,Z1495⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6614,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3235 63),Z7108,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R (R Z7241 u82 82) u104 104),(R u1 Z44 1)⟩,⟨Z1052,Z4690,Z1052,Z1052⟩,⟨(R Z1814 u100 100),Z5660,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2680,(R (R Z6782 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨Z356,Z3826,(R Z7512 u88 88),Z356⟩,⟨Z1185,Z4854,Z1185,Z1185⟩,⟨Z2104,Z6058,Z2104,Z2104⟩,⟨Z2881,(R (R Z6854 u4 4) u68 68),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z634 15),(R Z4058 u76 76),Z7675,(R u15 Z634 15)⟩,⟨Z1361,Z5065,Z1361,Z1361⟩,⟨Z2209,Z6334,Z2209,Z2209⟩,⟨(R (R u124 Z3122 124) u128 128),(R Z7020 u104 104),(R (R u124 Z3122 124) u128 128),(R (R u124 Z3122 124) u128 128)⟩⟩,⟨⟨(R u15 Z763 15),Z4294,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u26 Z1512 26),Z5262,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6674,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z7133,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3654,(R Z7282 u82 82),(R u1 Z201 1)⟩,⟨Z1080,(R Z4750 u76 76),Z1080,Z1080⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5751,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z6803 u4 4) u68 68) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R Z7534 u88 88),(R u65 Z434 65)⟩,⟨Z1201,(R Z4906 u76 76),Z1201,Z1201⟩,⟨Z2137,Z6106,Z2137,Z2137⟩,⟨(R u113 Z2940 113),(R (R Z6881 u4 4) u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z693,(R Z4110 u76 76),Z7726,Z693⟩,⟨Z1394,Z5091,Z1394,Z1394⟩,⟨(R Z2241 u111 111),(R Z6394 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3165 127),(R Z7049 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4424,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1541,Z5341,Z1541,Z1541⟩,⟨(R u113 Z2530 113),(R (R Z6721 u4 4) u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,Z7164,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z275,Z3708,Z7352,Z275⟩,⟨Z1096,Z4777,Z1096,Z1096⟩,⟨(R u102 Z1958 102),(R (R Z5958 u4 4) u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2787 102),(R (R Z6820 u4 4) u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u26 Z478 26),(R Z3974 u76 76),(R Z7563 u88 88),(R u26 Z478 26)⟩,⟨Z1287,(R Z4944 u76 76),Z1287,Z1287⟩,⟨Z2153,Z6166,Z2153,Z2153⟩,⟨(R u124 Z2994 124),(R Z6912 u82 82),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z717,Z4166,Z7760,Z717⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨Z2328,(R Z6506 u104 104),Z2328,Z2328⟩,⟨Z3210,(R (R Z7088 u88 88) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z965,Z4486,Z965,Z965⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5398,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6742 u4 4) u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z7193 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R Z7218 u82 82),(R u65 Z27 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4630,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R (R (R Z6765 u4 4) u68 68) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,Z7481,(R u15 Z320 15)⟩,⟨Z1155,Z4810,Z1155,Z1155⟩,⟨Z2022,(R (R Z6023 u4 4) u68 68),Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R (R (R Z6841 u4 4) u68 68) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4026,Z7643,(R Z562 u76 76)⟩,⟨(R u26 Z1308 26),(R Z5030 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2178,Z6246,Z2178,Z2178⟩,⟨(R u124 Z3100 124),(R Z6955 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z745 79),Z4250,(R Z7829 u104 104),(R u79 Z745 79)⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R u102 Z2383 102),Z6622,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3247 63),Z7114,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7247 u82 82),(R u65 Z70 65)⟩,⟨Z1063,(R Z4733 u76 76),Z1063,Z1063⟩,⟨(R u36 Z1820 36),Z5690,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u124 Z2691 124),(R (R Z6789 u4 4) u68 68),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z377,Z3830,(R Z7518 u88 88),Z377⟩,⟨Z1189,Z4877,Z1189,Z1189⟩,⟨Z2110,Z6070,Z2110,Z2110⟩,⟨Z2885,(R (R (R Z6865 u4 4) u68 68) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z648 79),(R Z4070 u76 76),Z7692,(R u79 Z648 79)⟩,⟨Z1366,Z5072,Z1366,Z1366⟩,⟨Z2215,Z6346,Z2215,Z2215⟩,⟨(R u63 Z3126 63),Z7034,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4318,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1516,Z5295,Z1516,Z1516⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6691,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3326,Z7144,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3666,(R Z7289 u82 82),(R u65 Z226 65)⟩,⟨Z1084,Z4756,Z1084,Z1084⟩,⟨(R Z1893 u38 38),Z5822,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,(R (R Z6807 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R Z7545 u88 88),(R u65 Z446 65)⟩,⟨(R u26 Z1236 26),(R Z4921 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2141,Z6122,Z2141,Z2141⟩,⟨(R u113 Z2952 113),Z6889,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z697,Z4122,Z7732,Z697⟩,⟨Z1399,Z5116,Z1399,Z1399⟩,⟨(R u36 Z2251 36),Z6410,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3186,Z7055,Z3186,Z3186⟩⟩,⟨⟨Z922,Z4440,Z922,Z922⟩,⟨(R Z1548 u90 90),Z5352,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z6730 u4 4) u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,Z7168,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u102 Z283 102),Z3719,(R Z7406 u88 88),(R u102 Z283 102)⟩,⟨Z1110,Z4784,Z1110,Z1110⟩,⟨(R u102 Z1968 102),(R (R (R Z5974 u4 4) u68 68) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2793 102),(R (R Z6824 u4 4) u68 68),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z507 u76 76),Z3980,Z7569,(R Z507 u76 76)⟩,⟨(R u26 Z1292 26),(R Z4951 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2159,(R Z6182 u82 82),Z2159,Z2159⟩,⟨(R u124 Z3005 124),Z6930,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z721,Z4186,Z7767,Z721⟩,⟨Z1468,Z5195,Z1468,Z1468⟩,⟨(R Z2344 u111 111),Z6526,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3220,(R Z7092 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z970,Z4502,Z970,Z970⟩,⟨Z1629,Z5409,Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R (R Z6746 u4 4) u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z7199 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7226 u82 82),(R u65 Z31 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4650,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1755 102),Z5496,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2634 113),(R (R Z6769 u4 4) u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3795,(R (R Z7494 u88 88) u104 104),(R u79 Z335 79)⟩,⟨Z1174,Z4835,Z1174,Z1174⟩,⟨(R (R Z2028 u104 104) u111 111),Z6031,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2855,(R (R Z6845 u4 4) u68 68),Z2855,Z2855⟩⟩,⟨⟨Z588,Z4038,Z7649,Z588⟩,⟨Z1341,(R Z5039 u76 76),Z1341,Z1341⟩,⟨Z2182,Z6286,Z2182,Z2182⟩,⟨(R u124 Z3107 124),Z6971,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z751 79),Z4262,Z7836,(R u79 Z751 79)⟩,⟨Z1504,Z5244,Z1504,Z1504⟩,⟨(R u112 Z2387 112),(R Z6638 u104 104),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3257 127),(R Z7121 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R Z7260 u82 82),(R u65 Z126 65)⟩,⟨Z1071,(R Z4738 u76 76),Z1071,Z1071⟩,⟨(R u36 Z1826 36),Z5727,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2707 49),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3854,(R Z7522 u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨Z1193,Z4886,Z1193,Z1193⟩,⟨Z2122,Z6079,Z2122,Z2122⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R Z6870 u4 4) u68 68),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4078 u76 76),Z7702,(R u79 Z660 79)⟩,⟨Z1376,Z5077,Z1376,Z1376⟩,⟨Z2223,(R Z6358 u88 88),Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R Z7040 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4338,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1520,Z5314,Z1520,Z1520⟩,⟨(R u49 Z2514 49),Z6710,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,(R Z7154 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3683,(R Z7307 u88 88),(R u65 Z239 65)⟩,⟨Z1088,Z4765,Z1088,Z1088⟩,⟨(R u102 Z1899 102),Z5831,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),(R (R (R Z6811 u4 4) u68 68) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z452 65),Z3895,(R (R Z7550 u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1273,(R Z4929 u76 76),Z1273,Z1273⟩,⟨Z2145,(R Z6142 u104 104),Z2145,Z2145⟩,⟨(R u113 Z2958 113),Z6898,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z708,Z4130,Z7740,Z708⟩,⟨(R u26 Z1406 26),Z5137,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6434,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3198,Z7071,Z3198,Z3198⟩⟩,⟨⟨Z936,Z4450,Z936,Z936⟩,⟨(R Z1552 u90 90),Z5365,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2538 113),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,(R (R Z7174 u82 82) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z287,Z3733,Z7423,Z287⟩,⟨(R (R Z1123 u82 82) u88 88),Z4791,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5994 u4 4) u68 68),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2798 102),(R (R Z6828 u4 4) u68 68),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3988,Z7584,(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1296 26),(R Z4963 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2165,(R Z6198 u82 82),Z2165,Z2165⟩,⟨(R u63 Z3037 63),Z6937,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4194,(R Z7779 u104 104),(R u15 Z727 15)⟩,⟨Z1478,Z5201,Z1478,Z1478⟩,⟨Z2354,Z6558,Z2354,Z2354⟩,⟨(R Z3224 u128 128),Z7096,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z975,Z4524,Z975,Z975⟩,⟨(R Z1653 u88 88),Z5440,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2570 113),(R (R (R (R Z6750 u4 4) u68 68) u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,(R (R Z7203 u82 82) u88 88),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34091 ok34091)
