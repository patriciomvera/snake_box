import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119859854393368) (lf 9003074065242245660740) (lf 90117)) (node (lf 31338833174537) (lf 1080981568782778396) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611341) (lf 891787497707962376) (lf 15906611341) (lf 15906611341)) (node (lf 1135041812513980628) (lf 1062942977795899428) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5033517067) (lf 1116999921649516590) (lf 5033517067) (lf 5033517067)) (node (lf 129753983303820) (lf 1117005968963469358) (lf 129753983303820) (lf 129753983303820)) (node (lf 134705007206549) (lf 666609713080860684) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224719037) (lf 134148204068900) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5704491029) (lf 981870490338148380) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669491) (lf 1004411578487455764) (lf 135802102669491) (lf 135802102669491)) (node (lf 193522637176864) (lf 7748479264659274694668) (lf 193522637176864) (lf 193522637176864)) (node (lf 3490079) (lf 846777889042399280) (lf 3490079) (lf 3490079))) (node (node (lf 6936696433977169445004) (lf 981877083783626776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 122610043519032) (lf 16980091037) (lf 16980091037)) (node (lf 13429788191944845590572) (lf 801722104512135188) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244397) (lf 1062947375842918450) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1335435) (lf 113262785167388) (lf 9003002015344788996178) (lf 1335435)) (node (lf 101166412513416) (lf 1080966176425066536) (lf 101166412513416) (lf 101166412513416)) (node (lf 63228026200147) (lf 7305676339897124077576) (lf 63228026200147) (lf 63228026200147)) (node (lf 2039929) (lf 882803388063301668) (lf 2039929) (lf 2039929))) (node (node (lf 9731940491) (lf 981891933633462330) (lf 9731940491) (lf 9731940491)) (node (lf 130853629116558) (lf 981901280824475732) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804250415255) (lf 846753699786424332) (lf 135804250415255) (lf 135804250415255)) (node (lf 974959) (lf 801734195516145706) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 819749699845537836) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 122609103093796) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925315) (lf 1098997065730392076) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 118760409694256) (lf 3178801) (lf 3178801))) (node (node (lf 1269911) (lf 131953609588760) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 1004418178912763974) (lf 614467) (lf 614467)) (node (lf 15906676909) (lf 972880883537641492) (lf 15906676909) (lf 15906676909)) (node (lf 3391869) (lf 972888582535069752) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000343173) (lf 981891932425502760) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 927837192293040172) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8043744303020015894674) (lf 972875385174114312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315055288) (lf 882808885621522468) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11745239183) (lf 1117009268907638868) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376418857106) (lf 1135039062123446362) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 7231889365801174908940) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 972878685990748202) (lf 1056889) (lf 1056889))) (node (node (lf 12550643867) (lf 131953610326070) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 122606955397162) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 1062930883167944724) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 129756868476976) (lf 3506491) (lf 3506491))) (node (node (lf 352291) (lf 136355548954648) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 134155385634932) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175186156) (lf 909808495569223700) (lf 16175186156) (lf 16175186156)) (node (lf 94568939913260) (lf 9002893916859104002108) (lf 94568939913260) (lf 94568939913260)))) (node (node (node (lf 13355901063) (lf 131954482970668) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 972885280778911752) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329366109) (lf 990900775847247908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 94567664025624) (lf 5570207763) (lf 5570207763)) (node (lf 7852204069) (lf 1004393985764278284) (lf 7852204069) (lf 7852204069)) (node (lf 8389369885) (lf 1062926485121531916) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 972888581595545642) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280084) (lf 131955757809750) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 14966128688) (lf 8389107771) (lf 8389107771)) (node (lf 13282196222757368004648) (lf 9002776801278559600660) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490135) (lf 846774593460338738) (lf 3490135) (lf 3490135))) (node (node (lf 127005875314855) (lf 927837191219298332) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486246156182241290) (lf 6567707497755597504520) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 68727597867093) (lf 828753594659684388) (lf 68727597867093) (lf 68727597867093)) (node (lf 138551552508028) (lf 972886384317087812) (lf 138551552508028) (lf 138551552508028))))) (node (node (node (node (lf 155659) (lf 136352529055768) (lf 990910678565617734) (lf 155659)) (node (lf 26940786647049) (lf 1117024659453181980) (lf 26940786647049) (lf 26940786647049)) (node (lf 129757137682572) (lf 74773770305544) (lf 129757137682572) (lf 129757137682572)) (node (lf 8121147447) (lf 103358119936036) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624254603) (lf 878304194132918326) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 1080983769014026286) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406036) (lf 6789068428839538032652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664527069) (lf 9002812839971183280166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85771907383428) (lf 774711504548495400) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 1004423673115541524) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 8707709956493916209164) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 1062950674377408560) (lf 3309861) (lf 3309861))) (node (node (lf 8117414155484147122316) (lf 819749693805658136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 122610043551804) (lf 516151) (lf 516151)) (node (lf 1639378441399468076) (lf 7231952420594004721684) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3482023) (lf 972880885953560632) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 131952335355932) (lf 1099008059235991656) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 8043735271623384268840) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 801715503818473480) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 97863514603556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 95117487743109) (lf 116562058567764) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227842879528) (lf 131955758317654) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798002144061571222) (lf 945832893064970252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105583) (lf 891806189405732906) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 981879286431170604) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 14966128676) (lf 66524279021593) (lf 66524279021593)) (node (lf 1597603) (lf 765693303332306964) (lf 1597603) (lf 1597603)) (node (lf 3326257) (lf 1098986069003108400) (lf 3326257) (lf 3326257))) (node (node (lf 1826967) (lf 119860592590872) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 1062972120894373958) (lf 1663171) (lf 1663171)) (node (lf 16175194347) (lf 9002857866071852417044) (lf 16175194347) (lf 16175194347)) (node (lf 3539325) (lf 990910677626093624) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221666949) (lf 1134999476013858856) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 927841590339616812) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 6936804508817045258248) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 118759872757796) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 1135024766928781398) (lf 11745222791) (lf 11745222791)) (node (lf 3825623061) (lf 122604673597448) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675162) (lf 765688909446594572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 7453331375972059414570) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627467) (lf 981886983012565050) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 1004423674591936554) (lf 138001394393259) (lf 138001394393259)) (node (lf 134156258156740) (lf 7453232284685629177876) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227973) (lf 1098999263142838320) (lf 3227973) (lf 3227973))) (node (node (lf 3020234789) (lf 6862945485923151052828) (lf 3020234789) (lf 3020234789)) (node (lf 8486466157489704943750) (lf 129757338239080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 990910675210174484) (lf 1990771) (lf 1990771)) (node (lf 100066498052150) (lf 972888582803505212) (lf 100066498052150) (lf 100066498052150)))) (node (node (node (lf 9740061028098481635332) (lf 1135014320024813612) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1080981569856520236) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785941) (lf 972886380290555912) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419804) (lf 111057654333476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013707411) (lf 13825605656) (lf 12013707411) (lf 12013707411)) (node (lf 7852236821) (lf 1004411577950584844) (lf 7852236821) (lf 7852236821)) (node (lf 139103053766869) (lf 801717706465624076) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326221) (lf 1098997067743658026) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 138554572406908) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094009373) (lf 1004406082942500914) (lf 4094009373) (lf 4094009373)) (node (lf 7181262891) (lf 882786895388868628) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 8707746006181656166450) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707362447522) (lf 8043600157037493141532) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893197963) (lf 7305577260705321746440) (lf 13893197963) (lf 13893197963)) (node (lf 112434676557187077582389332) (lf 91266444738596) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 107213926793240) (lf 972888583340376132) (lf 107213926793240) (lf 107213926793240))))) (node (node (node (node (lf 1204357) (lf 878294296783290396) (lf 1062958370959196230) (lf 1204357)) (node (lf 57727112224777) (lf 7822194198753371848744) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 6789149491433807593480) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 115454224236580) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 963877534855512118) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 7822257256844736544822) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 972858892767887372) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 8707709970787567370278) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 954848892909928580) (lf 113260973129768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685179542) (lf 122606686879780) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990885) (lf 972886380558991372) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 909830483788398640) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 981879282806915096) (lf 221207) (lf 221207)) (node (lf 17248526497) (lf 1004413780731969604) (lf 17248526497) (lf 17248526497)) (node (lf 15906726061) (lf 972878684514353172) (lf 15906726061) (lf 15906726061)) (node (lf 3375481) (lf 7305793459875714990136) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 1135014318951071772) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 1080981569588084776) (lf 102816082665643) (lf 102816082665643)) (node (lf 118211795902611) (lf 891787497708060680) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775325369) (lf 882806686598234148) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11611021453) (lf 16107815107) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 138554572914812) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 1062926485121433612) (lf 136354006221012) (lf 136354006221012)) (node (lf 2056415) (lf 93465468076074) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598984) (lf 819750799357165614) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622825) (lf 1004403883113906214) (lf 16711622825) (lf 16711622825)) (node (lf 7852597349) (lf 846758097832935444) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 1062958370958917680) (lf 3408183) (lf 3408183))) (node (node (lf 2214830105) (lf 963886874261880856) (lf 2214830105) (lf 2214830105)) (node (lf 15369674949) (lf 1004423676739420234) (lf 15369674949) (lf 15369674949)) (node (lf 16040943823) (lf 8707745989688981749780) (lf 16040943823) (lf 16040943823)) (node (lf 3441023) (lf 990893080071340088) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4765048839) (lf 837764099630121004) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 9297978762848117375020) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135158341) (lf 9002839845076273135624) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 1098981670956531748) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520417976457) (lf 1135026965952036954) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236851) (lf 1004411577682149384) (lf 7852236851) (lf 7852236851)) (node (lf 6241869909) (lf 828739301008605196) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 9002857878166480322602) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 119860593033306) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 122607492284464) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6912794663) (lf 9002758786880050085908) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 6936804531906789441586) (lf 3162443) (lf 3162443))) (node (node (lf 1368103) (lf 9150341751067296202780) (lf 1368103) (lf 1368103)) (node (lf 860231) (lf 630578717038575624) (lf 860231) (lf 860231)) (node (lf 16846332147) (lf 990873288862040084) (lf 16846332147) (lf 16846332147)) (node (lf 13826023568) (lf 9002956967253887303740) (lf 13826023568) (lf 13826023568)))) (node (node (node (lf 79174032212100) (lf 113261375938606) (lf 79174032212100) (lf 79174032212100)) (node (lf 59927477723149) (lf 1135039059036438572) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510599237829) (lf 9002902895471056437256) (lf 121510599237829) (lf 121510599237829)) (node (lf 114852675792886373586534460) (lf 120960775323684) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013756563) (lf 138548129792024) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950965997588) (lf 1099000914021089292) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 16980353237) (lf 7231952416195958210572) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 828760191729549360) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638229) (lf 113260166873112) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107373) (lf 1004423675128807474) (lf 12685107373) (lf 12685107373)) (node (lf 15906726059) (lf 81370840170516) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 909824988243640370) (lf 3490145) (lf 3490145))) (node (node (lf 1384489) (lf 981897978934149148) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 9002677715489687502856) (lf 15906463941) (lf 15906463941)) (node (lf 139104933028069) (lf 801734195516096548) (lf 139104933028069) (lf 139104933028069)) (node (lf 107214597963800) (lf 8117513256112264724548) (lf 107214597963800) (lf 107214597963800))))) (node (node (node (node (lf 1204359) (lf 878297595318222876) (lf 1098997069891141706) (lf 1204359)) (node (lf 57728185999369) (lf 9297933724652820332584) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 9002758780282980319240) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 129749620228132) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 1135014320695902262) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 1080983769550897206) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415315) (lf 765688905285795852) (lf 135804250415315) (lf 135804250415315)) (node (lf 9335178535360133824700) (lf 118758396723238) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5838675991) (lf 131952670801960) (lf 5838675991) (lf 5838675991)) (node (lf 3825655833) (lf 122607894986788) (lf 3825655833) (lf 3825655833)) (node (lf 1990887) (lf 972892977628856332) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 103361072824368) (lf 3440941) (lf 3440941))) (node (node (lf 1319067) (lf 954858784151683096) (lf 1319067) (lf 1319067)) (node (lf 17181409440) (lf 122608700686404) (lf 17181409440) (lf 17181409440)) (node (lf 16980517101) (lf 9002839851673342902292) (lf 16980517101) (lf 16980517101)) (node (lf 3506553) (lf 8707746009480191049784) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483200005) (lf 837761900606865448) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 1117024660258488360) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361377491) (lf 1062924286098276360) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956054201) (lf 990893079265738788) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6346382602072256233604) (lf 138552291123324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133603213598867) (lf 9298140914424935563348) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644776148) (lf 8707610877302113878028) (lf 16644776148) (lf 16644776148)) (node (lf 1153058960071049438) (lf 7231925411090868355114) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 6107144219) (lf 131953073455150) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 1004418176765280294) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693637) (lf 945837291111481364) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 118761349333040) (lf 3359035) (lf 3359035))) (node (node (lf 1319069) (lf 1135023662652096536) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 122609640210514) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 972886381095862292) (lf 16040714415) (lf 16040714415)) (node (lf 89620667826204) (lf 7305793462074738245692) (lf 89620667826204) (lf 89620667826204)))) (node (node (node (lf 13355786375) (lf 963864889196724268) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 954876382243618860) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 846751503716155400) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 1062957271447273508) (lf 16846119099) (lf 16846119099))) (node (node (lf 87970662170760) (lf 138554572824700) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094107685) (lf 1004423672310235144) (lf 4094107685) (lf 4094107685)) (node (lf 51133398294557) (lf 909804095509233676) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 882798992432857130) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 981901276663726164) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126002723126591642) (lf 122609103093808) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577781927) (lf 7231889370199221420052) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 9002839868166017318962) (lf 3162451) (lf 3162451))) (node (node (lf 100617059377319) (lf 7822194192156302082076) (lf 100617059377319) (lf 100617059377319)) (node (lf 565257) (lf 972854494452875272) (lf 565257) (lf 565257)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699)) (node (lf 16107462800) (lf 1098997068951617596) (lf 16107462800) (lf 16107462800)))) (node (node (node (lf 92368641532036) (lf 981891932828155950) (lf 92368641532036) (lf 92368641532036)) (node (lf 130303739125901) (lf 9297978763947629002798) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 990866691792273416) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067180253) (lf 120953259130916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1220629) (lf 819740903752515612) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1004400583371014164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135028616763703452) (lf 9002839847275296391180) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490077) (lf 990889780730806320) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 1116978477548142616) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021037) (lf 1004410481391730744) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846250155) (lf 6936777493816350752788) (lf 16846250155) (lf 16846250155)) (node (lf 3342691) (lf 1062968271261499442) (lf 3342691) (lf 3342691))) (node (node (lf 57727112241189) (lf 8043735265026314502172) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463885) (lf 801715503818375176) (lf 15906463885) (lf 15906463885)) (node (lf 9298276040563618513108) (lf 891806189405683748) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 116559171977240) (lf 1098997069488488516) (lf 116559171977240) (lf 116559171977240)))))) (node (node (node (node (node (lf 286725) (lf 16107462680) (lf 7748542346939895201862) (lf 286725)) (node (lf 57728185999399) (lf 1080983767806066716) (lf 57728185999399) (lf 57728185999399)) (node (lf 129757137682628) (lf 945830694041714696) (lf 129757137682628) (lf 129757137682628)) (node (lf 1135043461982748884) (lf 1098971775351734308) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9597722763) (lf 1135002774548742190) (lf 9597722763) (lf 9597722763)) (node (lf 129754989961356) (lf 1080980470479093806) (lf 129754989961356) (lf 129754989961356)) (node (lf 134704470204565) (lf 6272559594774731063308) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224653533) (lf 1099008059235991588) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980732527781374738436) (lf 131951865495580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1004413777510744084) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 972880883000770572) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 882806686598234160) (lf 3178789) (lf 3178789))) (node (node (lf 8117288054694580748428) (lf 131952669949976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 122607895380024) (lf 139100905906333) (lf 139100905906333)) (node (lf 1639370194860933164) (lf 8707664924895688933396) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3309933) (lf 1098976173398753330) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1597579) (lf 954870333855924252) (lf 1098999269853921372) (lf 1597579)) (node (lf 101166412513416) (lf 9297996775047603634216) (lf 101166412513416) (lf 101166412513416)) (node (lf 63228026216531) (lf 7453250292487068925960) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077753) (lf 891810587452260388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537246859) (lf 1116999922454822970) (lf 10537246859) (lf 10537246859)) (node (lf 1071952929991475342) (lf 131955624099924) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116066455) (lf 882782497342259212) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093889000144529899582) (lf 828755793683021866) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14429642887) (lf 837764098355052588) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 122609640030244) (lf 3825541145) (lf 3825541145)) (node (lf 1925283) (lf 1062926485121990668) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 990899676335603760) (lf 3211569) (lf 3211569))) (node (node (lf 1269903) (lf 954865381221548056) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 122610043633734) (lf 680003) (lf 680003)) (node (lf 16980484269) (lf 8117414150532183326740) (lf 16980484269) (lf 16980484269)) (node (lf 3416479) (lf 9002920936257845018680) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 131952670957608) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 7822203208151649861676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929188018558074372242) (lf 8117369107938839773192) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410180837560) (lf 891816085010481188) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 13892722831) (lf 1135023667417153620) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1135043461646352504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 7305676342096147333132) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050873) (lf 8707691958588081111082) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 1116992772810670134) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 1004403883382341674) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443613413) (lf 1098959680723779604) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 134154915053616) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 138554572242968) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 122610311299164) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140753663541484) (lf 9002920916466635718676) (lf 140753663541484) (lf 140753663541484)) (node (lf 107213927612460) (lf 972886383780216892) (lf 107213927612460) (lf 107213927612460)))) (node (node (node (lf 13356032135) (lf 1116987276527599660) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 1080980470344876076) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704738771155) (lf 882780300735184904) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329366077) (lf 108858631045156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570453523) (lf 95667175669784) (lf 5570453523) (lf 5570453523)) (node (lf 7852204053) (lf 122604942131212) (lf 7852204053) (lf 7852204053)) (node (lf 68725718556701) (lf 1098955282677366796) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178765) (lf 909820590197129258) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280076) (lf 131956026245210) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 129757338239024) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925227) (lf 801722100888240148) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 9002857882564526833714) (lf 3359067) (lf 3359067))) (node (node (lf 100617059360903) (lf 1080959578549895196) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 6789068426640514777096) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389599349) (lf 846767993437601828) (lf 8389599349) (lf 8389599349)) (node (lf 107212852920344) (lf 891820485338775620) (lf 107212852920344) (lf 107212852920344))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860440) (lf 118760544206918) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 1135039057962696732) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970471896088716) (lf 1062924286098178056) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986667575) (lf 107756703318052) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 113261912809526) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 9298140893534214635566) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9002984002601856041108) (lf 6936642381429482881036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664527037) (lf 972878685722312742) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 954848892909928580) (lf 783718703803252776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 828762948696850582) (lf 122605479460884) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 106994141370981130044981282) (lf 9002857861673805905932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 1098979471933243440) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615890572) (lf 837764092583575576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516143) (lf 122608163815484) (lf 516143) (lf 516143)) (node (lf 139104396091627) (lf 7305739396888977145876) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277173) (lf 846777891995222072) (lf 3277173) (lf 3277173)))) (node (node (node (lf 872488965) (lf 131954482839580) (lf 872488965) (lf 872488965)) (node (lf 25841543503883) (lf 1080980470076440616) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438020456222074355730) (lf 828737101985349640) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710125199416) (lf 1062947375842476068) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731940485) (lf 117661570195542) (lf 9731940485) (lf 9731940485)) (node (lf 167129056133164) (lf 1117012568180719706) (lf 167129056133164) (lf 167129056133164)) (node (lf 9076798002144061472918) (lf 118756651335692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105567) (lf 909820588183650346) (lf 2105567) (lf 2105567))) (node (node (lf 84626873552489231146975240) (lf 131952939237420) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639145) (lf 129757338239012) (lf 12416639145) (lf 12416639145)) (node (lf 8929278100447367282850) (lf 81367081975828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 118760543928368) (lf 3391797) (lf 3391797))) (node (node (lf 1826959) (lf 16107814936) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 1099000917913403462) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 7305793440084505690132) (lf 16175194343) (lf 16175194343)) (node (lf 3359103) (lf 118759604682808) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 1135014319756378152) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 7822239236948668891180) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 972878683709046792) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 990895278289027108) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 131956026663002) (lf 13892706439) (lf 13892706439)) (node (lf 7852204083) (lf 1004393985495842824) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029609626) (lf 8707628891700623392780) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 972880885014036522) (lf 2105593) (lf 2105593))) (node (node (lf 14698111115) (lf 131953878761530) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 122606955855914) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892455) (lf 972868788909555732) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 129749620686896) (lf 3260741) (lf 3260741))) (node (node (lf 3020201989) (lf 7822176177757792567324) (lf 3020201989) (lf 3020201989)) (node (lf 581701) (lf 134155384815720) (lf 581701) (lf 581701)) (node (lf 7852679251) (lf 118757188763668) (lf 7852679251) (lf 7852679251)) (node (lf 107214598701110) (lf 909830485801779260) (lf 107214598701110) (lf 107214598701110)))) (node (node (node (lf 92918464454791) (lf 819750800632234030) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 1080983768879808556) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470319301) (lf 8117459179931387346952) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658419772) (lf 1098989367538040868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161191059) (lf 116557896908824) (lf 14161191059) (lf 14161191059)) (node (lf 7852040213) (lf 122610043158540) (lf 7852040213) (lf 7852040213)) (node (lf 121510733455517) (lf 8707664920497642422284) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326229) (lf 9003001993354556440618) (lf 3326229) (lf 3326229))) (node (node (lf 103914386186381) (lf 1135043455203901560) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107757) (lf 1004410480989077554) (lf 8389107757) (lf 8389107757)) (node (lf 16040960235) (lf 891794094777827348) (lf 16040960235) (lf 16040960235)) (node (lf 3375457) (lf 9002893911361545863218) (lf 3375457) (lf 3375457))) (node (node (lf 8486285992611741450374) (lf 1080963976596471836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 972858892499451912) (lf 14698504331) (lf 14698504331)) (node (lf 139104933028083) (lf 1062940778772611108) (lf 139104933028083) (lf 139104933028083)) (node (lf 95668450738200) (lf 8117477227315245695044) (lf 95668450738200) (lf 95668450738200))))) (node (node (node (node (lf 1335429) (lf 774708756574732316) (lf 1098987168515031110) (lf 1335429)) (node (lf 31339370061833) (lf 8043555127638289121320) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071978770998051014) (lf 6936723444023752441864) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 14495907876) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206980094170578948) (lf 981891933365026870) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 96218744414351) (lf 131955221250102) (lf 96218744414351) (lf 96218744414351)) (node (lf 1540295949585891350) (lf 8707529812508821061644) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445872513900345131196) (lf 882796793409601574) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 116558702747780) (lf 954855489643642920) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107986125593821334) (lf 122606955348004) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876163) (lf 8707754992490189996044) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 945859281344233520) (lf 3195179) (lf 3195179))) (node (node (lf 221199) (lf 131952938418200) (lf 221199) (lf 221199)) (node (lf 12617973920) (lf 1004418178778546244) (lf 12617973920) (lf 12617973920)) (node (lf 139104396091621) (lf 8117396136133673811988) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408249) (lf 7748515317645549535288) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 774711505823563816) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 9150548923247225389096) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361361107) (lf 118756382998536) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303956283609) (lf 909828284765110308) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537246853) (lf 136353267605624) (lf 10537246853) (lf 10537246853)) (node (lf 3959873587) (lf 1135043459364651128) (lf 3959873587) (lf 3959873587)) (node (lf 14564376788) (lf 1098955282677268492) (lf 14564376788) (lf 14564376788)) (node (lf 2023663) (lf 1062942977795948586) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345582600) (lf 837765197866680366) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136351858475176) (lf 1004406082137194534) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258181) (lf 882786895388770324) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 1098987168514752560) (lf 3424567) (lf 3424567))) (node (node (lf 270365) (lf 981901273039798296) (lf 270365) (lf 270365)) (node (lf 14295801989) (lf 122609103339594) (lf 14295801989) (lf 14295801989)) (node (lf 16040943791) (lf 9002893894868871446548) (lf 16040943791) (lf 16040943791)) (node (lf 3539327) (lf 9003002001051137835064) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9597689991) (lf 878304193461829676) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 7822257251347178405932) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 7231970428395444469768) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 891820483057057828) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 136355549307000) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3422855189) (lf 1004413776705437704) (lf 3422855189) (lf 3422855189)) (node (lf 8389369947) (lf 846753699786522636) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 7305793452179133595690) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069837) (lf 16107815056) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126003273486450858) (lf 122608163455024) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16040911047) (lf 765693303735009300) (lf 16040911047) (lf 16040911047)) (node (lf 3260747) (lf 972878686527619122) (lf 3260747) (lf 3260747))) (node (node (lf 30239724216359) (lf 9297915703657241051164) (lf 30239724216359) (lf 30239724216359)) (node (lf 581641) (lf 6272523563778688778248) (lf 581641) (lf 581641)) (node (lf 16443662547) (lf 9003001981259928535060) (lf 16443662547) (lf 16443662547)) (node (lf 116561319952468) (lf 990910677894529084) (lf 116561319952468) (lf 116561319952468)))) (node (node (node (lf 756683911430455428) (lf 963865988708352046) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90673421238057828838834188) (lf 9298276000423524368428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134705007239381) (lf 972892977360420872) (lf 134705007239381) (lf 134705007239381)) (node (lf 139105067245805) (lf 14496366628) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161240211) (lf 756690508969213980) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 122605478903828) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 972878683977482252) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 846774590507466800) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 954848888546885656) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107357) (lf 122607492726834) (lf 12685107357) (lf 12685107357)) (node (lf 16040943819) (lf 1062930883168043028) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 9002920932959310135346) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 131955221037084) (lf 26940786663461) (lf 26940786663461)) (node (lf 13624713357) (lf 747672307484622856) (lf 13624713357) (lf 13624713357)) (node (lf 139104933028053) (lf 828755793682972708) (lf 139104933028053) (lf 139104933028053)) (node (lf 102265520603160) (lf 9002956971651933814852) (lf 102265520603160) (lf 102265520603160))))) (node (node (node (node (lf 1335431) (lf 819744752848519196) (lf 9003002010946742485066) (lf 1335431)) (node (lf 101716168335497) (lf 7822203205952626606120) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 765686706665242632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 134148203610148) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206988891270258692) (lf 113262785413178) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 96218677297294) (lf 1117024661198012470) (lf 96218677297294) (lf 96218677297294)) (node (lf 119311441748119) (lf 76969035464716) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872510601273245884) (lf 1098997067475222566) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 5838921751) (lf 1116985076229275688) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 122608163455012) (lf 8120639543) (lf 8120639543)) (node (lf 1892547) (lf 990910674673303564) (lf 1892547) (lf 1892547)) (node (lf 3408175) (lf 1062952873400696880) (lf 3408175) (lf 3408175))) (node (node (lf 1319063) (lf 131953072652312) (lf 1319063) (lf 1319063)) (node (lf 17181376672) (lf 1062972120760156228) (lf 17181376672) (lf 17181376672)) (node (lf 139104396091565) (lf 7231970434992514236436) (lf 139104396091565) (lf 139104396091565)) (node (lf 3187075) (lf 9002893914660080746552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 878304193193394216) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 1135039058768003112) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 1098953083654111240) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284696) (lf 101162049536036) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1171471) (lf 963886881576763476) (lf 1171471) (lf 1171471)) (node (lf 837769598262853778) (lf 1117024663211278420) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 765688905688498188) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 7453286339975785627690) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1135002773273673774) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 122610043371558) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693605) (lf 118757188206612) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 1098993765584617520) (lf 3391803) (lf 3391803))) (node (node (lf 1319057) (lf 131955757334552) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 122610312216668) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 891794097059708948) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 107212853870620) (lf 972885284268572732) (lf 107212853870620) (lf 107212853870620)))) (node (node (node (lf 11208351879) (lf 963877534184423468) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 131955221168172) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045589) (lf 8707709954294892953608) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298289549712696230074) (lf 1098986069003108388) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970662154376) (lf 1135043458626453624) (lf 87970662154376) (lf 87970662154376)) (node (lf 4094107669) (lf 122604674154504) (lf 4094107669) (lf 4094107669)) (node (lf 68725718605853) (lf 118756651433996) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 8707746001783609655338) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 131955623592020) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 122609640030256) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 7453250299084138692628) (lf 15503777959) (lf 15503777959)) (node (lf 3277139) (lf 7231970451485188653106) (lf 3277139) (lf 3277139))) (node (node (lf 96218610196615) (lf 8043555121041219354652) (lf 96218610196615) (lf 96218610196615)) (node (lf 7046995977) (lf 8707493781512778776584) (lf 7046995977) (lf 7046995977)) (node (lf 16309182643) (lf 765703198936973348) (lf 16309182643) (lf 16309182643)) (node (lf 16107724944) (lf 9003002003250161090620) (lf 16107724944) (lf 16107724944)))) (node (node (node (lf 1138699) (lf 131953073610798) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 1080966176827719726) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771093) (lf 9003001974662858768392) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067180221) (lf 1062970465587003428) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1946361877) (lf 837755302262030364) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407757334) (lf 1004403881905946644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 7231970430594467725324) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 97863514603568) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 1134992876326060056) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021021) (lf 1004411580903374904) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772246187) (lf 7231925398996240449556) (lf 15772246187) (lf 15772246187)) (node (lf 3178857) (lf 1098997068280528946) (lf 3178857) (lf 3178857))) (node (node (lf 31339370061863) (lf 1080980469271134236) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906611397) (lf 828737101985251336) (lf 15906611397) (lf 15906611397)) (node (lf 1135043461982863588) (lf 909820588183601188) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 116561319460888) (lf 9003002007648207601732) (lf 116561319460888) (lf 116561319460888)))))) (node (node (node (node (node (lf 548869) (lf 16107724824) (lf 972892981521170502) (lf 548869)) (node (lf 57727112241161) (lf 9150566931048665137180) (lf 57727112241161) (lf 57727112241161)) (node (lf 120959836651660) (lf 118756382900232) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023543) (lf 97859890708516) (lf 2023543) (lf 2023543))) (node (node (lf 10403029131) (lf 1135014320159031342) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 9298113871936450363438) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 666609713886167052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224653501) (lf 118758396264486) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 117108525670547) (lf 1116978479159509020) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 1004418175557320724) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 8117414146134136815628) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 118759604289584) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939732) (lf 1116985074618007576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135011022429847708) (lf 1099000916973879352) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1639378441399517228) (lf 9002812830075578630164) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3342701) (lf 9003074055346641010738) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1335443) (lf 963877533110681628) (lf 134154915053672) (lf 1335443)) (node (lf 12349415560) (lf 131955221135400) (lf 12349415560) (lf 12349415560)) (node (lf 102158438020456222141603906) (lf 765686710423339016) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 118759201587236) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11610988683) (lf 1135009371618508858) (lf 11610988683) (lf 11610988683)) (node (lf 26941189365801) (lf 1117009269645836372) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061571270) (lf 891789696731217932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 846770192460939306) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 113261241565228) (lf 14429905047) (lf 14429905047)) (node (lf 8120639529) (lf 14967046180) (lf 8120639529) (lf 8120639529)) (node (lf 1990851) (lf 9003074034455920082956) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 107759119401008) (lf 3244337) (lf 3244337))) (node (node (lf 1826971) (lf 131953878056984) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1004423676470984774) (lf 1614019) (lf 1614019)) (node (lf 9298240007368016167084) (lf 846758100785922068) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3441021) (lf 945857083797553208) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 1116985077504344104) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 1080959579623637036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206032956583854226) (lf 801715507442368520) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 909830483788398628) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 981902379597906006) (lf 11745222795) (lf 11745222795)) (node (lf 4094107699) (lf 1004379691844468744) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029675210) (lf 7453250294686092181516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050865) (lf 9002839863767970807850) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 1135007171320184886) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 1004410480452206634) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906676933) (lf 6272640663966070390804) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 120953259130928) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 6346436651858344083484) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1062972122370768988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17181843694) (lf 972892978165727252) (lf 17181843694) (lf 17181843694)) (node (lf 95668451541038) (lf 891816087292264508) (lf 95668451541038) (lf 95668451541038)))) (node (node (node (lf 1122313) (lf 1116999921515298860) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 9150539918246993887276) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311307530389) (lf 8707745983091911983112) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329235005) (lf 1062958370958917668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659219) (lf 100065222246424) (lf 10134659219) (lf 10134659219)) (node (lf 4093943829) (lf 1004403881369075724) (lf 4093943829) (lf 4093943829)) (node (lf 12839492372788973043740) (lf 6936777489418304241676) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3244301) (lf 9002920928561263624234) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736230924) (lf 1135026962529484890) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 134155384815664) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315742795) (lf 828743699055116308) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 972885283597484082) (lf 3391835) (lf 3391835))) (node (node (lf 127005875364007) (lf 927841589265874972) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 6936642379230459625480) (lf 14698537163) (lf 14698537163)) (node (lf 8121131093) (lf 882796790993436708) (lf 8121131093) (lf 8121131093)) (node (lf 107213658325016) (lf 8707755023276515573828) (lf 107213658325016) (lf 107213658325016))))) (node (node (node (node (lf 1106053) (lf 138551552344088) (lf 990900776652734534) (lf 1106053)) (node (lf 31338833158153) (lf 6420241649148895789096) (lf 31338833158153) (lf 31338833158153)) (node (lf 129757137633420) (lf 1098953083654012936) (lf 129757137633420) (lf 129757137633420)) (node (lf 16712130803) (lf 108856349163556) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476885643) (lf 113262785380406) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1117024660661141550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002017000365523092) (lf 7231790286609372577804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664395965) (lf 828753597881057318) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 116558702747794) (lf 819747500822282280) (lf 116558702747794) (lf 116558702747794)) (node (lf 1107986675685277862) (lf 1062972117538930708) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1892581) (lf 972885281047347212) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 882808885621522480) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 113261240746008) (lf 270363) (lf 270363)) (node (lf 12685090977) (lf 1099000917242314812) (lf 12685090977) (lf 12685090977)) (node (lf 16175177963) (lf 7453313349478921994260) (lf 16175177963) (lf 16175177963)) (node (lf 3309941) (lf 8707709980683172020280) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1409359877) (lf 1116982328255512604) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 9150539916047970631720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953392339) (lf 846751500763267080) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554777) (lf 1098976173398310948) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 95118293082253) (lf 119860593451098) (lf 95118293082253) (lf 95118293082253)) (node (lf 167129056133160) (lf 1135026966690234458) (lf 167129056133160) (lf 167129056133160)) (node (lf 9076798001593970114710) (lf 990868890009763852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 118758664699946) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598996) (lf 1116987275252531244) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622839) (lf 134155384815652) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 801722100888141844) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 990900775847247920) (lf 3424565) (lf 3424565))) (node (node (lf 999887088542466190) (lf 136353267253272) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1613893) (lf 1004418179181199434) (lf 1613893) (lf 1613893)) (node (lf 16175194319) (lf 972885281584218132) (lf 16175194319) (lf 16175194319)) (node (lf 3383707) (lf 1062968271664152632) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 783720904101576748) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350187) (lf 1080963977670213676) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327672045651) (lf 8117396129536604045320) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 103361072824356) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 1117012567442522202) (lf 13892968591) (lf 13892968591)) (node (lf 4094058533) (lf 1004403881100640264) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956382669815962) (lf 9002776796880513089548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 846770195413827626) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 1116994971833925690) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 1062972119015325738) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 8117315071340380995604) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 134148204068912) (lf 3293509) (lf 3293509))) (node (node (lf 6778363941) (lf 8043537106642709839900) (lf 6778363941) (lf 6778363941)) (node (lf 7047012421) (lf 1099008066416705644) (lf 7047012421) (lf 7047012421)) (node (lf 7718199347) (lf 1062968269248233492) (lf 7718199347) (lf 7718199347)) (node (lf 102265521307706) (lf 9002920938456868274236) (lf 102265521307706) (lf 102265521307706)))) (node (node (node (lf 92918464454789) (lf 878301994572759086) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723173) (lf 9298140892434703007788) (lf 59927477723173) (lf 59927477723173)) (node (lf 117112149942421) (lf 891787499989942280) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658288700) (lf 115455700910116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 16107307032) (lf 12013723795) (lf 12013723795)) (node (lf 11363464596172407341076) (lf 1004423672578670604) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 16980353243) (lf 9002812825677532119052) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 1062942977796407338) (lf 3375385) (lf 3375385))) (node (node (lf 121508719730843) (lf 756690501989793816) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107741) (lf 1004411580500721714) (lf 8389107741) (lf 8389107741)) (node (lf 16846266603) (lf 118757188304916) (lf 16846266603) (lf 16846266603)) (node (lf 3408225) (lf 8117459203021131530290) (lf 3408225) (lf 3408225))) (node (node (lf 8486322021408760414342) (lf 927843788289163292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 666607518621007880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641320661) (lf 1098969576328445988) (lf 136905641320661) (lf 136905641320661)) (node (lf 107214061027352) (lf 9002920942854914785348) (lf 107214061027352) (lf 107214061027352))))) (node (node (node (node (lf 1597573) (lf 878296495806578716) (lf 8117513259410799607882) (lf 1597573)) (node (lf 57728186064937) (lf 1080958479843557416) (lf 57728186064937) (lf 57728186064937)) (node (lf 999912930287337614) (lf 972868788104249352) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 120952453464100) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206988890263601156) (lf 131953610481718) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403384971431) (lf 1135020368009855030) (lf 131403384971431) (lf 131403384971431)) (node (lf 1540295949585793046) (lf 9002677717688710758412) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9445872513900345000124) (lf 8707745999584586399782) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 963862688898400296) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 14965669924) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 972888579582279692) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 118759872757808) (lf 3309867) (lf 3309867))) (node (node (lf 188431) (lf 1116987273641295896) (lf 188431) (lf 188431)) (node (lf 17181409464) (lf 122610043617348) (lf 17181409464) (lf 17181409464)) (node (lf 16175177957) (lf 828743702276407316) (lf 16175177957) (lf 16175177957)) (node (lf 3424633) (lf 972885284000137272) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 783718705078321192) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 1080983768611373096) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410819158163) (lf 990866690986606600) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303956283577) (lf 945857082320945188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11610988677) (lf 136353267867768) (lf 11610988677) (lf 11610988677)) (node (lf 102816619585683) (lf 1080981572540874836) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354006221012) (lf 747674507178983436) (lf 136354006221012) (lf 136354006221012)) (node (lf 2023647) (lf 1098971775351783466) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 954858788178526254) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1004410480183771174) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 891794094777729044) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 118760812396592) (lf 3506487) (lf 3506487))) (node (node (lf 270361) (lf 131955623100440) (lf 270361) (lf 270361)) (node (lf 15369543813) (lf 122610043732050) (lf 15369543813) (lf 15369543813)) (node (lf 16040911055) (lf 7453376399873705295892) (lf 16040911055) (lf 16040911055)) (node (lf 10939924504) (lf 1098979471933636664) (lf 10939924504) (lf 10939924504)))) (node (node (node (lf 10134560903) (lf 113261241720876) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 1080966176693501996) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 7305757404690416893960) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 118760409694244) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 136355549569144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852154917) (lf 1004418174752014344) (lf 7852154917) (lf 7852154917)) (node (lf 6241869853) (lf 882782497342357516) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 7453367404769078444074) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 136353267449976) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 122608700391472) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16040911015) (lf 6567806583544469602324) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 828760194950823986) (lf 3293515) (lf 3293515))) (node (node (lf 88859811084653856798556166) (lf 6715389547731715719196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047012361) (lf 630578717843881992) (lf 7047012361) (lf 7047012361)) (node (lf 16443662515) (lf 1062930883168501780) (lf 16443662515) (lf 16443662515)) (node (lf 117660831580246) (lf 118759873118268) (lf 117660831580246) (lf 117660831580246)))) (node (node (node (lf 92368171745412) (lf 963877534318641198) (lf 92368171745412) (lf 92368171745412)) (node (lf 103915460059277) (lf 7822239238048180518958) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237781) (lf 118756383457288) (lf 121510599237781) (lf 121510599237781)) (node (lf 139105067245789) (lf 129756868476964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161436819) (lf 774704907478728732) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 1004396185324437524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053717661) (lf 828739304229896204) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 882803388063301680) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638221) (lf 981870486713761816) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091067) (lf 1099000916571226162) (lf 16980091067) (lf 16980091067)) (node (lf 16040943787) (lf 1098959680723877908) (lf 16040943787) (lf 16040943787)) (node (lf 3539297) (lf 990910677223440434) (lf 3539297) (lf 3539297))) (node (node (lf 31338833174565) (lf 1117005967755509788) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906611403) (lf 765686706262540296) (lf 15906611403) (lf 15906611403)) (node (lf 136905641205973) (lf 846770192460890148) (lf 136905641205973) (lf 136905641205973)) (node (lf 107214866432024) (lf 990910678431400004) (lf 107214866432024) (lf 107214866432024))))) (node (node (node (node (lf 1597575) (lf 878301993364799516) (lf 990910679370924114) (lf 1597575)) (node (lf 12349415590) (lf 9297942731852075089960) (lf 12349415590) (lf 12349415590)) (node (lf 1728595) (lf 6936741458422261956616) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 828760191729549348) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720907) (lf 954870335869190202) (lf 86321394720907) (lf 86321394720907)) (node (lf 130853629149350) (lf 1080980471284400186) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804250415303) (lf 801717702841630732) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056887) (lf 1062940778773151782) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 1134999474738790440) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 122608700391460) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892515) (lf 118756651892748) (lf 1892515) (lf 1892515)) (node (lf 3440943) (lf 1098981670956531760) (lf 3440943) (lf 3440943))) (node (node (lf 1319055) (lf 1116988373152940056) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 1099000917779185732) (lf 565315) (lf 565315)) (node (lf 16175177901) (lf 7305757411287486660628) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 972886383511781432) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 954855490918711336) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 9298275998224501112872) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 6936777487219280986120) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315284664) (lf 1062950674377408548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956875) (lf 981901280086278228) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322978) (lf 1117024663345496150) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 6789167508031340363788) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067577) (lf 9002812842170206535722) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 954863186225037366) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 1004423674323501094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 990873288056274964) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 120960775323696) (lf 3440955) (lf 3440955))) (node (node (lf 303139) (lf 131956025802776) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 14967046248) (lf 118211393151111) (lf 118211393151111)) (node (lf 140753663541484) (lf 9002902902068126203924) (lf 140753663541484) (lf 140753663541484)) (node (lf 92369916657704) (lf 882808888037507132) (lf 92369916657704) (lf 92369916657704)))) (node (node (node (lf 13355835527) (lf 981891932693938220) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 1117005968829251628) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 9002857859474782650376) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 909835981346619428) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 85771570872344) (lf 1204243) (lf 1204243)) (node (lf 7852236857) (lf 1099000913752653832) (lf 7852236857) (lf 7852236857)) (node (lf 8389369941) (lf 990868890009862156) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 891806191687614506) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 1117009265485086804) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 14967046192) (lf 4094124077) (lf 4094124077)) (node (lf 1108016365720617126) (lf 972870987932844052) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359063) (lf 972880885550907442) (lf 3359063) (lf 3359063))) (node (node (lf 127005338443943) (lf 1080958479038251036) (lf 127005338443943) (lf 127005338443943)) (node (lf 860169) (lf 666607514057605128) (lf 860169) (lf 860169)) (node (lf 9224480056519836713138) (lf 91262686642212) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 136352529252472) (lf 1062952873401057340) (lf 136352529252472) (lf 136352529252472)))) (node (node (node (lf 2885787659) (lf 131954482987054) (lf 2885787659) (lf 2885787659)) (node (lf 103365704237196) (lf 954876382377836590) (lf 103365704237196) (lf 103365704237196)) (node (lf 134705007206597) (lf 1062924286098735112) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067049149) (lf 1098999263142838308) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 46731190542357) (lf 113260167823388) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 1004406080929234964) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 7305757406889440149516) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 1062947375842476080) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730837) (lf 774711497837576216) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684992669) (lf 1004413779926663224) (lf 12684992669) (lf 12684992669)) (node (lf 9224444023324234301610) (lf 7305712375291212873748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211625) (lf 990889781536456754) (lf 3211625) (lf 3211625))) (node (node (lf 26940786663433) (lf 9150539909450900865052) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832672909) (lf 846751500763168776) (lf 14832672909) (lf 14832672909)) (node (lf 1135043461982863572) (lf 118758664650788) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 117658683621400) (lf 1062957271447568452) (lf 117658683621400) (lf 117658683621400)))))) (node (node (node (node (node (lf 90119) (lf 136350381572120) (lf 9002956972751445442630) (lf 90119)) (node (lf 31339370061861) (lf 9298140883638609985564) (lf 31339370061861) (lf 31339370061861)) (node (lf 129755929673868) (lf 990866690986508296) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147479) (lf 101158828245028) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476770955) (lf 837769597188259894) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 1080981569990737966) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117540287063797563540) (lf 6567707499954620760076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224522429) (lf 91266444820518) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 117108525670533) (lf 1134992877669023772) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 122610043224084) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 846753702739410956) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 101162049536048) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615939724) (lf 1134999473395925016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516155) (lf 1004411581171810364) (lf 516155) (lf 516155)) (node (lf 13429788191944845590572) (lf 6936804515414115024916) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3285391) (lf 7231970454783723536440) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 981891931620196380) (lf 1098999263142936668) (lf 1597587)) (node (lf 1400875) (lf 1135020367070330920) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 8707628889501600137224) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872496543863466164280) (lf 990889780730806308) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720901) (lf 1135014320964337722) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369121227842879528) (lf 1135023668155351124) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8191327264458147414166) (lf 909804095509135372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105591) (lf 882798990016774186) (lf 2105591) (lf 2105591))) (node (node (lf 963870385950048390) (lf 954857688666898476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639513) (lf 122610311200804) (lf 8120639513) (lf 8120639513)) (node (lf 1990819) (lf 747678904554389524) (lf 1990819) (lf 1990819)) (node (lf 3309873) (lf 1062957271447273520) (lf 3309873) (lf 3309873))) (node (node (lf 1237135) (lf 116562057658392) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 122608834904134) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 8707709960891962720276) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 9002956965054864048184) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 1116999921246863400) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 9297942734051098345516) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 9002812823478508863496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 945859281344233508) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 131955758227542) (lf 13892706443) (lf 13892706443)) (node (lf 3825623077) (lf 1004384089891045384) (lf 3825623077) (lf 3825623077)) (node (lf 8191345281055680184474) (lf 972870987395973132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 7231970447087142141994) (lf 2105597) (lf 2105597))) (node (node (lf 14698111123) (lf 954865385248292922) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 122610043404330) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547845) (lf 6567788569145960087572) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 1062970465587003440) (lf 3178821) (lf 3178821))) (node (node (lf 1466531) (lf 6420223628153316507676) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1099000919389798492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17181843692) (lf 9002956945263654748180) (lf 17181843692) (lf 17181843692)) (node (lf 107214061830190) (lf 8707755018878469062716) (lf 107214061830190) (lf 107214061830190)))) (node (node (node (lf 2751668233) (lf 1135001675037114412) (lf 2751668233) (lf 2751668233)) (node (lf 59927477755949) (lf 9298113870836938735660) (lf 59927477755949) (lf 59927477755949)) (node (lf 134705007206611) (lf 9002893888271801679880) (lf 134705007206611) (lf 134705007206611)) (node (lf 68726792364093) (lf 1098987168514752548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403094675) (lf 102264245534744) (lf 10403094675) (lf 10403094675)) (node (lf 7852236837) (lf 1004410478438940684) (lf 7852236837) (lf 7852236837)) (node (lf 14832853205) (lf 972875385442549772) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 1062968270724628522) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 136355549151352) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 1004403883919212594) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 846758097833033748) (lf 7315742763) (lf 7315742763)) (node (lf 3277149) (lf 882803390479368242) (lf 3277149) (lf 3277149))) (node (node (lf 6715398561535624495238) (lf 7822239228152575868956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772278987) (lf 7231790284410349322248) (lf 15772278987) (lf 15772278987)) (node (lf 8389566549) (lf 118758396182564) (lf 8389566549) (lf 8389566549)) (node (lf 94568939094040) (lf 9002902928456405270596) (lf 94568939094040) (lf 94568939094040))))) (node (node (node (node (lf 1138821) (lf 756694358065217564) (lf 9003002008747719229510) (lf 1138821)) (node (lf 57728185999397) (lf 6715389554328785485864) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717255) (lf 747672308155727880) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 111055640854564) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 954870335600754742) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 1135039059170656302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834291348) (lf 7453151215494289850380) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104127525053) (lf 846767996390572070) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 116558232961156) (lf 837761899331797032) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986675685277846) (lf 1099000914557960212) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1925349) (lf 8707745985290935238668) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 891816085010481200) (lf 3211559) (lf 3211559))) (node (node (lf 270359) (lf 954857684640038936) (lf 270359) (lf 270359)) (node (lf 17248526521) (lf 1004411581708681284) (lf 17248526521) (lf 17248526521)) (node (lf 16980484331) (lf 7748461254658811691028) (lf 16980484331) (lf 16980484331)) (node (lf 3252619) (lf 9002857885863061717048) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 1116999920441557020) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 9298113868637915480104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092925651) (lf 882780298319101960) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775554745) (lf 846777889042399268) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537279629) (lf 16107815075) (lf 10537279629) (lf 10537279629)) (node (lf 167129056116776) (lf 136355549659256) (lf 167129056116776) (lf 167129056116776)) (node (lf 136903762043093) (lf 76972793561100) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056431) (lf 990885382684278826) (lf 2056431) (lf 2056431))) (node (node (lf 10330428896601853558792) (lf 1135001673762045996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297257) (lf 1004400584578973734) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315726437) (lf 828743699055018004) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 108858631045168) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 138552290541592) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 122610043666506) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194287) (lf 882786897804951572) (lf 16175194287) (lf 16175194287)) (node (lf 3408255) (lf 1098997068683182136) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764803079) (lf 878297596391964716) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 9150404810258172526636) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995624981) (lf 828737105206640648) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 1062952873400696868) (lf 16980599003) (lf 16980599003))) (node (node (lf 79724190736521) (lf 1135026963804553306) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094058517) (lf 1004410478170505224) (lf 4094058517) (lf 4094058517)) (node (lf 1810525) (lf 801717702841729036) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 8707709972986590625834) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 1135009370343440442) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 1099000916034355242) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 747678908983590932) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 1099008059235991600) (lf 3342661) (lf 3342661))) (node (node (lf 88255274378863047984037892) (lf 1080956280014962716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294601) (lf 5460866824533992112136) (lf 4765294601) (lf 4765294601)) (node (lf 16577896691) (lf 1098997066267262996) (lf 16577896691) (lf 16577896691)) (node (lf 107214867136570) (lf 972892980850081852) (lf 107214867136570) (lf 107214867136570)))) (node (node (node (lf 756683911430455428) (lf 837765199141748782) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403915789) (lf 1117024660526923820) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319253) (lf 8707754990291166740488) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672121417788) (lf 1098993765584617508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 136349106503704) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966112276) (lf 122604942589964) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 14832853149) (lf 6936804511016068513804) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 9003074050948594499626) (lf 3408153) (lf 3408153))) (node (node (lf 88521223348365) (lf 774704900767711256) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 122610043469874) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726091) (lf 990873288056373268) (lf 15906726091) (lf 15906726091)) (node (lf 3440993) (lf 9002902918560800620594) (lf 3440993) (lf 3440993))) (node (node (lf 8486322024707295297670) (lf 1080966175619760156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722117) (lf 8707529810309797806088) (lf 14832722117) (lf 14832722117)) (node (lf 139104664576213) (lf 93461709930532) (lf 139104664576213) (lf 139104664576213)) (node (lf 100066497314840) (lf 972892981386952772) (lf 100066497314840) (lf 100066497314840))))) (node (node (node (node (lf 1138823) (lf 783715955829489692) (lf 9002956974950468698186) (lf 1138823)) (node (lf 57727649128457) (lf 9150359772062875484200) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071978770998050958) (lf 747672311913824264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 6979715108) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206988891270258698) (lf 131954483052598) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403384971407) (lf 1080980471015964726) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 747674506507878412) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513899808129212) (lf 891803992664358950) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3691192343) (lf 981877087407915048) (lf 3691192343) (lf 3691192343)) (node (lf 3825655849) (lf 122607492284452) (lf 3825655849) (lf 3825655849)) (node (lf 1925351) (lf 9002920912068589207564) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 990895278289027120) (lf 3326251) (lf 3326251))) (node (node (lf 10551816850932691550222) (lf 1135001672419213336) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 140750106329248) (lf 1004423676336767044) (lf 140750106329248) (lf 140750106329248)) (node (lf 132507057823917) (lf 8707691946493453205524) (lf 132507057823917) (lf 132507057823917)) (node (lf 3449251) (lf 882806689014251576) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 819747502097350696) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431499) (lf 9298140890235679752232) (lf 102815948431499) (lf 102815948431499)) (node (lf 133604958691475) (lf 74773770403848) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641107641) (lf 118759604289572) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11611119757) (lf 138552290861180) (lf 11611119757) (lf 11611119757)) (node (lf 133603213631667) (lf 1080983771564163156) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644776150) (lf 747674510937079820) (lf 16644776150) (lf 16644776150)) (node (lf 1958111) (lf 6936777505910978658346) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 981880385942798382) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 1004411579695415334) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 909808493555646484) (lf 7852630117) (lf 7852630117)) (node (lf 3522871) (lf 1098989367538040880) (lf 3522871) (lf 3522871))) (node (node (lf 10805813393) (lf 1117009263874179096) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 1004423677276291154) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 7748524305053594992660) (lf 16040911023) (lf 16040911023)) (node (lf 13087408152) (lf 9003074058645175894072) (lf 13087408152) (lf 13087408152)))) (node (node (node (lf 11208302727) (lf 113262785298476) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 9150422824656682041388) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045637) (lf 972880882732335112) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 107759119400996) (lf 16846250203) (lf 16846250203))) (node (node (lf 87970662170764) (lf 138554572562556) (lf 87970662170764) (lf 87970662170764)) (node (lf 7852154901) (lf 122610043125768) (lf 7852154901) (lf 7852154901)) (node (lf 68725718605909) (lf 891789696731316236) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260675) (lf 972885283060613162) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 138552290705532) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486385306) (lf 122608834625584) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16577781959) (lf 6789167512429386874900) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 8707691962986127622194) (lf 3342667) (lf 3342667))) (node (node (lf 88859811120682653817520134) (lf 927836091707654172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860229) (lf 6936606350433440595976) (lf 860229) (lf 860229)) (node (lf 16577880243) (lf 1098959680724336660) (lf 16577880243) (lf 16577880243)) (node (lf 119859854835802) (lf 1062968271932588092) (lf 119859854835802) (lf 119859854835802)))) (node (node (node (lf 92368641532038) (lf 981880387217866798) (lf 92368641532038) (lf 92368641532038)) (node (lf 130304812884139) (lf 1080963977804431406) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704738771141) (lf 1098997065461956616) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067245757) (lf 134154915053604) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7748434236364146507923) (lf 783712106733486108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 122605479002132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 8707691942095406694412) (lf 16980353181) (lf 16980353181)) (node (lf 3440925) (lf 118759201587248) (lf 3440925) (lf 3440925))) (node (node (lf 121508719763613) (lf 131951864545304) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 1004406083345154104) (lf 103916399599773) (lf 103916399599773)) (node (lf 16846250187) (lf 6789203541226405904404) (lf 16846250187) (lf 16846250187)) (node (lf 3162467) (lf 118759202029618) (lf 3162467) (lf 3162467))) (node (node (lf 22542605918217) (lf 1135020366265024540) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832722061) (lf 74770012209160) (lf 14832722061) (lf 14832722061)) (node (lf 139104664461525) (lf 882798990016725028) (lf 139104664461525) (lf 139104664461525)) (node (lf 13826023448) (lf 118760409989188) (lf 13826023448) (lf 13826023448))))) (node (node (node (node (lf 1204363) (lf 878304192388087836) (lf 1098997070428012626) (lf 1204363)) (node (lf 11342758024) (lf 7822257249148155150376) (lf 11342758024) (lf 11342758024)) (node (lf 50033618231379) (lf 7231889363602151653384) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 846774590507466788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 95117487743115) (lf 963877535123947578) (lf 95117487743115) (lf 95117487743115)) (node (lf 130853629149326) (lf 1117024661466447930) (lf 130853629149326) (lf 130853629149326)) (node (lf 119311441649815) (lf 828739301008506892) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 1098969576328986662) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 783720902826508332) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 122608834625572) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990891) (lf 1062968268711362572) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 891820483057057840) (lf 3457327) (lf 3457327))) (node (node (lf 1826977) (lf 954863182198259736) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 1004413780866187334) (lf 581699) (lf 581699)) (node (lf 16980484325) (lf 7453331363877431509012) (lf 16980484325) (lf 16980484325)) (node (lf 3375485) (lf 891813888269008952) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9463472261) (lf 954870334661230632) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 6715398563727063498796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056162730178) (lf 7231925392399170682888) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1121531563521802424) (lf 1098979471933243428) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731956871) (lf 131955624009812) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 1117024663613931610) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12765696388745191374874) (lf 6936741460621285212172) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056893) (lf 6936804527508742930474) (lf 1056893) (lf 1056893))) (node (node (lf 10537361547) (lf 981884783989309494) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 1099000915765919782) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 81370840072212) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 14496366640) (lf 3473723) (lf 3473723))) (node (node (lf 319523) (lf 1135026961187029016) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 129757339123820) (lf 127007486173319) (lf 127007486173319)) (node (lf 140753663541484) (lf 972888580119150612) (lf 140753663541484) (lf 140753663541484)) (node (lf 107213659177000) (lf 8707746011679214305340) (lf 107213659177000) (lf 107213659177000)))) (node (node (node (lf 11208417415) (lf 131952939393068) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350181) (lf 1135020367338766380) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510599237843) (lf 7305793433487435923464) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727732019293) (lf 118760543928356) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3422724115) (lf 92368640737304) (lf 3422724115) (lf 3422724115)) (node (lf 3825508373) (lf 122604942032908) (lf 3825508373) (lf 3825508373)) (node (lf 6241820701) (lf 76972793659404) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 8707755008982864412714) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 1135023663994601556) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 122610311200816) (lf 4094124061) (lf 4094124061)) (node (lf 8121032745) (lf 8707628896098669903892) (lf 8121032745) (lf 8121032745)) (node (lf 3408215) (lf 8117414167024857743410) (lf 3408215) (lf 3408215))) (node (node (lf 100616656707719) (lf 9297933718055750565916) (lf 100616656707719) (lf 100616656707719)) (node (lf 1486237360089219082) (lf 666607514862911496) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 2007157) (lf 801731996492808228) (lf 2007157) (lf 2007157)) (node (lf 138549405024380) (lf 9003074060844199149628) (lf 138549405024380) (lf 138549405024380)))) (node (node (node (lf 5033271307) (lf 1116988376039227438) (lf 5033271307) (lf 5033271307)) (node (lf 129754989961386) (lf 131955221184558) (lf 129754989961386) (lf 129754989961386)) (node (lf 121510330671253) (lf 1098953083654569992) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224719085) (lf 129749620686884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5704458261) (lf 954848892573876252) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957911) (lf 1004410478975811604) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 7453331359479384997900) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 1098976173398310960) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730829) (lf 954855485616750616) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091053) (lf 1004418177973239864) (lf 16980091053) (lf 16980091053)) (node (lf 1941613) (lf 972875385979420692) (lf 1941613) (lf 1941613)) (node (lf 3178861) (lf 9003001997752602951730) (lf 3178861) (lf 3178861))) (node (node (lf 57727649128487) (lf 9298113862040845713436) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906414733) (lf 882780298319003656) (lf 15906414733) (lf 15906414733)) (node (lf 1117027414004498644) (lf 93465468026916) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 117660831105048) (lf 1098986069003403332) (lf 117660831105048) (lf 117660831105048)))))))
set_option maxRecDepth 524288 in
private def p33136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf22887c0c9018a00a2886cd6f1e2e055466e510ba21611542288daca217371422e8fee88870eac2214765818241ba3b1c13702c11d7e05e81ac897f1b0425f841f0ec61d943d687a30ed61d7c280818f0925442636084df220206cc3bac77502c21bee3a286fa897f04ec324841f097d441e3288352876f010c1db51058b5616a429551038ede1e563cb8794a20306cc26f8500a1ff374c7fd8453204143f635386ad0d21110e2ed8442a1f70eac1d2848aa1f336a47e884531f81110e07a84428f031b143c090eb0a5543de1d4857b0a5543d628d801d03d943ce02b806e8e2f1d0c38b50f1a1d643b2877c4fd096943b602b81ec887f13ec27e843ea1d715642aa86b8a1d3099c1388c9aa1cf0eac0758442a1cb19441aa47818d8a1e02871c3ab08851b863b486e0a1c3010403a50df8ca20d5a86ec141030d436e2bd808f0489436635e85e30cd9435e0db80ad01ad43560dc8392a1a70a74868c5b70b6614aa117c1c100fa08ba867d0cf1fee0f547f0508584ba4212867c3db079e402a866c6ad0d4a1902865c5d10baa0d6236ec3a10ad21b7486350c9806e430a863c1c1010208ba862c5fd0ba6121a861c539075d421629c8567073a070403e8037045e42141d7474d8ed21d32860c63708f604341c085fca17f150c34585faa17b1a3485dc4730bf91bae3a186eaa173145c28c865aa16f143c288865aa0af156c82b50b582020582859c6c70d2d42c606080d6a15f0e04856c6c7073142ae0dd8398a153192c36186b8a14f0e9c27f84fd07914296040822ca003429429f853b2001429672c85371cb5111e07a844685f30e2417c50a3874e017406683c8a13b0bf482b508d89fa416c014813d03591bd63b6864d8f461bd2325c64d0c9614aa845c1bb01820362840c5730b7507ae0e181eaa0af070c82b4faf8d960cb41cd40db8376036a20bc4ff019a105a7d4c653086613223b8c7730ee13e860dd80d89f13011483480289ea7192409d833c8f0316a435c46d58bb603d415f418b818206ec0694189831206640c545818b5e170a183cfab060e312c71b8211211a42047d0852d1ea615147d685652116073c38386d50f0216041838c4b1c6e0844846852d1ea615147d6908b039e1c1c36a86e521023e847c48faf0cc23ea484e90a180fe025284fc04502f204227a9c3071ea6312a321c6510d7118fe32186a70c7d42360178e36a1030c1c6258f891f5e14b48408f950a8a38dc7d6821107de0fcc7d48cf30cc209bc0e78585210742443835081860e0f6c625475d8eba1eb43764f5387b63e52760c211039d1d563308586860f0c1c7d685451d151b46105824b039d0c1e71b857f211a3e242a486d1060d1c46285877f0f361dda368c5650ea90c1e2bf8f890a9242348408faf1f42022467980351d821c443688703060e0b547a94ec1a11a3e840478ec10ace15fc7c48549210206f403d822f066a420a84ec3fd19e5426e2b28582a11b38dc7c48faf211a01041758d90a11b38dc8468f891f5e1454289802905d60b546c880e91ea5426605c816702de06b284bc05500a600348479095868e06b2849c74921231e3c3c0508f82ea034405c508d80b20f447ce5085a10a1c42845c2631e093e262a383d71f293a2e8438f94860f3eac29685150a2614442868b8105d6073c6c881f1042207e4173804901d2312c74582c1057e3e2402b830703d60d0c01480c5035a05c408450898c3a0494187508787ae3eaa842c79b0e8d420e2888021003e151c7d78e3705aa0b047a947558a8a3eb471b90810a5a01ec1d085830eaa0f82840c25704de3b040438cf2a0ff005c00780708ea31d443cd8702a0fb187409284a8a0f7055c04d50798232181c098862920ef1bcc3b98798a0eb11ec08650738b5a170a838c19d03360a843598310a0df16bc150506d8e5e1eb43c841138c9e1322086c113002204322c4c58904c609845ed458997a209a46054079810e02e203bc079001a01da2c2c5890a0a16122e3d069021117062e086a90b8d41ae2b28586a0d3039c07281aca0cf128c30f44178b72105a34dc4ff0b72106a34cc6990d4a1a6a81fc1c7207d1c5600280010e29419627f84168e271c4c38850638f361d42830c79b0e211df605c875b803e042236cc6d90eb51b4e369877c8e2b15941f046dd87c21b7438a47558ea21c4e3cd877e8dbb1b743aa470f8e1e1e74389505f88f24172386c79b0e1941761d283b6a0b7047c0918028a0b3048408e8028a0af018c0f6505589f60f9420b505386e641460dc8398a09f1ce43d6879ea09b03a415f460380d601b401445fd8c0614442fe504b999632ec1378eb29997098c130824b1995412664d8e1904ba37ba823c1c3052608fa822ce751c2609a465550439d06386c1348cb2a08309bc1318ce2a07f03a42ea82bea07b06740d18186a0730f341ed8c68839f06f40e750339eb240e48194ce599ca328416a8d0aa07340e472882c71ec53d667ac82dd058a0b647165035a06a0b7416c8e1aa0771a940a08354a0730b2c1708e1ea06f382416a8ef2a06740cc7accf5905a20b9c70e4f599c7e0b347ac50359c0e0b9c78550339c5e3d4416a8f8ea063016c02f81aca05f01140884bcfa05e2f3c015802f19012f3e8178bdd006a2f3a817c02d006600e45e8502d84e2099c12d8cbaa057096c133826d1bdd) (ReplayFast.packedGroup 6 0x352909c4f301660ecc20652118d4a1712907c4f322ca04f401451a5848616c48d2520d815e036a905c5b9019a1062904ce0919a6095475251cb8236472a903c17120d148168ed9032a407021c900c571048547fe2cc85c0a3fb090c045808701ad47ee2ea85fea3f3471c0a6919d06ad47de06481e3054147d601f80b8a3e710b425451e5a3ca051c15d51f18a8617ea8e6c5b92399479636a91e5057947be2bc8244a3db064419f51eb81f606c40b051e98c8a19ba37bc6f30e69059637b8164a37b46f40b051e785aa30ea8f2c5d90991478e0208070a3c34264038413d827a04140c14f5385663d4a8efc4dd036a475a8eac11b23a947760e48e1aa3b703a415d51d9824a12aa8ebc501224619b28eac3870c160acc39bc2f90d471cdc35151d38542076c0f18332a3a3443c15051cf87560ea426351cd819a0a828e5c60b05f1472620b90db2261471e1f5814b099547160208071238700640845135a26a05728e0c147035946fe26581a320c946f637c8740a3771bc437e51b9808a02e28dbc233053d46d6158830ea367068c26551b18ab6018c1e351af885a0f1a8acc37122b144c60669130a35b1ba43a751ab8082426401451a9a24614028d3c1a301b146962bd9064a347155c1e35189836603f48c49100a343120c82e519f81d2043a8cec243047e15ec3d45197846e465a8cdc5ad22d145d62f79104a2b345641188399033206748ba519983c6465e15a8028a32b1b34855413f827a04fc3015193814e42328b7c13722dd464609e813f0051463e0a281aca2df0d9c8b7518d81620a0a856c1bb2159462e09e8105030946268928132a30f1a9c3568696a30b161c3748784a307185435c51818bae1ae28bfc1b922fb1b341cc517b8b460a0a8bcc05900e1456611886a50d520d5c0d19158a2ef08c413f5175a2b245ce3578356a2e304dc8b7c647067d45b62b88240a2d7151c82e51698d9a17128b3c229067d444688883e50196031c2638435005145260a19148a2cb02cc0838182a2c70a6c15085b3048902a603680a901b5458632c84cca2bf09ec06d515d8b3a17028adc655028a0ae41ac515984620a7a8abc6d506b11bde37b86f102591ea60a684ca8df71bec3d45155818603628a9c24705014546366912f080216028a7c05703d541ce2d680c320e6035c1fc9064a29b15fc206514b885a044a8a4c3e50995451e05780d6a28b053432c84caa28702c406b51418186035a89fc5b9083144f6060829ea277167c2fb86908deb1bd40b15133818244ca89cc4771c2544de09b8162a26b193437751338b5e0a7a898c5b9053d44ae36c874aa2471e2c3b650f1840a385a874c0af03051bfe38b86fe8ed71c043b550c388ea0432852c1b90735426602980550359425e2d68418a11f02e483dc01700dd1ece35f87b189c214023d7c5af05391eb607a87ab8bb60b023d1c00d003204423c0c1c30f011e8602290988f3b005c84b479b8386448a25fc607097d1e5e0e190f08f1f1b042804755806641ea29bc5370ea91e260dc912a8dbb020436e477384da43a23b4c39d21851d162b490a48e8700fc84746d18a6a1b42147c38b051d08b60e0822c85f70e2417d41d7837e075a0eac1bf03a90a2e1c5828a87c30e841f042f787120bda17ac38905e90cee1c3833a85230e2c148428d87160a321d7c39d075d109e1d18426884b0e8c212442b874610aa39bc7450e6d065e3b981968df31dcc37c46f38ee61bca005c74300151ca63a187288e171d0c38546e98e861ba236dc7690db51b9e3b486e68e3f1e2438f472d8f2e1cb23c5c7a30f411cee3d1873a8e571e8c39547018f5a1c0236fc7ad0dbd1ce63d687388e5f1eb439747878f0e1e2a3b3c7870ecd1c963c787248dcb1e3c37247238f3a1c8a285c79b0a151b3e3cd86ce8eb31e6c3ac46a38f661a8a3bcc7af0d451dde3d886a28e031eac351450b8eee142a37fc7790a15065e38081968dfb1bfc0cb46df8dfa065a005c6df00151b6e36d800a8daf1b5c00546cf8d9e002a19cc38706710cf61c3833c867f0e1c19f43df87420f7a1f1c3a107c510a61d18428a22b13ec88a43b7874a0eda089c4fb022543b60e190eca1ef071487b509d8ab64272863c569218d44be0dd90b0888f176c2234f53870e3d4a7d4c4fb1f51106e27f841a847f071411f4243838a090a120c1c50481131627d84c487db0ea41f6504d838e413220ac4ff0829104e27f8412883313fc20c41ed838607b20f4c1c303d107be0e181ee848b071412250478116411a15dc1c705750afe0e382be88830eac22041e78386079a1e3c3a7078d12b627e84ac895713f425544a989fa12a2161c1c705850af60e382bc8583071c1604247838a091a1e4c3a707910f161d383c487830e9c1e043c3874e0f0a222c3ab0889129627e84a4894f13f425351118b5a4152266c4fb0999132627d84c8898f13ec26344cb89f6132a87ac3a7222110fe1d5843ea1b7071486d45298a5243d2857c1b9215d41f627e907c8dab071c36a512d8b5e1712895c0af216144a606c805b03d5449e09691258ede1bc63cb86f0a247079c0f68555053d44860758110a23f0a6c06480c100dd447628c85fa8ec31dcc3b047338f2e1cca88dc05b035944660a08180a22f156431e45938b16164c29551158296044a889c6b9053206b2888c0630ab6)) (q (ReplayFast.packedGroup 6 0x5e40498aeea6330f6456d50a780b2429a4c8c45d08a2264458553178a8e11dc930531589fa13fc97a531388da1102987c461076d4aae12e92aa93ff13ec4ff84d515714c3627d84ff2617023c2bd83eca6131a3427c53038baa0b022e4c25516510dee1bd8bbd25fa11d458584730b914bfe00b80b896c313f4259499188822ee23d5c2d716150dee27f837b135e2f0c27d837b12ea26443d5837d13531aac0cf8398932326441b58b8a93232f0c27d837b12ea26445948b6104c2092c5778b4b02f20d0458582d316e526465b089a9179226445a5824b165126a61318b28932309242b88245010e2bbc1308b288f5713ec26989908b932f2c1c1c2eb16510dee59493071786172458589a905a62dcc9828bb9089e4c0c3d5837b0baa0af41c192ff26124c3c19789b6a61326a427f85f313594c1e27e8621260d26a62e48b0b05d62f2a3d5c4fb09fe1eac4d449b389f626ca982c4fd09f62ba23d5c7ab178549f627e84fb09fe0f041e18517002e0fb23d5c4ff09aa25c22e4c5c9260a17245948bcb0f562bbc022810901d20b545b947ab8f5617245948bc324fa135427d9309132149f6984896e8f570dfc981478d807a49f22e4cb290b922dcc981817915de0e0c5e184fb05aa2f2c345878d179209bc26889908f1b05e457783830d162f24137930b131d1726981817915de0dec32e8bc30d561ad407482c10f5617242ea8bb917961134594853f006a4c34310863b0bd21e343a683af17324c460248479021d4c3e4bf81c9131d4c3627e9306a61309845b053038d621aac0cf81a517161a549819309030e011459482cd16e603a4087930b88f62ef2984d3030d621aac9828694a6072e2c58582e516514bfe9818bcb25fe2e0a4bac97509aa13844df49b3936613544b95307896e2ef2981cb83178613ec981930716520b6416f82c717162c2c5b981790baa03a457782c106ee0d045a582551322134c4cb530796524c1c5c1530397064c0c594930785be2c2c982d07517794c0e5c1838117160b6459453018c7a12da97fc2e116514bf627e84b317794bee32487791ea54be65de83dd15ad2b165628aeea5ef015c03a444189fa13ec220443f8ba610fa220c0eb08812ba61d5844695c32ba487a8ae0a5eb01641e14ac589fa13fc1e68ae907b60f0c02c8ac4a5e71afc33852f193fe27e626989f8a56b159429c92b4a5df440c28052ed838608724bdc4dd0bc21e3c881862492eb25ec4ba52eb88d60eda974c6c90c81190e3628642a5cf01440ea47378c121cda972d2e505aa0b5c5ee52e597c20bac5fc52e38a1210a23c1c34121b514de29b87830dce1d52970c6af09894b7e1a082fd05751c463888582a5bb15a403e825507c61d5c3748094a5b7193c26252d98a3207b296bc2430a2e07aa96ac2171c354b4e25c861109654b461a082c087c301fc2b283e0a59f159c12e822ea59b0bf40f652cb8ca21a4a964c2fd057d4b1e30e9224a25744ac1d752c58c6e42f2961c0e30b9a10a2960c5430c014afe2b38586a4db150c93652bd8c6e17f295dc51f0bf14ae638681d4a56f159c2c152b5875e4ace8498582a56311441d7527da4fa073a957c01f057549f693e8708a55b09bc0e752ab8ace14da954c07f097a0f8a953d0830b0541ae04c84db20d54a962318640a547015c8f150c7850609f42b882468dff15a437f90c6a50b0904942823ea54305f408546d38da6158294fc11924424a7683b812ca53707bc02b8224a53314640f4529788f6190294ac51f0bf5438e2e980eb08de438a949c2bd05761464948c01903dd4a3e03e8094a51b145c0f7528b8af6023c12352898ad20f82943c55b00c607ba942c517002e07ba941c497250301641e3527f80fe026293ec74d075d49ee39a86f3025949e62e985f8a4ef1b9404a52758a5e160a939c5d5057949c603e8098a4df05ec08646e58dca1c1a8d0c049234149b62e986890c0149ae043823ea4d31c143698707212214d413185830a0e1582933c5cd01c6109a932c0eb021d498e2a38477076d46862a391a0a4c3012482e525f8a8e0eda92ec05703cd496e1c386470e01496628c83c524a9495e0e281c30539495621e84aca4a71b242df51818bb24602337c6470cdd46de014910f236d494614f82a1046a0774295524f833a4192926c14d0cb213228ebc6bf23ad492e05e80bf0051492609b86470679491e30d83128c170df41cc411b8c16046c17d5245837648e61989238a4870a848b186a920a545c61b7822922e149061b7836714a9058e2708162892704643038492a47f1ccc39e47798e761de291ecf2f079e3c9291dc20d1c2d48e6365839aa46f48dc91c8e3b04123c1a91cc2170422381a91bcc2b189e082c5fd4f89810e07147c45235836604e426a86f58dea1402919c321022e182417d5231a46209bc1348e16a463337c1318caea45f48bc6688263193d48be13782691c0d33de67b82611c7948b673f8f4b04c2348a915c7731cfe097c7a5522982b2056c6485227a08a29b426a89dea08b134c27089da9a3f411468f826f04c6336a68fcf4104c2347a912c125095925ee269897aa44706d409852218c0e1892079c517048903be07980ef0359487e0218074a43b09a473d521b885a129290cc00f002e01d290bc141035948560a0835681ab006400d801d002e06dc0578603017e) (ReplayFast.packedGroup 6 0xd45ac8b630aca09bc2108b5302fa2e9c0864ab58aca01fc5558b8f089211fc2408b988843067c355835b07310f8e1f183fb15562eb4002cb21000a2e4a1f1c009090211d41fd80350a6a2aac37f874f0e1600ac5ae43e181d20422015c0350a6a098410581ce8007012c11783e1006e2cfc0014005812206ac0cf80048007002435b86ab0b7e00ac5558b2b00062b5498a83d11741000e04881ab033e000c23f800581ae2dca001c52f006e0014000800309fa2e445aa81bf0aca09a42c1877f20c6142c1f185cb084610845ce848115692dce27e84fb16e52ece23a8b60975b1aac35b85c487c3012c1f08b2b16422cfe1fd8b1c96430f5c00443e1967e0f845904b3f975a08bc025826904e22d4c0be8b3e975b012c1178475175a2e9c1348b5c975b15945d74ba7809608bc23f8449001214bc5558ba7175a2e441d192b321912e9e025822f08ea11fc22492b517292e661d087030e121d341d78b93173a06fc2e5850a87c3002429783e0971f13ec38487070dce424404c858702a2197427c4b8b96c22eba5c1c54f009a08140ea4b7392b6258c20f896087c3426c3bf906307c12dae29a8ec0969714d40e74b4782fa13ec2409308967f04341174b118ae20912555c46908811e1e2a7854d0eaf2c4487a8b1e8dff2e545e092b11769012e025822f80120f44580931507ba2b1a025c22f0f0e012c37f875707064c4c35586b50c7613ec27f8bb5097a2aaa3abc04b0eae2cd60048acfa5f2284e98a83d117451d5e310847921dd1bfe5d7838388f22d82025c787045e2cfc0258009263a0e0c1ed8ad5262a0f345d043838f0e08bc59f804b00120e0c3ab822f07061e1c59f804b00124c541e68b9e870708bc3c38b3f0096112c01b80090a660ebc3a384bd20c601fc1ef404b80962e420dfc4fd09fe153c2a680e3966a43d45c7404b973a4c745c9844d0b960024298807f0d561ad4585863d00962e3c1ea854d159e2ca459a81bf00a20e0c5b58a1301c50e0e5948b35037e010403f8091033e0694074810902a2061c1c182bb0dfe284e01a8b1c87070e841c146ff85e62c7404981f90dc61c340eb4383866a0d045a28b1d04aa1bfa025d31d172612f403f809109fa067c0d284fb09fe43d41e083c3166a1464006804b003201640df8acf005608140718b6b05824134084832f030e0ddc1a08a13163a09545a240e387421d2c0718382967f08bc5e092f900822c9416a8b6f260a03a4242810e967713f427f8b3b21ea2e8a594c04115df086c97b49db89fa13fc59f90f517551e1e4ed8aef0f0d2c2e27e84b696074c545d24aef88f22eea56dc04915a7151482e4569967a43d45d2422f845e15a438b878693b72d845dd499188962d845ca47ab8ae216923c3c09108091d5e1ed8ad28e2f151c930456996c22c1a117c0910012067c0d28449045e2c24581818300fe1c5c58687570f0e11ac57f8533006e0ebc3a3874f0dd21c2c04c815b15fa15a413b8af515ee1b445794787961202440cf81a5030613ec27f8b05097a1e1c57987ab15fa056c4f847ab806a09dc96e8af48f0f13ec4ed815b208a2bf43458a6c8eaf08bc579826115ed1d2e25e92c28ad31a2c3ac906308920e143a58b05097a4aa4961856915f20d0457a474b88c62c1a38bc07f0892002429785650eae2c142358aff006e0ebc3a3874f0e92418c374909107c61c5c3a547578aca002495490630efe139438bc26f15e513962b29274845f11ec5dd80090892120c237847b09ca2d1c5d785690f0e2e4c25e92a90eae1d4c38b86d925862dac3b38335045e095458e47878ad214cc01b83af0e8e1d3c831870b25522c8c3688b5a8ecf175407482c08e9701fc83544e588de120c22480090f0e2c745938b23164214cc01b83af097a01fc3a3874f0e961d64374876725862c5c2ea80e905820d0458d815b01320dac272478788f6120c22480090a6a00d42f48b95075e1d3c38581cf04162d7236bc2fd207d17a61308b5c8a6f1754968437ba4e246b43b440098a6e2e6497e800906f613f45de847b161612dc31b8b8302522b6c36b80590bd11b5e27e8537173213fc1e185e987962e9a2e4c7950eed14de97e800908ee2ef2004cbcb0d6e1ac435584fb00122e6429b8bbd07fa2f0c97e846117720fcc1ff8bb317921a442de84bd0cc22b0229bc00917322f2c5de8aef09fa067c0d284fb09fe12cc238846108f22f0c5dc8b0b0306055c29b8bb3097a27c229bc4fd096611e4585847117864c341f88b4b179209742b3853687071b6436b40099796002422489908013002401e8b2880132f2c1c18008888f06d43608501220618a2004d30716162f2c22385cb001214f41d7874b0f0e1d3c37485e90b922f0c3d58bc90cc62e2c0be8b728f572c2c5e187ab02a22dce8618bbc8f5710041fa8aef176601fc04945c989f613fc25e84db0cc22ecc5e4930d07f215bc1f68b4b15de01ec2e48098888f2f2c27e84fb088d00265e584fd09f60024223cbb90756111c5b98bbd0f564c76232844080132f2c29e83af0e961e1c3a387590b96109421480e1161600245e19321263a17a4310931ea6431aac35a83150c7a4c7e5de847521dd4c761bd931b823206d435f9319a24e1402004cbcb0a7a0ebc3a585cb0e8e1d6421480e11616037400487670e9e1ba498c80410212054427286651716))) (q (q (ReplayFast.packedGroup 6 0x48b6918922c82c706cc0b151df8d7e477a8fcc65923f11ffe0d987fea49300d4956516589e6459289dc4f1227541ae12e906aa477119c93641df8d9a0e6a090c12103bd27f630e89fc96d700bc5b552258a8e4baa910c61524a945261b39248a19313bc8a44745873a43220e0c1c10e89480e13c9202a12f030c84b51d98332068c06b51c187a20f5c729514387a2397a877c013002a4412853d237040e0854604506b80fa159c116502f810e09d402980570f3a458c11f4fe3a0d20442760c041021d35f630e91d88c1706e43054c5f89d6317a636c60905f1318e0438083053d317e2168bc897970ffc06d4bc9828613225e1c04300e12efe16f82e318190c76033831d24452ef635986af0bba441221cc65308712ee603083c2976706840cd81828873050c21c84ef09912e9e00c811f24b12e862b983ec973f154c1e24b9b8d6613f409184ab173301740d641df83be0c425c7c213043248ea5c5cb8b1afe0b3469d4b8b85ca0b3c7124b59836e02fc0d64b5796b22e2c5ab83d118c52e2e5c58b5987b22d625c5cb5718bd2e1e1e98e6296e70f2c1eb901296db153c0ea4b5d96ba0b541698dbc96bb35f41758f6e96b72d6c7c182eb1b012d6e16a82d31bad2d661ee83d31fc52d5e1eb83cb18d92d568c082c0968b13fc06181ac9683070c1d3855b0c9527f6912812508c612aa3ffc4d50a011ff63fe87ff0a5525e64bc80ff13f92cfe15982ee9677171410f85ab03dd2ce61bf90ac966f16c42954b33810e0912598c6a90d5e1a42597c6c30c752ca627d91c09647030c590c1bb22852c4e0d9816096171b049104af585d60b5c58b4ae182f2021c13a91b895a3015c0384acb8f2a189255ac5d52591276e2ea85fa81c70f440714757a4c208ba374c47716c11b5e1a0830e8b931724910450b8a16158c374454d8d8248d2220c441162e0b945b4444185a60b3c58d4383897a4b8c95441e1889e2ed2071c0e309fa13fc3ab40e38a9a0e0c4ed81e115960f6c59d80e308f20bac11743838882000c1178ae1167611ec237838315e9110616f8af5167618dc58540e389fa13fc0714383808a0b641638441070605e407481108a9b2d8459d454b8786003482e444189fa13fc58941e1a62a07845c38b370a9a2c7c22082e5045d110616682d907061b5c57a41e1a62a2d5c35586b70b8a2cdc2a6854b0a2e13ec58f820b156a000c1178ae108822d1c3748ad1174a2e7c25e8a3503c2086c81f8af5058e0e0a55ad315166e2c7c02b854b0a3206ac16982df07062bd417e821b057a0d043cd478782f246e22a6d315163e276c1758b370a96146411782d505c20e0c57a82fd2099152e8538b1f0a960e0c5918af5214e2cdc59082e105b2000c11789db170e2b840748179166640ba2a5d0a70a962bd41638b1e8a97429c58f82d3166e2ca411741bf8a96153c2a681bf1596429c59b8787045e2ad41c18b3116522bd255ac54b0a9e15340df8acb214e1e1c1178b2315ea2cbc55a89db166711ec59d47878a9e15340df8acb0a962cdc3c38b2185a60b7c1c18b2115e92cc61638786961b006415f438389fa13fc58641bf8a9a153c59d838307b606fa1c1c54d0a9e13f41c18af5165e276c23b84b2956b15342a78003045e2b843c382c705b22db455a8b86965f0b843c343838706152c57b854d0a9e2cbc4ed84770c6e151c2ff85d516da0b4c3c34b2f85d61e1a1c1c383045d2bbe0218aee96474c5459b8b218436015c9664b13970e43d45994b0d96da43d45974ad189fa13fc59c90f517412b2e27e84ff15a243d45654af789fa13fc1e04af589fa13fc5bd90f516612b8627e84ff15c12b5610d90ec8f0f13f427f8786958b021c1214ab581d22aae0bc902e88df18dc23d90ee888311bc2204749958a2b9a388c2fd05791ba627d84ff01120fb22c3c3cd172910860be810c8133135450540058dfe282a001c003000a108404c442387ae2d12210c3f100120f8e1eb8b1c813302640028af281330f8c0028003164a00249868b1308462c9c04c8383163902662b3825d00fa14bc1ce803708422cb4592931d1646112c86490850e8e1d3c3a483350eb21ba484887670132161c58b84db2585108e5d98b2488430e7422b92ab212643221f1c00907c6000a03dc01f02210016001800900f600141f1cb0d24fa2ea41e68bbf07062e6a002c00507c62bda025c04b13b90f8e2108003261a01ec1f180050012024435b86ab0b7e0a042118b5b263a2d72211c1bd0a6a108c93e8b568847159c2a683a309fa13ec3888a69084629aa37fc4d515811086001930d000a2d021f1c26f04aa2d3203dc00907ae000c1f8800516a9012e27d84d514d5001601a8009000613ec27f826100561c2437380050ade0fb403d8094800b002401587072122098429a8003261a001457a92b716190016986809105021adc35585bf001200ac383909104c214d4002804b07c62c82025d30d01220a04015870721221c243a68261006a14d4224930d075e012c23c8bbf07c713ec2c1858514d6159c2698b4880972e6c95b8b44800b1adc35585bf001200ac384874d006a14d455586ff07de0012001c009009608bc0018535006a0f8c210802b15aa2ad4590cb61177d2ad600481bd0a6a00d4130802b15aa2ad45c54ad58e121d3437fcaab08fe120423a86fe8843012c117800307c6) (ReplayFast.packedGroup 6 0x26c879870f071a49c6287850d225e49c406b532b80a22db2387d361265643cc036821b01360aac28780d1019e0cc43878ac526a2143c562934709720f5c1d8935ea6d70b5c694470f8a26143435b93290f521c3c0d6808720b612dc8a1d1431ce5399e96283fd0a91388e7338d3505ae388a9afd35f1cb14c1e0429306a1e74cac04d82ab23c248b41e883d721e60164038804326ca39628f0d07f007e4c1c83f86b7007e1d0c8f0536980aa12b29b3c9fd096d4d961348ca2a1e732941348e64a05f00fc879902ea6c3026c155932b26c2143c28693650b760e3406180d7158a4d9c01f85110d6e1acc03a8333003242645cd9334a6cf0e3406180d7007e01d402c841507e6152431b9350a6cb44bc01f90c181820e3486053638182034401f90c1a5ee43029b0c07726554d7e1288df6a6bb0f54652535b81863e829acc14d06b14cae995809b071a46b29a3d3471cfd4d5e03181eaa6ab2fcc0ff8c08a65f017c997532b81364cac15553538bea260c07f8a2aa6a339d41288dfc996338041278cb0a68f09446ff5323818a4c8a995c38d0a1e143435b934b0656087c9a385bb03de003400b805f00b6018c8d281ad26564c1c9a7c26904a232629a6d2e518194d2e99e93498b72254a9a3c5b9043e076c14a8b9f268b4cac1288dff07ba2fd29a1c5e501fe373a81ccc7520723182994c1a326520a6a9a0cc7118fe0f34633533f829a050c1c2533d92320a9449c509580c2127c1e34b9b86860b02387c70f17364252851c6f10e661e5499e50958b721adc1e490a3002e425299ecc6d025a0b5c3125337856631b2387c5b90e1d2e6e2dc86b7093e2e7c00b80c917350aae1559336a6771aa43b58076a66f1aa4999c76b12550aae04d831526660194155832b0662264c88fca4d14de045c6939222a0d747545344d278c121bb4379872f0f320be41598a5506ea29c43a2c6bd0bc61892155c09b266601dc6938a6f142a143c286855f055629148a78de9050e37fc90c8242855739fc1c6828501820aac390906120d64304021803f0e8a32ba835d2ad25ee37fc01f906b195d40be35b803f00de40bc88f4d278d5e1aa435b832d0f2e0e3450a8077266e349a99cce7303fe379a693c993149a1444287850d0d6e16ec52280c303a64c946ef82b314aa0dcc4ee80fb1a4e01042e3533793261abc35486b7065a1e5c1c680c12182003c0218041248615244ee863701f634ea99ac05700aa0c4a999c09b071a46b449552ff801a4bfa998c5b914b54cb61a08b32a60f05ac05c4e7b808a39ea8d6c50f0a1a4c1a84ac0611737458c84a829a8e1f2e7c1e0801701922e6c8b183470535075638781d4a18301d435b8017265a42623a2c5491cae39cc85e90c11cf234fc22c8755235a1d12996d32d0f5128361438a0ca65f0c0c0f6532d868e458a995ce7f25ba302a016c02d17fd4ca61a3808d22c54c9e1a38244a64b1adc15f82bd068603b40d65323810e0a6a990c37505814c7e2af8a14a6271adc0bc85c6a613069c0695307a1160364938c0c30b7549061ea83db1fc91dae0dd839a8c9319243b5518994ce178c5324e7b82f21df25f7c01f01711c4e278869082cb03ec0d8816483832fbc1ed8db08137070404d8712822313dc088409b8d52026c726826720a227741b68a710bee298c08681011a7d37b607f89d895df11cc25c4663889218a631b84b881371abc35486931c9a099c3318a70812f182431440018136000404b46a38c121a8a331c6631d011ea6060829a8e2739fc0e0c6a903820e5234bc1990346034a1dac1b70301070628786af0d52070438983b52586099c1288df5010e090c2dc83d71c82151c1fe86931ca2392c333c66115610ed6389850d0d5e1aa434b8547076a0ec43498a6314e20f741e885e71ca230347338e770cce016473e8b9f00e20f1c1f783fd0186476424b80d7099a06dc27c46978e2607c497e92410cba161434b87848e27143c35786a91c9e1c4c12692c31c02021c12185b907ae39642a383fd0d263a0c73d866515611ca602c83c48e271abc35487130a8e0ec43498e8314c6179c538471387ae396234bc729055d070635786a924e207041338a1503fe085c34b85470d2629c43318c0d15de37b234bc267062a152492086af0d52462434b41c18a1e070497e92c307fa0fcc3d441c18a1a28540ff82171bc62ff438992ad229e37d4142856724ea1dfc83081c11c8a0fcc97ec3d71c8149c63548e4f24e2093470092ad1bd607fc8288369139d49c67278a1503fe085c9388deaa5d716e45cf5189a27617c427b9188a5c711242fe52dd87aa3992968c66114e14b0e961826704ca32c2961cca104d2393a956c50f0a1a4ab23d4c6af0d521a5c7258e4f04a237d40438b3304860a546f181ff20a228ec4e784db0f5228d28c4ca6314de27743609188a4e3143c2868c0b00ae453c966829524e238ac700833714a94ad672c83db18154ace0db80d28e27393c6508a15042e2ff48a78285052a37d42b3906b0e2649d2586c2fd161a4b328c4d189132549063548a7124820db482989dca5631e4431252ad852a07ac955c017048549c6357835306aa0a54936c08d048549a614a8240a48341444ee924114e146de92b91b6a4a3434492852598d5e48428e9c0c923a546660e391988f3b09d43ce497b8d7a25ea92ac20b24d1)) (q (ReplayFast.packedGroup 6 0x1ec41ca8225043a0e6c89d819b0dae4d8465e47b1a35a0484288809b1546150c89b892b0a1e1aa43d89053215e0af44b39349048224e44a0894b12d208a415985e31d791ec68d683150242026c5518543226e259c48181b50d8203ec4a08117025a1bc42cf876f0f6225a2090c51101362a8c8d68543226e1aa4359832b02420e54112839b00e2066c0dc801100820c3c990934e997b4c9464f824b19794c96130824f1be546b6551934924d12a8e04d8aa3268d344e09b8d129a4f29bc52689dd022e349c0d893809547150c89b86a90ed60cac0dd83990a2246b493880cf264a167c93880cf262615142a185150a261abc35b937d014210041c28603028a03bc1ac848d240612e42dc8aaf26862a8a9b1c24f19454d1e04d850f0a1a4d8c3549346a70700fc06b538181f604b29b1c5bb018606ec9c0534783760e649a3936324e14e068d69271007e0fe403a937580b210528f0c2d705d638a289bc6a90d660cc431e51358796395a88fcc0905aa31124bcc0fb12f1433e0db9146a0731afc26e85009db7097c1328caa8ef31de419d41318eba04c26dccdad1b720f346e54e95822e31b2733c1b306c644da729c977246a26f2711c1171a2703ec65c44958c0e1252675cb5b1a7d2d765ae8e22997306c489a812c8e4f35841258d428e432e7c5ab452da19e40e2156c3db07aa394a0c7d3290359026e28a809b223e0984125826319d6063c0f8850d26ea399c14285b9055a1c84393870d0e9a3b6c10d87290a5a32e41fb8d128a5b1aa40dd839904361ea428685b90e524914060828503e2143c296931316660dd48f085470bfa3a5422492eb807a0eba8f0c50f25d53b6e10f829523c1399e9ba85150136447c125826304be33ac0c79381037649c4287850d0b7601b403580c30a2a144c287850d0d5e1aa40688ac51d9e3bb41eb83d11db63b9c76f85471cce4d6c1e390950d22180c8468b45028a0e129c0c5150136447c125826319d6143c8f08ac501b54dfe8348126a62701149895353815641628ddd1bb0259447e28a8ceb031e4d4c0328993223e4dd29bec1b7015e49c288fc3150d5206ec922832b223e0e629bdc6a90ed54de607881aca6b7030c9ad53758a2a1aa43b58ceaa6b702140448b45212a10529a9c51519d64d6c52d528f897210b425b507798ce0bac5f3502f88ca12b27fec491096d3e06360813120ee1892675c09b251e143c3548ffd0b7224ac1318ccb04c240bc120824320a60d04007801f19d604247c04ffd8136063c947850f0a1a16ec49582631996098414a850d245a087c39483d11a253f96092831097a72f4c66183d519913a567f28e951ff94cae23a84209d2b4cac74a533b80862b4295cd2b90e054b9e7608d23803201c25edcd2317b60f54689528f8136143c89d892b04c6092c9a48ac523c3309c1ee8eeca2771aa48f0907f20a247d2835c2b312453f8e1ca839b03720e126eacc7d1ffa0f3c80843f78aa24b9a0c7c18f07ee37527c0c2d3192537560dd92709a9f372c1698f76973703c45cd4d4d8e461c140e74d49806a1b949474d45806a0004372c6e5039d0fde0c7809b07ee092c13186a903760e64287850d015e02ac9a985bb158a030c28786b71a8a3b6c2a383b11fc64baa6a2c3d71dd91b767c082d31ba90fde0c7809b142a07cc10583f726a6143c28685bb01861aa40dd83990702277435786b7015644ec5318fe3235a04048a78d4e87ef026c50a81f30d52063c0dd8399040e29c435f906b13ba13849ba8385066a143c28685bb01862b1435481bb073202ac8d6914f13264c4c07d8d4d1a8a0fdc36e8d48a0d71aa40dd83990a26143c28685a720a60274053816b14aa4cec32385bb168a416482d906b14994b969728bf105a6311a099c13317d94dde99f84caa6eb063c9a9c6a903760e64055876b21824d1e0dd91aca67706ec354876b01824cec92152ad8202298a0e0c039039d063e04d81c1123207cc4958263199609849568cb882670b4c622412f8266063c097532d8202442283dc19102c140be12f875b84c6098468441c181361aa40e0839520f61d6c10392368eb749a42dc8a248383026c934875b1cf6070410581f3041207249a389dd205e4cb44c95347871a14340b5933b205e305a99dc6af0d6e1aa4359932f22254cb607d8bec83831d6c73d932d0a8e2854131824b2676273c934902f130603ec0e08dd4a677177c1ad850f07020dcc51d8b331442357c323935305a60cec51c87390d7a1e7c335532d8eb639ec2878a1504c6092c975d2eb05d60b4c777932d1f094bae6ec8d5f05aa2ccc1a08d828eb71aa41cc9051033606743ad92eb039224aa975c6a920a228544e7898304be098c07d8da68eb71adc3d080450eb549a699e892a8e1f0f14064829a85574d5c03192ea81371aa404d82ab0e1e4d1c99d839b03364dd4658821d0daf143c28686b300ae0a5493486d703dd33c61eb8cf0a6eb1aa43b591e0a6e712e425b845f09594dc61288df2a6df0514301533ba68e1c3c99d536d9c3a0b5c697507b807e0e6c3b5907b0e8507ee10a81fb1bd14d869b08327063623929b0c943063223ba9afc32714714d1e38782ab044a4d1a9a7c96912ce240c19385e301f636629a5d34b064e0c6c4d0534b95360c644e053478d521dac9a552b580be07b2879d2b51cfd32c69a78cb08e1f) (q (ReplayFast.packedGroup 6 0x16b4354876b062a297c36081b52726275a42dc6c10d52169c4ef905314951dd618a886110be0d6c0dd8d27109e1dd2409c6a90e6e06ec1cc876b062a4cc404d86b3279627542d485ad0b5647f48948a0d1d36204c90985c98d52414c85786c103761dac18a85c90a4a213e05784f301b6035c8ec813d0306010492545c98b5616a42d38869220a178c427885310b60e2c32386070b91484e0e38313015e21660d380d69027216435786a9102a204c8828cb9070a17bc389c5990e2532e635786b3056e2b2e9eb831290b316ac2d486c1036a0d6c35786a9272603ec83d84cf09aa32e442c921315964412909c3ab0752131442e48598d8206d442c8599253e46262ef8b309d37049418993b7258e0f14394805d01b132e64348a6d267e3ea2506c73703764cc435493cb013627542d591290b5247f43b5839906b632e485785fd214e12d48c48ee91cee3a6c0f98a0ca14f16ac2d486b3024a0c4c9db84b9095132e6360831523fe277a4eac6a90ed606ec1cc835b062a217c430877513aa27748578a65015e13cc90980d7027a492a4eac6a90ed60c540dd839906b61dd4522838b0d8206d49c980fb14e241ec1ba84cf09aa29545358137123e29a436fc119025a32e437680910dbe02ec06b491f8d5e10b496384c50aa60f9484047758d82298c9c48775214d21a643388690a5518ae25c862a8e6f24b44ea8737123e2382528c42f0951247e354839506b60e6c0dc81990d82026c193892b0b5216ac47a87c301f641ec26784d527911cde4ea8a5111c21aa4828835b20a642bc18a86c12662169c49793df0656247c490892307161cda9efc5e3036a4cc404d92690b5216ac49187c30c8e13cc8eb84d31252050c7d44a5194a223826f6c1990731294e011910494a323d40da83150d82275407d9393125e294c1958ded14a2349c9d8c5ad124937b60da85010ede1bc4096811712412946528892a94a703ec18a933101361abc3549269066616a42d58a5306b641ec26787c3159717bc2cc869094a716ac2d480fb01361abc8be819914a241ec1af892327621f0a528c6af099e27662cc90b293ab1aa44ea90af20a2414c1ad89d914a626524ecc6a913aa06e41cd905106b642bc4708315124e4e2449749d593aa24b20b0c4e302c127564ea88e1021a37b419384b91b21275649693df06560c543608a5112de27644ea81b5278d2946360831514a2263c4c48acb2201294618a93dd0d8229448ff8a6327c22932528ca5114ce4f8608b9126a7bf4cc4496926911ea0c549ee91ff125d4f7635e81b327254f6e1e292c6a16b04dc1af90b4a63306d407f84dd26314f668928500a7af06841ac5147836e030c8a353d581f60acc09686f718d94ac621983e5098925ee0da897a94e701140844a658ad6169252bc3e52102154c2564a5394ca29cc52b85e70c8e477a525c1b51496299c9e38a509497178c9c48a4b2562294a9e3c117278d277e9ea8a670eea277a9eac1b527124e4c4ec53d38386071c18653d18aea2b12881d1030c4d4f3e35786a9279b13c434a539386da4e4a83dc1b10a021dbc3b686f10c9a41ec096539389c2178c8ded3930a0145268a48367026e46f29e5c32b0ed51dd60da80fb224e137c88081910ee94f267d48928966f16d459b53c78c124efa9e2c4cf0d294f0e35e85e10c494f062198bc8a4b71aa42d39053215e262c92d8996a77f03fc2f2929ca77b10cc2ee53bb83b2087a9dcc3ab074e12929dbc1c70756176c29553b586322482432c86310ca14aa42bc85510ae14aa9d9c03f00e94ec615b8354a75f0ba473b53ad85ae3892893c1b501fa449c88053ab9f56082c71b53a99cc60f3c72b53318b5e4cc29a4c5af26914e8e1048e72a6734e8c99c53a79bda263c080896ea74b416c25553a3841607cc74c53a18ba617fa315d025041639da313c62b0d3a189a9cfc68d0bf9429e53890af13b91f0e3e187c10a55084e8538213246d4e762ca85c0a73713b42654acb8ede1794565539985661de29cbc72f18d94ac630492b0a72b17942f18a2ea31317948c453938ede1db43ca878b0c4a1a7c86c53918116090a9a8c4b926a1289e52f82a5144d4d467738ac51a3d3b9e7739350a71f045c18e475d8eba488a565c60915951bee322813902c319b437d8160a35346a43374b3b81b202fc59d538b896e4e2c25c4ee78496098c773538d841607cc60b523588c212b25b9cb731ffe0f447f3409ba46a170404d538b885a4b1a894d14f2251332e10b81fd041237a2658cccb19614e260da897b0bc21a7c8ef538784520acc75e529da53a18929c0c34104814ac692d92b0a6fb1cbc9be47378c8e0acc08b8736a6fb1ce417a828706754dde0928312a4e3082469f52358b2a026a090c99b054a260a04dc1210136150c354938103760e649c3913713821b042cf835b0d5e49c49be809108020fe44bb923526ed4e1e090899313060a944cd93858b7226aa9bbd37713794e0609088eca69f2d6c5ae83d522754d3607d80ff13f537b607d8deca5f70e2497d534786564cde0ec821ca64b1aa435992e5865a18f28f0ce03049e32ca8d6c137197133ae69d824b1ab92d6e5ad8ceb23c23a0289dd2e526992a8e4a0894b022e4cda3d8cdd707ae36ca36bc5e30d7a1bbc379878b0f3219ac34f862482432a8c04d85430d5246b489b892b0242) (ReplayFast.packedGroup 6 0xe141ad876b062a1b040da86af01f64e4c83d84cf09aa21c49e58879119e44143968a4915591cb63968ab8919f07140e39359119d21e61d5924d11a121c64258849145e28dc52491048133054435481bb07320e141ad876b062a1b040da86af01f64e4c83d8a3b099e02649e58ac10e5b471c0a6924d233a455a315c62b064e046c04d815f0e591f1e35486b306560adc1cd819b061d1cb636081b50d520da407d939320f6257c3ef87e1099e135488289651f52066499f83988c571b040da8969064e4e4a1c4c389215e290431589e30b5a2782315c3270f8e29041c4872d0236026c31590ad06b60dd40af86c10d5e03ec83d84cf09aa21e44388997220a21bc67b886a90e31b040da8a7513be16648c447c794820e2439686c1036a046c9a58a7701f6271c08b89df025a177c37693cf0e5e0dd463682b314f51cb6857811b01361aa43e381bb0ed642b49e5831506b60dd471188710d821abc07d907b099e1354396899721de21e48828025106a042449a4931926234a243cc3ab0752131443c472d8e5a043449ac1c91a521664498c2511a8121c636081b5138e29ec07d8387026e41ec26784d51512247c36f8a868f8f24e4193862b8236057c36090af01360da407d907b099e24d431583751c4616643898cb10bde43bc05c802114a518ae35789d8871329041c487c7126216b435481bb07320d6c3b583150d8218ac53c8a7d0376278449d8871109d18ae52083890f8e24c435481bb07320d6c3b5831501364f2c31586a9279606ec1cc86b3126e24ec4278a1b8386484a49dc3a9074a13cc0578404926f16ac2d48819102e0e14499c52b23fa44a465c462b943a17f44998a850bca18aa499c5e30c5524c6354811b0136278c53290531c4622160578cb08f8f1aa41c481bb07320d6c3b58a410f8e05441ad83151482046c04d838503621b040af8a1b27ba2214441910501f641ec26784d514922a2a3e3c31510d22a3a1c4c3271482046c04d86a90b4e41c454190a3071224ec36081b50d5e1aa43e387c511ee24c4882836b0d3a414c42b873d12663d4c49b438993c62a3c53b81b50d82414c1c4860914f6191c860c69d0eed428e9ee893a95071aa48518a83036a026c35488f720a641441ad893b0d5e178c3e387c512664414323885723ae134c49b50a383621b049c9893aa0e3290408d89350b9224ea541c9e324d206e4195839a94372a143609392938f2a0c0afc6c102bd1cb650d872d138d3bbe777824b1d05388e2ba824094f306d49c493c714f1287650d93891439057e0da84df0e5a03f4880912704ca1db40c8864d02bd33de09b82b301f6045c0d8812d1c461bbc130872b05d9324e32386bd23a92966131826119252926219924c948f045c5238a4911f623fc63685e501fe1cc43958b3e9493291c15988fa948f06c408b860901f64efc09689470dda0acc9cb4a4589ce3ea2520ca410b5e4e12520ca410b5e16e45574a43a70601d2520d34901821b040da85af0b6616e435b86a903761dac1cc8315211644bc032803f2182086c3d49329264609140d6924306ea04544f992230de21dbc28084e1156128fe14a9070944f48bc67b49d78d5e1aa434984010d292636131824b1abd1cb689381910e59215e27593c08e5b03f488446f792820c8407d89df1282045c2ef85e312d242bc9e7837512062a8c07d927a8d3b045c30490a28b9306d435f84dd0a021db43c5876f0e5a0dac07f85e725e6098c178411b8b92046c34e933101361bda3e1cb9f276e12b237bc5ab0b5a16a492291370dee17b43e146f786621aa41ca86b30c8248e40dc819b033244dc92284b30f861acc2f585d3070a12b486592ab07891a7634e811b0b5a1bdc4c686a90ed60c5408d919506b606ec2d585ad0b521724998809b10aa290442b85250bda213c38989d710d2289a37bc11b0b5a263434e86a90ed64cc408d8a3f062a16b452c85c10dee292408b859913aa289a51fc32d0b911bde2e08a43147e045c2cc89d5148d1a769d8811a863b13c4259411b8b9224ac922892b0d3a264c430885f266229142e4809b0d521acc50a876b062a0cb4526811703a6296c2da85b10a5617b431d84af14d20c7437b811a94bb01c402184068d3b264c531892b266229142e486a90ed6491418a832d142a29340e9811701fe06d409686ed0de21cbc3b782fb05ea1a74159910114b941b600d83c4812f41b404b4e9b87a62d72693c3ff16ad2b2e1ff85c094bb27748298a549497146428f85ba941b265c88249df822e182494e498b833612a24b7c3db0c4d1f9e35786b70d6644143c081c5038e2b2a3bac2b706a649b41aa47378292090a2e4c73701361aa40dd839906b617244c987e70fd226548828775215e0dd44b7898b026e4cb44c789978bde1c4e35786a90e251dd62e48737132e1dd44ca89890c121b04354876b062a178c9ee86250f22496c4b747758b92265c3f487e7132a1aa439b81bb0ed60c543ba93dd109e25ba3bac5c9132a265c35487370ed6178c195877512f917262e48a6f0b5a29724eac6bf263121a635f80fb09c241ea42dc1a701b1204e092842f06264d5c96347758bfa18aa2e4c6a90e6e06ec1cc876b2662026c40987750d521dac19991ff0b5a1aa40dd839906b61dac18a86b310b621a405780d510aa035c5cf85c9109e069c1d584ac90d3))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc8ec81828dbf432c2fd46a3864e4f721c4ca410d460e2454646a39482054c2d68a808cdf1afc83d462b83362162219c64706ca477a1b4c11b013618ac47787b50f6e23b48828433215e23741b485990cde239c09b932d132e23aa219c6a30c56046c476809b0f6a1edc88282a511be23bc47884330dbe2372219c8f10d7a0e2c35485a720a645fc473835b0866191c11488e50c124e6236fc62b02361a8c47786bd11da026c3da87b7220a0a9446f864911ce1f1c9b093dc8c9313848b886490e8209a437c8e668d47290431588e28cdf1abc35483750d2645f42ea819921c919261b79171209e19ba315c15312ce124e2d68954887303ec0d886bd0bc6277a0afc5ef0bb9054e5208099087242b41ba8e2306b61aa43b58315037609cc2d690af0712046c04d84930666054c4f6815f022e0acc74a87350de6488c0328b3a82bf16b44f241538d821abc0af815301f641ec26784d50c5608a432489970d460eac1d484c511251a8e2d6888b2209192608684b91ab918ae4448887141a2a42249d0ad06ea388c1ad86a90ed60c54857811b054a026c9e584931392203c4088229220a18ac07f8997139518ae4cb89cb021a1794694872704c61a2c6af44938d820a94357815f01f641ec26784d5092608a432489970c560eac1d484c5108118ae8779105004a04243154649821a18ae694859904c6357a249c8391076283450f44398d8209cc04c90af02360e24520809b064e10e4249835b06ea18ac47c87b90f762834523462b864e057c0a987c90f96283449e449394820e2404c827308720c9c36085ab0b5242bc08d809b0d5e1aa41ca8399066606642498e230c5623e43dc87bb11f60acc882822906ba3adc2ea93cd148d18ae19386c10d5e1aa40af80fb06d241ec0a984cf0f921f2c49e91750d29124e19386c1036a0d5c8728243002e007c0f782bf0baa1a54267821f0a0201943b786f10d3a04bc07d88f888730c9c2d585a9215e046c152809b0d5e1adc35486b30872388c249835b0c560cac1cd819903360c3c18893b70c921eec47d87810452175476285e50e2623fa324c3270d821abc35b86b302be03ec83d84cf09aa13243eb8959132e1e02315c3270b5616a447987bd0f7e057c29589971225124e19386c1215e0e5419588f30f7a1efc0af80fb06d214ac489907b0bde4f1221cc5a90d5e1aa41ba83950eea0cac3df87e684e7026408d83891482026c139843885e319243ff42738d8206d4856837506b61aa43b58315215e0a941c585a70c561a8c36f86090d3a1cf43b78501099e054c4f7822905664bec74a833914061cd409a87610226107421684931401054e0da86c10d3a1dbc28084cf0e32045c304838b01f60bc409685df0dda2cc4397857f24663a54143828905aa1bf40a982728dbf1b0435786b3112a225c4f580fb20f6133c26a8a9923ca2a4c59b85ef27791a8e36081b50d46182408b93bf13f633dc54e46a393d6057c54b462b8d8206d4354876b062a06ec9e589cf1442057c07d8137145641ec26784d5146a247c36f8a3088731b048578903036249a408d86a90d660c9c07d836902be41ec4ad84cf09aa1bdc4b1832b07360e540cc819b06ea044c3d6830e85e303ec0d88625253a1e643c981910df21cac0ae826105e110ce354832b0f8e3f8a04cc09907122904354862b0b5216b42d586a303761dac8ca831506b610cc711838508721cb42d68777117222dc42747778cbe1794553472d9482388c2d686c1036a046c04d86af0bc6215c26784d30cbe1cb4427801b038e149c5cf85fb1116182408b89df1f0203e474d472d8756009c2928bc9058617ec44993871141197e08d85fd09723ba41258e76887329041c480990c5616a42d685ab0d46465421983851c4606ec08d82a501361aa49e58439144608a432f85fd145e4e5470180ff04c21c9c0bc8ccc8cbf2124425884e88731aa43b58315232a0d6c9c493cb037606d435786b30bc6215c26784d30872286c42783ab1792210221cc5fd143e20fc41e8a290452441421c84b51dd110ce520862b0b5216b42d586a3232a0d6c354876b062a046c152809b0d5e169c829872d13ee4e2436081b50716178c42b84330c12045c34e89df0c4a3e0438c87770f22019432f4433903620744f384330a55215e2f186c1237910ce26784d313d2053421984c88e5b1aa482981bb0b5616a49e5880f102224ca351c6c1036a046c04d86af0d52169c3518fe3062a1cb41958885120e1f7c3f0894f128a14ac1ae8609022e4bec9df896510ae257a442c6c1036a0e2c1b585c90bc622148de86c1036a133c26989170c121a743bb8647128e1f343e788d11291245e3e487cb127a24fc468d3c10a55221647d88f90c8e1824860472d836a0a9448e836b0b92178c47987bd12261efc487852b0c8e215c8eb84d3122d1a8e354905311f918ae360811b0d52169c31586a320a6388c04d8a65110a046a351c1bb07320d6c3b583150d8206d4152838b1416273c2f193cb13d6182408b869d13be18947c087190ede1ddc3c880650a02197e32f872f01b648cc74a8091050e0b4c139462b87161aa42d3890312d249a419381b920a60e6c4a5832b0c8e2a8c35189408133046c1c482a51482026c354862b0ed60c540af872d0131233e0a68a4490e3139c926472d8b5a054435481bb0732) (ReplayFast.packedGroup 6 0x1bf4474466f835e16b437e866f10761a8c47e483b8b5a255a36fc7ad258d19be0da86a901321bf4359890512d621641b680fb0cde0c549b0839507360dc40cd91b50dbd075e02881d6835f1aa404c860b0dfa026435786a90d6620ec195839507360d6c1b8837f035e06640cd830f05621eb449a89c111ba239c47885e30c8e13848eb4935926a1b7c47b8968926b2414483832710ae133c26984c91201238e26a89648dbf25344b588590dbd20ee37e809911c60d6c1b8837f107523de1938868907723b44a08117126a18249b0894311ee241c47d8745056620ea4a1c4390362045c9ea894e926b27044a18905129a25ac0d880fb056621648a448f9864210e2471c09909260a0c3548399035e238c2d186fd126a0c5447c493f9a960a1c6ae493d8bc62dca49dc88b043d212607d8848892702648ae8492926f361c7a882d31c5d124e37e8493123d23e63608903272625a242dc37f11f1124e04c84930dfa23b419583150d52182c36081b510b6240c4a0837f13ae03ec2ef89de926b089410e805701a924ce3f780288f7f1adc3df911b03dd247e1128917843a244e01f8ad091f3168c85944938dfa124c471c6fd12cd23460748a72916f03a405b8a72888b03d422248b3851212b2445c03f00e1221e2f185e512bd22161cd819b0621216e48189690872250242cc96b09c22412425c4b70a591d7e0c3847503011bf637e80990b3a1d7a424c2b32291211e69d80351921211618a876a8dfb0264354860b0ebe026435486fd215606ec3b58b3904f60c5431591d9168a27cc9ee8ab0907f03ec4f946fd81321aa4855876b16720d6c18a86fc907b13848d4483b8c8e4df43c847ef8d6e03b49bc475f81321aa43f790ab03760dc4140862b0ebd204e6e88e7905a63df23afc6b70eea204c3af481b82924dba189c30f04360c4a409c08d0ee90c1e25c8306901f2d6c405c3d116b91fce0da8f808fdf02c404c47e78aa60f223e5cd4105ae38aa3e4c5d5057d1f1e06184148dfb1bf44e047c385aa360a0afc6af0d6610dc0af47bf80be03523ddc43109511ed63da83dd07a231a23dacc7507a6402a3c0cd4f1ce51de67fc82d51ec91dd62ba824681a706dc05680d28ec3154c1e0472d83364c222ddc50d0b751c4e9dc93a48def066c42d46df81f6452232fc1c50501172605880da8b77143c2dd40d58d5e1adc35480d4810b021404181ac8b53011c05c418f8d6e0a5414b818e871303c41b4c34305750a2602e83c484e715d4121419781d62aaa09ed3450496098c7768edf07aa309a090c08d0359035687581ee8133046c520809901aa048435483690236026452080d5279627040dd839906b61dac18a813d06ea266c85786af0b4e1acc4d08977134a182415986c1045204dc97d932d067226f44da873d09d21ccc8e58c6d137604542168a57098904f635483690236026452080d5279606ec1cc835b0b4e04f4829899b071626844e189a50c120acc36082290c8e1de209ec6a906d2026406a876b062a270c9ee897681ab046c52085a9027a03542cc935081ab1aa41b4811b0132290406a876b032e04f4199809b037616a48fe85ab2252429c25a865f2672178c4c3413d86d2046c04c8a4101aa06ec2d491fd0b5644a40cb86a90ed60c548ca8333027a47fc139413d83761aa43599053015e1cb427980d7027a069c160831284e7046c04d8385197209cc15287eb0fda14aa139c96d27ba261a0cbc99d054a261206ad1ff0b5a02644d686a901360da40dd93cb0ed60c5404c819704e6414c2d485ab0b5a169c35980af0e5a13cc06a80d70bf61bdc5cf81a70e2612ac3b087fd109e202c3f98c930fdd09ce2d68099135e026435483690ed60c542d693dd12e1065e5208369037616a42d6809923fa197c2f189ae82a706648d340998dbe046c1c482a502a6026485780990dbe0da408d86a903761dac1cc93cb04e60c541ad837514122a6c67b8a9e81331b7c08d8389054a02640a9c1531471026636f838907160da408d86af0d52169c0dd876b07324f2c18a835b0eea414c2e4809915862a6c54f81b50d7e191c08b82b30452475419d8abd0e7a1d0462f8733157e0bd409d8289032d172635483690ed60c5436f811b01322b0c2e48aba8eeb1aa41b481bb07320d6c3b583150dbe054c37ecac310d2282236fc11b07120a941b486a902a61b7c0db86fd108e21143b590af062a28f42e4884f14591bf68ff809b0dbe0da40a987750df91dde243848f0ba617ea3bac1b70b5a1acc05784f301aa035c37b8b9f034e1c4c39685fb0ec222cc427476187560e94242472d836e1494293884e8e2740bc25b46fd8d521b7c52090531c46054c2d6865f154a179c55946df82a6046c1c482a506d2290404d86a90e261b7c42388450ed6465488283150666265c4e880fb108a211c88285ab0d6628f41c282b709c24c6c4098a328dbf47fc2e0809b06d246541c281bb148216a48fe872702a61c4c354876b062a4f2c2d6811b1676019403686df13ea03ec08486fc8e4f009c012915b22091b7e1ad85a90b5616b435784b70e4e035c989809107fe10044fa81b101f604bc377864d02ba04d436f8359276e1232389c15312f204342d48a410e26046a393c5a90b5616b435786b30346069c05f87c306b11c661ed8bd88e2712e437ecceb1a762b141308c908def)) (q (ReplayFast.packedGroup 6 0x11240278bc7087e2edc2298002809f11742288bbb16124c745db404d95da2d7c0268ba507aa0022026c209009a00d447284fd09fe43d459e804f17624c345a4828700f9013e03f83a1009a00d447281bd012a1b8c36780df0005013627e84ff009a013c2b44f9187b60022472c8e51692092c5af4b7187fe2f12472c6b7035613f427f88e516be0984576920305420ffc87a8b9707962e92472cbc504c62d7a06fc0e101be2392473c00904162d7a472cb71260a2eda281c5f3165d075647282b311cd01f603e8f910a0a140c0ea822c9f23073c7c887030a0e41841164f91a572073a7c0c98301f6273a0c8c31b0566182432381910f221d127a9c6cd0b7d0646397873903213d4654880cd1abd3cbe27081b323ad17d60cd839a8bdb17d42f6852a9e5b16dc35c4f25836e02b40c34f1fa20a171237ac1b30de93ace2e9846b0bf1052e0a58eb2811300fc0444eed83760e4a774c47709713b7e1f291be9db3053432c83549da7151c82e80130a553b2e2da83bb08313ace0a380289d63104c20a86b3034e12b2754c413082a1abc8d94657829a4582276c4ed0989194e32986570a553a9e06184189d4b030c86b407b801e01ea74dc6c50b853a5602191789d1f0124236905c9d1b419406180709d0f01048bc4e85808e4172208c411051123460bc88d09ccf03445a24089811200a2041c083011241926f8c6c7072937a62f585f1166d378e30986b89abf018c6af4dd18c2218f26b7d1e104c2092c6664d4fa06207ba6a5cd4b05d60b546bd4c1f9da63b641ea8c1e9a23343468883cd1a390ab66a782ad2751357e2ad83c49a9f30245ff83cd180129ee99c8a7a9a9b0d248f74d4b9a660b5c7104ceb8b5e41bc675829c9a93460415e4cf799ee230c2f288da99ef179c2f188c099d7031412242a79a9a0a9a665c6bd0c8e45bc827866c993b191c8b7904f21b1324e2e885cf0d7131b632992b08cd3191426b866898d30414083910e97032e040d6460f8c1e1834295449582321252627c6cb0ed530de36186909863320416b8c9c985f4dac6f849c38a76270a615c6110955309e2b783ec8ec30f043b08c1b8aae1ae260bc40915a6101260ad1b1054216e43b04c13a4ae00a48878057054130460f982071d190a8e0e182a2981f16942054bf38a864aec2d24bd987520e9429085130b4a100a02ec05d08252f2628e906c974f14641444a47948e3c8c7a4845d1add2cee28685170b4901ce039805300b2106202ec3c700ba4192589cf2307b630d2561c37d21552b062b685a4957f13c434c4abd8d5e1a942e14ab381c60022556c6c90b89056e0ab815b1acd2aae70b8aa587a23832551c4df09a2280a54fccdf04aa3ac24c2c9851f2e0f2c7cf44bf89a212fa520ccb11481294630a8a50953b0c8474a4a9b8c2a2e9a54cc53b24912a5e30e8fe49523156c9ab4a8f823e4882546d1cf22212a2e02c9368855715541554a89895a12da4b6c011003201d212ec25d12d929068248a41209609546704a87918e232c20f88be84bb40b412e8ca104ae32fa12ec26f04b92a16046834d01e2053a541c013003601d2540cfd507ae3eea53ec059173d29ee7098f3f03f23a1253cd0db080929de1e583d71f8929d67a283d11e59295e2a9840f0e51294e02b8a1c94931abc35984ad03421322523ca471aea115c6b44a4788b611647944a238aaa07a2500ca231401291663a8c1503f23012520d04904ae412a12ec25d04e237d251ecc4b14670f747d54a319e0e3c0c1ed8c2a945f0f6c1e79012810302049444a2d9a06392412a8eca9453071413f4a2399964e349aa4a1f8a7a3a0250dcd891b3211446c742018a6a40a20fac20103ea30245f9820317f507d650d820f03ea305a50dca1b189d080650f8219040208346f44a1f943e37841028e3a943f08440fb8e8c943b15540f54a1b83f2304222ac45508ba114c7d344559f3611547c94a0d9d5a095c7a04a01941a30dc5008bf6941b28348788ddc941b08440fb8e86941330dc1078bf6940308440fc8c0e93ef27dc62c8bfd03f2304a4fbc9f71c9a08146f149f783ee084474749f598722fdc12b8c1a93df3cac61983d51e7d27b64f683d707ba30ba4f6cc3707b23c924f5c6f702a603645a2828893d327a461b8c31079a30ba4f4d23d07aa0f6c78f49e79866384c1088f3e93cb36bc1ec8bec928f251c60f83d71849251e1ee894693c3278462c83d718a527861ee89d987b23ef24e8c29504e5272e61983d91e4124ce0e38932888b176c22249c980722f9a4e3c53f1269270e2b3825d00fa461404a499d934226724e0ceb5137b095c70d49bb9c2e3ac412b8f4a935f32c408d49ad9d4e095c70549a59c1a095c754494992923c941e58f2e934340ac75982531c3126767528f1b04ae38224cbc4b9130f48d425b498587ae0f447c849798642277a4b8cd0704de39324b6cd091d9e095472749639e563cfc1e68f2092af04e426a8b1292ab336c79f8e131d5a253e29a8934929b182417b494987a20f5c78f494787b23b624a1c0a126a524d612a8d488e6f441c39b90e491fb11d425c48e98162101a337c4b9086212da2cdc13502b9124e0588280867b150c4ed419198da064419e41af813206bc354860a835f06bc24980990cde166c1bf828290b3126c093483b80e2087a37ec59d0cbd19be33781af0b5a) (q (ReplayFast.packedGroup 6 0x1d49d992190732010c8ec862b168a0a1c97a83c5173e18ec584850d0a321ae433b860123e6119a6eec6c90b8a352e2d68a7c8d9f352c367456d8ad615b435c4d7f8ba618026bccdcf1a760b546bf4ce18b4216442954ccb89f2239264ec293231e2c42233c46711c93046353839a978f43442958571053d25de9a6810112ed2f162b5857122792eee72482611a052ede2879294976335341c786b8974b047c5844b978c221eea5b8c6b30d5219025b6c5eb0be214aa5b5c37d21a9286e3658a1a96bf1aa489e4b498c3a0cca1e4c6c725950a1e2ab8611079108b612882870ace2db4003822c967b2cf40ff820b1bd52cf673f81f31d392c9e8488584961318442544b03854241bc576c09b14c92af6240842092ff15c44bf49bd84ee48024dccd3f059e38a24dbc9b71bca07fc72b49b7841607cc74942358a3e08d24d8c1ff195d269e4d18de103fe38ea362c6c50b89268e1058c1093171a9c4c5499f8b5e06ba4ccc283010e09fa4c7c6a70d6617124bfcb110482022c15044958ae209e42d24215842a081c7394131823204c424a475d865204643ae849492e716b43f3487181820a823fdc0c30b5a41923fcc57104f22cca3b9c35b0ee6097c96147738ee638641358ce08e83242403388e08e7f18749bb473d9dfe0b4c6ba46cf8d9e396a11ac23521a51cce16a82e705d635e238fc71f05a60b947b1471f9b520b346c246df8dbe422238dc00f007e454a302d0c50bf5164e23e939e8b170b245c044359566324a19dc4fd2305058e8b781370e821be406b809102c50be62168870828f051c21a84c685ef41a40874191832223aa17ac6cd07290a3632890b2832b0dfc6f841938bc6191c797419183761c6c1468195131e2ce44dc82f5136e064c4b9832b133e0db40c8428d85ea26dc0ca898f167226e419d897f136a1b348ca876b06b60dc418a85e31346191c86c87a50f2a157c3134195832a089c146913313690a4616b8e1a851b0a440ca89990452268c17a89b706ea26e42fe85e3136a0a344de837513720cec17a85fd136e178c7a481951e9e100467182551c350bd636589b5134e074e0dd9072832b06ec0ca8faf03a50a3e366876a83a7074c4db85fd03a626e42f181bb0e360bd44c7828f13320654195897f054a477217ac29106b6074c4dc833b032a06ec0c9897306e23ebc4d18c9d136d0a468ca89b4851f074c4dc833b032a06ec0c98973268e3ebc1b689b70bfa178c66589a322b225fc4c781c913720cec4da91511cf9074e0ca81bb0d8e2ce49e5898f12fe074c7d790ad03920dd414880990b6637bc599828e85234f2c0dd839b12fe263c0e48faf0326043406082a1053e0c1417e828f18c62ccc6a6850f0a3e1ae42ff8af315ea2cb2147c98f031612e490c8b111a3d074e0ca86c7279625fc59c898f03a607244cc82a5136a46541ba8e231bdd074e4da81950d8e4f2c4bf8b39131e2664152919506ea07242df858b048237ba0cac19312e61fe43fd899f05ea26e43638b39136a46543b5835b06ea0c544d1813705660ce439e873f0e661c7c8e589b109fa0a4417c82f7032a07443b2899903a625fc9228605051e1ae430c86150b2616fa147c5a701320a3a302c67b15790a4617a89b90d8e26d43b58315133e46541ba89a30566064c4b9813706b60ce439e8733239626c427e873f0e3e181430489b7248a25fc14889990b5e1604350c67b0d710646350819113451a864db833b0376064c4b9837107260c540d9885685eb0bd44da433b832613844b942f58cba064c8ca82f5131e0cec3509245070a04344db85fd0bc635d475a83411dfe0b4c70d46a185ea263c4bf81c912fe0bd44c7833b0d9a267c17d899903a6377419fca230b890bd6366876b062a46541ad899f032625cc1b889a322de0644159873d0e7e26dc399871f248a25fc14882fb13310a460e982f505ee0654350829086770a3417dc5af22d10a36366876b062a064c4b98999054a25fc92293dd136d064e0dc90af13720bec4db86cb2472182c1cd8faf20a641444bf898f062a267c4d1835b05660cfc32382a503a608a40c9833b0d421cfc38f828c8e3b143428c860085f742bc4dc82fb133e0a2c4d1837322fe26d217dc2fb03721c6e1cd86cd13690bee17d898f215e26e42f186210bfa0cac4bf81c91c360a9419fc8eb0f12266217dc1b906fa45f44da428b86c206420c9c3650c8e08a41458193032a0cfc91f82fa824308fc045812085170d94114864705161c7438d87330e7647b417d4a1b865a184c320445588aa286a56cc445258d287e7de83d11f71239e9bf81ac91cb1014613840c8db74ee425481ad01d6492a367cd4b1ed60b4c6d9453d8a8214d47cb45398a7214cc29e90288ad314cc50f42a3838a0a8a08ec11d26f2184c18743a1a32206021cfc53b254e2a620adc01f001e042206fc15b190a0564669409581ae254a027c48d09650136593800911ca013c5cb807d174a4c5456c8b6b0e0e424402683f3176213945b8407d87a20022027c04f1f222b62027c009079a2c0a026c8e715da013c5cb804d17620fc45e28a990e0e42449868b490ace14ec4728582809b013456c804f172e01f429f8bc724c62eea03ecaed00fe013456c803511ca06f40e78709262a2e941cf800301be1b6c0288ab2809f2bb401a88e50a82073c384874d075e) (ReplayFast.packedGroup 6 0x418c95448bb917a40b47d290291185227e1d583a51fde009c00a8449089e043c6d6489d900a005400e807503e20e9c1d58541007a073c384874d075e112c1e5900490c30e941d38ff507964022425c2e705ca373a420c01d002a01d2410c3a5002a3d941f08dac903f009c00a92a0903b00bc29d92a7039d20463658394900b0e9c1d2852c8feb122c34684868aa315040e741d78aa2075a367c3a5075610e68858ff91b9e114c80f42278d5a1a4a0c9c4ed00460e9427b80af11c9058e1d383a91f510456058827c81a7303c81d80d31fca04540c9882103760e64354913d044e1b2c8ac816306da0d7c4534163a2b2058c45388a311ee1fd20b1c1bb01823f940b188b88327005408a81bb003a146c0c992391f5e07b43d4827500ea062a0c9cfe5116a149428985fb06b600540138109022a45641d383ab032610e441187e3100a4d0c96384b4887333dc29285130bf645641d383ab0d9e229c44e87f50d7a040419381b1253e10e4963889e8d9f1494013915905821b3c4088f371019204609b81b101f63614159888f1132191c35e81608d9f3f941d383ab258e1fdc45c80fb03620c9c09b86470d7a058494f88ba83270d6c08a91590d9e1f8c40681930fe91b3e29285130bf600540138109074a0eac24684cf06b604548ac801d064e1b3c0c5806500ea4d1c40280fb087204bc09b86ef0c9a47aa402c81f10620a2c40e46cf816204560dd86cf24722014367934701820454150821b205520160dd81df06df236443088d5100a20ac1b788f68d9f007406081150542146c0f6875b074e0eac96383a5002a4bdc4254115803a005408a818b00ea06ec3548399148e030400a86b716be171c1a085130a4a0e941d39239031f17ec0b2c6cf16ba0f345ad411583761aa45af8399148e063c14a83ab0752195c08a923901320e941d38948822b024408a81bb0d520e641ad876b062a00749d98a0110221f944208164948f0054060801d0536291c3cd875b013201d48184a4783761aa43b583a5074e291a5afc1bb004614841c2824516be0e62607c0d3207613b485683750046148459c8245227a1adc06091630d8e1dac0dd8027074a146c1d3814f035a4cbc523d239043602644f445298c9a42d2069d03b036e030429280270a26008c29083a5075642bc83d8fa501a6490c83982bf0a523d8c91c82450bf644cc89e86a9013241446078a46a0e7034c83d8fa5215e149428980230a420e941d593470eb617ec8398373048a44cc89e8c0f0132291e2468cf7148d41ce060802301a6490c0db801d0a42146c1cc83930d524b3489e8f630489034e060801d0a3600540699073268e01d283dc0c121ae41ec9a381b70182007401185210a36490c851913d048a0dcc7b192cd0725428e0db86b30d521adc357876b20a20c0c0b69112a0f7030429280270046148428d82bf20e6490c7b18245227a1aa43b5905115aa05fc0c5507381822b0c0698b6b0d522b541504f6386e63d8a838c7330e3d41b618281eca09f06e491c504b9002195c3fa504986fe45ea42bc1b510ad40ee00e83a5002a0e9c0388b569e771b0446a4f3785161fc2607c5130a420e941d4837d02f2303a523c3a507520eac5238f371e923cec25e88bc91130dfc34c484189aa210221cc8890fea228c21c88a6904b20749638824a0630e941d389e8a05f1a941cc4ef99df23d2416a8e14a05b0ea41d592daa05714940138513002a0e9c15f8109044a0cc42fd934e9bdb1b1c1ba8ded21c940a627084dd104540760bc848c82c304042f3816089db0ea41d5864f09d93f962dc83a70752033420d4fe38a4a144c1d283ab0bf212e480e8ff508a2408a7d4c5ad08253e960a191ce9f3f033434d4f63a0764142712c2e71c493ad698187ad01e2044a74ec32d07293a4e1968613061e066c7d74e298bc635ba711cedb1c9137ae82b91cc9bcb01649d94de19cb63e6c16f8db29bb7369c72782eb1fbd2f1e5ad83d70d9d2e7e5cf82e70e3d2e7e5cf8d4305a234b25cfc2cf05d238b25a4c4f109192c268e68b9f054119e634186790d71290e1fa90648ebb150c5e3475b83763eba143c07700b24ecc8978286877336547cb84531f490a1e143807686974cfc1a590b886ef0ddc88c428787722c8c1dc8b3900b22a0c4b6828715224c541d392f5173e2c245128aaf0d8207ec18a81bb14f612e44d58ab1109e06d49c989f28d43125c24643b9850e026402c93b303760ee435085571bb50ee60dd82870772026402c921927663d4c50a8a410ee6347c121823f096e127c28b8729168a0d1c3ad92c287730a1c04c805924324ecc548806508ce290c5a481bb1ea60ee453789930eba29ec534849f23b22d1452d4b49850e2a440fd8099169137762ab861d25012d2602c93b30d42155c5a492808d4306ec98a8ddd0d4214346ed4ddd8376145c6edd1410e511a8635091690b491a8636386a12159290e130824f04d2290c59e4cb78186325e0dd80d696131b343b586cd232a0dc41998b550e7d269e361863d0c8217cc25949a38aae184494041fb934607ec4d34a43a402376c0ff8dfe9363016490f446788ce07cc4d84467996e082c64b42879bba016414380c30376290a143c059050e438454892f5078a12bc2868519076e1b2c4b681bb0ed63ebc31b82bf144a26dc1eb8b5a850f4c5402c86cb0376)))) (q (q (ReplayFast.packedGroup 6 0xdee0c9837a82e713b40c9816103661b040bf8173118513b60a8817f205213b4294c17f09eb22a445587d289db0e941b381610bc21494289817f032617e41d5802702a2005408590f90d7a191c33687a70df21e943ca8137066a0e148f584f506de18920c9c4ed032513de250861e85e30e941d488e88327064c19a817f004614842cc80d3048e12e4663419382c205fc1d383a907563cec45f88cb097e231c0c985a71162106c0d384b9094d064e1d383ab097e231c96388970c120e1c1d482f110563ac40c987da839706cc0b9c4df220214a43b6416191aa05fc46083a9075605cc32b84ed1146236c32386bf039613bc41781b306ce04dc0b041cb82e613b446d817f118213747f14173919a072c0b9817f118213447f141cb82e60e941d48599080505ce0bf85250a2605cc27b85ff02fe23040e586cf02fe12e20b9c17f0a4a144c2fc84f90ce205cc0be917c8ce305fc46084b90d9d072e0bf8027002a042a0bfc17f0fba05fc1d383a90f8e22d20bfc17f074e0eac0e583a90b873ac445841cb8396231c0bfc5c302fd19160d7841285df01c4402425d8d8e1daa0e5c17f215e072c0bf82ef004e0e9400a83ab02121f8c24685df205a200436087ff0ede1e5458586c704ba0c6c3f287f127961eda177c4f102fd072e0bf84f11ffa201403283270c0e009c1d280150756121424385df039603e4084812f0dde1bcc395879905de18941ad917f1e75170e1d283a90b3213c4201417f82fe0dea275cd291aaa0b546b0438b86e6218212accbd04a90dee68a88d882ff0dec0bf84f50b8620241b787450f221af41c583a707524f743f184eb1002191438085a7148d170e0bf84f50a4a144c2fd83a50756170c33886bd0bc606d434f84eb09e6123407c89df09a614047fd876f0de21e544b7812e8d3f1af401383a5002a0eac0848825091a1d1426792ee8ce320bc0dc837d22fa23522e1c17f09ea146e1b6886889eb0ea41d5831509ea20245b5882f0d7e06d41b684e101f614043b6864d12ae1d8c47b44f5862a178c1938b6b0fc60db479786470c8a22321bdc37b01a622021bdc17f01a61fb4351881903720df48be887c86df149428985210a360e9c1d586070c121ff496387f082ff149428985210a3605fc1b787e910ca1a8c40a436f82fe214c1bd831509ea0dbc434882e86df1af41bd8315074a149428985fb07560054013817f0212123426788530bc60dbc2bf86710f4a1e543a2869f181d0dbe289817f06f614942fd80230a42034c121885d071e28341b785c301322702506ceef1e9d21760bf8023002a14840698243148202e48ca836e89eb05fc40493dd0fc50dee0bf836f02fe008c00a86cd0ed602e429285130bf6148406982430fba1edc19385e3141909761918325101109567518e0704aa33420bfc25d0a4a144c2fd817f074a0ea4279840482ff0e941d5817f203909761bd825d0a26214c29285fb09ea178c05787dc89eb008c29080d304863b44728824b1e390dee27588530a4a144c2fd85210a360ea41d5886510ba178c7e88fcd097a13cc7ed425d8a26214c011852101a6090c27a81b902a214942fd8449004e0e9428d875f02820b04516825d10ca33942f18fc11da23f7c01b837a945b144c290917f0b4913d629285130bf60e941d580010916121427a817d1459214e011852101a6090c1ad836d06d60d8440a8853242a1a948294d1582c622e2275c4eb1f4922ae1d383a90f8d22361d483ab20951d8e1b3876290eb0e9c1d5888d258e22aa436c3a7075621b49638874904b0e9c1d586070c122092663c89f0001277e1d383ab253e277c46292c71125303e79791d7036a1f8a37dc4d503661afc37d4a4788261fda27ac5250a2605ec27a8a4696bf104c4a94b5d85060a041b88246957b1b2c8284a478bf643ea506ce3f1d8a095467c48f79146195c46648bb903e384a44fcee7141a384a40fc81f198e0984756481f8496095466d41cd807a150452341cb80020e941d3889f03960b340e682d305aa2af445d88f7103e36e247bc027002a23dc6e748bb913e0b4c5ae83a507520eac6d684871b7e37146e484bd089622ea5aec001113e072c16681cd05a60b5455e8027002a0eac084817916be2d7468c82611e712d7e00a8027021205e400083a91a2a098479a4b5d802a009c0848001113e072c16681cd05a60b5455e8179074a2d7468682611e412d76000889f03960b340e682d305aa2af400a8027021205e40878449075e1d1c3ac874b1a36098479e4abd804e0e9400a83a907563eec7e78fd91f923684087844909023f4c523d12b0e9523de0be8108913f0e9c1d28504903f120440f489d8c260c32430c14106a104467e183cd1fa9000600083cb00020e9c0884821879604461eb900a80030e9472a8001022220847fc82cd05a63eec55e8dac90430e9408882d51ca904461d28e5500023d940888ff905d636b41738fbb02fa2082088c3a5000204446d68e55100a1494013801d0a26005415f886113b60b7c7ca832f00e921861d28e5500021a341728fba822314940138513002a120408886008003201400e8015000201c23c6c5410f1900061d283a70002141672a83cb1cbd00064308805004e00741d2801507520eac03a81f1113a3fa47f784bd113e22ec243810902a23e9442e80ad1a1a351400085050dc6) (ReplayFast.packedGroup 6 0x107e0e18a0087571aa40ce839a875335041648e2a827304e4151c2a3038607143d788ae854703342dc82a284ff071413f8317071732841278df4862f092c1308cbe84ff071490441639fb6392c16a8f5e8273058c426813911060dfc0fec1c50b4609fa09cc163109a04e440b81b906fa45f443d41398fd606c41d5886b027221bc270884882c707f41d5886b0fd6058c43f832107520e2c09c886f05660a2c54e88830e620e04395881701f62cfa0fec3ab10d60ea409c886f038e07141598e1f1d6e092c779416383fa20d40e1816283fb0eac435813910de0c5c20f81f103f9107e0f883ab10d604e44378333062d0eae1d4838b027221bc29381c70a2a070c0e2873f10e60eac18a832d065621fc41a8607083e220c2fd86470d7a1d143c9878b0cd612c442681c91c06094470d44b187520eac196887f083e220c35e838b027221bc3238315038e070c39f88730c0e1fac3a287930f1619ac2bf811914520df432f88170122344a20fc1c307560cac41a83a90036004c20f884d06fe045403789f6883f1fac0e381c30e7e21cc1d5832b106a0c5408c83a9027221bc01281c5002607248578817021203ec6948d2b049e46b21d5c1c703860c3418586a70be90c5e159831687170e2c1d4c13910de0d7c1b083a9110504560e2811487170e2c40b83ab1106178c43f841f0f890c5e0e383170392387220fc6cb248a2b0c42681fd051e21ea0fec835039204e443781c70036070c009832d10d60acc6ef8e0503fa01d45fc43ab87160ea6857881687171fac1c5888302a2177c0e38025038a004c07d810909d60ea4698837f109a34ac12887cb0b3221ea1d4c1c5038e177c27582d50e660dfc426824b1ac50e2e0a8802500260e2c3f58109027221bc0e381c307520cb4198886b106a0acc07d8d2d1a8e07cc6b143a9838e070c44e886b06320acc07d8d768717178c43f419386a2066481783528273071c0e2838b102e04e407d87ea829b071c38f8e508273071c0e2838b0272441c4418193102e0db40a686fb10ed064e40b836d038e009400987eb021203ec3998d308273071c0e2838b102e053443b8139004a004c1ad837506e2220c42684db0fd604248f580fb0df21e9c0c985df09d61afc8f4825104ae34aa0c9c14d10ee071c0e2838b0df6205a0a6c14d03250e9e1988076874b125c8d8437b86aa0d442bc8ac486df08141088de686cb12bc61543378c5a18cc35c42f18d661aa431d42efa06e3c7206fc0df22190b0e2d68aac8327071c0e2865906b105fe092861d26e635f200ec01d18a60f547de401d879e0f3462c4001800200720b9c1b70ebd058e198821c803b0e941d38b56802b09d46a640018002007400a8841248a01c20b0c59d04fd04ee08d89488217418c04040d38d5e1a52013c3db1db9008e35f85008003009c4558001004622c2000c0010b3222c2011c17f0046148417880d30b5e12e41218cc681a73a6c000402782fe007400a84b905dd00060bf84f50a4a144c0bf85f90002034c09d81610796114c0bf8027002a0e9c0858dbc82c300041d3813b0a4a144c0bf85f907560f2c803413b81a600040bf8027002a0e9c1d5845108ba0f2c0858db681a7034c09d81731f4a1494289817f0bf205841d383a907561374810819302c63ac454341938326107c456413b874a0ea420280af0fc1034e0bf8cf70a4a144c0bf85f902c20e9c1d483ab01a6407c25a84911d62064a069c4ef0275000600080d309de05fc67b85250a2605fc2fc83a507563fcc09dc4ed083e058409d8163032722e41618874827722c41d383a9075622ac75887d481a7000406985250a2605fc2fc83a507520eac7d281731ff63fcc25e88ad080a058c05b8bd88003034c292851302fe17e40b083a5074e0ea41d58193066e00041b285e1106221e426c813b1fe10d961d283ab1ff63fcc25e882709c621e2000c5250a2605fc2fc800102c20e9445388a10bc2135c7fd433780020e9c1d483ab0cae3aa444d419382fe00041d483ab09f2195c44d88ab0f9d04ee20f88c91d6222e2069c5250a2605fc2fc83a50752034c67b8fec81a71494289817f0bf20ea41d5813b02e6405c22580d309de1494289817f0bf20ea40b9813b0756405c22580d308a6370c0bd9019074a101c2bf816102fe0e9c1d483ab096a4b1c758819302c21af419b87f1112606d433491230f1d0cde0b082c38fee18241b24193901a226436081b512f105ce0bf8cf682770e9c1d483ab027611441e5900282771494289817f0bf2009c00a83a90756405c229810b1b85034e1d283a907563fac80a8451203500061bd864702e605840bf8001104640a42f08361181d000609d8fa506f605840bf80d3117a134c000828b111d034e7d2816106f61494289817f032617e419a8027004614841d283a90756178426e90ff0002034c16182471efe3bac19b8fdb02f210121b2c32112f504ee0bf84f5099e13bc09d800102c20dec32385e103720d94304836f23be0d6c8be889686cb0e9c1d483ab0b8606e4267864702c60d941ad917c86cb1b342f086bd0cda1e943ca93c3062a1dac3e8413b86f605840008529097e0a2c448400182fe13d41bd81610bc20e9c1d592c705e61af432384bf118a04ec00083650cda1e7c069873922ce21b2000c17f0962000225fc161097e13b63eb88ab1159)) (q (ReplayFast.packedGroup 6 0x12c0d281ab0352067c5c0443f84c6082440e4381835606a40cf81a507010f8e020810881c70f8c5c682cd16e9012e004804b03a2038a025c0090096078421f8477159d10fe21f804b09fa161c31b84b68b0f03e40f084cf090e4c143f5443f80960784117847b0906161c5ca83db087e2b5a2dec4bd140d136e26989cc884715c434582770b490f8e16a82e716d1094e98287ca812b2cb426786b70d621aac27d84ff07fe1a442de8b2b12a6198405780048097002412981e1099e1adc0d582a109b6025402586e907c62b7c00180f905ae12349828b1687c70f8c3628ae687c700240f0844925d61d3c385802b0e91012e0d586b70542136c5d6804b162a0b5417382eb16a22d4c468822e809700240d586b70542136c04a8667240613fc4a980b1015e012c211824b07c5199e26784ff08064c344a980b1015e012c3688b2b04962d3204ac009175a02541ff86ab0d62133c34886670356067c27f895301b202c4057931500961b441e88ba88da31aac35884cf0d2213ec13186610dfe1b42333c4ff0cce2d8a374cb150d8a2b8a04acbad01291b4626786b10d561a445958661141502560d5819f09fe0252362c2eb0005136e004825316ca2cb410584db173a2eb43628af10006055c1308d448d8b13fc1ff8bcd12a6098c05880af0095136e10581e108924bac01e874f0e1600ac36884db15e22d3c1319203179917a648384d3120114ce299803b075d07865b092f90012078426cc587087f4c545d1438197022b5c0948b0683c310fc11781e10bd20e0435b86c5269907860f08381136510fe38b84d883c3136421f854703c2113c3ab443f9322078626c843f070207845c98459021a2c120f0c4d9087e151c0f092611609078626c843f0dd2078226cc6ab0d62133c2f484d90d2117a61c085e90fe227fa2f4c4d109f6137c26e8a0689b30e042f4880109b213ec27f84df13e1200627d84ff09a227c22f4c3810fe217a44ff47f1870213ec27089f88bd317a426a87f08bd316644fd83818bd213741c047f795d22dfa1c0c5e909a2200407f89a909f60e044df45e98fee133c0d2819f0bd2060c05789a90702257a3fbc65d099e06940cf85e9030602bc3fb4801845e17a64d4880102f22d8457585e91649200640089a909f61374268838106fa29b2400c9a909f620041be8a60900326a4269880106fa299a400c38113511ffe53384d314c11ff626e84d114d91fde27f87f709a2134c55347f789f6256426e89648fe313ec27f8aa08fdb2ebc25e8bb48fd72dbc1698b248f971f2c5878af305aa2be23e5caf516ea0b4c59642538a6214d459640b38286094c1d980b28f871f2c17587c28fd316342ca852a8fcb0c54147417584ea05d403c47e3843a01da3dfc03f111600a40688084883f1efc08f84a68027004c20f47e185d635da3efcc9b199e0b5467147dd9e16381c16a8ef08fb72fdc8f38c288fb335d46b182d51a551f4e27781430fa51f5e0308b988fab023c2bd82428fa706dc87447d19ca20b5c70f47cf819600a23e6c0af07691f1654887c1882e357a3dfc4a51afa185415f47bd8d661aa431e47b9809203ac236810e8f6f15e4295475d8aa6306a059c4f30286094c1f280b308090006000875c8f4f00045b647a5800233823cfc00123a108d600082348bdb00042f6479580023b4a044c0010111194e0008652829700040a543a180020e823c9c0011e3d1e460008c128f170004634476d8002464a3b1c0012321183e000860e8e8b00046f44739800224ca399c00112851c7e00091968e03000440d413f800204fa37dc001166d1bc6000884e8d9f00045de469f800246da34ec001249519c600092508cdb0004907466b80023e22334c00121a1195e00091988c9700048d5464980024412323c00121a5189600090a88c07000484645f98002192a2fac00120b1170e000905a8b4f00043014029800200a2295c0010a55148629090428ad3320c1758ccc8aa330c465945418cc21612294c295050226ba292c26104c6343a290c26104c63492148c2911c09144e5c38c0889eb10142628461182d13b690681f11505132626488e4861b06cc18641cd88960732271c35b173d074e36681d282c310bc0b044db807a154225fc4af172d12c63658e9c872f193c9cd43638a8215a21aec4e718d90056043801486a700041428139221d0c3635f883c84ff0c6c34e425389ce2a320fec6bf0c91058628c93da829b15543df411581864192010ccbb04a6326a00dc115215e0082009c01b0386004c41d4021822a008485687c103fa0452010c021038e071408a9107029a1f32010c115215a00820a6d0ad022900861248021002602e43dc836304fd04560a685150a4605848ca81150b4a04e40e2884310be0a944ce414d8a2a05848ca81150376149c0e381c5061a49141cc86a50bf60d4c1ae889509620e5c0a644b182c2465446b4397872e02bc13f439790c60a2c428416182c2149c0e38515206620442fd4161883e1f7c19885150a4e17ec0b0414d838e00940098109029a178c399882d100e03ec69841618fb2071c012801322fe05840848b9f029a12c42f18862861b071c0e1832b061a0c2c353819b072d12d61988810883f1ef400d801300de107a0b0c1c502c112c61248021002645fc05c827e86bb0d741b0836b10a10d76433835d1149) (q (ReplayFast.packedGroup 6 0xaf2413ce1b20823d3a412ccad243a3852411c5c3095920760528409011e0a0240dc65309891e5e02a879700e120660a781a8902f3d0c70982d51ded205678a82e91e851cf6175873c901b269479848099c2a3abc12b8f46900f289c9178f08900b02842d346e584c21b92400c22b00e11fde54c90830a811b9601a86e5006a42823f8cd2b05c235d23f6c2eb1fb11fae1d182be8faf15dc1f644cb8ca6132a3e8c64f029d1f2e7098d6d05a63bda3dfc2e505ce35d23dbcd7905d60b4c7bd43eb87d6131a3d0c0d723b203dc34e479d828a00a23cbc0b10c55128e25191a28ec3252453e89ec8ebb27ac4f4475787f21fea3a7d0710fa234c2039cea700e51d2648c8ea714491c5e87b8571080d052611d814922e60a7a37fc6790412082c63f405f80be016c0d446f181ea176c96446eb808206f2374c65106ea1a5236dca91250e0cbc84446b98b5a419420b939083af3ebc365921903ae35341cc46b7860a0c0c2a586b5811a06a2358c61325c91aae0dc814106e6060233cce1b1e9a084461d466b84ee4e02333c0d1019e01f40d4464b9d2611041d187b68c871acc2ab81150789000e00187d68c4b000c3df45cd80061d7219bc003066d171e0018d488b17000c64e456d800615b22c3c0030cf1152e0018bb08a17000c47342f780060bda090c003024113fe00186da89fb000c796411d8006047227dc00316a90216001808489b3000c649448180061d82237c0031a9d11060018de28847000c5ac441d8006190a1d1c00323010e7600192068703000c90b4253800619aa077c00301dd08be001864a8457000c84c42058006444a101c0030f41078600190ea83af000c3cb41cd800618920dfc0030f3906f600185c6835b000c83441ab80061ae20d4c0030359067e18a8b8f04262822081c1b70de101f600181670b8d013620b91a48097000c3eb83c48017000c0e186730cfe163c875852a801300fc97b40039352002c0268b35265601f459a81a900064c540048103033e0f6c025419f8016013427e84ff033d06a659a800b009a13f427f8b1f262a002456483db163a067e57b84710a1a152a001c00316020bac5d5410380062b741758ac68097000c5ce82eb15fd000e4d4804b0016013496280090206067c4d4800b009a1a3402592c5000611f42a386010baa2dba081c9a90096002c02692c50206002c0268b95034b11f492f4103801226a4025800b009a4b141d684d881c7150c2114051a5ea1572001c05105a20b3c1668b2d001601341178003090249bc56f40518562038c22080e305a6014458c810301c5067e56b83db1729040e07c82b1001601343e592c50fd5038e158805100160134071810315f61f2c9628b06825300348e14103801601340be8b4702060b548618bc08207002c026817d001601348618b2481c7040c0718b1a82072bf40288b7708de2e2204ac4751d81014618a804b8d56067c1cd400b83521ad40f0804b0016162c005841d09fa12dc37f400b8016094c374400b8016014418c81e1012a11dc02880091566080c005822f025211243ab85330e8e1c340eb82df163e4c5456440958016012c1c08a1300110146025805116f200241ed8acd079a1ac2028c04b03c21aac27e86b50fda161a005c04b03c206ac0d4819f034a040c333800b08ee2e02005c04b0cce078422480950012040c55981f9037e0b4c5b380f90a6a13ec27e8ae916fe038435b86b50352074418885d5057a0d045a183a30072081456681bd16f24bac98a87470e9e2dec386870b00a20fdc0e7822b001506fe333804b0d6a06a40818ab303a20c4400480950a6a06f40df81e1089213f411780030906438c81f8ae516f22dfc5b3839d25d607342e687470a162df2333c04b0d6a06a40818ab303a20c4404a81e10fe208bc23d86668207025408182df02060254117800305c20b641638af116ea23445c64103812a012c5c2810315ca1bac117871705aa2d9a38bc04b170a0b9c4688b768dd707840258749099e03e438b848d260a2d9a081c009012a14d40f0844900961d245bc92eb0e9e1bac08180028e9302540258749045e1fdc1758b848fef1d2411787f185be02523a4c7f1262a02540f084790b0e0b843a447f1809602541028acd05c22b723f6c4772601040e02581e1089213f427d81570066040c38b80e10fee2d9a3a4c07d175502563a4820500962b2458c8b1d0fda2cb404a8adf05c6000a3f6d26316491d26004820515924c541e68b1e8e2f012c16482d717091ac698a8b7a840b0814117841d09fa12dc102822f0d621bfe02581ab0352067c0d28b81164a0b845e046b1809607840d486b50b172acc23d81d106221ac220ec04b03c21aac35a92970c79081602581e10d561ad407c8205083a162c952863c8b1703e4102841d260a067c0d4804b035613f40d284b70b162dba20ec1e10dd23e445c9847717690816032804b01f200240f086ab0d6a10743748ab3040a1bfc25e87170e9219041ed847716f21d5e16f8b1c8e93002427e84b724fa0f545d1471783c23e445c884770fd91bfe0258ab303a213ec11189808dd3012c0f084cf0d5613f435a863d096e1222368d0630eb20e0a362c257257d1ade35b86c515f60b6457e46c585be0b945bb46b796322bcc16d8b1a8d63012c0d581a9033e06945c08b250ccf40fc1638b6e8b0f) (ReplayFast.packedGroup 6 0x48441aa436ba15a0dac55843178d661aa404d80990ad629943d3863c84cb0c5c0ac80c101b60024961873d04ca0f5c1e88ca3194a016435c8b0884cb002439e8265062e056406080db25860f5c72083f1082e0f4472183f780b2357c584431780120c5c1328caf07ae0f441ee8ca3194a3a545e840018a86000412885a4862f0024726831710a5097e357801b007e034403587010e720d52004c26304be00240ac828504923f7410585350f824734748854f107a030415080990c420fdc386877b0ac10fde5c183f718b629f47e3483d84be002413182611a123f741e883dd1f8e213c62d47c184be00241318fdd04963b3c1308d0902b20a4c14a83d71f7e0f447e38d5f07e64192332c3f30f81093609381a8830b3f141ed8c548013056400485af0b8a1a9412686650ff220f483781a306aa067412480870eca0ffc12f840113c2006c01f91f5030a1e7a439cf8f05d6361a41ec00902b216bc2e286a5049a199412f82490b2a0ffc4f080870ff215c400d803f00ae00a40a28355057203b4295858b03ba0344037466584be0984683825f04c219940ac91cd049a15c4004824919d61d942ca83d719f60fec1f88d05228a33fc1ee895117ae20f425e83b708c2340235cc3f10f811996004825f04c2341c126857104920f5c1e88cfb19fa0fc435c8d5e801305641248665018221d4004886b803621aa004c875049a021c3fc81590cca15c412f801b049200240ee81db10ee21e40a9887290f3021c3fc801b01a21c042d3858b01da439243bc15904be0934332887500120ffc12489e1010e006c0ed80ab00521eac2a180c101a2094c2c580ed20e100261ff800913c121d60ac912f0cc921ce87280ab0b3e00a4437c2b90a55218e105820918b1199612f8159049219941ff886313c221b600d886910d72c0c150859f013219a42f589d690d3032444548638cca244c1ff825f13c119960ac866510bb47344a9466584c2097c683826104be05643328cfb07e2105c6af83d119f919960ac866503ba0764130825f07b62f5c9518ad519160b7c677466584c2097c1e683db19fa0a1c5eb42518cfe13620c2c0e90309093612f824b10b907f653285550f4e275a0acc1fd02b209441338e7f049a0f74605425183fa3934429824d83fa0564961824904a209341338e011cfe1f549e88ac5010e08fc28b8863022a1ca41e88e6484a307f40ac92c30492393472782511bea1f549e88ac5010e08fc28b866510c700fc12491f5037205044004665822a1ca443145bd8436453a0acc159240607f41ff88690b7a09341eb8dfe8b7b056490181fd07fe21a41c5c3d71c990dee4318e4c82b30dec0fe873d01b607f4124838b0faa21b41328ca70ae20904900808b001e035c0db886b07ae328c711854520ba0fec931859908c211e465691f9196632a464081590cca16f2435c1fd04ca0e2c12492010116035c0db87d5194e003c1eb8ca31c46151482e83fb0f56118423c8cad222a32a4640815910d521b60fe824907161f54722857104824804045800f01ae06dc43683d707a239047118e430a8a41741fd926308c211e46a585991c9647e47288e471a622ab44ba84bd01f628142f18a0690db07f41c582492402022c06b81b70faa391465083d71c82388c2a283b707f61eac23084791c9644547238d3102ae21ae25e8a0287170e2c126826519310dee0fe837b24060ffc43483d71c9a09346ff48699c8209346fb437b83fa1cf41bd885304ca0f745e8485387ba2ff239ece4d04ca32ba1bdc1fd04920dec126826510ce32621bdc1fd062f0f5c1e88e411d2a390a0fec2630496097c18b885324063f740fe83dd18b507f612f8263062e092c0fe90ad10a6480c0dd839904922b14365837b019e01ac1298bb71bb507f618b873d049207f4198832b013245a443487d5010e254c8d2841301964a1c49d4869862e098c125825f10a7214c767431784be0984683831701b6098c12f82611a120f5c67d883d0a8a0edc93184791a160bac64543178492097c18b826304c2342490083dd20fe2f5a0fec24b04be4cf42e0917d22fe45a490181990d5e3b341ab85990416243c48e890b03fa23ca1bdc26304920a1c43480d1232a033c1cc86a9083221ac901837b167a2892435c24b04be3b341058a2490d300fc124933d22fe423a430c2fd250d210623d85fc8e7b3bb442082250492218439e886910811cf6124873d10c2219c961473d90820924430873d10d308741bdc03f00ae0dea39ec2490e7a218413182611a12219e83f920090cb0b8c728437b958a021c28b837b047d218e1e88e4290c31cf44308df50e7a093c65082511c9e39341ff92fc90c3098c39e824b1d9e217618b88539d9a0ffc1eb8ec68e7b3bb439e485183c207ba427c05911151cf6420824d04be1cf4132891f19311cf6776873c909b4ba431f85430c1d1cf642082490e7a480483f8224909342ec202473d9dda1cf21bdc01b005207bc0a282b506f51cf61248773010e099c12f873d21aa46e416d8d4090830bd499e473d8e7a097c126826704ca37cc71e9203193d20f676d8bba907703a4014473d9c5e092c13182611d7e3e349018cee85231cf4148483580a64dd2080c54708d635fa07fc83501fe040446e483591d603ec47f48318bf21a42417c2df05c6386a416c2f503be41fc3a1482b8a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c6a453c8df0d46259a452c24901822c0c14a916904920304581800910f606ec0d48001050a04e48458b3b0f560a1c87685450eb61ccc0928899896e13ba3dbc5af050a04e4364860f03551a6e0f081ec883f1b5420f4687a6c637da30dcca5049e37e230bcbd30496221c9ae8bd084cf0034133460d8676186429546039ed20b4c6d845e59af21edc9d68e768b67147c1224499893212322a5c4b91a3d000617d80008a9312dc68f4525a6f644f227bc285027202642d987a70f791306260930a89d31a1c0d5424da616100a11ec5cd0789053e0a78daf17da0f3c6dd414f829e0f6c1e68be8829f2f9c1ea8daa80c3186c30b852a80030a1409c80090492000411e8061043a08940ee81db113a222c658852912a6053c365904f20fe01c46a68043035618344d1869b0af643dc45285ed0a91053e513934726c1018611e80610436217205cd0c308190186000814f1a3e087c0ee8331049202648e98009071a4d1c11e8001050a04e4631806106e61f0444e854b114e2ccc39c851f008e180c30f4061800208f4198814f0012092473d824d0132318c44e829f0172011c030837509e2436c2014061800208f4198800904920264631889d053e152c05c8047071a0e141a381a900c21ce2126c0ff1131053e19882490132474c004838d047a00041428139029e093485785e50a4a11e4238818307661d8a126c21f0002053c658829303ba0cc4124809923a600241c69347047a2294274847708f211c427b88a9003e023412648a9a362092404c8009071e152c30f83a3269d13de658824906620264004838d09ee023c04681a9212a1a6c4a944f7871a0e3c6a6854b0d22128443b838489d30004292814f843e0774124833101324d1c000800918c6053c0b5837309ee1f020a7c249066202646318009047a087c05c8011008e13a444b838d06620054149854b096e1264250814e89d30cc425c414f83520d1c1c2814f21b613a426248a786e605ac1c682930a962ccc0d4851f20cd17962fe85e50a41229607f810d0a0913de1c682930a962ccc0d4851f09ed228e4c6893091430a1409c85b70b6617b4178489d819a254a44dc7430456222a44ccdcd04c634ea11ed08b00d601b40008249268e49140dd809910e2077456a876b0d8e44bc1248099227a030414281390012318c449876d10fa08f41c24893896e4d2c7d682631c6d223e1698f568f8344c46af813c8a4b48b42c483db0a4a4d948794739855a098c3e0450594b232041348d4087d718bc31a81aa84a72aec4fd854d156d0006142813904920fac9a38253111e087418b81dd03b622442b88293000209244458891001241fc0388b110082010c1a085050d96374439c4505a6c21412447c25307d60024124821b0662473404c91d300e20a74449804100860dd41a08b3b0f561ca42a1816484a74d1c1f582850272002412480c1178a01b4035924503760264438913d03ba2b54000839b0d0a1eac2a290b1227a2f140608c6304a61fe443e83410e7346c40b245618ac2092c1308cc907ae33022b0d1c1110d1416282826119e233d2282ce3107ae38ea277cd1104c214121f5c0090492087c11281dd03b2076c198838f071a026484583eb0a8a224414281390ae21eac295867b06ea0cec44743eb84920024112833101320e341c7821f03b607640ee889705261ce41f5837521b60e2a1f5c2490012225c43d8293035215c404c85a50a220fac0d5861f094215821f5c87b0692353485b8385111e003c00f84ef03060fac216810e912f44c46af88968ac315841308c051ce60f6c72a4897855a092c013489392fe0a72448d13112a5223e149887b162206a400f8126911b33e41308e3e910f37fc1278cae9107207c655824f1bf915a612582610ad1220607b835290ff25ac28d89048bcb1794443895c8bcb179c2f2896a90fb0a1409c82450b8621da43dc34710f302345884877868e06a243ad34d12ee0642436c67b0d0a06aa435c6310c7206aa251d089096d018603084a290d30684380812090a711c4204484f87ae3e1a350c6a1097120f653b8a1e8f8337549208c65079a31ba013cc1f0f82009c61047c1879a0f3c61246b987fe0fe408a86b88e7b19bc54447198e7a1c6462c473d8e320f4c7e2471987a20f7462a46659f160f7462441858c1e18f200ec01d030a3ee22b0cd1d0e3234321c5d0650d710c36481894b061a25a218bc5b7062d0dee352835486d715648364265835217d423741fd8d861a4a0acc1ed0ec617d40d4400984ca05641c581fd239a00244a9886920dd099e00c8790801305640fe91cd0716002406082a114fa0dec0fe81590eca47341b541fd83fa056413280090cca099c72683d707a21582332ce7f07ae0f4472c86651cc9162e500821f1f01158672086651c85153e25791b0871707f4004838b04ce214c726438b98160f7473f41fd84ca056412481fd0ac221b413283ff00121dea0fec26502b2092439e81fd00ae222c89980d10a9d07f639e805704ca0ffc0048159049207f4445858b071639022c5cc63007e1e4402b801b049203040688bc5227a162c07693b303ba086c0008f588ef71dec5ff83dd1cad1dee1eb83d918111cf613283ff02b21ce61fc84170d73357c5ab4561818221aa0fec01b013602642b581fc8a9f16bc631803f0f221fe42c5814501da) (ReplayFast.packedGroup 6 0x49e0008397049216243438317004e1b3400980090b2a1634307863d0c760e3409382650392185c2d6891084cb0ffc132877a824f21ec900866b2722090400b801f035206ac093849b0d9d1a1e12480990c2f45a401345f59ade160431182548b6f42248d84589804e09242c4458b8d0e092c1308cc084830d2412045898d9a171423380988b03221c1258261199114961f49064872f036c05780270b82036c0138599004e0004901800904920c161c281bb273a0284055815324b245a406c83590e4e02fc0e38028853f092c19c402780020a7c99e82fb00020a7c99e8009072e0dcc01380010492087c943928506090e5e000829f267a0bec000829f00120e5c99e8375004e14940008249043e4a14658452580020a7c99e822500120e3414f801300024cf41cb86c70d16167c2c784f70492026433d821f250e05d40d1841912a513de1988184872f000414f933d05f60e5a233c33104490e5e000829f267a089414f8001049200241c2933d071a0e3c1cb80270002002410f8cb1068e0d240ba4397801209241c28249167600241c68001267a009c10f928708de0d1c182429f81b6009e0138001053e0bec99e43178d961ac209ec79d0709009e14f82fb015e02843ad81bb012200241ad8153004e03641f983fd07fe02fc09e8a0108ce0e5c18b413d8002092496b8f5102790ad63b586a70d8e4f4c1878385056a1a7217dc32b04490a7e124800905f6000499e829f043e08941c68047260e053494383f316bd119e004835b04920e148a2831685f7002414f83ff0376000412480a1015e1bdc0a980d9168a02fc17d8375047e119c92284e9027a28041e18ee71f0212bc08688a288cf119c10f88a485f7054c0dd86f7168a02bc004800104920e1417d924509d2280451242fb853e06ec06c81530dee02bc1ff804700020924233821f06661dac44982fb0d4e0714562869d0a2e143c4f5905d086212b2233c00104924a1c025813c84a710e4129429f8002119c14f933c89d3017c0f344678376009e013800104921dec4f5824b0a2e2b144a342fb86661dac352835907c2162c45142ab896e227a14fc21f250e009a132c24b128d009e00082ad0e72092c9018026848b145c132417583c211ba04dd291057d01be33e84e8809706749c8851708dd0006000804b00de092403b913d0f5206ec29280990b6e3ebc56a404b80de44c417d8001049201bc12286c7001244c433d8175013616dc27b838d053e4ca40258d2706090a7e000806f048a1b1c004867b02ea026c1558466848b091403787af053e44c46af8467912e0ffc182c61704c2093c443861b07aa2fd217dc29f053a0a6c2db828902790a7e03787c0848b09140378890848b01bc124913d0f522bb43e041c98392221c10b8bd1049e2fd20bac6c700de0024124867b0d161ac404c829d053e06ac0ce83050735029e03081aa81370a7414f805b0d3501be00080a7050e026c004824902ea160404c818f00de030415093b30bea347c25b908906821b7a037c24901323d4c004896700de003c01f80410a0a075c1b990af048a25a45db82678bc614820ebc8ed01f6240a0bac0a700020024124817506e601dc90c80c1048a490c28b90ec831f005c133417584920004053809b02ea01dc4b681bb05f60f8c282818f03ae3e04134c46704d22cf20c7c0a700020924004807712da0f8c0dd80c124320a1c04c88a505421e441c290ed00860d042868519031d05d60538001001209240438743007e4ecc97b9329045505669b68e3e814f026c004824902ea160404c8f53049200240ba8581014e062c04d800102b116063658e930d623ebc35b8341037219dc1c24175814e062c04d800102ea062c000809b0d9616042c4905710b91c8600183c282eb092404c8f5302b3259c916855f1231029e00480150e421adc0538249013602647a9885d0e42092400480150d6e02648fb8087014e0004142813905260794446804700f205d40ac488d8492002435b8099052617d404d8f5312a61ce48e491b10682422235bc6cb1f5e0cb451f84408beb0e3435b40a78e42021c00082850272002412480c103761d6c04c82a123ee1adc0f2876b0d4e1b1c05383850682422418784b7182a17d4023852c814f029c0ac4721a116223404d8721052e3d4c42e48a58d8e0ccc1cd4721911a092484591cd010e0a849218079001a011c390488d8012026c00082490526415c845888d008e1ce2446c07902ea0dcc0b58b330352145c95a4589a45a22342c4488f9c7a223c6cb488d911a0f545ed8263194922361308269245a4b742c444f78b6e13da42cc04920bd0c5e51a89cf0a9a28e204dc00901361a2c33d8685049221ec2b88001050a04e42cc859f06ea2c4400b801f018a22343598099062e19a41789325071a0aec0d488590bb92236142813903560a84030855903d9026e17d82490f56026c59d88a50002002444688a703720dcc588897f001e005c062806f03da1adc10948a791da0c8c12487ab013625a4004838512060d2407d88a712ce1b2c0d5861112c2138498d48a78d4623b2446c2490f56150c04d851112d22cec00488df114e06e41b98b110ff225fc00b801f018a07b416086b71d26259c2f183271119229e46f82490f56026c4b48009070a240c1a488a70d9611040d5861101f6138448689150632)) (q (ReplayFast.packedGroup 6 0x414f802104d609646f740218002008215ace091e3a0bac6b342a59e7e0f5c790429f80024822134c0010ee63824669826f1e35077692281dc84cf00044d641dd83ba00042e083ff07f21fec122c76122d1077606d92590c5601ac0ee800103761b348b49141048a0fc43b042618972094e00088ba83bb29042e0825324061d940ee83ff000227b20eed20303ba030404385710492000403680d107fe21f4940894884a7036c12485c1051e15c410d87652722325a122c5c5047a1acc122424b931e0c3a122c12703bf3cfc1e88f2a802b034400a41d780c20c3a0dfc08d264d06b61a082bd0a3e2cca092c1b903bd026621884a6804f08ac9d94015819e06b42d34009817a19b2002c00509c2134c5014001804e005403b8009024a009c0688015000217049d9822b02d625b430b8a73037e1622000c0150492009c0928001019e0a1c0eb83f9082a091404c8749054a29fa122c027024a0054124800901a24ecc0eb822b02d60ffc4b68c4f0d961d6c539836904a62f1a0ebc24900120494013803f002a4ecc06780d1051e45a4115809902d606f42cc838506860054013812507fe00049018287178e18dc1224125804e00540928076824321dc0904125824a00540138001001209244b69219150632c4121823f0a2e0d1c8a7826903ae06ec1b9822f0cd5075e2e08125802a009c1438001001248644de8124802b09240eb8027002a00240c6c03f031900560eb8015004e0004124824b19623d4c83f82728497075c01380010492219c0138581024a0f5c02c8bc30b1509168a1882104963b5a0ebc249248a02648b48014824f12e44c39373080904962c083d104c1005600a8027000204941d386cb024e286c866821d027b015c4284127802a09240008125209e1b2c01383a7024e002410e8057027a01c4316804103ae091428242538c5e091634585430ada1692120d1470e5104f688b863d0c2607ba04ec09d0ed9049e1228125a48a0056092896711da00540938241002a049c09e854884830c9c513413d84920004092802720fe259c00a8127013200241c78cb1027a090c11f833b0a1e0dd42fd826712d1049600a81270a9209040938015037632c45138009024a0d04844934a8483049c00a8d1f024e009c1248009002a152c0008cb1027a07140368099096e06ec1c781ab094204841a08373048211e405c4241837618ac64b87a10cde1a72092c001049232c410e9285024a048209ec579048100560138245002a033c0688127027a071440190af0dd60e5c414413d824e009c122806b002a09240048099019e0344000825305561b1c85786eb11463b9c06780d10dd602441ad84b9027a0ad40d5849d09423a9c3128aaf16520a7a15ac09106b619dc33e864f091a0fcc08a8aaf053f1b0441f8e5284a70dd49354245804e00fc0048249031b4c1c83f889a827b19bc24d8624802b009c035803f024e00040048249002a4bb410e8245031a04f49a5424f8142170a122c0cf01a200fc4348ac5010e091200ac249001202bc1c28027019e03440048373024e09240008099071e0cac00a803f05560284095889511a6200c41488f911ad04ae38085c30351005606780d1007e071400a8869158a021c0d581a90a2e147c2e1861e824f00040048249024e259c12782530d1642bc1ba916d11da0c9c2fa832b0255094e1248001024e0024013907f137a094c12789670d0e17d2129c12712d2093c1248967013200241c782651c51093e12481270012009c01f9307122e0e344004127849202640138001001201ac09392ed049e1a1433d82530a8a163c0d5806110a20872129c1270012093c342867b04a6009c0358249013206ac0138001043a07840f783092112377444c424f84a6092434384ef0492000459d802700d6049c10e81ef25da094c0368009049218ac64b84870569049e129802700da092404c80010012049c342868b06560dd48b685c7053e151482e824f08f2220a14fc009049200041ba916d053e162a127cd6f0ad215441278c2e853f0f5c2c042618c36092c1308cc2824f094c124809900122cec093838f04ca13bc2438253004e092404c8009071e09942778127070a1c0414f44ef849202642a283f10f5604546b78aaf0933178c558429f8376092459d8001001218ac06b8b45053d121e01391470e5213bc08184b8853f02f414489bd0ac1098e8e091351cc5094e013806d00d6092404c80010122034406783ff04c64bb43b586a50d8e2cec20083f9015e028408a80290e5206b407784c504a62fcc243821d096e4b1c0f7425380120d6c24684b904a5098e1ff8027019e0344124809900120e3c195829f0d1e1a2c33d90af06ea06ac37585c704c6179214fc06b07fe033c068806d1676049c13283f9015e028408a83850dd600a43948701035203b40b24263896e126425c418d831a3b0c1258e3c831b098c9b8412b804e0194004835b11da259c0eb8941022e252c1598a9d0e6a1cc4379872b0e7604ac176818d053d1a1e2a18bb70b4919ae7c085048c2f009c0008249019e1bac93585898002228c7c082a5133603ec4f1439781f6228a132c4d923e104f60dd80cf0e660284057813d0351049e29185150b49009e01385c10b120e5c00081270a861a1c01386cd00261e4c2e285d50b5a3a4c19f8a0112210726486831911bd) (q (ReplayFast.packedGroup 6 0x231e19980770c5601d425b861d024e01d425b861d00ee47640dd862b168a2a0c4b688910086486411787c514fa1cfc45c833d0fcb1f941eb88a6918b0bac70648c385d2386a1bbc1b706ed0f2e1e58dba918304bc0da93d88cdb381c3368f0a914f229c70b48bfa5ea4a042da811480eb01dc45a81bb0086476403a48bd8be2073245dc1bb00eb08ac03a48b990da42b245ac1df11630a1c30d41df854a26c40ef48af8d96182a456d1591495213e3658613109d22ae3b682c091531db498148a79ae20bac7a647d98d121a1a09cc1390fb1226e01e889a830b1b0c0c248a58d861a52451cdeb2415055668d81551b9121be89890db1f3d1c5e01e886e8c2f145c2878716806f00dc30b489b806a00e46464899828213b231dc6ad0d4a18ea44bc42f0a55224e30481170fe5224634e8c968bbb1acc35785dd0df5223699c8a14910f1f5452044c1880e130420648858896407a441c545076d0d9e28885a4842b08549d5430d92060c341b3894a90f71bec20c48778cd20a82437c037193521a6013807690cf219c17282cd1b01219e7b082d31b4921766b88e1705a63bea429ce691ee20b4c6e0484f865a2212413c11b22d11486290882690130004404480d80022032005c59f00150e8600d83a0907300044dd41ad84ea06b2025c29300951b1629d86c48f3f495c3cf42358a1e08d241bc001134120ce000899c8f67000493a4671854619c2323c2a30c8d0abe00082ae85530004154416b8bb205aa0a4c1b30f65031606281488dd31b1c37447e985221fa2414c27710f512fe08f84be85230a4400942a780020a9a410c32326bd0e7e137839e8e3f071c38f480388c649e208dc0010235200612182528ff70b941738d988feb382c793826f19a908e60008d2b1ae609bc6424145828a08e23f7cd691c160b4c77a47178a3e1c5a3f2cf291c160bac6b447c19e823c84756908519b51ebe20383ed09ce1032312c5d50c49009e8ae80268f3b0b9c1688e2686174e8c63a41d783ae070c185479185021db41234207840e30ca3b6c28106820a0a0b0c4b702c212e2337c4b70cde4b1a3b2c3790f5a1fd23abc84f1f151d0e1bc82468473006c11c83568e733c1c1eb8f0283e7098c10581f3136e0f2c74b473385762a6c15e41d39716074a393c70109d90d563ba801701a908e611c886f06a90ae600d823706aa0ae42d346fda50e087a379c5c30951183621684c689db02341234291804e02c437e428f841239e2013c027051d053630681aa804f009c36681bb0522086c17d912d02a605348b4429183761b34013912d225249640f0413981f20a42013d1ff09da087c3798315004e04e44be8a190a362712379d20d09db06ec2e0859909da0cb41958315004e04e44be8a17143246541ad8139004e20cc3519389138a040c508466b8fde0aea276c1390b8213b41ff866b0de645a2335c7570b8113b63b284ed131e170401381390c56035c05e9201273a45a408d8d4b12aa12dc256930f129113b692283330d9204e42e0866b0b8a13b41ff86f382361d82335d259027247648a0822b06661b242e28075047a046c02189488c4b174c07b414f855a053c172801c82d70d1415e413b80be07aa013d1ff004e04e43359168804f07c431291690d6646540dd813b2766009c99a816b06860e1209dc1bb03e22a0c4b680d70d3a010c8b48d4b027204ea35bc21704163012358c287130919ae08d85c10caf036c1ff89ec8c4b195c0f886248caf17042cc81f10cae46545008a830d9217142d685ab0e5204e408d85c1273a1fa4358810314be0e14467866b208a29d2358c11b076e1d82336c2eb1ac919ae09c85c10b8a046c1fd87608caf1b24896833e89db450484b8de522a90dbe522836f1d3207dc739435987a231c2182cc5707ba3f5214fcf8b1c5e08446244245896e18744cb423b9c6e3eac1088c4a845307840f44139827246520eec3550476195a0a5c14b098d074e6d08f5d05a6392209cc5c103ba092412286c903763ebc0e981c5038e166492c8139070a0d645418152827304e40e381c503ba000482984ed106e20e415982291d41074e2e08599048a1b240dd85c10492163489681d301b2036c9c8830483a717040dd81dd12da074c1ff80430d3a035a0e9d16903a60a7a316c62b0f41108e6268fb1042238e2004c423001109162e08249048a16648b4908b01b64f44182419f833e48da182c0af0609189636683330ed5186e4108fe107a23fda30bc03b190117d621688e484ab18642ae4099823e0262122c5c104aa0fe43fd83ff00020912130c4b7085e12b212ad1d90b8216649ce81dd04924864541825522d216bc529864904e632e464b81bb070a014c336826084ab077490c82490fca45a42d78273066609522c5ce0b1e520b5477a45899a7e113c73c44d189a2281a2c0c63d24c619020bfc17f096d096e2c08bf504b62ff22c0c25704da30722b4c4770bf915861ee8c008aa30f441e98c088a97152c80883dd18dd152e1e883d318f91526429905c8a0b0adc29542678002099a23fc04920ba11fc20444ef9ce6086460244a187b630e2243cf19185a0f6c786426784ce3c9a1e7c00113e90e5e7048f19042230b21b4c4b71e290d1e1e68cd6861f2fdc70683cf1c150a7e000876084d73c641e88f0e84b3385c70683cd1c1507760ee91948043) (ReplayFast.packedGroup 6 0x259646385fe92c346c483e928692bf105420980cb1439191e8988d5f0c8e2e9c14d495d87ca42e2440c29b0346069c4404959843e0cbc237448b867a1b5424549579c2a3d141088c3492ab25541738c7f03ee3a7a4aac2e7042207e460c494798ce0f747ff49439522079c511805b08351f3e06387ce9267016c20c40d38d52034a35ac3bb04a90ab635a82e705591f463e884a892630b9c17287b0923f0cb425c491d85ca0b9c6d946958bf21a5248bce411eb60b547e045d9a3b641342ec9214910b0d8c29f85351ffd11364428457089922164428ff8922b1a9c3e8479d8ca2171a0b1c1630f3a39f41668f7e9227244c48a82d11c4924567bd82cd1ced244e7ec8f5d05aa39223e8c6ad0d660532226c44d1fdd0c6e0f481e10ca207a40f384e903c2005c00c87d084330c6c18c8327149d083610682191cf11ad69a08a2f1fce0f547ff408b81161ad2487c01117dd196e206865b080d04869c8812089f703a427d423d896608f4256490d8cee0cda485c3bb096515e683284dd01960f1a1a7c34f0af123ce48e851b11e5241e66f83db17a90c6e4c4831b132924160138908800704140b380030051136e27084da920317bc2fb852a91d731441758be291cf041434f465b87ca13e22bcc5790cb50c466af831091bb1f4c15f43c1a06a23744738f1c86232a5c1e08bb90aae0c42410c82118ea0f5c630482187ba0f647fb447f88fe101a277cc3917ee09bc5ea423b8b1e14aa103c4e71dbd07ee103823a8393072427781fb189608ec48244ef839223ac0cf882109de009c46f44ef804e24020e4ca3d033e0722103c4ef041a081a0e4cc4f14360722482c741142e009c98f8faa92030c9c48d41fb83f60c8c1928994904320844c148ff8596381247bc0c1272123ae0008f0490e721cc71748e785c23822472c7d30581237681a8f0091b7493436a8ed8919b03a424444dd8df6104a268c4df09ba134241fc83f1b5922361698f5a89d713ac46682d305d63af241fce5505a63d923f4cf751b920b4c73847e792e23f722d7c40d080e130c3eb43678a3e0d9a2aec83f135507962d78027002616343f4806103ca15723a7ce751b9a0b4c7bc43438ef239520f9c2ff068606a20efc1df05ce0b347b541df9cb60b44710417789c61d3a0b6c8671c99029e33f8673014d05962dc87e680eb05dc0b681a880e701d49d9805500ee00fc333816500ea01dc058800100ea4ecc02c8077004e00fc08d807314b5059603a8077276607cc06881650d960e64115803f25ee213c1c481df048b498c09c416580ea01dc05881f300ea01dc9d98059007e4bdc4b686cb109e313c46d861b0c6e05920f9c1f300ea01dc05880752766015402c807701a222344cb82451821223603a8077004e00fc97b81df00022232122c0752766015402c824506652356090857c83e701dc46a88db00ea4ecc03b802700b200fc00092f703e6285246dc075276601644a448d9892a21b487248d78a1a447246ac0b100e9230e4618d2a91a7000450a45ab8b5615720b2c11b0fd60592468c2bb02c9233e36a85e4919b30bc70148cb86fa06221dac37d076923166ca8e3b05a63d5245dc5430ada19cc2d248699ad6231479948198f921f4e07880ed03511ac66b68f4305d6384a2b9c2e50ae519b61c68371103118f6520834104d115ce1698ef283f7285c193897c83af1b0c31e407580ee476403a8043117505fe35986a90b01049e3f8866c80eb15cc3588077192e02f48978001024e21a403a817f142a0c8c4c94075992e02f403a876b0d4a3bb465b825d189e44bc31591d9024e21a42b783f5099207ec1b885a10f5a075c9a541fb8002285459d914f03f51ac603a86b10ae715cc3e948b58d1637c23e9c075116a1f4c03b8c4f1dda232c206932b217a1fc2465c8b500ee325c05e80750ed61a940938c4f23b20fd4613928f099123262d1828105060de494548b18baa1802456c2df059238123e9c0750e7115ce65b807687db130414042f99c0e35941698ef082ff0a042bd8b5c80eb049c4348077150648644b691d90c5606ec448822f168a010c0bf807509721b2c19686370ae626ac1f687d313e603ec17c8287115905fe03b8a8312da224402191d9037608ac3158b45243208bc0938869116226ac8b289f301f605fc365832d0c6e12bc97a82f9115b22b40b242f99ad20f5c6b8417f866612dc0b082f902fe4e2c47242f9878a357c28b924707da0be416048b180ee2a0c4b68891008618ac8ec81bb168a48641178869135645944f980fb116235b2463ca4b09b122b63f582bb057e22b408d430d861a25a2443c6a920a11d2612488868aef03ec09745738ae615dc435412780ee01d446382870c561d24627876b0d4e049a3a4ca8300ee25b44488043243206ec8ec822f10d201d44638287000223243e3912f0c561d2450a86b30d52292c09390ab0eb618dc1b882bd02c92326541807712da224402188c7050e07cc03b91d9037608ac897862b00ea231c143836b24ba1d6c09348c780ea231c18a8077150648644b691d90376313c117889100861fc4417caef08091fc641787f0875710541d58412918f2a0c03b896d1122010c2038a8300ee25b48ec81bb243208bc4638c4f04ba381c6b2866d05a60cf477848c7950601dc4b68891008647640dd9219045e01d446386370fc9)))) (q (q (ReplayFast.packedGroup 6 0x481416e430d9f3e0c3235ac2a310ed02ce14880b286ef16d435a40ad815a0dda1e4c3750791012e0d1804a846b0a8c11a42e98aea0ba241dc1c71075210e0098027112920be009802710bd20b6009802710850ae615c83568ff721f4121464b8d96192a0eec1dd06ad13de36584f68fdb009c416425f819e097a333c0450ccd01f60cc807c89a3134497847d1a28a193c8e38b108f770b741f090328f530e541c986a9249d034e0698a648f43221c27f4107820e0414014473781ca12b230fc5710e6e45b2078c2bf057a03c486f42058c3e0812174c29727210b461688e0485bb0ba43d082dd10ca34c216ec2dd05b6350a174c8730ff638fc1748d2e8f430b7c16c82e11b511c9e3e982ba8d571aac42593af1a751b5e6d18e4b05d63f6a355cda10fda39222e4d065082a16d41e3455385d62fda293c5db01ea0dea264c5350dc9116e6b68f4308b63cf221dd0571f3e250a21cc16b071205d21d3c4171522257a1bdc7cf0df64192186c413082a016c06a429b96b60f7489d426597be35c41ea8d6a84ab076c4be41919abe105c4b0409f861a027c039411182223eea04fc5a3061a086c04f833123e20644591825504ee0e3c3d488c684ab168c04f8331032202c40dd830d00da47c4293821b0a86276c85586a910e217241bd81a1803e22420c8c09f0b460cc48f885d30b9e0c3410d8bb70bfa10e42a191c50322222c2008a8b096e18120c8c30d0436168c04f833120fe47c42e9819103420e3c132861b129242ec25b81af080a29248e68ba083430c342d1809f066241fc8f885d30ba2173c2a189db0322186c85d84b7095a06840cd81a7099244fc1bd409f83220a6c198832b129206bc04f8255071e0dc42e38bc684ab098c498883c813f06441d38331053625240d7861b061a01b410d809f06fa042425b802504a9027e0dd806d0036027c2e48891003e03a41bd43a785360c340c883a7065614942a9838f06fa47144a481af0875172600d827d0ae21c9a2dec17102d208aa14dc30d043606442a982770f520a6c02991e30656456429288d08aa7064441e826305ce2dca1e5c3d7079514960088d2286c722141b18e5b0a62395a12ac25512ed0dee1cc837b218d13fe3e78418899b366c1758fc083230c340c884ff14ae16f42668637016220ba266c30d09fe064453e85bd1d4a154c941872114ae1abc039821b0b4602c420291d9099a13e425784750a49027e04f80148b7b13fc186819114ae01642d1888b0b7a18dc42445bd861a13fc1d3805900e20104039821b0a4b191c3f244ff861a01cc1988191061a168c27f84b7093e125c039821b00da01942bf83150972164405891d903760cac5908cb7087202f45e4852509921a941cc835b13562abc4f985770dae2ac2292ccb703760c5426788fd0f421ccc1b890ab0d7626ac4f980fb118113fe18683a70a4a16441868059032201cc10d85a3062a12e48f888d70ba20f141958439040e001427f452583220c3402c8071008212dc24b80730b4612e424684b909e6133c18a832b09ff21fc481443b8fd62f1a1dace150f1a3c8a0c8c191061a0ed45918a7c876b06442a9830d14fa16e42de83a70c8e0a92119c23306a506460c8830d0b4616842c880b123b201cc0368797076a06ec5908cb70b9202f43948bc90b4e155c3dd43b581624764039806d0f2e13fc0dd8b21196e172405e87291792169c2ab84a908760ed466544ff821a499476081b7004a172427f86a70fa1122e01487cf0a490646186807306620c3402c85a30322150c8f888d70b9e174c03883c5078e01042548605034e290a21cc0b711e50646186807300b2168c445807100220104195819109162f1a0c8c4390322179415d83710d5627ec54080fb126234ea21cc8cf08711cfe6d782d31ecd1c862a992808e1f1f3c04484148c8f0a1c53e91cd035d17265a287208a0b241c66a430d8b920c32034c02f00d10f0e0669286861b0c3413b8b57019a0f0c4ba8a9114020dfc1be88de87870c3413b8b57019a208413d896706fe0e3c4b485e3055a42fc85e8265118e103c20242ad928e0f5c1ec8c7e803b0ab400e40cda262191a064cc15019203341e1430d861a22bc18680b704fa0c340dc90af0a0a20844f08571030e1dec85d88fd126119567c183d71ed51416410830d0e1e09e430586a923a612e44738944861b25fc4f088210b460c3431c839911f606640ce835712a61abc83283f904f90c364bf870f0b462d5c32a8a9110422d5c009857f066612dc39f8953061a16842c883bb0a0919564bf870f1301064e0c983570caa0afa47dc96906c20db447d498796263d12387d13116ae191e3238d5f0a1a1c3a4bfc97f0b46261c5ab8a911402237e18a88de930f25fc4c0c6fd16ad25fe11885a30afe0c324bdcc6705aa30fa001c16f0005251627988ca91e70df413e860b037213cc354903d0542061a37fcf111e2e12f4789445198ee1144639466b8dfe3a0496a8c0c85334a4c2e382990cd523c6195846f88de087a43fc87f0d8206cc9ee8501128a25ec47848df91e6237a1a9c353053525f614a869e90ff21fc477497b84fe1dba4bcc2170416301a37ec32b0df913b65ef82d318510e061c08246830f061c86e84ec92ef2a3c3d24031806200ec5ee4975843e0cbc94348e7820e239a4b8c2fd252525be16785731c09) (ReplayFast.packedGroup 6 0x70c319856d0a5617442ea833b0b721b6a117c47b0c51000e02280030ef9028e2e188fa800711e423a816f02ce004c0518045000605e48c5822f16ad18e631c905093530114051800293170e4c4c583948afb221435686b30afa2452225cf2108963ce24d2d28d048d2096000882519ba09bc7a3424188f20432087c9a508f20edc28692d309660104120810e934b149498844938b46124a4d0c88b00ae26322ecc45f09710d460a085d906a12676064920a90ef104c174841481cf039c43b41c984420722025c04b0449266e01a826f24ee2a624cac6a706021faa3c3c61b0e52208233ed1b1241619f2252c91509491c962a384771d091c163828dfa8e2b120c8cf47058e2a1c1477183d71da91c8e23b86288e2b1c8c61147058e0a3b949318ee08e0b3aac38287148e470f74771471585ce3b22382cdfb0e0a0bac6ad47059bf61c1438a80011bf605e4662853f00e607c46a2471582a237ec382c04305d60b546ad83e11d75199e0248479233d132634586868553150c5608a6507d61a1a115cf83099208ac4cd82a91ed513261ee8c46855338b41548e891f0607e429a83dd188e3dec77f800109923e1438281c115323614676931101ca199a382cf831c5a0aa477f8e8903f20abe3838725055d0aa64ca8c4700e63e0c38a8f7305520f447b742a9932a311c10d8f831dfe015c716820b0a6a00040e1855b078e422494383c3050a023c15487230e0a00ac0e08ced2066361413a80150f0d1c564ce8f851c5a3bfc7c184e584160004272877f0f0a418c3858715169526767168eff1f06082c29a899b1ed60ffc67683f10dca3dca4cdc3d71f0526561ee8f828cab4ed4470422b84563e0a264c65507fe33b41f88f731f063bfc03981f1099238b2369c21b00e508ae1e883d71ede3a547b5407d8252014c006807d02de08aa283ca99073e1c1428386d29287016425788bf00e1230e2b387b28f7f05344a142b5856a1efc46149918c6e0c2a469c827027505860b0830a827704ec1c5c001125504ee08d807301b60fe41ff813b240603041c58870827701cc0a98b3b02762804469413b823644f40dd813a88a734bc71884531c691dd63348774844f1a9c113491d923a0d5a4c6c21d00e52626039819e930318dc8fd497f80824b9a4bec04100e62b4410e49798a2214345864977844a07220aac18902aa23d245ec1c3117925ce1a2838492cb01cc0e4495f821a35b247ac9dd004e23d2499c07301b11196232926491e301cc06d48db80e62082457c041008a036a411c367057d16ce15d82bd003e16ca234c46924c91f5e2c38404806f226c01b4175816205d23cec4b30c22208a396cf030f1a381a2ddc5bb12c91a5e1b988da8bc3178488190388d2706ac18085c68d0b00d40e7467da50e24cc0f746599df630a41088e048c9f068c457463180be0daa2aec49f096d156607487ea8097491402540098e5a1a5c0db80092565012e02580da89431284793404b8096011405781bb037a04240d181a7018206ec10f86fd11e215644b944cd86fa0a0a0aac4cd24520552266cda11a06055c7e94175818647340ba41fd8d861a4c3ce81fc8097012c06d446f804e1572042c6310c7208f2025c0af010a42b402543d587fe0ff434c4357899a3902042d245010905d604391a4810b012c0ba80850cb105d610f86850cf60784237408586561bdc0a9821f009606ec1c7908b11e22d1404286fd02ea156433e864f0fae265c201404b87aa257c05881bb06560e648458fa1043e054c352929300960d5a04dc50d0a22026a4afc3d5043e0bf40dd908b12bd0f561ea8659a1161bf43da446f83760cac845846e87ab05dc19580b1070a06ec1c7908b01b211bc10f81530dee1bf40ba851d0cb202ac34e80f716ae0ff423083d5000204e21eac02707aa2a8c53149758a8a027a43ec6850cf621f21e9c3d307ba0f4463543d3a01a0f4c63c435992ea0f741ac4975a0260f4c63f49738e7a1ed2046c2ff011a06a20d6c1ad0785257e1c78438928f009c4c9434f87460d3c0d548df91be35a232fc09f0cbd11be0a9846e8d271aa43578692928b325c05e8b5c90f309a443c8020928717341e349318b46232420549179796027a483c2fd25324b223e1cad92111108e3e18f851d060b4c6ec434d8386018c014420d841a108a046c08d069a16cc47248fb922a12b2078c5d501e123ce22f80f68a7314e480048df9ae20f6c5ef488d911a3902468c8d1188a0f5c61f48d187ba0f647b348bb8c3e1eaa433d31f14dd05b643389b902d91ade35686a511750a3e4bc828e8617279c35b830a87ab0f5446f485fa23e31fa1eac85f07aa2342473d02505aa3dda46fce79204e0b547be48d19eda398416a900e919f3dd481182d51ce1231e34b818b09d120ae3b6882b0f21230663f8bed05d63022457c1a701ee1f3a20ec301083922561b392c0910f2a7c70b4885803e10c4379441f9afa107a432c6c910c921fe1668d628aa72f7c2a98c3a83bf077c48b487d8b1e05322b9cd670ae6382243bc169021121ce2c7890090cb25cc2e2485f980e31ec16a8c4290af348467382d519550a3e1478c789097167404f44fd8f4e183c27e4145803e05141234737922a12a2087c10f24ca1cda107c20b042e2f72106c20d18f2083c60347f580021fd2116c32710ad07fe0ff822c9093)) (q (ReplayFast.packedGroup 6 0x10c422280e30ae207141b285cd1176090c00f87c923f6029c4fe86fb0c0d111620f80e30a8642b43d5443181821ad220fc27901b50d9634485f3038a150c36185710ce613f43d392030c1e22ec12187d50b9a1f44222801f0f924b1c4d3832f11e1099e04f898c848b1bec08a414d8b3e17e40a6409981320094042802700e601ac10d80dd14b6000412789490ec20f144388517158a0912127c26707ae20e2122c749080d0376013807301324914557806b004a021430380dd0002046c42a824516762ac4154872912790916856812f8b3e21f206ec02712921d8415283c5093a22e459d4099989e181c039806d25da02643b583ed0d4e091400f873d0e2500963038025076e143439480dd025e093c3eb8492849f181c30880dd0d961602097c025076e145402180990c0d037601283b70a2a010c30380990c0e009492f83b70a1a1ca406e92d3094e107c3dc85e481bb00941db850d0e52497c0218607092612ac256846500e60cbc36a880e804b0094021860700e603749768099025e09166af898c825f0d9424940dd80e649140398025010a181c097832b01b904be0e288551792124c31583ff101a0f4441c40dd804e2abc039831500d6009402186071356019408189f30362026424983c50a3206ec1f68431110a11bc9318479025e1bb4377872f0c9a037431682b1153a2a4a06ec091019e23740d484e30b350266127862a804b01cc0dd86070c321ca430a86110d4e0ec40428399013224540e28025038e21540008aab01ba02bc1ff8a73048a227a06ec0011482207c85f84790271026601386a703760e6435986070c3a18643eb8ad510e20c543948611155e010c04289ab00ca148c08189f308de0fb408f84310132498c23c857701ba1bb42f1872f093218b41588733153a0dd454a44998d661ab406783f307fe23521f6c805112102161f680850fe601cc03580b10c56181c4c68d5f09320edc286912f03dd12661b283b109261a9c356861510a203043384493932e12aa1f6c073066201cc10d808500da02c4315860707da12e41db8ad30a1a143c39484ab0d6621c44a243ed8c0e01cc03687f3010a0fb403580270762040c55780b10c562ce44488a9b086217ec2ab846f08f212640fc43ed804e02c431589ab038a145400d88431792124c82e8ab106ca2abc1be88f913e5021603980270162021432f92ec810b01cc03580b10c56181c1f685571276212c14088e9011e15ec2d787af010a12e249dc607016218ac03983ed0fae12b46af821c90cb1ebc25c47d78d4e1daa2abc4a9094e155c1e243ed80e64914058807307da01b430380b10fae10c444847d789721f5c74543ed90960fb23f9c0730fe60cac18847f3816218ac303861d00e60c4c0e3806d258e03d4448460782621f5c03941318c0e009c4d589f30362009c4d5806500e649145548aaf02620f4436090788faf009c4d58327248a2aba303c073248a009c4d58aaf064e01948578ab10bc62aa430381190fe51d460ad883a88572fb41eb8be68447020411183bf9e7e0f7461940818b6a104c1df811517860202214cd9b03030f5c6d24081810210a428685170b6a0454209855720ca031c0c08751013e10aa3a8d1f50fae1692040c0810b6a104c1dd83bf10c906062da8413077e04542148e95010241941dd85570ab621940ce81a30a2e1434445818110da169404f87e2885316d420983bf022a222c52e4081844616d420983bb077e156c08a841709ae10a425b8081127601ca040ca7b04a6336c79f8f351c263ab401a80810ea22d2a0c0d1e30301135e2da8413022a135c215c42b00ed1ec61758ffe89af16d420981151d0e088c83280c7077e105c28c85170a1a135c3d889af0f2217ec09c49af8b3a2f0c04f47b18a2e168c3a1c2830e860a0226bc5b5082604541df888a8857156c10e42238b6a41940ce841307760efc2ad8115082e1464111842b2472087c10e8e87065601c42928043057e12dc3c083d7107d131e9ee88f4844716d42098115044645742ad828714022462111d15d0b6a41940638413077e045420b82230ab6145c10f888b00e22d74021809e844716d408a84130ab61f8c111442b904e49a2214c5b50a2e1f549c89064873f47342ad920a83f31ec406ecdcf1bae26dc5f880dd192a07e421583fd1ba6370c0218429076e143428a83d11b7a4a0c6e3814b097a0e7a215c05907a236f2214c46103f2370c06e8c9507fa374c6e384bd136e2fc40218dd707a236f402c8429098e052c26281a317921abc82a44299bae0f446de80dd192a26dc5f88043073f45e44d880b11aea000453541f981ba0fcc64a40dd936e2fc46a180431bae03740f881f925ee354206ec0dd1b86375c6a185350dca35d206ec3f11bb203741f78dd281bb375c6a189af1bae26dc5f88d4304de010c54c83d1073e1c0c3838dbd0a12159c3ac909100b235842c281c5011e373c01480dd08520edc2869281250612446e3842b09ae109a214c509089211846e384d3085126de1ee8dd6936326dc4dc89b1192a36cc6ba8dd71a8614d42e086e507e2370a4dcc9b1159636ca4dbcdd7135e350a4d9c28512c126c61eb8dd6935f082c6ba49ad83e201ca3bec2c704551b6e1788aac8ba317142d68760812b149404a4183834606740c145c3831223d219dc54300c6156c1e3849d078a) (q (ReplayFast.packedGroup 6 0x2ac43f8d2a89330a4c4d24495861a087a0b3c05523c505060b3814110f10c8609c82fd024d0bce00082b484ff16644a940d781b6035c0618098829302bc8a3809901b504b636088e1036a045c190860904fe1dbc3c784cf029224bc85788f501f604b494e86ed0bbe1cbc374906b153905263c784cf05e6052426988f512521a5c145892284ff1b040da827e892702cc49243c38b6e0f0a237cb6b021911ae105878c88d3000410481ce812f253435e809688cb267c2e2444580be1a6a21ec001024d10d61a0869282ab09a40aa44319966055c73e4429a67608720acc159085207e4215c2d3045510a616a87e0883f3a5410f408b811635321fbc2fd02d50fb63b187cc87ab134426a84df09c22ae21aac45906a90ce616382df1b010bb623b916a85670b840fc426d834e22ca119c0011c2e09b47a5415d81f60acc0ae8a9c801f003c119415d85660d7c09b87350e621be4395873b02ba2cfc17689c7067108ce00f8232879f12bc3e140df84d2037c2e143ada4e22fb21d0c1f100e628021cfc64924a50e0690587d510ed0d168d884bf06990a1e6d283450302366c14383d11d2a36720ffd0610e1a07fa1aac45703f10a1e14380b1010a0a1e6b38429004e0a1c6d380011b4a0f742978be51b4201cc93181f10702322c1cf83ef06aa367a1cfc1f9050e369c6d1869925a10e060fc82871b4e0ff41ea92d11b450a1e1438da486cb249418ec59d12a50a1e6d08429063a359c1a2828703e20fc46cf83ff1916498c0fc853106ab1b94698434587ba2f9218ec3d11b390c4e02483e0858b0b6416282db1a590a2603b89ec847f027c15440a981520f9497040bd800202f406780f797ee0f7470b40bd84920c4c47b850f0a2e030405e823f038a000406780c3034e06740d1875d1d0a0a2402389ef0a961a7423c846104da03dc1a087188627033c1e783dd10710ae608782408543212c141428d8f1a1124210427d8f9e105213cc9150de5099e23593a084bf18dc2b44251804e260a123c9e507ba10aa11ec345088107961d3895283bb4c3c286928283b32e9483e82be834307143ba41878d6626520b9c32f00e505361ba828c806f0eb401b4145852a0d5209dc59712e90056013801482634b4c11e412192b20892077c6fb0af103b61be866c81cb1bf411240e3807e1c3a06ec59503c902760db809c817f071432540ad838e149a055c35b12dd02a61f28114814f17cc61b4085804e0a0c00a827c80f7022c121406187e22522028c5130aa21582027c00102a9012e08d8962802b0054053804f009615c402881bf0ae223dc0e281bb035201cc03683ed01ca03b42f240518096013c77681bb0ae223dc64b89330da6480c3fc808704be21c2027c04b0ae223dc7d0404b883e01cc035806d0b4209e413b8015014e15c40e291d90c56012c03083130e3e1eb483e804f013e099c99b91b12516038a027c3fb076e3c941f08488809709e431580730b4209dc00a85710096099c1db806d038a0fb48558b23225e1a9c35286a9110a01440a2404b80e602a402b80850186012c06a92871d4d012e0e2839f0ce20a5434f867d087a1cda00ac04b002a036c03d80c1009e168c08d86b90541012e053804f002a02ac025813a8157005413c818b00f5005603d80150b72037200ac07b00e6030415086d303b2005413b80aa802b01ec05680a70f561514060912f038a1fe40438014815b013c03d80c10b46046c15086d304b902ae05382311091013e056859f00f602b40538121038a03043fc808707fe005437b815308020fe40558417009e1d84438404f838a15c405f87f90ca201ec05382951abe21b446c88a503ba12dc36a88fa802b01cc06887010b4e005420081a9023e03bc0274121a25e01ea056c07b014e02b413b8279031604841f8841701b9048604f83c0815b01ec3d58545015a0304090840107ea036c20b83f7129104867a283d71e4502b63d58545099e02b43fc8a78815b1eac2a28b3b00f6071406089ed129201cc38083f7212a399c65b407b80f615c49c89203192d01ee05380ad04ee01ec1fd809f21860b7203dc2771dda480c4ba809f07e2036c47880a9076e01ec4a180e38f8e021203dd20300f625d404f88f101520fc40e280db00d64c3c0a580ad04ee090405380e30d5a1a94357834f02ed038e04f92030ae2036c4788277015247641f881c501c60ae43d284d70109038e0e281a1048d01ee2d180a700f61ba48b6407b8b4601ea05fc9150c1e12da03dc31d09e215c4121868f015a029c03d80bf0b0e046c15a40bf8d0615c40e286b30c320532056c789240602fc05680da817f15c444c920302e609dc1b9916c815b02b42b884b3017e038a056c571001e010490080ad048d02fe0db8017017e048c1c040e38966480c0db857101c6126c09083a108d2061a090c57104ee0482071cad309664b4c90181b70ae2451c31580d7095a4e446af8266814f038c2a180a7092a15c43d5844500e601ac0e28267131a0fc49319225062a18ac09888bf0c8612a2098c7c7094a04c2071c0e3088a01cc10d8eec814f111407185430ae20714344867f014e14ac48085d5076e09440e88435052a480c49888ba84a311142a181c50ae2029c48083b70a5617543d3807300d6038c133861f04a20304584811b0972258a053c5a30a86146433f867303c2) (ReplayFast.packedGroup 6 0x920e1c26f1c1d06c60f988e481e7365c0798fb6835b0b9417381f883170bf40d6417798060f74736416985c21df20a9c7fd0ffd043e087810c829700fc14141378b1a2132096c03302ae0c02079c2eb1c7902ee34084d8812f36546b2809707ae362204bc09717c626b405d809717c636541e88e951b1502ee04b8be31b2a01cc97680bb1b2e0ffc00a8c891aae253c69740bb80e601ac013804300020f446c88d8b03ba363c05d83fd07e602c46c9814b1b1a12f453540bb9b22498c0fc852f191202ec1db8d2f0a0e188418340bb9b2211c46c9849b0f0a1c2c54c8d2e812f0f746ca4009800200244828a14801306fc0008009017629bc04b832506e623d41ba93dd14e1025e00480971ec604b400080bb1db200140df8a6f01e62934304831f10ce111c4a3892a812f000400480bb025a29c40df8a6f01e6293418f82b110ce0e840e88096825b000400480bb01e629340df8a6f215a04b2079c1bf0002002405d8a6f064a0e840798df121aa01cc53888f506da0a7a079c00105fa37b47b184c714e102ee0df811b01760bd419980f3083a37b208cc1772186058a05dc3750d9a046c46985be8013000405d88f50012046c85780f391a63d4a004c001017623d452a8989125602bc0008073062a42bc53881bf14de0d840008993215e29c441793890012298a05dc827000224ac000802714aa264c0df8a6f065201cc0dd88f1012224cc0a980bb0d8206c409b83870a3603ec0e5835f14e246ec531854d023213c4535914b14d103161d081f100e6067c0f880c5037e1b2c1c6816906e6070c0ea81a301e6062c09c41d583e21b2c062838d038605a41b99057088a062c0df81f100e6196409c86790c760b54120830e838705ac1c48444831707c482b8073037e07a20b4c0c5071a06fc365829902d204e40f88073132105a60f886cb037e03141c68229215e415c0e18169088a017c31884e903da42e40c586370e3a486c3c5850a831707c4062838d0d9606fc114816900e60a6432c84e902f2062c0ea87da84530a640e18073070a0c6c11481390fb604a408680f30d360dac2819047018219ec0018a410e8108a631781ab0bd617c433440f38252056c34d8d4d0f3503160df86cb03e20e64828819d018a0e84114812902b607b4079879a845312b415a41e98c6e27ba0c9c2e705a103163658399033207c41d080c503d2079c28b80170032090c0c940c583e20e843658399037606640628229069607b400c819313a20c5a1a5c22907421b2c1cc81bb0aaa0c5e5568952845307c445141bf8d9607c403983ad0742135c270811b062e415c0cf84e320ae046c1c681bf10de3a9c93441bf88760dd40df913103d213a41a58228837f15ec0df834908890c5e270811b0d96184c18b832d1d2612c422081ab214a25ca270c1f100e61384196821289c30eb40f883a108761384277837f0d9607841b8895c89df0eb41d081f120ae13842da86cb09c70e640ce841889c307c41d083ad114607a226bc2c3075b135c2e083ac89bf137c0f588ea89bf2fec5df8bdc83ab019c0ea43ad89be254a107c20f0759137e1d084e1065a137c0f88073037602c446344e18d96138226fc00114b5135e00084d714b6135c36584df09c31dac4a944df83e2027c1ff88f112a5135e2ce811b15591346951821c8967005489e44a781d24b7a24dc0010a81112e29481ae888702bc00443cf83d634f41718e7c8747014c20d4167a0fe059c8f1805304050de600f89da86ab04b4490415585060552188c3550f190c2601789c886031b44371927e858317a427088e285670e8c45542ab8082478c2de810883d70b7c15941c7874617920d0c8070e59044e00084ee81eb2a2c44540a7810e47d2025d0930d89007e33b868b0d021a34188804b014e17c42718441003e227c857810d0cba03d408993a71a7637346ae8c91108e270a089c0f50cee1a2c02586810be2138c220801f050103d633b868b0d021a34188804b014e17c42718441003e13f444f90af016203d200fc5d5068214dc00f81a081eb046c9d3895e8097138c02581ab06120c04188849a809703d418886810d1619dc2ea81c703d6137c08985ff0df60aac240804a82271a2c26f84d7062217545cd868d0bee110c08983790baa0b0400f84d108150de61bc834102360cd42218f3d08961f02155c31106f21d9c3b241eb81ea0c4434080270baa1a2c33b83cf0966129c2fb83750582007c00c896d034207ac1b7837f05562852253c4b30d02009c2ea85bb0186129a259c5d50182129e0dd837511c90f3e34093ca81eb0c4483e85d501ea4c82188c6770d02138c25386810d1a13f401384e30d1619dc2ea81c70a261bec3348515014e18dc25983110dbe2a5c1e781e12102451228ac4b7097227f42e6872913d60e3418844a78882129a27ec68b09f9144e2fb85f1097113f626f84d70d1a1032271c37524e5137e2ea83750582004417684de844308840fa891889bf17541ba82bd09be06ac34086770d260c2424dc37f0935137e2ea83750582007c3468eb50a8e135c0e386fb1742102226bc37509ad07ae0f081ea89af42bc2ea82c106fe243a268c5d5038e10345d085470df512be01380130c9104f610e813d044912b693980aa89573bf470c82d31ae5129e25b861d03571a0433b81aa893726340e440ab8ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x302017c02f08d1080e01e8308802300442be412980e61344010c3010da6478c00b8203025216f4425917f12a6473490080211255080e8f1805300aa005c4258202860311e444142cb85960b8c69642f3812e38ec1758fb485a307e411582c902b1081e0db83f51069051e009895307ca3aa405a850d0762100c20285a1028e1abc86484c525fe46ba0a3c3e520aa01740d1860c816b0f940a3835d0df60dec10383b30ca6100c20280b516750b0e042825c8563246c0138a38854f04a40b4875084d702143b5423d874e0e82043c0870b5108b62a3898083030b7c16c818084270b8c1708d40836722f40eb41698092010405c89ec81b71f740b488ff1c3502e602480b9008201140d9821301b607b648c919b122107a614282a6836b08d48e687ae817306d442581b50092011426680b90082012441041dd845e14b20dac11b22d222bc1c541899b92408c1758e7082931f1c009827c822f0cc403941039d4e0262060c89b194600cc69940b38cca00943ab40238312146c47a8023029202cc060892a81671afc0c4851b11ea008c0a481b51212040c196892d0bc6157c313892b0bc21e6449289270ee202ca081c125125502ce05981e90a01008e0c480230a36052447a40238312146c47a81b9036a0d54490892d022e27544938103247224a448484d3271e4494011418986320c8c0c48a0f0432491432a4189864e06240ee892d12560b0c49241dd804e49145374189864e0c8c50b875b1211040e4178103092624aa0bac001031207740ba800906aa1a8c47a8327065603040e590a521aa12dc25c86a506b6317c11684d314d507760c4800102921a8c47a418982ea00040c48a6e82eb00248278175000223d408d865d0a360c5432a88111d261b2c11e8384836701041124189804e000449640c18656049205ec38b0107046c89e80c10012009c00081bb02ba02f452d80d700da41944ce80830af61fea0bad245001105767768085810a057418a80051672009c28d8b23156105760028027164626aa042c00501620014042837d004e2c8c4f940d98162035a002c005004e0364922832d018a285206cc005004e0c5406c806500e607c4195817502ba06242f18a6e8313009c538415da15e42b41ba88f5004e264c0138a4d14de06cc013815d14a905d60138993004e29bc4498a4c81b306ec00280bd804e455452d40058376035c0028015037602f406c86d302ea0262071c2d317bd00160dd80050312038c5204189800a000432b40a980020f6c4434005813201cc1988189148202bc41c802707a2093c406889f07e607741fe9263022a02a4598800510110626000818900e601ac12481bb004e132406b81490132033c1ff840107f21bac3e385c90d420a920c4c1bb004220cc1cc83f90d52045404c41559522288c20c40e3817a0362027c00104663c62012c025009e038c2e0895281c7009404c40d3885201da026c41304fa03a42ee4025804a006c02680d3031207b41d8804307e60ff437d883501c6122421b842f0f9e1722071c3f3106a1acc021846d0bba0554074872101c507b60c480d3009a0094021801b08c20ec41f985dd106a01cc03880d1014207b20c4c04d00860fcc41a8e8c81a7013402780250086006c93191a1244a151c23e83f3106a03f4040928102aa1acc06941558de6028407a40d38036020c24586f304f212fc8c38bb6809b00941d8826b0086034c1f7802502aa11e40c4804f24c61a6423083e507ce0fa400d80a31d2a0eec141804d244e1b5a135c02502aa11e4135926305ba0cc425b40df8506037a135c02502aa11e406983ef009e07420aac15500e5091629d850682ab034c12291a107de0552122c0d307de07c402782691fae340c7e98fd90fee39220aac04f02a9034e021804f004a152423f8409106a0a1c23e82831d1a046c40a404f81a6013c1f883ff008620d40428070827f20d43cb8071022a1f1c1228a510e41034e027859d036d013e06981b701a60fec1ff8025009e11841f88043004e496427a836512a2000437f40d3809e498c1fd8545027e16b4069413f87e2045474a8412809f0fec1f883ff0a8a04fc158804f2342034c13542b1827e06da135c835022a478a0dbc09912a504fe09f83ff07f6013a09fc58d004a009c1f88545003646842368e871f52129449280010db60da2027c04f1e2903f626e84150ba61754327404da31a1ca4061826910660fcc050804c804b009492f82f3027e00940218ad3004e0a1c00d807300d64634531899301fa0fb447a413f80863a5409f8025050e2b4c2e0826b000206dc1f9818905064ab447a41b780020a1c204892b016e21d209fcad307fa17041348283125500960868025016e02bc0b3402580e60ac431582b1003604fc0db8b4500490ac602192e6855f0a1c49b82df0592387a14fd22b0fcd099e02c83a28487012438a42298a8e099a030c68b0cfe0e640ce8419082a046c030421589b2002a0f2c1e5074107ce3478df083db169c06787d283ab20d45e141cb839607520f4c4d31251072e5198c4b03d23c1408d90871f2a072c1f98115004907a671b8f0503aa02c47d5821519e60abc01541d583aa3a2a0a8c1512241072e5198c4b039607567d58a3318960f4474a8f9c80773e6c1758e30806300f4018402d807600e401641d18506002406f41cb996e) (ReplayFast.packedGroup 6 0xcac1988085024a12dc230808112a63ac41de8bc281bb03141994077851e255a002c00500ee0fc40cc8009051101de0cd8005036a24441d087c502f616542c692590f6e0e840028077066603740f1816082f700140da891107421f140cd898f0b2a004c366814b02f61e4c181832d04c2247a0dad19b033700144a98919047a06641f88009000a0a220ccc005109616741f881ae800b009c0028073122d062603989ec82fb043407f809682f70cfc364833282ab229c1ee855280b7079c02d815482bb0cb42ce80c5066202140f6414b824a167441382a5024a167400680850d9a17142d68925225a16341ff814b20fe20020a5c14b061607b20a5c0e50f690496006808512a6052c1f8812482970034425814a82a7357c20f414387e202144a98125824a0cac0ea808192a6105c0408494824b02140d740f592a6151453283f1082e104c74a808181ca06ba006c00d0b46167c2c788b51be20974363867b00262594112821d05560784093852b0236071a006c1430102466c0a982250286020407a812514ca16942b78267022a00344458071008610120a1c14302a725942ce8073033e023a0a1c0f516761b3428e850d0a321e4a09fc3270395020609f808111b504fe04083ff11e20c744b24081844a03d4040813f07fe06dc04c86cd225a41fc9008252827f020400082250e52258a040c08107e21e1a040c08125da0894006812501ea04fc0a183ff00864684759892502ba06ec1bc862c82870204112800d027e03d434387ed080900361fd800c827f03d409f8225024a4bb40a99145099606640a183850725054e10e805700e2478c021848f02a6062209fc12501ea0894013825d14ca16942b78115036d049607a85450b2a049209bccb707f20452092c2010549020604085430c7d020691c819d189e004c3658225010215bc2b5858d0ada268c20d81b681eb16442d080f5189e004c04040f5844a049400680f5043a09ec5b585a10b46101409b83e516460aac3bb860507aa062209bcd5f001d049611292ed0b4216741f883b7008604fc0db40f59dda167411280f507e23a541d5895281eb3bb4112800d0b42168c4c6805723c6181416e400d87ea003462786cb00260e6c0ce813716e241944a9400d801a07cc07a83f50802049459d87d902f6049c00093330722035c495412585220bd42ca81250d9a49641c2879312ca0e6c896813d03360adc125417b8f521e1a006c40103e604c400985a10b22003491d8081067a235c0bd898b094a09dc1e187e282f74a0400740818d9605ea006c40107ea03d409885250b3a05f400682dd036e0dc41d5808102b20f1c3d6907d057505f620081310b3a081c03840f5880203d4098c1bb01ad03d607a84f3238a208207ac0f5026205f408641af83ca07b20bec17d22fe052e18382a4826304340be90d481eb212c23740bd80122f7c61482d317ed023e48c808f139e0b0c51d825104d61b2c35182b0811f0b0c51d8251105a05741be837300462884039808f088628aa047c5e70865020e287851f0ade1372007c00f01062d5c04790d501ea02f2047c08316ae471404780f5801e261416f8262801f020c5ab80770662003a05ec2ab011d003e0078948811f0f2c6d583d11b5d020e5ab80730106034491c8949010602c40508b5700e601ac03680010c36003c4c292ed005219bc10c408396ae0264041862b23b22d5c039806b00da2524013861b24163a9c06187c7228e0fa40d7811b013e168497687bd10f600a483a8624810718ac8ec8b5700e601ac036861b081a101c05e81c50c2e023c01480830702482c8a387430f22196c86188f28107101c04789490c2e10343158b5700e601ac30d930b0982020c3d784c30262003c354886a817b252400080270502008a041cb5700e64bb4203806d0c36185c04784c10f5e1e7430d84b716ae01cc315808300da4bb405e873d112102f635386ad0d661874259813c8107186c3158985081a4dcc3538844801f186c5ab86d30296482c13680bd0106027c11a800f0162219205ec26d0296482c5ab861b0da602f4359811b013e41fc29284b9096e06d401f80f506a6117c12640bd8c362d5c83f85250296482c15180730da60afc14e803f0c2e21940a5826d013e02f2136c14b24160a8c5ab861b00e61b4c013899f131e16ac837852520fe0afc25c84b7034e09b401f93730be9052e5ab8073035e45a40a5424d885a09320a5cb570c36098c0428307063e052c353838f097212dc41e828305ce03d42318b7282972d5c0398085060e0c7c2928013035e0c8c0a584ff036d0c8e5ab8073035e0cac04285250fd60c1c30583e3178e0c7c009837f06e22edc38d84ff12a50c7e04f83068637482c3224317a4c60892155c52505550b463658dd085973a544cb42738faa09cc13342018002008a0ffc53b0401006e00d86948047264c0ff802314e107fe161892a82b3056416882e1059505ee307864082f3159c3d981ff0efd05be1c681bc815f05e4057801b135205e40b7817b015e462c00d80450f4202140bc917f12a502be0578179157902be0578045233e05e485785fd122502be05b8317015e000a18bc1790c7212e2187c45118c101ee44e807a857f00a40ed879e836306c415f430998760bac5ef4307810a0e2a10ac5bd0f45064e0c99036818319fc10a4037806e)) (q (ReplayFast.packedGroup 6 0x1c042d38137022a436c1278134809f06ec06b876b01321aa41f981148037013c00d829f00ee0a0c011401b803600947de8e4d017a00147c58181004a02d2027c01b007e009405e9179001d006e05e8077009e3f7400d89e0809f04142bf807718b2393478c804f004610fc141856507e63f2a082c9d918b103d6032801a817b050478c40b59d0e003a025c04b0ed102c62a38378813f11dc11640778b8201960a58065001e01941f88fa90066009c0028225033e2442032c07700e6466c01380051abe07d4488403380e607c4032803280ef041c6a5916880370fc42a2800500360edc02ec225035d006e00d827f07e2163c02e80050026151423b818500ee3a5400d827f07e2041c0028919074e07d203bc4610a8a004c04f841480bb006c1d985a307e20fec13f80130a8a017426e8061082609f40af84371199017674a85450026006c2c7827f07e2105c02e85a3000a072202ec55b12c2225c8d8401b92a60fc40ea805d12a6004c2a283fb016a006c03b405d80360fc4009854507f62b6c1db80bd12a603d42c8810500ba1abc2da93b7098a0b040584077800a089403b40b1800a0f3c0be405d800a16444a984170026419420981a3033a069c05887a5276e017426585d7058212a425c812102a904162ea879509ba02c6485822280370ffc00d80b107f62b6c46540b187f60ffc058401b87fe0fc4009854514ca0fec082895300364192082c3fb0a8a29941ff83f102b902c61f8895300261514002801b20ca10542da8a65076602f405688cb0766254c23c810503aa02c4110415d92a6419456d8182817b001405e817f02b2058c157816102ba1a2c2a283b722be22520b0c005017a15140b083b7033105860bf800502c205620bfd1a10a8a21640029033017a05fc06d8141055505fe002903302fe457c0ccc225033e24620bfc00512ed05ee0b182ae817b02f43dc8027002615148d086cf22d102f60028163055e05640b080bc82c70b1404b82e5059e387205ec00502b2263c345915d0bfa1b245568b710b02046c18b80bd07ba21720b0c00502bb11dc006407792320b0403b41578d2205ac34c4155841a24620a9c53f03fd051e4158281046e4aba0a1cea702fe003a019d2630065050606c8001004e008a09ac8f503522ca409a92270de903660dd80d8827f0ab422e824682770bfc40c412f8976136c26a89d2825b006408f8556824b0dcc1a840b180c606441e283e9069901f603e80b11115024e0b4883a81070ea471e407f85be0b1c6c14033800a04941808033025e049401982eb060204b409d8033060207e42a2930f000a01fc16f8fa680ff0c040fc83fb000a01fc16f8fb280ff0c040fc8545076e11240028083000207ac7854033825a0c042a2930f076e112409d807f07f60ffc09f8e7d03f239bc2188033012504fe03f83f10a8a0edc224930f06020fec09f8d3d1a7234fc2e584bd02861d4c36c8425092205041e88d3482870c041fd8d3d0a8a4c3c69c84bd07bd04fe1fd8005027e0b8c71c4141917e3a5209fc03300fe15141db8449261e00140ab82e31c6a024e07086d10dc6024a09dc3ff000a04ec64f8c8105c632ca09dc3ff000a04ec0f58cf882770014175812f83d6025a096c30107e20ffc0968d17194e0bac647412d86020fc4002812d025e04ec1758db507a2370209dc1eb1f4504be72e83d11cd104b618083f11d2a0054002812f025a1c12097ce331a6e0b8c735412d800a253c0f582f2824b001426f854510b1041e002822481e302bc53940cb800a0a0a063c18d072902a63a281cc814705a40de409f834e23ec25b402d805a34ca041c0e1025901ee3a281aa8043256c4da8085189e2aec25c813e8037032c0c180c7020d0016041807b003600142ca80a3004221640a540218036008403d83fb07fe027c4c78bb3132e052a051c02702a501ee04f801b00f6001204fc15d0035020e8cd801a8043006c2cc801b000a0084198807b8d9a11942e84021803600144c7807b01060cc436684650041020e12f814a80f7151400d8027000a010c198814b096e01c49878a8a804315140aa88590626205a00dc085000a0cc419581250972020c23c88fd045e027c00d892b06ce000c0a3904d0042058c16081b902821d7a010c0050656020c092822f00360cc425c8479013e0d9c8268085000624ac1c5802100f61f6c054858a8107028c041868b0035020e09280830e4608fa041c0a3010a254c0028331024a12e425b80210106027c13b846107e244c40728eb08107028c042800512a600841958013071601ec89880e50106169410f809b027101ee1c6808512a6049400283310ae20e04414855d00f606a2051c085000a254c1988125097212dc0098143013e0e2c0518381077603c415482b4814702140a1809f000a0cac1c582b5014602aa078c8730035028e07882a88043052c042800520fe0cc400984b70972008409d809f07663a5498785910145008600283310972021401084b70436004c4a98377025e150c15485ef047504be042800506560e2c292801b104604e2040c3db19a9006e040859f0b321b1c0028331010a04941cc84b7097206744a984f11d96006a040c59f0b3202040428013000a0cac198868f06ea049425b84b912a604bc37d842f091a476c2ee4081800a0cc404084b9029502061f88599000a) (q (ReplayFast.packedGroup 6 0x4660ad812082170004235408f81b603547818f971c62082c0058077011e0874000853d001e072c04e83a5017a025c24881c10e0e42443818759012e3e4c0708f991c6200043d9858524aa142432e8621084e11242fe845481b7034c06ac2250153067c050407b80f6036c00980050d32089c59790af099e0cbc0fe811880f7004c0058abf002642bc0df810d0569004e09480a90216004c866885b12ed004e317810b0252002c0a68a1b24e60354009810500f6074a094c143002617c42f58128815304c40548143921a18dc06d40a98d5e04c493180a9001d04c608b85f10be6433405483b7001d02a636185cd0e52268c054410b8bd617c408584af025304c4082410b8d1a19d41f580db8d860e5206ad0af0be60432009c5eb0be2004a063c077004103062a384770c010196005874e8027019400940a98be202a200bc01704e5020e00584cc80c707c40d14061836e0e5a02dc2810376051a01dc3fd0e4a1a62019c21f011d003610a804a801700ec002800d0066002c004821d23620b4419d814a801700cc01d80650016016c2a18a650d6e0cdc0a5405b800a00cc030863e806700ec005814b0066016c030c027000a1ce44f681290fe1016e032820080670194343400d804e003a005c00500b6089401d800b000a016c10e858f0b3e018400780330019018602b811b16821b1c0bf400b804e003c2c7859f000a016c10e91b102be00ec0f9800b00ca0414030886d000a0f02030c005043a018c354840f01aa009c20280c705f5002e2cf803b00ca0014345800b0182175408285b900c222ec1e1405b8076002401381888077052c01d8543000a050c0ca833d094617f4224806511ae17ec85d856916d60924085810506ba020c06d805a81070e8410e80830769016e002929b00b5042e0a5803b0a8600140a18195067a128c2fd85cf11ae200c06d81c5044a087425b8a8b03dd036e0a5803b000a050c0ca833d108215a400780cd04ee05ea01dc1c906e209ec13b80db000a06540a58065004e071c112812902b200dc3d6814b0286168400282250252009c25c8449091a0fd41b1803b03d607341d783d70e8e39a40858dfe839b07ac6f082e31a6500ee00282250252009c0e6809707ae00ea0e4c00516d60b740b487ba81b700140e481270782036c1b891da839300140a1814b094600145b582a7024d050e032814300e6023c002819e828716842c8814b0392050a06ac5b901a907360f88249000a089471d803302523e5c04b878d05d611241dc92791f690726002821d062e0cec00740939332024a06bc0d7038a00142e040d7837e023c0e48073036e0e8406881c5062a0ccc17e81cd01ae4f741af80851bda041a0e6c1c5011e0e840df833305fa072403981b7215e3d8c0428361020d07160e481bf038a0bd406841c5839a072400482f516d6071406b41cd83920bd46f88084839301dc0e3c00906fa0dfc04280d7037e03440e2c6a3023906fe03b81bf011d06f615d82bd00324b620ddc727052e171a0dbc015042e006a078c1630f9100c607480f0805b00c4101802c81eb0b346bd401380260e7a013c02701e901ee009807a81a7009c069405d804e0172063c027018d02a600980a8812b009c04a41b5804e07520d9c027055506be01382c08253009c09441ab804e0b2a026c013009903f600980fc810f009c04341a3804e0792053c027014d059e01381668337009c570418d804e06320ccc02712fd061600982788007009c0014011802600420c1c0271785060601389a082ff004c3df417d802620c20b1c0270a490586009848a82bf004c48a415d804e243a077c01301dd055601392fe8287004c27b4141804e471209bc013103503fe01380fe8113004c0444135804e222a098c0130df504be013907e8257009c73d4121804e46e203cc02700f1047601388ec80e3009c0384029802600a208ac027125d041e013894a820b009c4a94103804e23ba06cc02712d5035e013890281a3009c4b340c3804e2502042c02712d1013e01389388027004c013c085004e013c1124083825e136c51b40278106009c061804f1f41020e027819e804f009c512407f911e01fc04140cf809e25f205ed1b1043902d60278e94813b0164025c04f23c500f601e866108ae012a00ac01517f9026616f8286802b00544f083050e4a026462e4015816a02744f08015050502d603b82011859028603b808e802b005407a409d93c2027462d8bcb01e9027660e825b0ace028404e801b0a6a160c3c2870b0382468414340a198ba0264182409d90c630b204cc02505d60b541438667187902462a384770bfd013e06c8085009d01b670b83d71c1501ae20381a50811013e04c80c300d601cc027802725da433c03686b30d521ef43a285b10b6a16042f6809c80db02640818091131a04541f4804f1346030c867807300d601b4013855b03660d1492f809d912a196a048c099022a0fa402781031346030c82a90cf00d601cc03681f10282009c0eb898d068a0f5427c8cdd1e8a3d2470a8531126a3abc00a8825004501ae027807300da034406780a125da169c04c811d012201ac943898c812302640a1804e80d7030c8e4812b0191013e12e807300d6013c007406ba5da01ac04c80c3009e050415284b70aba3b2c0dd81311dda1dac5a2809126b602741ad86bb0d52) (ReplayFast.packedGroup 6 0xe3c21a404b801a014c16b804b0471003600080e1001a023407c8138801b201c070852101d6003406c81030c4648b2006c001013e003406380e10a42009c330882508ea049a06cc0eb00060c9c06c400d81c2148408382690102112400680f681c303ac0018141100e021e971800301d617f4134800301d6009c4208239000202043fa8717013e2904124847308c620943b482df0e8e326c70890630eb20b240708383014e1e0c0434141804e000c07588410472000404087f50e2e027c04685fd014e112423187690e8e1d6409ec2d31c223ff493341138102000409e40f984d2020407c41078226020408387f4811b29041348003049218f41c285b30372023209ed14d013d03fe995802681f3000404f802726564532075c0810002027c91887f501d60f6c08940eb9482009c0758637102218cc8528013049201cc4c6838506820d247498337052a04f2075c0030d96000404f82490112045c1348521214a06cc1c282390c7a0b5c053c001014d02562bf87f501f203ac224857f08ae052407f8141012a044a0a4c57f104905062bf810787b648b207fc00119b609c42108f1481f303ac2bf80f7847211743fa40eb8afe1482053ce0504de333a040c0810113000400340818002027c05a922d010209bc55240878002070c66c408187a2335a013c00b1a3d000e04090af0492009c00180fe804f42bc1248089014e009c419808704d1029e0008081011203ac857824901ee381c7048e0b000a08cc41b8773014e0f6c5fb40f78002020404480eb215e09241728f01000a20cc13480a7090d0226000808101f242bc124801f0d1612ac42e808904de095c1698ea1199e029c0438c2907b61fba044c001020e44e412490af01ee05740aa8001028202240034141803e000404080f910ba041c22487ef0a661d1c3ac8e050d1a3854707874b1c22118c04080f900021f2a083d0af01fe020207bc081215e03fc345868d01ee102c23b8d1e81ef2904124837521b503ae16482db05be382400f8e04810342bc124808101d6036c0c940eb8102000404b80eb1a560b1c16c8d63003e0a1a075c43d010300141248081047209240408001000a027c8578d2b04ae354c053808711bd020685780790101036e85790750103000c086400793da009c1df8077000e035407b80810e460c22003c9ed077e01dc013809f07ba337c07b80db0a7602040cf80071ae1036e1ee83bf13da009c03b80f7010235c417587231e9901de392802080bb01dc02e406380ee018a068c07710cd030e03b8106815b01dc06840a580ee030a042c0770109013e03b804e80f301e40868079045e120c0a0882080f302bc03c811f015e020a03cc005045e347a019cf3f1c2e008406d80050102229a010c02101b600a40198e17007a229a019c02101b60f745fb803d0aa500a61f98023836a0412010c07701b600140108079020a008c052802107e6011c01980eb1d1e11b40a480290a220ef4873403381b60fcc1fe80ad004202bc0198ea9035e3cf2019c077013a06440318032815b036c1fe800511110086010804707e60ff482e8489020a02b409c406985d601a2010c07707fa116c1d8802082470a0c134811f80ee008a001c077032a062400584f100061b0c196820102ae04e2001c189000613c40af80fb0272041408f817f0911047e1d883b309e2002c59884b702fa047c091816082fb12dc00590fd132e0eec363817c832b062400181270012034c112419392ca0504112418980ee000c23c84f100162cc41e486c709f60622001c00b09e2064c2428b49000610320c9c15f032a03ac84f8192832b01dc10087e48327002c278840c8313080440b417f86ea1eb20afc00b157d03ee03b820080d33d340af83d71e51001e1378a9913363514384800701f61b84034415f9e9a0f741e88c3b016a21a20a7c76d05fa06f208ec0770239041603b81048177112c05d4109817204240018163008b053c022877a829f03541178045055a035401882d511a1011605b8240807b08bc01e89ad0572011404e8005013e053c13787f5068e48c20a7c22f007a26b415c814f1e520b9c0d98f0c829f1e342248198808b010400280af00f204341f0814e807b001404f822f010201140578079048204341f0803d029f11243c6858a807b02bc8618031045e162c77c810f0336053c16a803d1d41053e117866a821f064c17780c5859a08aa040c09f0102043c2ef82e105ce03145ea87df19a2334c333932b19aa337422b803d0f1a32ec0fb84a71969031608782d50bbe03143338efb07ba1f6a062c10f05aa0b9c1708a31029e07c41d080610cb20bf42538333050203120a7c081021e027c54c870721220b9c243932b0a82261a087c10f18760f747a6410fa34227b2040c09f04de020429093170a0902062ef809f2462044c13787df0cce020204fce191e82027c087847b1e9e053c61c82e703663c6a087cf4b029e30e404f8f41013a3cc408783cd1e4d01e60578045049204ac03c8832829f027c0a78f2723423d3c0248e191e8211e416a919f1df9053e1ed8f4a813f3d2c04f814f0941027e7a08e1902be35cc17584ab013e3d3a0afcf091ae60b7c70c414f9e82053c70c8d7324c60bac7a7414f9e4e0f5c7a5414b83d6084c741414783ba053a0a1c3db003504c603e81668253045c0d54121815e)))) (q (q (ReplayFast.packedGroup 6 0x1c0c830802a80730074038803b0072025201dc0030baa00d405881d90a8e011c38a807f0c6a0fcc082816b007603f201fc1d108fa00fa034c00b02450196052809480c3154c4538211014100e600e82fd24e6000c002801722ee21843da401f803a000c355401987ee0bf42ea85470026007c0588ab50c0218d41f5801911422142015c0fb013e01a46a992cf1909009e005854706620cac01f89db24e611f40a640138182004c048401d802e00ac013803900f200740f883a100c24274172820f04c900760508027007201e4002801d0056005c9dd927322ee03ec04440398056005c01c806105ce19aa01cc0a1004e001400e802b002e087c0ed803901260484091401d803a009c015809701d201e4483807b00c9025e00e80d70056022600b848705ca237a03dc01712aa0282025ca1b0095019600b89f7014100fe8fd807b11610076013802b002e087c4308147003900e600b81ad06ae050c00a402b805600e48ed8341024a00fa020c0dd014100fe153802a807300ac0118017007200fc17e836f014100fe038803986560102015c02500ca00ac01c803f06f100e60158039002e022203fc2fd012900ae01280650072175400b821f07ee1bc455a82fd0e220d0403f8379013644c4096802a80ff005c10f8ab500320bf437885d50c6a0fac0ec885102ca14b2038c0170151019600b8039008207ec0504041802e089201cc025004e18dc1bc8039007f25e404a40398baa005c10f8711006f0dc4006402b871a00fc1c7801f11ae17545cd8017043e0cac1fb82050871009e00b80d4804b005c3f280250412082c4604025802e0004012813f0f19009601283dd004d009683b8017802e04c401c40178056005c01b8041013a00949318b8a808300ac00b803702f600044d6807f03a5005e032801700f20604005802b050603ec03280170082467c24184490046002c03c802b135a068416c8f14802f00ac00b802505ca0194931800b034a01c41f98dcb005600941728d6d001637342728dbe80e30a0c057401780e2025c04c80171b71026601582e5002e044204bc06500e2025c31b8163026a1f2402c93670c51025e0158099012e0b94059407180160194015828300e2030c07d802b1e2a0b946b640c380160a0c31b8aef015f03ec06f407180560a0c04c809705ca03ec7804065806e00e445b81668073002c0158122806f00ac0d68025123a0f5c00d402b836600aa01ac22900260402015c03700e202bc06c92630f0226b401b80af24c601c406c802b0f9648940218001006a028408f821b04ea220449f804e806b14d44d68037015e498c03880d900561f2c1f9800105a60704032870701f6424413a909b256e3aea015c037015e01c406c92630f0200dc057926300e2036406d803900ca324401a80c3005500e61698039006e02bc03880d9034a498c00089ad00ca14ec0e087090dce030c67487551025030e38390910a7600dc057807101b2036c0d2800b01f61ecc40e8563135a030a06dd2630f950366058817301e102be038800b135a054c0578b5b0272108c07d80a10436033c0fc82d51a8e0364643827502f213aa06cc001135a1a1412287070bc62c9a067c2eb085502be01b80af0d6201c4053c163025e060c02a8053014e14442ed83b70912139c07680fa815f00dc0388163030601540c38128814f0e340d8407181a600de01b813500b2003a01bc037022e1b4c05780710366029c07d80b7825e002c1bf88d7176e2d748e68729001d029e00089ad0fde1f2c03fc6630f1900de03881b3016e03ec0c081b300e20dfc05b800b00fe14ec057812f135a000401b81cf014e2edc061c1e916b9029e3109255014d02de17c82c705be358a057c07103662f1a047c449021501c60b189ad014201c43e4832b0302058c038800b000222a408f40718366058c4d680a100e20e3c19587eb05760dc408d87e480e307ac00589ad0002025c04782eb06223ecc0e5878d00e2115431085d880e314e400089ad03d6025c0e082eb00e2049c92a8fb481330b6404c40a786722312052c005029d027604e82e51119027607a8286812b0e840504085815a0294042828b0185001e0398006811b047418c80a4807b054c0e74023807a008c06d8001022a05d408e40238016008c1418083265609042064023804600f2045c0af16d500f601e80cf01aa00f6003803d013a0ae412c406780ce0472044c1bf1395021e1698c4081032d6c120817108f2012417b407787b620fa038c14b01e5018e09081190256435202ec5f70bde19c2025d03f05e21562022c55f014100fe0d3813a807717340778480804702dc01140278f6236ba011c1090219005e02c8134800701dc00b83f307fa011c1ff82ed0076041420b81b501ae02140728002802f0fcc00687250042008c031810500ba0114050821f002e0c6c197830c802f087c0c5829a801b000408f40038a960d6433083d28003002c00180011066022401f824900e2041400b85b9031d00060018001049206340034003800603ac0068807010e044c13480ff004e148404080f7018d009e0068001024e009c23a8112801b041c04080eb0002027c001800d089217f404a400d804e000404f8249000609a4520800d05d206740d3808b011a029c04087f50e2e03ac3b487470eb2012c29088410bfa08e4231813c811b) (ReplayFast.packedGroup 5 0x241ee8bdd089e301a004c5890003000403880110012005c00a807900320824105885e8033005403c80090046205a00ac011002a08241058026802b002400b801d0cb20844071401180020282002c0670141000600b822500220004004816d003601e400c4001800207c400a801f004601e400280250012005c4bd878d0892065c187402587b2007c03c801500220092002c1f10002005400f802300f2001414680090685001600f81f1000a00540118079007202e429c800100121de442b88cf0f1a113422481511a8900960048f6705aa3ffa00fc0150022002401383d90e7d0076004885c802b004400a802300f20024473401580220014000800910ba009c00a853b003a00bc38383f32122426c429401d802200245ad885d002e087c0098780802b002436e4013800a18dc12f80bb002500460048011003a011c00a8063011601e4086810f011e077a00ec005001200fc020803d0505004600b8011003a008c410401d8022005c23381f1003e00740008017005a2d2c38390910e121d340128037217a03ec002837f04ea4af4018844905a6042c019401f83e2005c008802d08ce14d400f803b0a5a07a4072401f804a001485e840c8023005c17d821f000a00ac00f807900921ee402580630116427c0cd83f3021a0ec4082801123620132025c38d0092039c02f8079000a00e407d808306e20a04051815b093100e60048816803f00ac1c7801708ce002401c80350a8e164c00f83f3009603ec1be837f11ae04dc0d787e8803f151c00b8467043e001402580fb0896412400f404b80121f2a00ac009013a0f6c00a404780120a84020803f804600fa020c00901f602aa01fc079122500f6004800303a500ee00b89ca803b00740048076807300242f240378046005c00487ef07b613b2019c0090fde180c4618d588063005c0168535001200cc1ed8030806700243f7860311863ae2018cbe1188611641d7402b804600140f880030e46000400b8bcf16961c1c8488009019e108c0fc82d5190e09142f18584804f002400b8132803f13642fd401d8012005c0438bea802b002400b801505ca0b345f0401980120b9c0624009803e005c054801f003a002406b802100720032004c005003e00740048547048600fc00e8009003e02c400c8027109e0102004c01f0002007400b8069071e00ac01180650096002406880328057007c00b802700120182013c065003f007400b8225043e0bec013802b006e00c400f4037871e0e3401b8298804f0064013402b802e0894000802b0196047a015c01d002e089400282fb043e07c4000838f071a0a6419a834106e20dcc1898bcf007a)) (q (ReplayFast.packedGroup 4 0xa0c0078017030602d4029801d10160202007c01700160004003800f0056016410d8163026a191c141801b178e0e3c1594017844a060411280d300160874000800708960a04141800f002e101c20680bd0ab6357c20883e5217a127c24e815900ea01bc542834f072206a200fc00b0506029c2f2401d830601540b18007030e06aa00dc21b00160a0c00380b6802f007c1eb801a8003005c003800113da3ba400e4001802e0004931801c8033002c026401782720ad400b800b0fca0084140876d0032087c190814500720aec2e3802507221f4a00cc7e5016a00ba00bc127002e089400c800b0302058c4544007805a06fc003402d866200b4005804b044a013c06981b3039626148d884970a9e0104063402d806600b40464033896a0dc4005804b044a04bc02b818100660a0428b850f0aea02fc023404f844a0604141404d85060e3c1c6837100b60cac03f4019915a0062025c21d0129012602e804e800300040364047850a2692020c00108a500fe0008050807b0334027403b84aa013a01cc28512e100de14288c880670a145ae40318192013a017c001155500b69a3804e805700043bd40278002450a012c293009d007e0008e72803b0004709401b8002395200cc0011a55005e0008e06802b000460440118462013a004c00102ee) (q (ReplayFast.packedGroup 3 0x1cc00280148007001c000804501590006001800b050600240008023043e1ed441087b900250026005828300fa0002001c0030002008c0d987b48007000c00081b3004605a411288210f7226cc01e802500760e740b74003800206cc10f4001802e003c00080030012087c01f8011006a004e1f98190802300fc2f2818b0d55002600780290003003c00b800b0002001c14182810032164c01a801b043e00fc00491b10ab6004c0c889b3018e41f420880110092021200dc035000e002c14185930a8e0a040219263103a01ac2bd8185004e001c9408031006e235a00cc0170036006414d401b801e005c000801f0016) (ReplayFast.packedGroup 0 0x680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33136 : (runProg 6 (evenMask 217) (s33136,get4 s33136 0) p33136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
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
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h44 h48 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u48 (R u40 (R u36 Z2035 36) 40) 48)
  have u56 := (R u48 (R u40 (R u36 Z2047 36) 40) 48)
  have u8 := (R u48 (R u40 (R u36 Z2048 36) 40) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4104 u76 76),Z7768,(R u1 Z4 1)⟩,⟨Z978,(R Z5180 u56 56),Z978,Z978⟩,⟨(R u102 Z1970 102),(R Z6755 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z3016 u90 90),(R Z7200 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),Z4364,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5486 u39 39),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2181,(R Z6884 u82 82),Z2181,Z2181⟩,⟨Z3216,(R (R Z7291 u82 82) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u26 Z478 26),(R Z4763 u8 8),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1371,Z6136,Z1371,Z1371⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6986,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3465,(R Z7501 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z718,(R Z4932 u76 76),Z718,Z718⟩,⟨(R u96 Z1542 96),(R Z6476 u44 44),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2775 u56 56),(R Z7104 u116 116),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3813,(R Z7630 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4160 u39 39),Z7839,(R u65 Z29 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5255 u56 56),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2089,Z6784,Z2089,Z2089⟩,⟨Z3071,(R Z7217 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z277 102),Z4496,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5818 u39 39),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2225,(R Z6906 u82 82),Z2225,Z2225⟩,⟨(R u63 Z3241 63),(R Z7398 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4786 u8 8),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R Z6204 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2535 113),(R Z7030 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3545,(R (R Z7526 u44 44) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4988 u56 56) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2798 102),(R Z7123 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3874,(R Z7662 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1071,(R Z5319 u39 39),Z1071,Z1071⟩,⟨Z2131,(R Z6813 u44 44),Z2131,Z2131⟩,⟨(R Z3122 u116 116),(R Z7238 u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z4668,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R Z5867 u56 56),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,Z6936,Z2326,Z2326⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7429 u44 44),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4835 u8 8) u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R Z6296 u88 88),Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R Z7051 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,(R (R Z7559 u44 44) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5054 u56 56) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z6688 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7149 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨(R Z3986 u8 8),Z7696,(R Z3986 u8 8),(R Z3986 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4304 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1088,Z5398,Z1088,Z1088⟩,⟨Z2164,(R Z6843 u44 44),Z2164,Z2164⟩,⟨Z3194,(R Z7261 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4735 u8 8) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1303 26),Z6040,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u48 Z2364 48),(R Z6957 u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3357,(R Z7463 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z694,(R (R Z4891 u8 8) u56 56),Z694,Z694⟩,⟨(R u26 Z1507 26),(R (R Z6392 u88 88) u116 116),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2669 u56 56),Z7081,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3722,(R Z7585 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z952,(R Z5094 u39 39),Z952,Z952⟩,⟨(R (R Z1894 u38 38) u39 39),Z6735,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2977,(R Z7176 u82 82),Z2977,Z2977⟩,⟨(R Z4048 u8 8),(R Z7736 u44 44),(R Z4048 u8 8),(R Z4048 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4116 u76 76),(R Z7787 u44 44),(R u1 Z12 1)⟩,⟨Z982,(R Z5190 u56 56),Z982,Z982⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6761 u82 82) u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4424,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1135,(R Z5500 u56 56),Z1135,Z1135⟩,⟨Z2185,Z6889,Z2185,Z2185⟩,⟨Z3220,Z7331,Z3220,Z3220⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4768 u8 8),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,Z6156,Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z6990,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,(R Z7510 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z722,(R Z4939 u76 76),Z722,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6516 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7108,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3830,(R Z7638 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4178 u56 56),(R Z7852 u116 116),(R u65 Z34 65)⟩,⟨Z1025,Z5293,Z1025,Z1025⟩,⟨Z2108,(R Z6793 u88 88),Z2108,Z2108⟩,⟨(R Z3096 u44 44),(R (R Z7224 u82 82) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z285,(R Z4624 u39 39),Z285,Z285⟩,⟨(R (R Z1205 u8 8) u56 56),(R (R Z5825 u39 39) u56 56),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨Z2238,(R Z6911 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3250 127),(R Z7402 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R Z4794 u8 8),Z579,Z579⟩,⟨Z1414,(R (R Z6224 u82 82) u116 116),Z1414,Z1414⟩,⟨(R u113 Z2539 113),(R Z7038 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3551,(R Z7530 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5031 u39 39) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6596,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2834 127),Z7127,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3879,(R Z7678 u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4250,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5344 u39 39),Z1076,Z1076⟩,⟨Z2136,Z6818,Z2136,Z2136⟩,⟨(R u63 Z3140 63),(R (R Z7243 u44 44) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4692,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),(R Z5964 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2344,(R Z6943 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3295 127),Z7436,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4844 u8 8),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,Z6336,Z1482,Z1482⟩,⟨(R (R Z2593 u82 82) u116 116),Z7060,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3635,(R Z7563 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u26 Z875 26),Z5061,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1817,(R Z6704 u116 116),Z1817,Z1817⟩,⟨Z2912,(R Z7163 u44 44),Z2912,Z2912⟩,⟨(R Z3998 u8 8),(R Z7707 u44 44),(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4312,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1092,(R Z5405 u56 56),Z1092,Z1092⟩,⟨Z2169,(R Z6851 u44 44),Z2169,Z2169⟩,⟨Z3198,(R (R Z7269 u82 82) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4743 u8 8) u39 39) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1307 26),Z6068,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2380,(R Z6968 u116 116),Z2380,Z2380⟩,⟨Z3380,(R Z7482 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z703,(R (R Z4902 u8 8) u56 56),Z703,Z703⟩,⟨(R u26 Z1517 26),Z6408,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2719 49),(R Z7085 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3756,Z7595,Z3756,Z3756⟩⟩,⟨⟨Z965,Z5122,Z965,Z965⟩,⟨(R u102 Z1901 102),Z6739,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2986,(R (R Z7185 u82 82) u116 116),Z2986,Z2986⟩,⟨(R Z4060 u76 76),(R Z7743 u44 44),(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R Z7794 u116 116),(R u65 Z21 65)⟩,⟨Z986,Z5201,Z986,Z986⟩,⟨Z2016,Z6767,Z2016,Z2016⟩,⟨(R u127 Z3050 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,Z4448,Z247,Z247⟩,⟨Z1155,Z5591,Z1155,Z1155⟩,⟨Z2189,(R Z6896 u44 44),Z2189,Z2189⟩,⟨Z3224,Z7351,Z3224,Z3224⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4776 u8 8) u39 39),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1392 u95 95),(R Z6172 u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2527 113),(R Z7004 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R Z7514 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),(R Z4947 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1648 96),Z6540,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u102 Z2789 102),(R Z7113 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3858,Z7643,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4188,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R Z5300 u56 56),Z1051,Z1051⟩,⟨Z2113,(R Z6797 u88 88),Z2113,Z2113⟩,⟨Z3107,(R Z7228 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4640 u39 39) u56 56),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1235,(R (R Z5836 u39 39) u56 56),Z1235,Z1235⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6915 u82 82),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3255 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4800 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1438 96),Z6248,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2543 49),(R Z7042 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3574,(R Z7537 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z759 15),(R Z5036 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1755 102),Z6616,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2846 127),Z7135,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3883,(R Z7682 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4266,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1080,Z5351,Z1080,Z1080⟩,⟨Z2144,Z6828,Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R Z7247 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z390,Z4708,Z390,Z390⟩,⟨(R u26 Z1295 26),Z5996,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u48 Z2349 48),(R Z6947 u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,Z7443,Z3318,Z3318⟩⟩,⟨⟨Z671,(R (R Z4878 u8 8) u39 39),Z671,Z671⟩,⟨(R Z1494 u95 95),(R Z6352 u88 88),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2610 49),Z7067,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,Z7567,Z3661,Z3661⟩⟩,⟨⟨Z917,Z5071,Z917,Z917⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z6714 u82 82),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u113 Z2943 113),(R Z7167 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R (R Z4020 u8 8) u39 39),Z7722,(R (R Z4020 u8 8) u39 39),(R (R Z4020 u8 8) u39 39)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4338 u39 39),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1096,(R Z5416 u56 56),Z1096,Z1096⟩,⟨Z2173,Z6855,Z2173,Z2173⟩,⟨Z3203,(R (R Z7283 u44 44) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4750 u8 8) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1314 26),Z6100,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u102 Z2391 102),Z6972,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3434,(R Z7489 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z709,(R (R Z4913 u39 39) u76 76),Z709,Z709⟩,⟨(R u96 Z1528 96),Z6436,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2733 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3762,(R Z7609 u116 116),Z3762,Z3762⟩⟩,⟨⟨Z970,(R Z5167 u39 39),Z970,Z970⟩,⟨(R u102 Z1956 102),Z6747,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3002,(R Z7189 u82 82),Z3002,Z3002⟩,⟨(R Z4072 u76 76),Z7755,(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R Z7811 u44 44),(R u65 Z25 65)⟩,⟨Z990,Z5207,Z990,Z990⟩,⟨(R Z2028 u104 104),Z6778,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4468,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1174,(R Z5644 u56 56),Z1174,Z1174⟩,⟨Z2218,(R Z6902 u82 82),Z2218,Z2218⟩,⟨Z3228,(R (R Z7389 u44 44) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4781 u8 8) u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1397 26),(R Z6188 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2531 113),(R Z7022 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3530,(R (R Z7519 u88 88) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z742 79),(R Z4959 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z6560 u116 116),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u102 Z2793 102),Z7117,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3863,Z7650,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R Z5310 u56 56),Z1058,Z1058⟩,⟨Z2121,(R Z6804 u88 88),Z2121,Z2121⟩,⟨Z3116,(R Z7234 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z294,(R Z4648 u39 39),Z294,Z294⟩,⟨Z1280,Z5846,Z1280,Z1280⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6930,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7413,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4810 u8 8) u56 56),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,Z6272,Z1468,Z1468⟩,⟨(R u49 Z2547 49),(R Z7047 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R (R Z7552 u44 44) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5041 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1765,(R Z6664 u116 116),Z1765,Z1765⟩,⟨(R u127 Z2852 127),(R Z7140 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨(R Z3978 u8 8),Z7688,(R Z3978 u8 8),(R Z3978 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4290,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1084,(R Z5390 u39 39),Z1084,Z1084⟩,⟨Z2154,(R Z6836 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3166 127),(R Z7255 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4728 u56 56),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1299 26),Z6016,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2355,(R Z6951 u88 88),Z2355,Z2355⟩,⟨Z3324,(R Z7450 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4884 u8 8),Z690,Z690⟩,⟨(R Z1499 u95 95),(R Z6372 u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2635 113),Z7072,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3697,Z7577,Z3697,Z3697⟩⟩,⟨⟨Z948,Z5081,Z948,Z948⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6726 u44 44),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2956 113),Z7172,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R (R Z4038 u8 8) u56 56),(R Z7726 u44 44),(R (R Z4038 u8 8) u56 56),(R (R Z4038 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4352,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1112,Z5442,Z1112,Z1112⟩,⟨Z2177,(R Z6878 u116 116),Z2177,Z2177⟩,⟨Z3211,(R (R Z7287 u82 82) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z459,(R Z4755 u8 8),Z459,Z459⟩,⟨Z1364,Z6120,Z1364,Z1364⟩,⟨(R Z2397 u112 112),Z6981,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3456,(R Z7497 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z714,(R Z4919 u76 76),Z714,Z714⟩,⟨Z1535,Z6456,Z1535,Z1535⟩,⟨(R u113 Z2744 113),Z7096,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3774,(R Z7625 u44 44),Z3774,Z3774⟩⟩,⟨⟨Z974,Z5173,Z974,Z974⟩,⟨(R u102 Z1960 102),(R Z6751 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3012,(R Z7193 u82 82),Z3012,Z3012⟩,⟨(R Z4094 u76 76),(R Z7762 u44 44),(R Z4094 u76 76),(R Z4094 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4110 u56 56) u76 76),Z7770,(R u1 Z6 1)⟩,⟨Z979,(R Z5184 u56 56),Z979,Z979⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6758 u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z3017 u90 90),(R Z7201 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),Z4366,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5491 u56 56),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2182,Z6886,Z2182,Z2182⟩,⟨Z3217,(R Z7292 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z481,(R (R Z4765 u8 8) u56 56),Z481,Z481⟩,⟨Z1375,Z6140,Z1375,Z1375⟩,⟨(R u49 Z2509 49),(R Z6987 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R Z7502 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z719,(R (R Z4934 u56 56) u76 76),Z719,Z719⟩,⟨Z1546,(R Z6484 u116 116),Z1546,Z1546⟩,⟨(R (R Z2776 u38 38) u56 56),Z7105,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3816,(R Z7631 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4164,(R Z7845 u44 44),(R u65 Z30 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5257,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2095,Z6785,Z2095,Z2095⟩,⟨Z3086,(R Z7218 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u102 Z282 102),Z4508,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1181 u95 95),(R (R Z5820 u39 39) u56 56),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2235,(R Z6907 u82 82),Z2235,Z2235⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7399 u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4787 u8 8),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1408 26),(R Z6212 u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2536 113),(R Z7034 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3546,(R Z7527 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z748 79),(R Z4995 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6584 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2799 102),Z7124,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3875,Z7666,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4242 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,Z5320,Z1072,Z1072⟩,⟨Z2133,Z6814,Z2133,Z2133⟩,⟨(R Z3123 u116 116),(R Z7239 u82 82),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z4672,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R Z5872 u56 56),Z1287,Z1287⟩,⟨Z2329,Z6937,Z2329,Z2329⟩,⟨(R u127 Z3291 127),Z7432,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4836 u8 8),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,Z6304,Z1479,Z1479⟩,⟨(R u113 Z2572 113),(R Z7052 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3613,(R (R Z7560 u44 44) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5055 u56 56) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R Z6692 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7151,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨(R Z3988 u8 8),(R Z7700 u44 44),(R Z3988 u8 8),(R Z3988 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4306,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1089,(R Z5400 u56 56),Z1089,Z1089⟩,⟨Z2165,(R Z6845 u116 116),Z2165,Z2165⟩,⟨Z3195,(R (R Z7262 u82 82) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4736 u8 8) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1304 26),(R Z6048 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2367,(R Z6958 u88 88),Z2367,Z2367⟩,⟨Z3372,(R Z7465 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z695,(R (R Z4895 u8 8) u56 56),Z695,Z695⟩,⟨Z1508,(R Z6396 u88 88),Z1508,Z1508⟩,⟨Z2700,(R Z7082 u88 88),Z2700,Z2700⟩,⟨Z3733,Z7587,Z3733,Z3733⟩⟩,⟨⟨Z960,(R Z5099 u56 56),Z960,Z960⟩,⟨(R Z1896 u38 38),Z6736,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2978 26),(R Z7177 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z4052 u76 76),(R Z7738 u116 116),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4118 u76 76),(R (R Z7788 u44 44) u116 116),(R u1 Z18 1)⟩,⟨Z983,(R Z5191 u56 56),Z983,Z983⟩,⟨(R u102 Z1975 102),(R Z6762 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3037 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4438 u39 39),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1150,Z5502,Z1150,Z1150⟩,⟨Z2186,Z6890,Z2186,Z2186⟩,⟨Z3221,(R Z7338 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R Z507 u76 76),(R Z4769 u8 8),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1388 u95 95),(R Z6160 u116 116),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2524 49),Z6991,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R Z7511 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z723,(R Z4940 u76 76),Z723,Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6524 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2781,Z7109,Z2781,Z2781⟩,⟨Z3847,(R Z7640 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4180 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,(R Z5295 u56 56),Z1026,Z1026⟩,⟨Z2109,(R Z6794 u88 88),Z2109,Z2109⟩,⟨(R Z3097 u44 44),(R Z7225 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4628 u39 39),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R (R Z1206 u8 8) u32 32) u56 56),(R Z5830 u39 39),(R (R (R Z1206 u8 8) u32 32) u56 56),(R (R (R Z1206 u8 8) u32 32) u56 56)⟩,⟨Z2240,(R (R Z6912 u44 44) u82 82),Z2240,Z2240⟩,⟨(R u127 Z3251 127),(R Z7403 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z586,(R (R Z4796 u8 8) u56 56),Z586,Z586⟩,⟨(R u96 Z1425 96),(R Z6228 u82 82),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2540 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3564,(R (R Z7534 u44 44) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5033 u39 39) u56 56) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6600,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2837 127),Z7128,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3880,(R (R Z7679 u44 44) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,Z4252,Z88,Z88⟩,⟨Z1077,Z5345,Z1077,Z1077⟩,⟨Z2141,(R Z6824 u44 44),Z2141,Z2141⟩,⟨(R u127 Z3151 127),(R Z7244 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4700 u56 56),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),Z5968,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2345,Z6944,Z2345,Z2345⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7439 u44 44),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4846 u8 8) u56 56),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,(R Z6340 u116 116),Z1483,Z1483⟩,⟨Z2594,(R Z7063 u44 44),Z2594,Z2594⟩,⟨Z3637,(R (R Z7564 u88 88) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u26 Z881 26),Z5066,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6708 u116 116),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2920 49),(R (R Z7164 u44 44) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z4000 u8 8),(R Z7709 u116 116),(R Z4000 u8 8),(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨Z173,Z4318,Z173,Z173⟩,⟨Z1093,(R Z5409 u56 56),Z1093,Z1093⟩,⟨Z2170,Z6852,Z2170,Z2170⟩,⟨Z3199,(R Z7271 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4744 u8 8) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1308 26),(R Z6084 u44 44),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2381,Z6969,Z2381,Z2381⟩,⟨Z3420,Z7485,Z3420,Z3420⟩⟩,⟨⟨Z705,(R Z4903 u8 8),Z705,Z705⟩,⟨(R u26 Z1518 26),Z6412,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2727 113),(R Z7086 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3758,Z7596,Z3758,Z3758⟩⟩,⟨⟨Z966,(R Z5124 u56 56),Z966,Z966⟩,⟨(R u102 Z1906 102),(R Z6743 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2992,(R Z7186 u82 82),Z2992,Z2992⟩,⟨(R Z4062 u76 76),Z7744,(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4126,(R Z7795 u116 116),(R u65 Z22 65)⟩,⟨Z987,Z5203,Z987,Z987⟩,⟨(R Z2024 u104 104),Z6768,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4452,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1167,(R (R Z5629 u39 39) u56 56),Z1167,Z1167⟩,⟨(R (R Z2212 u44 44) u47 47),Z6899,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3225,(R Z7359 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4777 u8 8),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1393 u95 95),(R Z6176 u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2528 113),Z7007,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3519,(R Z7516 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4949 u56 56) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6548,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2790,Z7114,Z2790,Z2790⟩,⟨Z3859,Z7646,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4190,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1052,Z5301,Z1052,Z1052⟩,⟨Z2115,(R (R Z6801 u44 44) u88 88),Z2115,Z2115⟩,⟨Z3109,(R Z7230 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u102 Z291 102),(R Z4642 u39 39),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1236 26),(R Z5837 u39 39),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6916 u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3257 127),(R Z7409 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4801 u8 8),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6252,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2544 49),(R Z7043 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,(R Z7538 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5037 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1756 102),(R Z6620 u116 116),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2847 127),Z7136,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3886,Z7684,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4268,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1081,Z5356,Z1081,Z1081⟩,⟨Z2145,Z6829,Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R Z7248 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4722 u56 56),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1296 26),Z6000,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u48 Z2351 48),(R Z6948 u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,Z7444,Z3320,Z3320⟩⟩,⟨⟨Z680,(R (R (R Z4880 u8 8) u39 39) u56 56),Z680,Z680⟩,⟨(R Z1495 u95 95),(R Z6360 u88 88),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2632 113),(R Z7068 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3666,(R Z7573 u44 44),Z3666,Z3666⟩⟩,⟨⟨Z922,Z5072,Z922,Z922⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6716,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2946 113),Z7169,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4024 u8 8),(R Z7723 u44 44),(R Z4024 u8 8),(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4346,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1101,Z5417,Z1101,Z1101⟩,⟨Z2174,(R Z6869 u44 44),Z2174,Z2174⟩,⟨Z3208,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z450 65),(R Z4751 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,(R Z6104 u82 82),Z1341,Z1341⟩,⟨(R u102 Z2392 102),(R Z6977 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3437,(R Z7490 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z710,(R Z4914 u76 76),Z710,Z710⟩,⟨(R u96 Z1529 96),(R Z6440 u116 116),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2738 113),(R Z7093 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3763,Z7611,Z3763,Z3763⟩⟩,⟨⟨Z971,(R (R Z5169 u39 39) u56 56),Z971,Z971⟩,⟨(R u102 Z1957 102),(R Z6748 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3003,(R Z7190 u82 82),Z3003,Z3003⟩,⟨(R Z4074 u76 76),Z7758,(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,Z7814,(R u65 Z26 65)⟩,⟨Z1004,Z5215,Z1004,Z1004⟩,⟨Z2029,(R Z6779 u88 88),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z4484 u39 39),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5650 u56 56),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2219,(R (R Z6903 u82 82) u88 88),Z2219,Z2219⟩,⟨Z3229,(R Z7391 u44 44),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z531 15),(R Z4782 u8 8),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1398 26),(R Z6192 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2532 113),(R Z7027 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3538,(R Z7520 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4963 u56 56) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z6564,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2794,Z7118,Z2794,Z2794⟩,⟨Z3866,Z7651,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4208,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,(R Z5311 u56 56),Z1063,Z1063⟩,⟨Z2122,(R Z6805 u88 88),Z2122,Z2122⟩,⟨(R Z3118 u116 116),(R (R Z7235 u82 82) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z300,Z4652,Z300,Z300⟩,⟨(R Z1282 u90 90),(R Z5850 u56 56),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R Z6932 u88 88),Z2295,Z2295⟩,⟨Z3264,Z7415,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),(R Z4812 u8 8),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,(R Z6276 u44 44),Z1469,Z1469⟩,⟨(R u49 Z2548 49),(R (R Z7048 u44 44) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3591,(R Z7556 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5044 u56 56) u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1808,(R Z6676 u44 44),Z1808,Z1808⟩,⟨Z2855,(R Z7142 u116 116),Z2855,Z2855⟩,⟨(R Z3980 u8 8),(R Z7692 u44 44),(R Z3980 u8 8),(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4292,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,(R (R Z5394 u39 39) u56 56),Z1085,Z1085⟩,⟨Z2155,Z6837,Z2155,Z2155⟩,⟨Z3175,(R Z7256 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4732,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1300 26),(R Z6020 u116 116),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2358,(R (R Z6954 u44 44) u88 88),Z2358,Z2358⟩,⟨Z3325,Z7451,Z3325,Z3325⟩⟩,⟨⟨Z691,(R (R Z4886 u8 8) u56 56),Z691,Z691⟩,⟨Z1500,(R Z6380 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2636 113),Z7074,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3703,Z7578,Z3703,Z3703⟩⟩,⟨⟨Z949,Z5083,Z949,Z949⟩,⟨(R u36 Z1834 36),Z6729,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2958 113),(R Z7173 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R (R Z4040 u8 8) u56 56),Z7729,(R (R Z4040 u8 8) u56 56),(R (R Z4040 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨Z194,(R Z4358 u56 56),Z194,Z194⟩,⟨Z1122,(R Z5451 u56 56),Z1122,Z1122⟩,⟨Z2178,Z6880,Z2178,Z2178⟩,⟨Z3212,(R Z7288 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u26 Z471 26),(R Z4756 u8 8),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1366,Z6124,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6982,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R (R Z7498 u88 88) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z715,(R Z4920 u76 76),Z715,Z715⟩,⟨Z1536,Z6460,Z1536,Z1536⟩,⟨(R u113 Z2745 113),Z7097,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3793,(R Z7626 u44 44),Z3793,Z3793⟩⟩,⟨⟨Z975,(R Z5175 u56 56),Z975,Z975⟩,⟨(R u102 Z1967 102),(R Z6752 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z3013 u90 90),(R Z7194 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z4096 u76 76),Z7765,(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4112 u56 56) u76 76),(R Z7782 u44 44),(R u1 Z7 1)⟩,⟨Z980,Z5185,Z980,Z980⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6759 u44 44) u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z3018,(R (R Z7202 u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z225 65),Z4368,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z5493,Z1129,Z1129⟩,⟨Z2183,(R Z6887 u88 88),Z2183,Z2183⟩,⟨Z3218,(R (R Z7315 u44 44) u88 88),Z3218,Z3218⟩⟩,⟨⟨Z492,(R Z4766 u8 8),Z492,Z492⟩,⟨Z1376,Z6148,Z1376,Z1376⟩,⟨(R u49 Z2510 49),Z6988,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R (R Z7507 u44 44) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z720,(R Z4935 u76 76),Z720,Z720⟩,⟨(R Z1551 u90 90),Z6492,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7106,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3817,Z7632,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,(R (R Z7847 u44 44) u116 116),(R u65 Z31 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5289 u39 39) u56 56),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2104,(R Z6790 u116 116),Z2104,Z2104⟩,⟨(R Z3094 u44 44),(R (R Z7222 u44 44) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u102 Z283 102),Z4510,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1183,(R Z5821 u39 39),Z1183,Z1183⟩,⟨Z2236,(R Z6908 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3248 127),(R Z7400 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4791 u8 8) u39 39),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1409 26),(R (R Z6216 u44 44) u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2537 113),Z7036,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3547,(R (R Z7528 u88 88) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4999 u56 56) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2801,(R Z7125 u116 116),Z2801,Z2801⟩,⟨Z3876,(R Z7675 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,(R Z5324 u56 56),Z1074,Z1074⟩,⟨Z2134,(R Z6815 u116 116),Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z7240 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4676,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1289 26),Z5956,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2342,Z6938,Z2342,Z2342⟩,⟨(R u127 Z3292 127),Z7433,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4837 u8 8),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,Z6312,Z1480,Z1480⟩,⟨(R u113 Z2573 113),Z7053,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3620,(R (R Z7561 u88 88) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5057,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),Z6696,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7158 u44 44),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨(R Z3990 u8 8),(R Z7702 u116 116),(R Z3990 u8 8),(R Z3990 u8 8)⟩⟩⟩,⟨⟨⟨Z141,Z4308,Z141,Z141⟩,⟨Z1090,Z5401,Z1090,Z1090⟩,⟨Z2166,Z6846,Z2166,Z2166⟩,⟨Z3196,(R Z7263 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4738 u8 8) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1305 26),Z6056,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2373 u38 38),Z6960,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3375,Z7467,Z3375,Z3375⟩⟩,⟨⟨Z697,(R Z4897 u8 8),Z697,Z697⟩,⟨Z1509,(R Z6400 u88 88),Z1509,Z1509⟩,⟨(R u49 Z2706 49),(R Z7083 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3735,(R Z7592 u44 44),Z3735,Z3735⟩⟩,⟨⟨Z961,(R Z5119 u39 39),Z961,Z961⟩,⟨(R u102 Z1899 102),Z6737,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u26 Z2981 26),(R Z7178 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R Z4056 u76 76),Z7739,(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4120 u76 76),(R Z7791 u116 116),(R u65 Z19 65)⟩,⟨Z984,Z5193,Z984,Z984⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6763 u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4440 u39 39),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1151,(R Z5506 u56 56),Z1151,Z1151⟩,⟨Z2187,Z6891,Z2187,Z2187⟩,⟨Z3222,(R Z7340 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4771 u8 8),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1389 u95 95),Z6164,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2525 113),(R Z6996 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,(R Z7512 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4944 u39 39) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1644 96),Z6532,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u102 Z2782 102),Z7110,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3848,Z7641,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4182,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5296,Z1046,Z1046⟩,⟨Z2110,(R Z6795 u88 88),Z2110,Z2110⟩,⟨Z3100,(R Z7226 u82 82),Z3100,Z3100⟩⟩,⟨⟨Z287,(R Z4632 u39 39),Z287,Z287⟩,⟨(R (R (R Z1207 u8 8) u32 32) u56 56),(R Z5831 u39 39),(R (R (R Z1207 u8 8) u32 32) u56 56),(R (R (R Z1207 u8 8) u32 32) u56 56)⟩,⟨Z2241,(R Z6913 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4797 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1427 96),(R Z6232 u82 82),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2541,(R Z7040 u82 82),Z2541,Z2541⟩,⟨Z3566,(R Z7535 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5034 u39 39) u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1712,Z6608,Z1712,Z1712⟩,⟨(R u127 Z2840 127),(R Z7132 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3881,(R Z7680 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4254,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1078,(R Z5349 u56 56),Z1078,Z1078⟩,⟨Z2142,Z6825,Z2142,Z2142⟩,⟨(R u127 Z3152 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4704,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1293 26),Z5984,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2347,Z6945,Z2347,Z2347⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7441 u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4847 u8 8),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,Z6344,Z1490,Z1490⟩,⟨(R u49 Z2597 49),Z7064,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,(R (R Z7565 u88 88) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u26 Z882 26),Z5068,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u36 Z1821 36),Z6712,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2932 49),(R Z7165 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4002 u8 8),Z7711,(R Z4002 u8 8),(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨Z179,Z4320,Z179,Z179⟩,⟨Z1094,Z5411,Z1094,Z1094⟩,⟨Z2171,(R Z6853 u116 116),Z2171,Z2171⟩,⟨Z3200,(R (R Z7280 u82 82) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4748 u8 8) u56 56) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1309 26),Z6088,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u102 Z2382 102),Z6970,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3432,(R Z7486 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z707,(R Z4904 u76 76),Z707,Z707⟩,⟨(R u26 Z1519 26),Z6416,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2731 113),(R (R Z7090 u44 44) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3759,Z7601,Z3759,Z3759⟩⟩,⟨⟨Z967,(R Z5130 u39 39),Z967,Z967⟩,⟨Z1923,(R Z6745 u116 116),Z1923,Z1923⟩,⟨Z2994,(R Z7187 u82 82),Z2994,Z2994⟩,⟨(R Z4064 u76 76),Z7747,(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4128,Z7804,(R u65 Z23 65)⟩,⟨Z988,(R Z5205 u56 56),Z988,Z988⟩,⟨(R Z2025 u104 104),(R Z6774 u44 44),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4458 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1168,(R Z5631 u39 39),Z1168,Z1168⟩,⟨(R (R Z2214 u44 44) u47 47),Z6900,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3226,Z7360,Z3226,Z3226⟩⟩,⟨⟨Z512,(R Z4778 u8 8),Z512,Z512⟩,⟨Z1394,(R (R Z6180 u82 82) u88 88),Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z7011 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,(R (R Z7517 u44 44) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z735 15),(R Z4950 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z6552 u44 44),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u102 Z2791 102),(R Z7115 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3860,(R Z7647 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,(R Z5304 u56 56),Z1053,Z1053⟩,⟨Z2116,(R Z6802 u88 88),Z2116,Z2116⟩,⟨Z3110,(R Z7232 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u102 Z292 102),(R Z4644 u39 39),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1273,(R Z5840 u56 56),Z1273,Z1273⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6918 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3258 127),(R Z7410 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R Z4806 u8 8),Z618,Z618⟩,⟨Z1447,Z6256,Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z7044 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3578,(R (R Z7541 u44 44) u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z5039 u56 56) u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u102 Z1757 102),(R Z6656 u44 44),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2849 127),Z7137,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨(R (R Z3974 u8 8) u76 76),(R Z7686 u116 116),(R (R Z3974 u8 8) u76 76),(R (R Z3974 u8 8) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4282 u39 39),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1082,(R Z5360 u56 56),Z1082,Z1082⟩,⟨Z2146,Z6830,Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R (R Z7252 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4724 u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1297 26),Z6008,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u48 Z2352 48),(R Z6949 u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,Z7445,Z3322,Z3322⟩⟩,⟨⟨Z688,(R (R Z4881 u8 8) u39 39),Z688,Z688⟩,⟨(R Z1496 u95 95),(R Z6364 u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2633 113),Z7069,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3668,(R Z7575 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z940,Z5075,Z940,Z940⟩,⟨(R u36 Z1828 36),(R Z6717 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2947 113),(R Z7170 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z4028 u8 8),(R (R Z7724 u44 44) u116 116),(R Z4028 u8 8),(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4348,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1110,Z5436,Z1110,Z1110⟩,⟨Z2175,(R (R Z6875 u44 44) u116 116),Z2175,Z2175⟩,⟨Z3209,(R (R Z7285 u44 44) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),(R Z4752 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z6112,Z1362,Z1362⟩,⟨Z2393,(R Z6979 u116 116),Z2393,Z2393⟩,⟨Z3452,(R Z7491 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z711,(R Z4916 u76 76),Z711,Z711⟩,⟨(R u96 Z1530 96),Z6448,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2739 113),(R Z7094 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3764,(R Z7623 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z972,(R Z5170 u39 39),Z972,Z972⟩,⟨(R u102 Z1958 102),(R Z6749 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3005,(R Z7191 u82 82),Z3005,Z3005⟩,⟨(R Z4076 u76 76),(R Z7759 u44 44),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R Z7833 u44 44),(R u65 Z27 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5221,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2083,Z6782,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z7215 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z275,Z4488,Z275,Z275⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5690 u56 56),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2223,(R Z6904 u82 82),Z2223,Z2223⟩,⟨(R u63 Z3233 63),(R Z7395 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4783 u8 8),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,(R Z6196 u82 82),Z1402,Z1402⟩,⟨(R u113 Z2533 113),(R (R Z7028 u44 44) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3539,(R Z7521 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z744 79),(R Z4964 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6568,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2795 102),Z7119,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3868,(R Z7655 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4226,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,Z5312,Z1064,Z1064⟩,⟨Z2125,Z6807,Z2125,Z2125⟩,⟨(R Z3119 u116 116),(R Z7236 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z328 79),Z4656,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R Z5860 u56 56),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z6934,Z2300,Z2300⟩,⟨(R u63 Z3265 63),Z7422,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4831 u8 8),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,Z6280,Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R Z7049 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3593,(R (R Z7557 u44 44) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5048 u56 56) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R (R Z6680 u44 44) u116 116),Z1809,Z1809⟩,⟨(R (R Z2906 u104 104) u116 116),Z7144,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨(R Z3982 u8 8),(R Z7694 u116 116),(R Z3982 u8 8),(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4296,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1086,(R Z5395 u39 39),Z1086,Z1086⟩,⟨Z2156,Z6838,Z2156,Z2156⟩,⟨Z3177,(R Z7257 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z406,(R (R Z4733 u8 8) u76 76),Z406,Z406⟩,⟨(R u26 Z1301 26),Z6028,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u48 Z2360 48),(R Z6955 u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3326,(R Z7458 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z692,(R Z4887 u8 8),Z692,Z692⟩,⟨(R u26 Z1505 26),(R (R Z6384 u44 44) u88 88),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2645 u116 116),(R Z7077 u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3716,(R Z7583 u44 44),Z3716,Z3716⟩⟩,⟨⟨Z950,(R Z5085 u56 56),Z950,Z950⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6731 u82 82),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2961,(R (R Z7174 u82 82) u88 88),Z2961,Z2961⟩,⟨(R Z4044 u8 8),(R Z7730 u116 116),(R Z4044 u8 8),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4360 u56 56),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5481 u39 39),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2179,(R Z6881 u116 116),Z2179,Z2179⟩,⟨Z3213,(R Z7289 u82 82),Z3213,Z3213⟩⟩,⟨⟨Z472,(R (R Z4760 u8 8) u39 39),Z472,Z472⟩,⟨Z1369,Z6128,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6983,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R Z7499 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z716,(R Z4921 u76 76),Z716,Z716⟩,⟨(R u96 Z1540 96),Z6464,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2750,Z7098,Z2750,Z2750⟩,⟨Z3794,(R Z7627 u116 116),Z3794,Z3794⟩⟩,⟨⟨Z976,Z5176,Z976,Z976⟩,⟨(R u102 Z1968 102),(R Z6753 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3014 u90 90),(R (R Z7197 u44 44) u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨(R Z4098 u76 76),(R Z7766 u116 116),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4114 u76 76),Z7786,(R u1 Z8 1)⟩,⟨Z981,Z5186,Z981,Z981⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6760 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z3024 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4422,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,(R Z5496 u56 56),Z1130,Z1130⟩,⟨Z2184,Z6888,Z2184,Z2184⟩,⟨Z3219,(R (R Z7317 u88 88) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z503,(R Z4767 u8 8),Z503,Z503⟩,⟨Z1381,(R Z6152 u44 44),Z1381,Z1381⟩,⟨(R u49 Z2514 49),(R Z6989 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,(R (R Z7509 u88 88) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z721,(R Z4936 u76 76),Z721,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6500,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2778 u38 38),Z7107,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3823,Z7633,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R Z7850 u116 116),(R u65 Z32 65)⟩,⟨Z1023,(R Z5291 u39 39),Z1023,Z1023⟩,⟨Z2107,Z6791,Z2107,Z2107⟩,⟨(R Z3095 u44 44),(R Z7223 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z284,Z4512,Z284,Z284⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z5822 u39 39),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2237,(R Z6909 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3249 127),(R Z7401 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4792 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1410 26),(R Z6220 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2538 113),(R Z7037 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3550,(R Z7529 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5029 u39 39) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6592 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,Z7126,Z2806,Z2806⟩,⟨Z3878,Z7677,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,Z5326,Z1075,Z1075⟩,⟨Z2135,Z6817,Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R Z7242 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4684 u56 56),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),Z5960,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2343,(R Z6941 u44 44),Z2343,Z2343⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7434,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4842 u8 8),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R Z6332 u44 44),Z1481,Z1481⟩,⟨(R u113 Z2575 113),Z7055,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3632,(R Z7562 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5058,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),Z6700,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7162,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨(R Z3992 u8 8),Z7703,(R Z3992 u8 8),(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4310,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1091,Z5402,Z1091,Z1091⟩,⟨Z2168,Z6847,Z2168,Z2168⟩,⟨Z3197,(R Z7264 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4739 u8 8) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1306 26),Z6064,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u102 Z2379 102),(R Z6966 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3378,(R Z7481 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z702,(R (R Z4901 u8 8) u56 56),Z702,Z702⟩,⟨Z1510,Z6404,Z1510,Z1510⟩,⟨(R u49 Z2707 49),(R Z7084 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3746,(R Z7594 u116 116),Z3746,Z3746⟩⟩,⟨⟨Z964,Z5120,Z964,Z964⟩,⟨(R u102 Z1900 102),Z6738,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u26 Z2984 26),(R (R Z7183 u44 44) u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R Z4058 u76 76),Z7740,(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4122,Z7793,(R u65 Z20 65)⟩,⟨Z985,Z5195,Z985,Z985⟩,⟨Z2015,(R Z6765 u88 88),Z2015,Z2015⟩,⟨(R u127 Z3049 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4444,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,(R Z5507 u56 56),Z1153,Z1153⟩,⟨Z2188,Z6893,Z2188,Z2188⟩,⟨Z3223,(R Z7350 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4772 u8 8),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1390 u95 95),Z6168,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2526 113),Z6999,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,(R Z7513 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z727 15),(R Z4945 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1645 96),Z6536,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u102 Z2787 102),Z7112,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3854,Z7642,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4184,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1048,Z5297,Z1048,Z1048⟩,⟨Z2112,(R Z6796 u88 88),Z2112,Z2112⟩,⟨Z3101,(R Z7227 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4638 u39 39) u56 56),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R (R Z1208 u8 8) u32 32) u56 56),(R (R Z5835 u39 39) u56 56),(R (R (R Z1208 u8 8) u32 32) u56 56),(R (R (R Z1208 u8 8) u32 32) u56 56)⟩,⟨Z2271,(R (R Z6914 u82 82) u116 116),Z2271,Z2271⟩,⟨(R u127 Z3254 127),(R Z7407 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4798 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1429,Z6244,Z1429,Z1429⟩,⟨(R u49 Z2542 49),(R Z7041 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,(R (R Z7536 u88 88) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z758,(R (R Z5035 u39 39) u76 76),Z758,Z758⟩,⟨(R Z1737 u38 38),(R Z6612 u44 44),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2841 127),(R Z7134 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3882,(R Z7681 u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4256,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1079,Z5350,Z1079,Z1079⟩,⟨Z2143,(R Z6826 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R Z7246 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z380,Z4706,Z380,Z380⟩,⟨(R u26 Z1294 26),Z5992,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2348,(R Z6946 u88 88),Z2348,Z2348⟩,⟨Z3317,Z7442,Z3317,Z3317⟩⟩,⟨⟨Z669,(R Z4848 u8 8),Z669,Z669⟩,⟨Z1491,Z6348,Z1491,Z1491⟩,⟨(R u49 Z2598 49),(R Z7065 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3641,(R Z7566 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z887,(R Z5070 u56 56),Z887,Z887⟩,⟨(R u36 Z1822 36),Z6713,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2940 113),(R Z7166 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z4004 u8 8),(R Z7718 u44 44),(R Z4004 u8 8),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4322,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1095,(R Z5415 u56 56),Z1095,Z1095⟩,⟨Z2172,Z6854,Z2172,Z2172⟩,⟨Z3201,(R Z7282 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4749 u8 8) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1311 26),(R Z6092 u116 116),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u102 Z2383 102),Z6971,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3433,Z7488,Z3433,Z3433⟩⟩,⟨⟨Z708,(R Z4905 u76 76),Z708,Z708⟩,⟨Z1520,(R Z6432 u44 44),Z1520,Z1520⟩,⟨(R u113 Z2732 113),(R Z7091 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3760,Z7604,Z3760,Z3760⟩⟩,⟨⟨Z969,(R Z5135 u56 56),Z969,Z969⟩,⟨(R u102 Z1955 102),Z6746,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2997,(R (R Z7188 u82 82) u88 88),Z2997,Z2997⟩,⟨(R Z4070 u76 76),(R Z7754 u44 44),(R Z4070 u76 76),(R Z4070 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,Z7807,(R u65 Z24 65)⟩,⟨Z989,Z5206,Z989,Z989⟩,⟨(R Z2027 u104 104),(R Z6776 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4460 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1171,(R Z5635 u56 56),Z1171,Z1171⟩,⟨Z2217,(R Z6901 u82 82),Z2217,Z2217⟩,⟨Z3227,(R Z7367 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z518 15),(R Z4779 u8 8),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1396 26),(R Z6184 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2530 113),Z7015,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,(R Z7518 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4951 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6556,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2792,Z7116,Z2792,Z2792⟩,⟨Z3861,(R Z7649 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4202,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1057,Z5306,Z1057,Z1057⟩,⟨Z2119,(R (R Z6803 u88 88) u116 116),Z2119,Z2119⟩,⟨Z3113,(R (R Z7233 u44 44) u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u102 Z293 102),(R Z4646 u39 39),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1274,(R Z5844 u56 56),Z1274,Z1274⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6929 u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3260 127),Z7412,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4808 u8 8),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z6260,Z1452,Z1452⟩,⟨(R u49 Z2546 49),(R Z7045 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3579,(R Z7545 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z786 79),(R Z5040 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1762 u100 100),Z6660,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2850 127),Z7139,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨(R (R Z3976 u8 8) u76 76),Z7687,(R (R Z3976 u8 8) u76 76),(R (R Z3976 u8 8) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4284 u39 39),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1083,Z5361,Z1083,Z1083⟩,⟨Z2153,(R Z6834 u44 44),Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4726 u56 56),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R Z6012 u44 44),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2354,(R Z6950 u88 88),Z2354,Z2354⟩,⟨Z3323,(R Z7448 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z689,(R (R Z4882 u8 8) u39 39),Z689,Z689⟩,⟨(R Z1497 u95 95),(R Z6368 u88 88),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2634 113),Z7070,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3670,Z7576,Z3670,Z3670⟩⟩,⟨⟨Z941,(R Z5080 u39 39),Z941,Z941⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6720,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2953 113),(R Z7171 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4032 u8 8),(R Z7725 u44 44),(R Z4032 u8 8),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4350,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1111,(R Z5440 u56 56),Z1111,Z1111⟩,⟨Z2176,(R Z6877 u44 44),Z2176,Z2176⟩,⟨Z3210,(R (R Z7286 u44 44) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z455,(R Z4753 u8 8),Z455,Z455⟩,⟨Z1363,(R Z6116 u88 88),Z1363,Z1363⟩,⟨(R u102 Z2394 102),Z6980,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3454,(R (R Z7496 u44 44) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z713,(R (R Z4918 u56 56) u76 76),Z713,Z713⟩,⟨Z1534,Z6452,Z1534,Z1534⟩,⟨(R u113 Z2743 113),Z7095,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3765,(R (R Z7624 u44 44) u116 116),Z3765,Z3765⟩⟩,⟨⟨Z973,(R Z5171 u39 39),Z973,Z973⟩,⟨(R u102 Z1959 102),(R (R Z6750 u82 82) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3008,(R Z7192 u82 82),Z3008,Z3008⟩,⟨(R (R Z4092 u39 39) u76 76),(R (R Z7760 u44 44) u116 116),(R (R Z4092 u39 39) u76 76),(R (R Z4092 u39 39) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4144,(R Z7836 u44 44),(R u65 Z28 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5251,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2084,Z6783,Z2084,Z2084⟩,⟨Z3068,(R Z7216 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z276,Z4492,Z276,Z276⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5705 u56 56),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2224,(R Z6905 u82 82),Z2224,Z2224⟩,⟨(R u63 Z3237 63),(R Z7396 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4784 u8 8),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R Z6200 u82 82),Z1403,Z1403⟩,⟨(R u113 Z2534 113),(R Z7029 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3540,(R Z7522 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z746 79),(R Z4984 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2796 102),Z7120,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3873,(R Z7657 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4228,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,Z5314,Z1070,Z1070⟩,⟨Z2130,Z6808,Z2130,Z2130⟩,⟨(R Z3121 u116 116),(R Z7237 u82 82),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4664 u56 56),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z5866 u56 56),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2318 u47 47),Z6935,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7423,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4833 u8 8),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,Z6292,Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R (R Z7050 u82 82) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3594,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R Z6684 u44 44),Z1810,Z1810⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7147 u44 44),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨(R Z3984 u8 8),Z7695,(R Z3984 u8 8),(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4302 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1087,(R Z5396 u39 39),Z1087,Z1087⟩,⟨Z2163,Z6839,Z2163,Z2163⟩,⟨Z3185,(R (R Z7260 u44 44) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4734 u8 8) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1302 26),(R Z6036 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u48 Z2361 48),(R (R Z6956 u88 88) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3327,Z7459,Z3327,Z3327⟩⟩,⟨⟨Z693,(R Z4888 u8 8),Z693,Z693⟩,⟨(R u26 Z1506 26),(R Z6388 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u36 Z2667 36),Z7080,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3718,Z7584,Z3718,Z3718⟩⟩,⟨⟨Z951,Z5087,Z951,Z951⟩,⟨(R (R Z1893 u38 38) u39 39),(R Z6734 u88 88),(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨Z2965,(R Z7175 u82 82),Z2965,Z2965⟩,⟨(R Z4046 u8 8),Z7732,(R Z4046 u8 8),(R Z4046 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4362,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5485 u39 39) u56 56),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2180,(R Z6882 u116 116),Z2180,Z2180⟩,⟨Z3214,(R (R Z7290 u82 82) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u26 Z475 26),(R Z4761 u8 8),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1370,Z6132,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6984,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3463,(R Z7500 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z717,(R Z4930 u76 76),Z717,Z717⟩,⟨(R u96 Z1541 96),Z6472,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2753,(R Z7102 u44 44),Z2753,Z2753⟩,⟨Z3810,Z7629,Z3810,Z3810⟩⟩,⟨⟨Z977,Z5177,Z977,Z977⟩,⟨(R u102 Z1969 102),(R Z6754 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3015 u90 90),(R (R Z7199 u82 82) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z4100 u76 76),(R Z7767 u116 116),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33136 ok33136)
