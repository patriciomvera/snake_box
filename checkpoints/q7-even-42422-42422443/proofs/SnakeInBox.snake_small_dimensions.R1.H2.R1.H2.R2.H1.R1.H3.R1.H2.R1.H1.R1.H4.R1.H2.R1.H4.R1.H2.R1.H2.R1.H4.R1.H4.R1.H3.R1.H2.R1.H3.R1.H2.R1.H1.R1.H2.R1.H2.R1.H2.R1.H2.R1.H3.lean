import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s21345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495825432) (lf 57349) (lf 57349)) (node (lf 3825639445) (lf 6789032397843495747592) (lf 3825639445) (lf 3825639445)) (node (lf 1925283) (lf 1044942872669356092) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 10403029131) (lf 98963563216948) (lf 10403029131) (lf 10403029131)) (node (lf 138001260109995) (lf 909801898767892488) (lf 138001260109995) (lf 138001260109995)) (lf 1990771) (lf 3375485)) (node (node (lf 12282159251) (lf 1117012562409111616) (lf 12282159251) (lf 12282159251)) (node (lf 99740291179273090748661770) (lf 9002776801278559600660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 141303956283577) (lf 136352529055820)) (node (node (lf 4362346513) (lf 882786897200971796) (lf 4362346513) (lf 4362346513)) (node (lf 135254360342678) (lf 9003056034351061729318) (lf 135254360342678) (lf 135254360342678)) (lf 3187075) (lf 138546787123216))) (node (node (node (lf 1204363) (lf 837755297832845340) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 9002677715489687502856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443547845) (lf 8117477227315245695044) (lf 16443547845) (lf 16443547845)) (lf 3490125)) (node (node (lf 10537246853) (lf 9150566944242804670516) (lf 10537246853) (lf 10537246853)) (node (lf 11658900736126696767540) (lf 8560036924712169029644) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 16309182643) (lf 117660831105040)) (node (node (lf 12550643867) (lf 1135043453861691468) (lf 12550643867) (lf 12550643867)) (node (lf 59928551661581) (lf 945837291111677972) (lf 59928551661581) (lf 59928551661581)) (lf 16846315739) (lf 138551552344148)) (node (node (lf 860217) (lf 882803389875388466) (lf 860217) (lf 860217)) (node (lf 138003542139091) (lf 1098976173398392882) (lf 138003542139091) (lf 138003542139091)) (lf 3490065) (lf 981870486713761816))) (node (node (node (lf 565253) (lf 85769423781916) (lf 565253) (lf 565253)) (node (lf 35737953558581) (lf 7231925392399170682888) (lf 35737953558581) (lf 35737953558581)) (node (lf 7584161895) (lf 8560235114981610897478) (lf 7584161895) (lf 7584161895)) (lf 3359067)) (node (node (lf 10134659219) (lf 1135009369000771642) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 1044912086343712780) (lf 1663171) (lf 1663171)) (lf 139104933028021) (lf 136352529055768)) (node (node (lf 85837127663780156267462668) (lf 1135043453861691504) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1089990970954113218) (lf 945837292856688660) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 114852675792886373586534460) (lf 5100470288)) (node (node (lf 1400999) (lf 134148203995196) (lf 1400999) (lf 1400999)) (node (lf 68725718556701) (lf 1098976173398786098) (lf 68725718556701) (lf 68725718556701)) (lf 3473695) (lf 100061195714584))) (node (node (node (lf 13355835527) (lf 819754093328646196) (lf 13355835527) (lf 13355835527)) (node (lf 4362543129) (lf 882780298319200264) (lf 4362543129) (lf 4362543129)) (node (lf 68727060930661) (lf 1098993765584830546) (lf 68727060930661) (lf 68727060930661)) (lf 3244397)) (node (node (lf 83418980732527781374738436) (lf 136347495530560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15503909063) (lf 945832894810177548) (lf 15503909063) (lf 15503909063)) (lf 16577880279) (lf 102265521045562)) (node (node (lf 270351) (lf 801717705861644300) (lf 270351) (lf 270351)) (node (lf 7852499029) (lf 828753598149492774) (lf 7852499029) (lf 7852499029)) (lf 2105583) (lf 98961147199504)) (node (node (lf 102816619585683) (lf 1044946171204460618) (lf 102816619585683) (lf 102816619585683)) (node (lf 942181) (lf 891813888537444408) (lf 942181) (lf 942181)) (lf 3277107) (lf 5235114008)))) (node (node (node (node (lf 155655) (lf 810733699129049116) (lf 155655) (lf 155655)) (node (lf 64325524299797) (lf 7748263089678137262088) (lf 64325524299797) (lf 64325524299797)) (node (lf 1876069) (lf 990902974870536252) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 13624270987) (lf 98961684267060) (lf 13624270987) (lf 13624270987)) (node (lf 137451504222362) (lf 9003056017858387312648) (lf 137451504222362) (lf 137451504222362)) (lf 7986896979) (lf 3506557)) (node (node (lf 14429905047) (lf 1135043453861691456) (lf 14429905047) (lf 14429905047)) (node (lf 128657491845314) (lf 8560090972305744085012) (lf 128657491845314) (lf 128657491845314)) (lf 1153058410315284664) (lf 117660831105102)) (node (node (lf 1466531) (lf 990873288258060308) (lf 1466531) (lf 1466531)) (node (lf 5839167513) (lf 8560172049193664806954) (lf 5839167513) (lf 5839167513)) (lf 3318163) (lf 5637783568))) (node (node (node (lf 1597587) (lf 9150422815860589019164) (lf 1597587) (lf 1597587)) (node (lf 135802102669491) (lf 7231871349203642138632) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986798663) (lf 8117513256112264724548) (lf 7986798663) (lf 7986798663)) (lf 3490127)) (node (node (lf 5301739535) (lf 837769590544482358) (lf 5301739535) (lf 5301739535)) (node (lf 516151) (lf 8560090967907697573900) (lf 516151) (lf 516151)) (lf 68727597867061) (lf 107212852920344)) (node (node (lf 12550627467) (lf 136347495596110) (lf 12550627467) (lf 12550627467)) (node (lf 61028197556295) (lf 7748515297854340235284) (lf 61028197556295) (lf 61028197556295)) (lf 16846119099) (lf 1135024766928781398)) (node (node (lf 163834346553387) (lf 909828286174543928) (lf 163834346553387) (lf 163834346553387)) (node (lf 1126020867820241098) (lf 8117450195821876772914) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3293461) (lf 819754091852234776))) (node (node (node (lf 10000375941) (lf 981870486714171420) (lf 10000375941) (lf 10000375941)) (node (lf 4362543159) (lf 8117369107938839773192) (lf 4362543159) (lf 4362543159)) (node (lf 16712016101) (lf 8560235117180634153034) (lf 16712016101) (lf 16712016101)) (lf 3178845)) (node (node (lf 12013723795) (lf 1135009369000869946) (lf 12013723795) (lf 12013723795)) (node (lf 11953868503918561476612) (lf 8117450174931155845132) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9298276040563618513076) (lf 963877533110681628)) (node (node (lf 121506572230797) (lf 74771019038728) (lf 121506572230797) (lf 121506572230797)) (node (lf 8929206034056095482002) (lf 9003001981259928535060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153060609606975708) (lf 119852807421968)) (node (node (lf 1958055) (lf 990899676537126980) (lf 1958055) (lf 1958055)) (node (lf 16980353243) (lf 945857082320977976) (lf 16980353243) (lf 16980353243)) (lf 3195173) (lf 102260219002904))) (node (node (node (lf 7305658333200028598407) (lf 837768491032854580) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 136901614297269) (lf 990866690986704904) (lf 136901614297269) (lf 136901614297269)) (lf 13429788191944845590604) (lf 3457393)) (node (node (lf 83418980840616371656237060) (lf 7516831808) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1630405) (lf 1044912086612508684) (lf 1630405) (lf 1630405)) (lf 16577650871) (lf 119859854393408)) (node (node (lf 1319067) (lf 891789698409218060) (lf 1319067) (lf 1319067)) (node (lf 7852433429) (lf 91266713354278) (lf 7852433429) (lf 7852433429)) (lf 140754267586798) (lf 1116991671687872528)) (node (node (lf 8929043885775664726162) (lf 1044950569250971730) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13060808272824844976194) (lf 8117513249515194957880) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3506491) (lf 7516815384)))) (node (node (node (node (lf 1138821) (lf 7896017197248293535772) (lf 1138821) (lf 1138821)) (node (lf 134702322573461) (lf 6567707497755597504520) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852630117) (lf 115455969345596) (lf 7852630117) (lf 7852630117)) (lf 3227975)) (node (node (lf 7453250302387237781643) (lf 98961684283444) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723839311931) (lf 7453151215494289850380) (lf 68723839311931) (lf 68723839311931)) (lf 16577896691) (lf 3408255)) (node (node (lf 3825410057) (lf 119852807913548) (lf 3825410057) (lf 3825410057)) (node (lf 51132458688581) (lf 7231952420594004721684) (lf 51132458688581) (lf 51132458688581)) (lf 2056315) (lf 138549404860494)) (node (node (lf 15503646887) (lf 909818390569893926) (lf 15503646887) (lf 15503646887)) (node (lf 189121772027928) (lf 1044928579286925354) (lf 189121772027928) (lf 189121772027928)) (lf 3326217) (lf 1117010363385823248))) (node (node (node (lf 1409359877) (lf 85767544635420) (lf 1409359877) (lf 1409359877)) (node (lf 100617327796375) (lf 747672312182259720) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638257831) (lf 8560280149878373056580) (lf 15638257831) (lf 15638257831)) (lf 3277139)) (node (node (lf 1224988445433233416) (lf 1116992771199696950) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11806492703664705601568) (lf 7231952416195958210572) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 112434676557187077582258228) (lf 10939367448)) (node (node (lf 1286173) (lf 1135026961187029070) (lf 1286173) (lf 1286173)) (node (lf 50033618231379) (lf 9002893894868871446548) (lf 50033618231379) (lf 50033618231379)) (lf 68727329366109) (lf 136352529055856)) (node (node (lf 1400971) (lf 101162318291000) (lf 1400971) (lf 1400971)) (node (lf 1126020317460381850) (lf 8560181060790966075442) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375389) (lf 98961281417240))) (node (node (node (lf 1105927) (lf 981870486714220572) (lf 1105927) (lf 1105927)) (node (lf 8120639543) (lf 828737102253850632) (lf 8120639543) (lf 8120639543)) (node (lf 7181262891) (lf 1044946171472969802) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 14161436819) (lf 9150566947541339553850) (lf 14161436819) (lf 14161436819)) (node (lf 125357547602052) (lf 8560181039900245147660) (lf 125357547602052) (lf 125357547602052)) (lf 1135043461982748852) (lf 98966985769012)) (node (node (lf 121506572181645) (lf 909801897895477256) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704933397) (lf 8560054953404329705510) (lf 5704933397) (lf 5704933397)) (lf 1056891) (lf 810733698323546128)) (node (node (lf 1466419) (lf 909835982755938374) (lf 1466419) (lf 1466419)) (node (lf 138553297944732) (lf 1098979471933276216) (lf 138553297944732) (lf 138553297944732)) (lf 3326245) (lf 5100797976))) (node (node (node (lf 9739988966106397196292) (lf 7896044232040197341236) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136351858475188) (lf 7453367386077380771848) (lf 136351858475188) (lf 136351858475188)) (lf 1958119) (lf 3178869)) (node (node (lf 85771907383428) (lf 119852807913536) (lf 85771907383428) (lf 85771907383428)) (node (lf 1908933) (lf 747678906030800916) (lf 1908933) (lf 1908933)) (lf 8121131113) (lf 138551552344128)) (node (node (lf 1269903) (lf 990868890211549196) (lf 1269903) (lf 1269903)) (node (lf 64327135043605) (lf 882796793678037030) (lf 64327135043605) (lf 64327135043605)) (lf 8658067521) (lf 1135009369000722448)) (node (node (lf 3825639475) (lf 120953527591004) (lf 3825639475) (lf 3825639475)) (node (lf 1876163) (lf 990893080339775544) (lf 1876163) (lf 1876163)) (lf 3350935) (lf 117653516173336)))) (node (node (node (node (lf 1138823) (lf 819740898383806492) (lf 1138823) (lf 1138823)) (node (lf 1098979476296319124) (lf 7453151213295266594824) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 958565) (lf 127550597431356) (lf 958565) (lf 958565)) (lf 3162443)) (node (node (lf 42333143965709) (lf 963869282075836468) (lf 42333143965709) (lf 42333143965709)) (node (lf 35738221977629) (lf 666609717912698892) (lf 35738221977629) (lf 35738221977629)) (lf 16577880275) (lf 13086425104)) (node (node (lf 3959644179) (lf 1117010363385823308) (lf 3959644179) (lf 3959644179)) (node (lf 51132458688525) (lf 8560117993903508357140) (lf 51132458688525) (lf 51132458688525)) (lf 16980599027) (lf 119859854393428)) (node (node (lf 860199) (lf 1098969576328912934) (lf 860199) (lf 860199)) (node (lf 104576584825608357357961290) (lf 8560118010396182773810) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326221) (lf 85766202163224))) (node (node (node (lf 106501) (lf 1116978477548437532) (lf 106501) (lf 106501)) (node (lf 1107986675685277846) (lf 7231889363602151653384) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16577781927) (lf 9003056050843736145988) (lf 16577781927) (lf 16577781927)) (lf 3211609)) (node (node (lf 1204243) (lf 963872580610555962) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 8560117989505461846028) (lf 614467) (lf 614467)) (lf 139104933028083) (lf 117658683621400)) (node (node (lf 51131384569869) (lf 138546787516500) (lf 51131384569869) (lf 51131384569869)) (node (lf 102158438020455122562727954) (lf 8560199058696801173524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 114852675792889672658419804) (lf 98959536357392)) (node (node (lf 15771984011) (lf 115455096930364) (lf 15771984011) (lf 15771984011)) (node (lf 68725718605901) (lf 8560280139982768406578) (lf 68725718605901) (lf 68725718605901)) (lf 3490077) (lf 1116991671687872536))) (node (node (node (lf 10134560903) (lf 9150548916650155622428) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023605) (lf 8117396129536604045320) (lf 66524816023605) (lf 66524816023605)) (node (lf 16846250155) (lf 990907373990936658) (lf 16846250155) (lf 16846250155)) (lf 3342691)) (node (node (lf 46731190542357) (lf 5637767232) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027664488512300269574) (lf 909804097791148044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712130803) (lf 107214598209590)) (node (node (lf 990879889489084556) (lf 74774039224328) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 64327135158341) (lf 828753594928267302) (lf 64327135158341) (lf 64327135158341)) (lf 974959) (lf 85767544340496)) (node (node (lf 102816619602099) (lf 108858899685446) (lf 102816619602099) (lf 102816619602099)) (node (lf 2105565) (lf 8560172056890246201400) (lf 2105565) (lf 2105565)) (lf 3309867) (lf 119852807749656))) (node (node (node (lf 5033271307) (lf 98961147297844) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 9002893888271801679880) (lf 33539064487979) (lf 33539064487979)) (lf 1657386792662171752) (lf 3449251)) (node (node (lf 98966516703364) (lf 117655261069376) (lf 98966516703364) (lf 98966516703364)) (node (lf 1663051) (lf 8560036929110215540756) (lf 1663051) (lf 1663051)) (lf 136905775554793) (lf 117660831105100)) (node (node (lf 2214830097) (lf 1098955282677751820) (lf 2214830097) (lf 2214830097)) (node (lf 118211661586583) (lf 8560199068592405823526) (lf 118211661586583) (lf 118211661586583)) (lf 17249050873) (lf 117653516058640)) (node (node (lf 3557187605) (lf 134148204101727) (lf 3557187605) (lf 3557187605)) (node (lf 1892547) (lf 1098979471933669432) (lf 1892547) (lf 1892547)) (lf 3473729) (lf 138546787287064))))) (node (node (node (node (node (lf 90117) (lf 1135043453861691416) (lf 90117) (lf 90117)) (node (lf 7852204085) (lf 630578718649188360) (lf 7852204085) (lf 7852204085)) (node (lf 1990851) (lf 107759387836476) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 11476770955) (lf 1116991671687970868) (lf 11476770955) (lf 11476770955)) (node (lf 102816283967642) (lf 9002956938666584981512) (lf 102816283967642) (lf 102816283967642)) (lf 8255348851) (lf 3391869)) (node (node (lf 14429642899) (lf 1135026961187029056) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233316286277107722) (lf 6789203541226405904404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 136905641238713) (lf 138549404860492)) (node (node (lf 1319069) (lf 891794096455729172) (lf 1319069) (lf 1319069)) (node (lf 135254360244374) (lf 7231925411090868355114) (lf 135254360244374) (lf 135254360244374)) (lf 3219847) (lf 5637767184))) (node (node (node (lf 1335435) (lf 837755298235498524) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407757334) (lf 6272640657369000624136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155989721284) (lf 8560199085085080240196) (lf 134155989721284) (lf 134155989721284)) (lf 3359055)) (node (node (lf 85771370446980) (lf 1116991671688364084) (lf 85771370446980) (lf 85771370446980)) (node (lf 11658900734477227950108) (lf 8560054939110678544396) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 2007157) (lf 10939662352)) (node (node (lf 14698127515) (lf 117653516222542) (lf 14698127515) (lf 14698127515)) (node (lf 59929625468941) (lf 1044916484390223892) (lf 59929625468941) (lf 59929625468941)) (lf 16846315707) (lf 981902379597906006)) (node (node (lf 860169) (lf 891810589130145842) (lf 860169) (lf 860169)) (node (lf 138003542139083) (lf 7305793456577180106802) (lf 138003542139083) (lf 138003542139083)) (lf 3522833) (lf 85769423388696))) (node (node (node (lf 9463472261) (lf 1116978477548535836) (lf 9463472261) (lf 9463472261)) (node (lf 3825655861) (lf 7305712368694143107080) (lf 3825655861) (lf 3825655861)) (node (lf 8121098345) (lf 8560280150977884684358) (lf 8121098345) (lf 8121098345)) (lf 3391835)) (node (node (lf 10403094675) (lf 102260219150394) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 76973062193164) (lf 1728707) (lf 1728707)) (lf 136905641205941) (lf 138549404860440)) (node (node (lf 85837127663781805736230924) (lf 630578720997998600) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 981902380672499858) (lf 9002956945263654748180) (lf 981902380672499858) (lf 981902380672499858)) (lf 139105067245789) (lf 5234688016)) (node (node (lf 1400975) (lf 891820484734795844) (lf 1400975) (lf 1400975)) (node (lf 68725718491165) (lf 882806686598266936) (lf 68725718491165) (lf 68725718491165)) (lf 3490079) (lf 1116992771199516696))) (node (node (node (lf 11208417415) (lf 819754093865517108) (lf 11208417415) (lf 11208417415)) (node (lf 8120705081) (lf 891787497708158984) (lf 8120705081) (lf 8120705081)) (node (lf 68727060930637) (lf 9003056064037875679324) (lf 68727060930637) (lf 68727060930637)) (lf 3285391)) (node (node (lf 83418980840616371656237074) (lf 138546787221568) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 14430036103) (lf 9002956940865608237068) (lf 14430036103) (lf 14430036103)) (lf 16577880247) (lf 10939367488)) (node (node (lf 221199) (lf 828739303625916428) (lf 221199) (lf 221199)) (node (lf 6241820693) (lf 9002839861568947552294) (lf 6241820693) (lf 6241820693)) (lf 2056439) (lf 98961281417232)) (node (node (lf 133603213631667) (lf 111057922941002) (lf 133603213631667) (lf 133603213631667)) (node (lf 876647) (lf 8117477220718175928376) (lf 876647) (lf 876647)) (lf 3424567) (lf 5637767192)))) (node (node (node (node (lf 155659) (lf 810733699934355484) (lf 155659) (lf 155659)) (node (lf 7852171285) (lf 8559919828922833928200) (lf 7852171285) (lf 7852171285)) (node (lf 7852597349) (lf 1044946171204288572) (lf 7852597349) (lf 7852597349)) (lf 3342661)) (node (node (lf 11476885643) (lf 98963563315252) (lf 11476885643) (lf 11476885643)) (node (lf 1126002723126591642) (lf 6124985642184786214924) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7986896947) (lf 3539325)) (node (node (lf 963870385950048390) (lf 5637783628) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 119860392116362) (lf 801722104780570644) (lf 119860392116362) (lf 119860392116362)) (lf 1121531563521933496) (lf 10939662414)) (node (node (lf 160535408967684) (lf 1044916484390510612) (lf 160535408967684) (lf 160535408967684)) (node (lf 8120885273) (lf 8560181056392919564330) (lf 8120885273) (lf 8120885273)) (lf 3326211) (lf 117653516222480))) (node (node (node (lf 7158066364012550996100) (lf 9297996768450533867548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107859607) (lf 7453232278088559411208) (lf 101717107859607) (lf 101717107859607)) (node (lf 6912794663) (lf 8560235113882099269700) (lf 6912794663) (lf 6912794663)) (lf 3539279)) (node (node (lf 1171595) (lf 100060658925622) (lf 1171595) (lf 1171595)) (node (lf 11806208975238779568160) (lf 801717706734059532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 68727329169461) (lf 107214597963800)) (node (node (lf 14698111115) (lf 138546787287118) (lf 14698111115) (lf 14698111115)) (node (lf 12322920488879339945998) (lf 8117450179329202356244) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9298289549712696230074) (lf 119859854573658)) (node (node (lf 163834346430474) (lf 945857083193573432) (lf 163834346430474) (lf 163834346430474)) (node (lf 990912328639266970) (lf 8560172053591711318066) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326229) (lf 837768490630152216))) (node (node (node (lf 13221601413) (lf 85769423798300) (lf 13221601413) (lf 13221601413)) (node (lf 35737953558553) (lf 8560090965708674318344) (lf 35737953558553) (lf 35737953558553)) (node (lf 136355080093924) (lf 945866979670638666) (lf 136355080093924) (lf 136355080093924)) (lf 3244381)) (node (node (lf 14161207443) (lf 1135009369000886330) (lf 14161207443) (lf 14161207443)) (node (lf 11953940561512599404548) (lf 8560172032700990390284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1135043461982863540) (lf 1116999920441557020)) (node (node (lf 88521223348365) (lf 74773166522376) (lf 88521223348365) (lf 88521223348365)) (node (lf 6241820755) (lf 1044916484659019796) (lf 6241820755) (lf 6241820755)) (lf 140754468946140) (lf 7516389392)) (node (node (lf 1958031) (lf 1044942872669577284) (lf 1958031) (lf 1958031)) (node (lf 14832853149) (lf 990893079265771576) (lf 14832853149) (lf 14832853149)) (lf 3227941) (lf 981886979388424216))) (node (node (node (lf 1122313) (lf 837768491838160948) (lf 1122313) (lf 1122313)) (node (lf 12416630964) (lf 1044909887320457224) (lf 12416630964) (lf 12416630964)) (lf 1957999) (lf 3482023)) (node (node (lf 99516339626131) (lf 136347495546944) (lf 99516339626131) (lf 99516339626131)) (node (lf 15637995717) (lf 9003056020057410568204) (lf 15637995717) (lf 15637995717)) (lf 9150697582724241866934) (lf 10939662400)) (node (node (lf 1319063) (lf 909804095509356556) (lf 1319063) (lf 1319063)) (node (lf 64327672045637) (lf 1098969576328626214) (lf 64327672045637) (lf 64327672045637)) (lf 2105473) (lf 1135006070465789968)) (node (node (lf 8929061900174174208146) (lf 115455969452114) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892581) (lf 8560235107285029503032) (lf 1892581) (lf 1892581)) (lf 3178813) (lf 136347495530520)))) (node (node (node (node (lf 1204357) (lf 810733702350274588) (lf 1204357) (lf 1204357)) (node (lf 134702591025301) (lf 6789068426640514777096) (lf 134702591025301) (lf 134702591025301)) (node (lf 7315693637) (lf 1098993765584617532) (lf 7315693637) (lf 7315693637)) (lf 3260743)) (node (node (lf 1155085) (lf 98963563331636) (lf 1155085) (lf 1155085)) (node (lf 33539064504349) (lf 7748299120674179547148) (lf 33539064504349) (lf 33539064504349)) (lf 16846332147) (lf 3473791)) (node (node (lf 84626873552489231146975240) (lf 7516880972) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 59928551710789) (lf 7453313349478921994260) (lf 59928551710789) (lf 59928551710789)) (lf 8389615707) (lf 138551552344142)) (node (node (lf 1035927981061849222) (lf 945847187588923430) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1549304248285167640) (lf 9003056036550084984874) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3178765) (lf 810733698323546136))) (node (node (node (lf 73733) (lf 963856087936139292) (lf 73733) (lf 73733)) (node (lf 135801968320663) (lf 9002758780282980319240) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040911047) (lf 990899677409542212) (lf 16040911047) (lf 16040911047)) (lf 3293523)) (node (node (lf 1224996691971784716) (lf 102259682181178) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11806492703664705568800) (lf 7453313345080875483148) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 112434528969722038816768052) (lf 13086851096)) (node (node (lf 33537050976269) (lf 117655261069396) (lf 33537050976269) (lf 33537050976269)) (node (lf 102158438020456222141603906) (lf 8560181044298291658772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 68727329366077) (lf 138549404860528)) (node (node (lf 1925291) (lf 1098979471933562936) (lf 1925291) (lf 1925291)) (node (lf 1810525) (lf 8560199075189475590194) (lf 1810525) (lf 1810525)) (lf 3391773) (lf 98961684070424))) (node (node (node (lf 4764803079) (lf 85769423847452) (lf 4764803079) (lf 4764803079)) (node (lf 66524279136281) (lf 7231952413996934955016) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040943819) (lf 9003056054142271029322) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1135009369001164858) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630279) (lf 7748542315054057996300) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 1135006073083625524)) (node (node (lf 720662262378037388) (lf 945830694914506760) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 51132995625029) (lf 801731997163995174) (lf 51132995625029) (lf 51132995625029)) (lf 1056879) (lf 837755296490422288)) (node (node (lf 32439284441139) (lf 945864779774967878) (lf 32439284441139) (lf 32439284441139)) (node (lf 778331) (lf 7453367412465659838520) (lf 778331) (lf 778331)) (lf 3162411) (lf 5235015704))) (node (node (node (lf 9195012228) (lf 837768494254080052) (lf 9195012228) (lf 9195012228)) (node (lf 16644513974) (lf 7748515291257270468616) (lf 16644513974) (lf 16644513974)) (lf 62129856946281) (lf 3277173)) (node (node (lf 98966516703378) (lf 7516880960) (lf 98966516703378) (lf 98966516703378)) (node (lf 1613961) (lf 7231871355800711905300) (lf 1613961) (lf 1613961)) (lf 8121131065) (lf 10939383884)) (node (node (lf 1237135) (lf 1044912086343737356) (lf 1237135) (lf 1237135)) (node (lf 1761367) (lf 9002893904764476096550) (lf 1761367) (lf 1761367)) (lf 8658034801) (lf 5100797968)) (node (node (lf 64325255864371) (lf 1098999263142862940) (lf 64325255864371) (lf 64325255864371)) (node (lf 1876131) (lf 9003002001051137835064) (lf 1876131) (lf 1876131)) (lf 3375425) (lf 136347495546904)))) (node (node (node (node (lf 1204359) (lf 819740899725983772) (lf 1204359) (lf 1204359)) (node (lf 134152566751380) (lf 7748299118475156291592) (lf 134152566751380) (lf 134152566751380)) (node (lf 827461) (lf 1099005860212703292) (lf 827461) (lf 827461)) (lf 3195211)) (node (node (lf 9887797105876965343236) (lf 981883680853753908) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723839311925) (lf 9002677717688710758412) (lf 68723839311925) (lf 68723839311925)) (lf 16577880243) (lf 13086752784)) (node (node (lf 6107389979) (lf 1135026961187029068) (lf 6107389979) (lf 6107389979)) (node (lf 59928551710733) (lf 828743702544842772) (lf 59928551710733) (lf 59928551710733)) (lf 16980599019) (lf 13087146068)) (node (node (lf 3825524745) (lf 882798991828877354) (lf 3825524745) (lf 3825524745)) (node (lf 104576584825608357357961242) (lf 9002839868166017318962) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375377) (lf 85767007469592))) (node (node (node (lf 4630618117) (lf 1134992876326354972) (lf 4630618117) (lf 4630618117)) (node (lf 1107986675685179542) (lf 8560054936911655288840) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15503777959) (lf 1098986069003436100) (lf 15503777959) (lf 15503777959)) (lf 3227993)) (node (node (lf 3422724115) (lf 981886979388473402) (lf 3422724115) (lf 3422724115)) (node (lf 680003) (lf 828739304498331660) (lf 680003) (lf 680003)) (lf 136905641320629) (lf 117660831105048)) (node (node (lf 85837127537679366701088780) (lf 1135043453861691476) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 102158438020456222074355730) (lf 909808495837659156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 114852675792889672658419772) (lf 100059182202896)) (node (node (lf 15771984011) (lf 120952655151164) (lf 15771984011) (lf 15771984011)) (node (lf 51133398229021) (lf 9003001997752602951730) (lf 51133398229021) (lf 51133398229021)) (lf 3522845) (lf 1135006070465789976))) (node (node (node (lf 11208302727) (lf 1134992876326748188) (lf 11208302727) (lf 11208302727)) (node (lf 3825639449) (lf 8560117987306438590472) (lf 3825639449) (lf 3825639449)) (node (lf 15772246187) (lf 9003002015344788996178) (lf 15772246187) (lf 15772246187)) (lf 3178857)) (node (node (lf 46732801155093) (lf 117653516156992) (lf 46732801155093) (lf 46732801155093)) (node (lf 12027736546106338197510) (lf 9002920912068589207564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712130791) (lf 1116999922186387510)) (node (node (lf 990878240020267148) (lf 1098953083654496264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734814781461) (lf 7231952430489609371686) (lf 46734814781461) (lf 46734814781461)) (lf 115457138689183988937637950) (lf 1134992876326060048)) (node (node (lf 100617462112403) (lf 1098987168514957382) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810593) (lf 882806689282687032) (lf 1810593) (lf 1810593)) (lf 3326251) (lf 7516717080))) (node (node (node (lf 2885902347) (lf 98961281515572) (lf 2885902347) (lf 2885902347)) (node (lf 94905178124558541550665754) (lf 8560181037701221892104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1657395039200723052) (lf 3539321)) (node (node (lf 1237015) (lf 1117010363385823296) (lf 1237015) (lf 1237015)) (node (lf 50033081294923) (lf 9002758786880050085908) (lf 50033081294923) (lf 50033081294923)) (lf 136905775554745) (lf 119857706909772)) (node (node (lf 4362346525) (lf 747678908379611156) (lf 4362346525) (lf 4362346525)) (node (lf 135804116066455) (lf 8560235097389424853030) (lf 135804116066455) (lf 135804116066455)) (lf 2105597) (lf 119852807749648)) (node (node (lf 7852171315) (lf 5460866824533992112136) (lf 7852171315) (lf 7852171315)) (node (lf 1892515) (lf 909834881834975292) (lf 1892515) (lf 1892515)) (lf 3506497) (lf 117655261069336))))) (node (node (node (node (node (lf 155653) (lf 6715425576528734748700) (lf 155653) (lf 155653)) (node (lf 4094074901) (lf 7231754255613330292744) (lf 4094074901) (lf 4094074901)) (node (lf 1990819) (lf 1098986069003108412) (lf 1990819) (lf 1990819)) (lf 3227973)) (node (node (lf 13624254603) (lf 1135006070465888308) (lf 13624254603) (lf 13624254603)) (node (lf 137451504287914) (lf 8560280116893024223240) (lf 137451504287914) (lf 137451504287914)) (lf 7852679251) (lf 3416479)) (node (node (lf 12282159239) (lf 136347495825472) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385788735498) (lf 801722101559345172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 141303956185273) (lf 10939433038)) (node (node (lf 1368227) (lf 909808494965243924) (lf 1368227) (lf 1368227)) (node (lf 1108003719927611542) (lf 9002812842170206535722) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3285391) (lf 7516815376))) (node (node (node (lf 1597579) (lf 7896044218846057807900) (lf 1597579) (lf 1597579)) (node (lf 101717107957927) (lf 6789149491433807593480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892455) (lf 909834884116725828) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 1171471) (lf 1135006070466281524) (lf 1171471) (lf 1171471)) (node (lf 532543) (lf 801717703512834060) (lf 532543) (lf 532543)) (lf 68727597867109) (lf 136352529055760)) (node (node (lf 12550627475) (lf 119852807913550) (lf 12550627475) (lf 12550627475)) (node (lf 12249052438445024641036) (lf 1098959680723976212) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16846250203) (lf 117660831318102)) (node (node (lf 1400875) (lf 882806688410271800) (lf 1400875) (lf 1400875)) (node (lf 121510733373595) (lf 7453367409167124955186) (lf 121510733373595) (lf 121510733373595)) (lf 3178773) (lf 1116978477548142616))) (node (node (node (lf 10000343173) (lf 1134992876326453276) (lf 10000343173) (lf 10000343173)) (node (lf 31339772813337) (lf 7453286321284087955464) (lf 31339772813337) (lf 31339772813337)) (node (lf 13282196226605860044900) (lf 1044943972449714246) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473755)) (node (node (lf 12013707411) (lf 102262098198586) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 7453367388276404027404) (lf 1613893) (lf 1613893)) (lf 139104664461493) (lf 138551552344088)) (node (node (lf 86322065875085) (lf 666607518017028104) (lf 86322065875085) (lf 86322065875085)) (node (lf 1089988771729391762) (lf 8560280123490093989908) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141304224719069) (lf 5637341200)) (node (node (lf 1958059) (lf 909834883244310596) (lf 1958059) (lf 1958059)) (node (lf 12839492372788973043788) (lf 891813885987225656) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3522847) (lf 102258876825624))) (node (node (node (lf 13355901063) (lf 9150404814656219037748) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023577) (lf 909801896486076424) (lf 66524816023577) (lf 66524816023577)) (node (lf 13429788193594314408036) (lf 1098999263142969436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375473)) (node (node (lf 83418980840614172431630340) (lf 5637783616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 127008023044231) (lf 8560280119092047478796) (lf 127008023044231) (lf 127008023044231)) (lf 16577781975) (lf 13086851136)) (node (node (lf 188431) (lf 76972189777932) (lf 188431) (lf 188431)) (node (lf 7852433477) (lf 882796790993616934) (lf 7852433477) (lf 7852433477)) (lf 2056431) (lf 98961684070416)) (node (node (lf 6863008549520194945170) (lf 1098989367538212938) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 942183) (lf 8560199078488010473528) (lf 942183) (lf 942183)) (lf 3506487) (lf 117653516156952)))) (node (node (node (node (lf 9518817189505810874372) (lf 810733700068573212) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 101716973740181) (lf 630578721870413832) (lf 101716973740181) (lf 101716973740181)) (node (lf 7047258181) (lf 111057922768956) (lf 7047258181) (lf 7047258181)) (lf 3162439)) (node (node (lf 13624369291) (lf 1116991671688069172) (lf 13624369291) (lf 13624369291)) (node (lf 35738222026805) (lf 6789068428839538032652) (lf 35738222026805) (lf 35738222026805)) (lf 8255332403) (lf 3359103)) (node (node (lf 1677893641) (lf 119852807864396) (lf 1677893641) (lf 1677893641)) (node (lf 128656485138570) (lf 9002812830075578630164) (lf 128656485138570) (lf 128656485138570)) (lf 1153058410315186360) (lf 13087146062)) (node (node (lf 1368103) (lf 81371108990996) (lf 1368103) (lf 1368103)) (node (lf 8120868889) (lf 8560199070791429079082) (lf 8120868889) (lf 8120868889)) (lf 3211529) (lf 7516880912))) (node (node (node (lf 1089541) (lf 85767007764508) (lf 1089541) (lf 1089541)) (node (lf 135802102669479) (lf 8117315064743311228936) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040927463) (lf 945863681135755332) (lf 16040927463) (lf 16040927463)) (lf 3162451)) (node (node (lf 1171591) (lf 100061195796534) (lf 1171591) (lf 1171591)) (node (lf 11806492703664705601592) (lf 9002812825677532119052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 112434676557187077582389332) (lf 107214866432024)) (node (node (lf 14698373275) (lf 1117010363385823310) (lf 14698373275) (lf 14698373275)) (node (lf 12322920488879339913230) (lf 8560172037099036901396) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2072701) (lf 1117012567442522202)) (node (node (lf 1342130966965346314) (lf 990893079467360312) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1126020867820241050) (lf 882803390747803698) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3408153) (lf 98960341893144))) (node (node (node (lf 13221666949) (lf 1134992876326469660) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023607) (lf 801715507710803976) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315742795) (lf 8560280153176907939914) (lf 7315742795) (lf 7315742795)) (lf 3277149)) (node (node (lf 12013756563) (lf 102262098264122) (lf 12013756563) (lf 12013756563)) (node (lf 11953940565910645915652) (lf 882782500026875916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1117027414004498612) (lf 1134992876326379548)) (node (node (lf 121506840682645) (lf 882780300131205128) (lf 121506840682645) (lf 121506840682645)) (node (lf 5704933445) (lf 9003056024455457079316) (lf 5704933445) (lf 5704933445)) (lf 139105000128732) (lf 136347495104528)) (node (node (lf 16040386703) (lf 107759388057668) (lf 16040386703) (lf 16040386703)) (node (lf 139103053766813) (lf 1044936275599523896) (lf 139103053766813) (lf 139103053766813)) (lf 3260709) (lf 1116994970222805016))) (node (node (node (lf 13745036271623) (lf 837768491972378676) (lf 13745036271623) (lf 13745036271623)) (node (lf 136351858475188) (lf 74774038937608) (lf 136351858475188) (lf 136351858475188)) (lf 7584211023) (lf 3506545)) (node (node (lf 99516339626117) (lf 138546787237952) (lf 99516339626117) (lf 99516339626117)) (node (lf 1908935) (lf 1098955282677858316) (lf 1908935) (lf 1908935)) (lf 2039929) (lf 13087146048)) (node (node (lf 1319055) (lf 909804096918732812) (lf 1319055) (lf 1319055)) (node (lf 51132995510293) (lf 7453367402570055188518) (lf 51132995510293) (lf 51132995510293)) (lf 8658067577) (lf 100059853537296)) (node (node (lf 8929061901273685835922) (lf 1098993765584724050) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925349) (lf 945857084065988664) (lf 1925349) (lf 1925349)) (lf 3244349) (lf 138546787221528)))) (node (node (node (node (lf 1335429) (lf 9150395794262824747036) (lf 1335429) (lf 1335429)) (node (lf 101167217918100) (lf 666607515668217864) (lf 101167217918100) (lf 101167217918100)) (node (lf 893029) (lf 1044956066809086012) (lf 893029) (lf 893029)) (lf 3293511)) (node (node (lf 15944059559947) (lf 1116991671688085556) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723570860085) (lf 8117234002149041668108) (lf 68723570860085) (lf 68723570860085)) (lf 16443662547) (lf 3506559)) (node (node (lf 3959660571) (lf 136347495596108) (lf 3959660571) (lf 3959660571)) (node (lf 42336231399437) (lf 7748461254658811691028) (lf 42336231399437) (lf 42336231399437)) (lf 8389615675) (lf 117660831105108)) (node (node (lf 466983) (lf 990883183862710310) (lf 466983) (lf 466983)) (node (lf 189124053745688) (lf 828760191998033970) (lf 189124053745688) (lf 189124053745688)) (lf 3244301) (lf 819740897712504856))) (node (node (node (lf 4630585349) (lf 981870486714056732) (lf 4630585349) (lf 4630585349)) (node (lf 828762948696850582) (lf 6789167505832317108232) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16040911015) (lf 9003002007648207601732) (lf 16040911015) (lf 16040911015)) (lf 3342675)) (node (node (lf 1224996691971784712) (lf 102259816398906) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 565315) (lf 7748461250260765179916) (lf 565315) (lf 565315)) (lf 112434676543674628493180980) (lf 13086867480)) (node (node (lf 51129237020685) (lf 1135024762163740756) (lf 51129237020685) (lf 51129237020685)) (node (lf 102157552558725185994768402) (lf 7748542319452104507412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 68727329235005) (lf 1135043458626453624)) (node (node (lf 12550758539) (lf 107758515421244) (lf 12550758539) (lf 12550758539)) (node (lf 68725718605909) (lf 9002920932959310135346) (lf 68725718605909) (lf 68725718605909)) (lf 3440925) (lf 981883680853491736))) (node (node (node (lf 4765048839) (lf 1116978477548601372) (lf 4765048839) (lf 4765048839)) (node (lf 4362543157) (lf 7453313342881852227592) (lf 4362543157) (lf 4362543157)) (node (lf 16040943787) (lf 1098989367538319434) (lf 16040943787) (lf 16040943787)) (lf 3162467)) (node (node (lf 1220629) (lf 9298276008120105762874) (lf 1220629) (lf 1220629)) (node (lf 56630687948871) (lf 8117477196528920117260) (lf 56630687948871) (lf 56630687948871)) (lf 8121147479) (lf 1135006070465912884)) (node (node (lf 8117288054694580748428) (lf 990866691188293640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 64327672045651) (lf 7231925408891845099558) (lf 64327672045651) (lf 64327672045651)) (lf 1056831) (lf 85766202163216)) (node (node (lf 11289920813158069854226) (lf 990900776048754758) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 778327) (lf 7748515317645549535288) (lf 778327) (lf 778327)) (lf 3244331) (lf 5637668888))) (node (node (node (lf 1138699) (lf 9150422829054728552500) (lf 1138699) (lf 1138699)) (node (lf 16644513972) (lf 8560172030501967134728) (lf 16644513972) (lf 16644513972)) (lf 70926084186217) (lf 3309941)) (node (node (lf 98966046916740) (lf 136347495596096) (lf 98966046916740) (lf 98966046916740)) (node (lf 1908873) (lf 7453232284685629177876) (lf 1908873) (lf 1908873)) (lf 8121032761) (lf 13086916684)) (node (node (lf 87971266216078) (lf 1044912086343999500) (lf 87971266216078) (lf 87971266216078)) (node (lf 5839151175) (lf 8560181054193896308774) (lf 5839151175) (lf 5839151175)) (lf 8658034753) (lf 5235015696)) (node (node (lf 4094074931) (lf 127550597431391) (lf 4094074931) (lf 4094074931)) (node (lf 1925351) (lf 1044936275868319800) (lf 1925351) (lf 1925351)) (lf 3408193) (lf 7516880920)))) (node (node (node (node (lf 1335431) (lf 837755296893321244) (lf 1335431) (lf 1335431)) (node (lf 134152768102548) (lf 8559955857719852957704) (lf 134152768102548) (lf 134152768102548)) (node (lf 16443580645) (lf 7453376426261984362564) (lf 16443580645) (lf 16443580645)) (lf 3244363)) (node (node (lf 9887797112474035109892) (lf 98963563380788) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 68723839311901) (lf 6789149493632830849036) (lf 68723839311901) (lf 68723839311901)) (lf 16846315731) (lf 10939367440)) (node (node (lf 10537361555) (lf 136347495825484) (lf 10537361555) (lf 10537361555)) (node (lf 59929625468997) (lf 9002839851673342902292) (lf 59929625468997) (lf 59929625468997)) (lf 16980599003) (lf 136352529055828)) (node (node (lf 7046750217) (lf 891806191083634730) (lf 7046750217) (lf 7046750217)) (node (lf 104576584825608357357895706) (lf 1044932977064640562) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440913) (lf 85767141687320))) (node (node (node (lf 172037) (lf 85767142080540) (lf 172037) (lf 172037)) (node (lf 1107986125593821334) (lf 6789203534629336137736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076870068535266164902) (lf 8560199086184591867974) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277145)) (node (node (lf 5570207763) (lf 102262098100282) (lf 5570207763) (lf 5570207763)) (node (lf 1614019) (lf 882782497342455820) (lf 1614019) (lf 1614019)) (lf 139104664576181) (lf 119859854393368)) (node (node (lf 85837127663781805736280084) (lf 1117010363386036310) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 133605361377491) (lf 8117513229723985657876) (lf 133605361377491) (lf 133605361377491)) (lf 114852675792889672658288700) (lf 102258473893904)) (node (node (lf 1400973) (lf 127550328922172) (lf 1400973) (lf 1400973)) (node (lf 68725718605853) (lf 1044932977333436466) (lf 68725718605853) (lf 68725718605853)) (lf 3408159) (lf 100059853537304))) (node (node (node (lf 13355786375) (lf 9298275991627431346204) (lf 13355786375) (lf 13355786375)) (node (lf 8120639541) (lf 828737105475076104) (lf 8120639541) (lf 8120639541)) (node (lf 1126030764498567338) (lf 1044950569519480914) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211625)) (node (node (lf 46732801187861) (lf 119852807848000) (lf 46732801187861) (lf 46732801187861)) (node (lf 12027736550504384708614) (lf 8117513225325939146764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712130775) (lf 102265520750650)) (node (node (lf 990879889489035404) (lf 666609717040283660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 64327135158293) (lf 7748461264554416341030) (lf 64327135158293) (lf 64327135158293)) (lf 2105595) (lf 819754091852234768)) (node (node (lf 133602945179827) (lf 945866978798223434) (lf 133602945179827) (lf 133602945179827)) (node (lf 17181671584) (lf 9002893914660080746552) (lf 17181671584) (lf 17181671584)) (lf 3162419) (lf 136347495432216))) (node (node (node (lf 5033517067) (lf 98961684168756) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550600218) (lf 7748542312855034740744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1657395039200723048) (lf 3187075)) (node (node (lf 3691192343) (lf 1135024762163740736) (lf 3691192343) (lf 3691192343)) (node (lf 99740291233317385855918146) (lf 6789167512429386874900) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 136905775456441) (lf 10939662412)) (node (node (lf 2214797329) (lf 801722103908155412) (lf 2214797329) (lf 2214797329)) (node (lf 135254360342726) (lf 8560280133385698639910) (lf 135254360342726) (lf 135254360342726)) (lf 2105593) (lf 7516717072)) (node (node (lf 64324987412501) (lf 6124949611188743929864) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 945863679390810172) (lf 1990891) (lf 1990891)) (lf 3522881) (lf 1135024762163740696))))) (node (node (node (node (node (lf 90119) (lf 6862999529118679597084) (lf 90119) (lf 90119)) (node (lf 7852236853) (lf 7453115184498247565320) (lf 7852236853) (lf 7852236853)) (node (lf 8929278100447367282850) (lf 1044943972181000252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 11476787339) (lf 98961281613876) (lf 11476787339) (lf 11476787339)) (node (lf 137451504287898) (lf 1044909887589253128) (lf 137451504287898) (lf 137451504287898)) (lf 7852679219) (lf 3473789)) (node (node (lf 14429642887) (lf 138546787516480) (lf 14429642887) (lf 14429642887)) (node (lf 129207314768011) (lf 7231925398996240449556) (lf 129207314768011) (lf 129207314768011)) (lf 1153058410315284712) (lf 13086916686)) (node (node (lf 1400995) (lf 945837291984273428) (lf 1400995) (lf 1400995)) (node (lf 8120885333) (lf 1044928579018129450) (lf 8120885333) (lf 8120885333)) (lf 3293443) (lf 136347495530512))) (node (node (node (lf 1335443) (lf 837755300114546716) (lf 1335443) (lf 1335443)) (node (lf 101717107957911) (lf 747672308961034248) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047274567) (lf 9002920942854914785348) (lf 7047274567) (lf 7047274567)) (lf 3457359)) (node (node (lf 1140973575) (lf 9298276004821570879540) (lf 1140973575) (lf 1140973575)) (node (lf 516155) (lf 7231925394598193938444) (lf 516155) (lf 516155)) (lf 68727597867093) (lf 138549404860432)) (node (node (lf 14698111123) (lf 7516880974) (lf 14698111123) (lf 14698111123)) (node (lf 12249124504285601103884) (lf 7453367392674450538516) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16846250171) (lf 1117010368419266646)) (node (node (lf 163831125205002) (lf 891813887665029176) (lf 163831125205002) (lf 163831125205002)) (node (lf 138003407855819) (lf 7748515314347014651954) (lf 138003407855819) (lf 138003407855819)) (lf 3277077) (lf 1134992876326060056))) (node (node (node (lf 13221568645) (lf 85767544750108) (lf 13221568645) (lf 13221568645)) (node (lf 66524279136309) (lf 7748434226463977652232) (lf 66524279136309) (lf 66524279136309)) (node (lf 16712016103) (lf 9003056051943247773766) (lf 16712016103) (lf 16712016103)) (lf 3490139)) (node (node (lf 14161191059) (lf 1116994970222952506) (lf 14161191059) (lf 14161191059)) (node (lf 11953940565911115702338) (lf 7748515293456293724172) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1135043461982863588) (lf 107212853379100)) (node (node (lf 121506572230805) (lf 801715506838388744) (lf 121506572230805) (lf 121506572230805)) (node (lf 1089990970752647314) (lf 990873289130475540) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 140754468946164) (lf 117653515730960)) (node (node (lf 1368207) (lf 945863680263340100) (lf 1368207) (lf 1368207)) (node (lf 12839492372788973043740) (lf 909828284765143096) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3178789) (lf 102259682131992))) (node (node (node (lf 13356032135) (lf 9297978767246163886132) (lf 13356032135) (lf 13356032135)) (node (lf 8120639513) (lf 945830694041911304) (lf 8120639513) (lf 8120639513)) (node (lf 13429734148749317144652) (lf 1099005860212736104) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408241)) (node (node (lf 83418980840616371454885892) (lf 119852807864384) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1035945575395639430) (lf 990868891083964428) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577781943) (lf 13086867520)) (node (node (lf 86441664369572614215221262) (lf 882782499154460684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5704818709) (lf 1044926379994873894) (lf 5704818709) (lf 5704818709)) (lf 2023663) (lf 98963563118608)) (node (node (lf 8929061901273753084066) (lf 990907373118521426) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942187) (lf 909828287046959160) (lf 942187) (lf 942187)) (lf 3359035) (lf 119852807847960)))) (node (node (node (node (lf 1106053) (lf 810733700471226396) (lf 1106053) (lf 1106053)) (node (lf 134702591025331) (lf 6124985639985762959368) (lf 134702591025331) (lf 134702591025331)) (node (lf 860261) (lf 1044950569250865212) (lf 860261) (lf 860261)) (lf 3211591)) (node (node (lf 13624500363) (lf 1135006070465986612) (lf 13624500363) (lf 13624500363)) (node (lf 35738222026781) (lf 7231790286609372577804) (lf 35738222026781) (lf 35738222026781)) (lf 7718199347) (lf 3383707)) (node (node (lf 3825410069) (lf 117653516222540) (lf 3825410069) (lf 3825410069)) (node (lf 1053962173196812426) (lf 828743699323617300) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1153058410180968632) (lf 136352529055822)) (node (node (lf 12282290311) (lf 882796792805621798) (lf 12282290311) (lf 12282290311)) (node (lf 189124053745748) (lf 8560280135584721895466) (lf 189124053745748) (lf 189124053745748)) (lf 3293449) (lf 136347495596048))) (node (node (node (lf 872488965) (lf 85767141982236) (lf 872488965) (lf 872488965)) (node (lf 135802102669463) (lf 8560036922513145774088) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577798375) (lf 9002956971651933814852) (lf 16577798375) (lf 16577798375)) (lf 3195219)) (node (node (lf 10035172900632860393480) (lf 1116992771199598646) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 96718788228421268288241696) (lf 828739301277106188) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 112434676557187077582389300) (lf 13086752792)) (node (node (lf 8043618171440365453450) (lf 119854284357710) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728595) (lf 882786898073387028) (lf 1728595) (lf 1728595)) (lf 68727732084845) (lf 1135026965952036954)) (node (node (lf 1532075) (lf 1044936275599810616) (lf 1532075) (lf 1532075)) (node (lf 1126020867820175514) (lf 9002893911361545863218) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3424537) (lf 98961147199512))) (node (node (node (lf 882786900221427845) (lf 963856087936303132) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3825655833) (lf 9002812823478508863496) (lf 3825655833) (lf 3825655833)) (node (lf 7315742763) (lf 990902975944425546) (lf 7315742763) (lf 7315742763)) (lf 3342685)) (node (node (lf 14161240211) (lf 1135009369000935482) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115943859833552900) (lf 9002893890470824935436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1135041812513980596) (lf 837768497676632116)) (node (node (lf 121506840682637) (lf 891787499385962504) (lf 121506840682637) (lf 121506840682637)) (node (lf 7852433491) (lf 1098959680724369428) (lf 7852433491) (lf 7852433491)) (lf 140754468896988) (lf 138546786795536)) (node (node (lf 130853293572238) (lf 1098986069003329604) (lf 130853293572238) (lf 130853293572238)) (node (lf 16980353181) (lf 101162318004280) (lf 16980353181) (lf 16980353181)) (lf 3309861) (lf 1135009369000722456))) (node (node (node (lf 1677860873) (lf 837768492375031860) (lf 1677860873) (lf 1677860873)) (node (lf 136351858475188) (lf 1098953083654209544) (lf 136351858475188) (lf 136351858475188)) (lf 1958123) (lf 3539313)) (node (node (lf 810733704834072708) (lf 117653516222528) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630345) (lf 6789149498030877360148) (lf 1630345) (lf 1630345)) (lf 8121147497) (lf 138549404860480)) (node (node (lf 1269911) (lf 945832893937762316) (lf 1269911) (lf 1269911)) (node (lf 64327672045589) (lf 8560172046994641551398) (lf 64327672045589) (lf 64327672045589)) (lf 8658067569) (lf 102258876825616)) (node (node (lf 1482805) (lf 1044956066809110620) (lf 1482805) (lf 1482805)) (node (lf 1990885) (lf 9002956965054864048184) (lf 1990885) (lf 1990885)) (lf 3277117) (lf 5637783576)))) (node (node (node (node (lf 1597573) (lf 9297969746852769595420) (lf 1597573) (lf 1597573)) (node (lf 134152768102578) (lf 7231790284410349322248) (lf 134152768102578) (lf 134152768102578)) (node (lf 7852564549) (lf 120953527566396) (lf 7852564549) (lf 7852564549)) (lf 3342663)) (node (node (lf 42332338626571) (lf 1135006070466002996) (lf 42332338626571) (lf 42332338626571)) (node (lf 68723570860061) (lf 8559955859918876213260) (lf 68723570860061) (lf 68723570860061)) (lf 16443662515) (lf 3539327)) (node (node (lf 6107144219) (lf 138546787287116) (lf 6107144219) (lf 6107144219)) (node (lf 59929625469003) (lf 8117396136133673811988) (lf 59929625469003) (lf 59929625469003)) (lf 8255135803) (lf 119857706909780)) (node (node (lf 319497) (lf 1044926379995160614) (lf 319497) (lf 319497)) (node (lf 1794139) (lf 7231952437086679138354) (lf 1794139) (lf 1794139)) (lf 3293453) (lf 837755296490422296))) (node (node (node (lf 1409392645) (lf 85769423683612) (lf 1409392645) (lf 1409392645)) (node (lf 1107986675685277862) (lf 765686707470549000) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16577781959) (lf 1044942872938086468) (lf 16577781959) (lf 16577781959)) (lf 3178841)) (node (node (lf 1224996691971768328) (lf 102260219052090) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 581699) (lf 8117396131735627300876) (lf 581699) (lf 581699)) (lf 112434676557187076642734132) (lf 13086916632)) (node (node (lf 51131384569877) (lf 136347495825492) (lf 51131384569877) (lf 51131384569877)) (node (lf 102158438002440724053245970) (lf 8117477200926966628372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68726792364093) (lf 85763786211344)) (node (node (lf 15772115115) (lf 108858027065404) (lf 15772115115) (lf 15772115115)) (node (lf 51133398294557) (lf 8560235103986494619698) (lf 51133398294557) (lf 51133398294557)) (lf 3473693) (lf 98963563118616))) (node (node (node (lf 9597689991) (lf 1134992876326518812) (lf 9597689991) (lf 9597689991)) (node (lf 35737953542169) (lf 7748461248061741924360) (lf 35737953542169) (lf 35737953542169)) (node (lf 16846250187) (lf 8560280157574954451026) (lf 16846250187) (lf 16846250187)) (lf 3195235)) (node (node (lf 29139004497941) (lf 5235114048) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736550504854511682) (lf 8560199054298754662412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8121147447) (lf 100066497495094)) (node (node (lf 990879889489084564) (lf 1044909887320743944) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 51132995624981) (lf 9002812839971183280166) (lf 51132995624981) (lf 51132995624981)) (lf 1007727) (lf 85767007469584)) (node (node (lf 11289920815357093109778) (lf 1044943972181205062) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 778319) (lf 8117450199120411656248) (lf 778319) (lf 778319)) (lf 3260715) (lf 117653516058648))) (node (node (node (lf 2885787659) (lf 9297996781644673400884) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 882780301003620360) (lf 1531963) (lf 1531963)) (lf 13577380161132323242088) (lf 3252619)) (node (node (lf 810733704834072708) (lf 138546787287104) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 127556637982856) (lf 7748380189865518874644) (lf 127556637982856) (lf 127556637982856)) (lf 113643749955258445950943288) (lf 117658683621452)) (node (node (lf 2214830105) (lf 76973062479884) (lf 2214830105) (lf 2214830105)) (node (lf 5839052823) (lf 7748542329347709157414) (lf 5839052823) (lf 5839052823)) (lf 8657969217) (lf 5637668880)) (node (node (lf 33538661834773) (lf 1099005860212703327) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990887) (lf 9003056044246666379320) (lf 1990887) (lf 1990887)) (lf 3440961) (lf 136347495596056)))) (node (node (node (node (lf 1597575) (lf 837755297698627612) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 666607518889443336) (lf 1499191) (lf 1499191)) (node (lf 15638241477) (lf 7748542345840383574084) (lf 15638241477) (lf 15638241477)) (lf 3293515)) (node (node (lf 10537246859) (lf 1135006070466052148) (lf 10537246859) (lf 10537246859)) (node (lf 68723570810909) (lf 7231871351402665394188) (lf 68723570810909) (lf 68723570810909)) (lf 16846315699) (lf 13086916624)) (node (node (lf 10537361547) (lf 138546787516492) (lf 10537361547) (lf 10537361547)) (node (lf 51132458639373) (lf 882786895388966932) (lf 51132458639373) (lf 51132458639373)) (lf 16980598971) (lf 138549404860500)) (node (node (lf 466953) (lf 1098971775352168490) (lf 466953) (lf 466953)) (node (lf 121510733439179) (lf 97863783120946) (lf 121510733439179) (lf 121510733439179)) (lf 3457297) (lf 85767544340504))) (node (node (node (lf 4630683653) (lf 85767544733724) (lf 4630683653) (lf 4630683653)) (node (lf 1515577) (lf 801715504489578504) (lf 1515577) (lf 1515577)) (node (lf 1908841) (lf 909835983628353606) (lf 1908841) (lf 1908841)) (lf 3293529)) (node (node (lf 5570453523) (lf 1116994970222854202) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 909804095509331980) (lf 1630403) (lf 1630403)) (lf 139104933028069) (lf 13087146008)) (node (node (lf 85837127663781805736280076) (lf 9298276023513268551766) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410953375891) (lf 8560235087493820203028) (lf 120410953375891) (lf 120410953375891)) (lf 114852675792889672121417788) (lf 4295163920)) (node (node (lf 1392780) (lf 7248535612) (lf 1392780) (lf 1392780)) (node (lf 68725718556749) (lf 9003056040948131495986) (lf 68725718556749) (lf 68725718556749)) (lf 3440927) (lf 100060658843672))) (node (node (node (lf 11208351879) (lf 819754092523339828) (lf 11208351879) (lf 11208351879)) (node (lf 66524279119897) (lf 9002839845076273135624) (lf 66524279119897) (lf 66524279119897)) (node (lf 68727060930667) (lf 9003056058540317540434) (lf 68727060930667) (lf 68727060930667)) (lf 3178861)) (node (node (lf 83417800140907063963435012) (lf 7516815424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 98531217821735768159698950) (lf 8560235083095773691916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712130743) (lf 107214866645050)) (node (node (lf 270363) (lf 747674510333100044) (lf 270363) (lf 270363)) (node (lf 6241820741) (lf 8560118003799113007142) (lf 6241820741) (lf 6241820741)) (lf 2105591) (lf 98960341893136)) (node (node (lf 102816485367955) (lf 990902975072010314) (lf 102816485367955) (lf 102816485367955)) (node (lf 843877) (lf 8560181064089500958776) (lf 843877) (lf 843877)) (lf 3227955) (lf 138546787123224))) (node (node (node (lf 9597722763) (lf 963869282075672628) (lf 9597722763) (lf 9597722763)) (node (lf 102816351084699) (lf 8560199052099731406856) (lf 102816351084699) (lf 102816351084699)) (lf 1657395039200706664) (lf 3219847)) (node (node (lf 5838675991) (lf 119854284357696) (lf 5838675991) (lf 5838675991)) (node (lf 99739700883462732043010058) (lf 8560054943508725055508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 141303956283625) (lf 136350381572172)) (node (node (lf 4362346521) (lf 828743701672427540) (lf 4362346521) (lf 4362346521)) (node (lf 118211594469526) (lf 1044926380263669798) (lf 118211594469526) (lf 118211594469526)) (lf 3162371) (lf 136347495432208)) (node (node (lf 4094107701) (lf 6567671468958578475016) (lf 4094107701) (lf 4094107701)) (node (lf 1925315) (lf 990899676335603772) (lf 1925315) (lf 1925315)) (lf 3547567) (lf 1117012562409111576))))))
set_option maxRecDepth 524288 in
private def p21345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c31445f18ca6191a2d0c6530b4100362f8800c8ba317c42e845998be216622c8c5f10b21161e32885868c7f194431f45978ca2165a319c6510c6519a633586688c4f19ac31346738d0a1a0a321c6850c85195634786548c831a3c32046238d1e188a2f3c68f0bcd198e33186728c9b198c326463d8cc618f22f7c6630bdd192e33b864a8c3b19dc30e45ed8cee17b22cac6770b2918e633f86388b8b19f42e2457f8cfa15fa316c67d0c59156e349855a8d1b1a5c2ad46598d22156a32bc6950ab51956346855a87d3195c1f445c58caa0fa22e1c65907d1059e2e181668b8317040b345bf8b8a059a2c5c5bf02cd00362c5800c8b0f161c006457f8afe00326a5c411196935260268c8a84f70a9c13d427d854e09f21cdc3d307350cb61eb832c85ff0ae417f430385720c0a17ec2b905f90ce615d833898d70d9c6354d09830a3422637c2bd18dd344e1618d1299ab10ec66a4cfd88a233f2669c2c119a533662508cd8998b0b046624ccd882a32da661c2a7198532f61608ccc99030adc65e42d180960b421e6c3cd19010c2e160830a86130b0418444d1831213421a0c2c30681064e0c2819283cb06240f241e9831207a21a4c2c306910d0e161834283db06240f641e78312079a0f5c18903d50b9e15f82e6861b0b04186430f85820c3a1a3c2c3068d34e615f8d3882bb06240ae4c9d830a32726a3c04d190919e620e84c88b5f19e42d74d4598fe064c21882f68b7b16f40b34af395e62bec1b38b729a8700fc1664d4181ce33dc16645e38cf2178a69fc1af050534f609081529a7716a433a41cd8ad207340ba4d3980ce10ec1734d378312147c28c81ec9a6b02b4055802a859b0ad41664c75825231d2699c34f06d20d94594434585860d12579c36906ca2bca698c17b051e34be08a813c9a5b0d746144d2b86e20d7461545bb8bfe16ea694c11b0a2e0cc41cd4d278a3e0a12692c26704a2098c3de4d2391e623e419888fe9a4310c42254d1f80b63476022807295b70c4c1908ada9a372cc41a88c2e9a332d2461a835b18b522be15a803f01ca33dc166434589420d123e1c8af0f85345e08f809f02a5345627282e107050d1606883448bb717c42ed48af84c2093c45747c38f8609243ee4d13818e0d1a688c017003e01ca687c04501e2343600d80729a1704a41444d0980b6064a21ac439086a15a2683c2c3018e0d12682c51f050d231e4708843051e231a681c2c30689163e328858e9a0304840ac4ad988e211bc203439386ea0e4a164c2b505912b3603b81ac95930b9c17b4ac582220434546486590ca2b14564831315cd2b164328ac506222b3256ac40d05992b1618b886595b22b5418e8ac4848f091c6808d0310be09944324d038496094c4414d01848e1ee43d4824d0f5933fe2b1855d0a1930ce24984970515162615c84510b1233f218cc319062a30ca67ec07d035933ee20982ce8c1319443044cf9817a00f4105835d194e328665080e48b5319442d44cf78c1616ae2f885aa98ff10ec63f4cf581ba04f2679c5650ac6064411e8cf182e6073a677c571055d153e04f854f00be00aa676c411006632d2675c4110a6611a2674c415089e01dc65b81ab19cf324c2e34ce5999e15e42b44ce389fa14142b44ce1821a0da40724cdf80fa06aa2eec67d0bb933760cf819716b5336e20c841518753366068834884430aa41104cd7806a0b2a66ac22518fd334e042830a8b671a142d94cd188fa19963328622999f146c28c8406999b02141864c7f830a31fa665c457061a0c240118521080d332620e85030895331e08b839c998b02141874cc38a2e046c13d4cc18a5215a20aec4a101a207a20adc15b02d2057265fc261049e22aa65ec42b00aa0b722c6c5c90cfe1632287c0430145142e287855f0a1532ee33085ca997316043004cb78072062a65ac207031532ce165846919631814330c6770cc132be1038cab8a6612d22e9ccab0ba532b627481090471186630c8cab8cfa1802168c40307de0b42654c35d017a039a653c4190416062a652c4e902120e02651c0e7194317342d3c6630b4d327e30c867d0b2503e627c84ff0ad103ce07c801301e532661608c98993b10c411580630325326e63880ee9933116c047830c98e3030c06081748a9f05140a5809f02ea0304638454d8a9a15742a74c71830a028c0158145029631c230ac6510c29325e2ad847d0d1a199634786648c1b19f430c45818b02183264ac0c501e9324e33e85d28cbb000c318c44f035516162c286308b07160c32e4c91818e03c2647c0a3191b008407845e18b0a1782307c5830c1d322e15e82d08b130c042c485d8991311a430c867d0cbd321e2b7847c990b0af421082d08c3f031407b45898b12187a2efc5df0bab19dc2ea459f8cd6167a641c103020e00aa082c105020200aa640c51d02460eb263fc06703250ac615282b089a3083406281e8899713441f784ca848f31fc640825f048e1ef2640cc7f115e09143ee4c7f84b2090412b87c298fb0d2c1af8bd498f705ac0b7815898f331e45f3832117a531e618d831517b531de1908bfa98e705b40b8815897372e6c639820303e22e8263ac55d036a0a225cdc1ff173531ce6398b9b840e07d45cd4c73972a07ec5e84c7180c605d2637c04b05a131b602480f698d70d341af8b3c98d300cc01e803913f5) (ReplayFast.packedGroup 6 0x38e614e82970f8938de1ef82cc9aef15c42898d769ba716a43198dd301c938d62188e229c6707ec1058a109c6314741d44e2f87ee064a651c2050266328c0c54e2d895a38ae23184449c53116c1874e2787ce0c1204dc0790636026a180c079089a0c02712c05305b519d61048cab026619d42d48ca89c4708940c9430186360c02710c22503d132866508ccc9c3f0c841654e1d8ac6157c2628546989f13a46274e1b8082062a644c079089a0c6c64483008bdb062c15185ed0b95386601c80331409384e0da81290505178605f81f503ae384c0c545d7807a09e405d81ad0bae324c2f085c703ae0f840c54e17873e344a70ac1d51c2717742e34e1182f62232707c0bf091e0ce2706c3670599382e00581d68cf717f433d4e0987c20b322f5c5dd0bd5381e2ba82b29c0b02141cf830a9c070fb41fe84c69b0f06046c34e01852e22da6fdc3511bf5119e22784669b7f1a446df8d4a99570d742428caa9bff118c6634dfd802600840514cbb9976119a6fdc10f01c9177e13c85de8bc7125468145d38ba60b2a2c5c5e30b1537e606281ec9bef0e2416e4df5873e0d02264c3fd099137ce007801b01e937c61fa8cbc9bdf07bc1354ded8026322a6f5c2dd07ca0cda6f4c5850c25379e2c385ce9bcb00640514de390ea04f22cbc0790b9e165c04e4de1881e01041a687b90315377e21382d69bbb01e404e4ddb851e0a744674dd9884231ba6ebc5cd0cc612ba6eac495098d374e1c583369ba3034425081ec9b9f198423245df800600140d685df03ad373624b81e690ef0a3c43b4dcb84f22b362278acc9b9312544514dc782a231b2403c809100e0a4440b4dc5884e014c16e4dc3891e02fc19b4dc1831612cc6dfc6630b9936f620f8d489b77092443e4db9892a344a6dbc2a70a2a19526b1c5770302358a24dc49f093514fe28a853e9b6b02640bc813e9b2710fc6c982f69b6715f42844db18afa36ba6a7cd4f056536be0c183dc8b770f0c2dd4dad88360b322ddc2970b7536ae082802b03b608e26d4c46d08f52fe65fc8bf509e6319a5fcc4f109ea2fe2694c4431a51313e08483849843219418c8c210642313a065c0cf019605d26d3c5710a260ee46bb4da5824205d26d1c1210511368602680f49b3f145c6af4cf5822e0edc67a4d9d835e0a22680cd010165366e2c585af02253666289853e83a7074c6614d9783a609ea6cac10907050eae16182c1075516fe2df862a9b2701ac05a4d259a4a02d267dc0b519f604f22f4c5b90bd116ee08a85150b7604fa2ccc5990c15363e0228657005535ce0228cdf8cae01ca665c12307960562453c3ed07fa1332451c41d099922862f8839c912b05f403780b4911b0ac409f88758b7217ea40ac0a901651ee66b782cc823f047408f802a8ed31da43dc88750ad620540c188a30ade229c1e783dc9107125468348758ed2337c43a8883111a228c40a81830ed222542368d730126332a43ac883111a228c40a818307660f2c1e788a1114e118c2898d77052221d40908d3f035e0a242b285231b1e02940ba81cf019208c40f44d8f902a0f3c45383cb1142223445184631b1e22526c8c1750462073a6c7c46d05f6363a680c59f0b81332e68088751996229c2bd83dc9b1f11ec332832a9ae7331c05984630b3635cc45346258c8618923dcc17d0f71363621084cc9b17157c2b1854a9b1315ec28f854a9b0f15c41488d629b0b031c07a4ccb8aee118c28a82911aee0ecc1dc8cca9b0713842b4449b893615a26aec5270511332e66581589a8b14741e4854a902b228c3b48815111a0264441857702f235142cf85f91aba0aca6a2c1791a8936062bf8d7f8b8e062a6adc29d1ab535f669280b29af7159c0e74d798ae235de158853f1aeb19cc2fa4d738c460cac17c82fb114214746ac4d7182c6358a6b7c5d10c1535b628b82fb073935ae0d9845c9ad3041411d4d678a520ec26a6c46d1a99359602480a29ac70ac46a780b29ac319bc23d45bd8b6616f22ddc53f0b761a2a6afc11b0739357613087b89ab715c41584d5982460eba6abc46d0655355608b83bd1aa7144c1ce45538be21a2223fc567070511e623f855308f135462bb82b09a9f16842fd4d4d81520caa23ec66908f9351666f80b28cdf17f433745ad8b6616b2694c46d08f93496311859a9a3702d465a847c99f7167c2db4cef8b0a181a670c5130735337e054889499af176c2e14ccb8246228232bc05700b205d20b3c1670cad331e059847b196b168c3374cb3803201ca657c5130ca5329e05480b495ab034425081ea81ef003c00d80f68a9f01242a74ac985822b223e1c2b519651a5e0c28d448d2b34cc68d469380623382348c419195d1a3e1e98d2886330c6c18c4685806a2b522c4c07d0b111a0e69287c28cff0a94677467d856a33ea33bc2b519ad19ae2288cde8ca70f4c6634651807a329a323c419196917fe1608cca85670a94159430585720c1216bc2b705ad0b7615b82dc84470aa4111430185720c02157c2a5055d0ab615282ac85570a9415542cb856a0b2a163c2b5058d0b3e15a82ce866f0aec19b42d9856e0b6216dc2b705b50b7e15b82de86670aec199433b85760cea19ac2bb06690e761e9839c86570f5c195439987a60e622dfc5ff0b7d17f62ff85fc8b4717fc2d141678ca6059a2dcc6530b71188632986208c53)) (q (ReplayFast.packedGroup 6 0x6545184f2f94ba065c5b04a879e5e2dfc0cb8a869e5f068c0cc8a309e5b3544781c66f1e053cae1a8836318b52cf61b48361069e2cf2794c369142d28b6516819915093c9e0cb8aa096c7067c0cb8b6293fb27f40cc8a0a8f73386c20d80410f713c960c7827296bf2d7c1394f2396222c741ac8b14915f02f41ad88ae9e43386c6b7cd6f1d193c7e10e8f01042d319e10e8b5f844a086a2c6c03300e216340c54a2f881e319a512cb5f144a06840ca8a2e944b289452d4b5f833e068c0cb8b5e9e3b103c20a841b186d28960cc8a2497df3c741b8835b17dd3c765ee835d17a93c6e05d80bd148d2a0e5418a1714360d645104a839e360dc41ad8a829e3729e41ae8a729e33121c25a4f1780923242181c6010c1a0c0a511ca3b0332288a78ac48509693c367868a6b0332289a786c19703462d9a630c28f1e192d460d1819716a130ee6308c3b069e30b2630c34d06ca3182778c4a11de13c4e01e8a169e2301f40fb4f0f8aca15842a54f0d822a3842785c17f04ca3c12784c0cb06853c1e59e835916553c162bb82b29e0715dc23d4f01818a03c267ac10d161d2356260850890bb06bc6d1439b8a26045c1de839a90532174148829d1051217642e828f11a917a61498cc30bd233d2610c7530f012196229830886332194610831906460c7c6124eff86560be477b47538ea61d5414b876e9dfb118c29f4efb82d60f7277cc293052a20ea77bc3cb1ab12f1e5e18bcf06262f1a46ec8dd11c51d4e148829d0ea53bd60bf81770ea93bce58781f917293bc6068834685bf0b7c778877f04be1cfa778c25704b21d3216fc7690ebe099439c405580aa0b7a777c0150046028a6f2c00f1bc93b1e1eb8ec69ddb0a4440f48cb851e232a775c46318c93ba621982e69dcf0c545974eb9892e07a2439c873110222f414988368b1309e42c44e739d7239ca772c46311c13b8e4838837052e22f275cceb901ba1fda765cecd1d9520ae1468299053620aa468c117022a2342770c299051a20a2439cee110260a3c4394ee185320a344134edf88a60c3276ec08100fe05d276dc1d119853b660ec8d0502de08e246ec3bd11b9206e06b80db1035371e14c8cf49adb03146e3464387ae35b428b86429daf095c3b445eb8bd60a8a76acdb70be5078e2b2856703c608f40b7828a9da706140c482368cb315942b085468c87190c32c442d885a112a561cc0d1586300a768cb41069a2cba767c04901e13b3616182bf06f93b2e64183829d93048c1a34ec785f616fa75bc3831d6e0df2762c4a709521eca761c4ab0ed13ace2b684a71d653b0606c81408b5b16b40894ebf821208f275ecebf1d7a204a75fc0d701b2227275ec0db10a53aee2b085670a0d3ae606b8e729d6f040c1a3422181fa088275ac3c9075d3ace1df8540956731e455d8ab106262aca297c52f0ca93ac65438a7f0636282a16fc42b05bd3abe189867c9d5b04b409283469d57042411d4dcf9b9e172a754cc5115d20c5461b467f82f60a7433f4e338c8617d20a1ce33144207e452741418282057c0a14ea784160dc47234ea580020b2a751c2670fb53a8603181928457018c1154e9f80b6016411e4e9d862619da115c22b03253a6e18d832a9d3303140f44e9781960d2255fc27917792af655f831315792b0e18a8ac295db30ec62a831515d93a5610980f29d27121c05d81d699430fbc1f582251c46006c0f6454f830a153a450c5711141178624785e08baf00e465041f783ee175a3e1c4130f853a4601d8e1e995708246554ca38072328a33ac4110ce93a3e1b28e869c8f106c7234d43881a350a6b6c11b1ad93a3620d8e8c9c33010470c4d5b82f6356a665c18319951a1615a86849d1b01041654e8b88360db47234ca986ba32a2744c0770c613a1e20b82cc9d0b0e7c1874e83808a03d26cac4e91b293a06216842f0ad139fe24b820f0999088626b82209cfb06bc71d4e7b8042004c0a780a29cf3114c18741078ace041c1c18e7780c205d273ace75177e082c5844e7583f607e45a646bb893607aa21dc185057e10ec66746b98d721aec2034c0982f606040bf873697f72fec18e831318112fee5ff831717f539ce3d280db10a939c67388e7310fa035c3ea4e7381ba03643d64e718f32202406d883090230a3414788109cdf02a4236832c9cdb02341d2830e9c8f01047234da78af2141a450c3b90a2636646d3868902be22826f6c34307de37b2654c03d041632a2735c3751b8539a610781e89b7736ec4314e6780020b32732c65119ce19aa717c01b1c5d398e14780e684db08941364e618086020c0514dfb8b5202f46fd44b386ba12ca72fc05b1cbb010c0394e5b844a07a400d8e229cb3084c72bc15101e5395610680c508bf012407a444588be1112729c05b00e516661678599013933ee0bc8cfa9ca3011468680f48b7f16fc1954e4f818a07aa726c40f196d392e24b80c5042207aa70dc41b1c3534ee2c0862d066e0cd41f282fb05ad32a62428d3b1951248e494838b1245392630e83009c8f0b3c6b78e1a9c8b125c0f54e438a621fe269dcd3b096933de24b84ce8c7333dc0704603872218e43014e418aee11b40c0847d88fa0aca71fc577055911f623e85f89aeb35d429e4e3d818e0d0a66cc2c319b135c62bd83cf1b5d22361e1809902f215bc14e8d71111938ee294812d0511) (q (ReplayFast.packedGroup 6 0x3d1a04ac31b05e20bcc04a8bb30346291204ac2f305e2050c04a8b090346284204ac2f305e20c8c04a8ba1149102566a382f10576352420483ed07de385c0708095177e00e41ba834f090a0cdc2e3864717390cde3168333072e0c22070c2f305760cdc07083e98346293a070c375084e0adc278834f090a038400482dd0c26160430786630cb60fa422284ac866f068c52342bb85760bcc17481a314850aee17882e917610386242842708220dd427883370c5e18b42c186711c5902561788bb6801b043405e82bb006e014c1ba85c907ca0b7430b85ab0b220034070809500e1172608680bd006e014c1ba8337177218d20a1c31b0646050c2e480130172008464583ed0842292c0868e7506d23f1e10585d69ceb2ed47428bba9497172400981431916107c21080b9021a39d41a88a4a9ceb03540d18e750bad17267e385c902860bc40d18bb7017a10546518b9c9c5710842674bb98b561644070809900e117265dc85c902860c6c7154bb982860c8c5dc4fc78b92050c18d832306a2292c5dc8e2b9bfe0bc40d18bb297730bc45d0c1a31771292e17881a3176d17261f78c8b00220ff418d85c905e20c345d945c98346050e06a831b06462e8417982f105d2292c52184270286321400983231492105418d8a451f8a291c05e8ca3147d050e20a8143149e333427885cd0b92198c2c18e2b096d2e861798a49148a2e84642801306a2291c7e2c4951bff0e7c1a34ba186d2293a582c41d083e2eba2c5c1fb040e082c58245418a8207e41028ba08a832c940fa8b0c844303f42c5822089530a7c2548540827f045414b813e903b0fb41fe84ce900f201c4158ef9103915fe1f78d48894b126c0f6437b8ade37fa0b0c37b05cd02de022857e816302c40b080b688c3129423085389f8715c408b83bd1c21358e0548d629a4b02a46928e6e9f83138c11d823d03ba09d277ec56f1df93efe1f583f7099d3ef6260850a9e47137c2864bef97de3c8a7ddc25b04ce1da27dcc20d04e93ede37286e300551ace35986b100553ed67da8ed70fd53ed612c82650f5d3ece3e888ab048a21e27d8c187037d3ebe2638ea387ee112a571c34d06ca2b8a48cc2631d45243e400826112091ff64878387071a1ff2487c93507161fe2450c2fb11411f9648787e512320e243f547e5870e0e343f2490f8fc6243c1c589149f5b0fd41f6844a9eab061c7aa4fab994a31fa7d4c4df04713e9e14b88b29da33b441b3835118593e962278468867302f41ae848506713e8e02580a29f43048c0c183cb02ad1a3e1da868e88e313741be412b88e215a2093c12b024d3e160218f849f3f0224186468b995a3bc4652412d825a14a4143467b8d1617f415844f78cf613da233c65f08cd3e761f98405098d3e6e1b4898a824f049c015487586ca0d841a789c9073e271a157c875055d3e661b289ca9acf04b46b34f979dea2772290c5210a4a101a7c4c4171f113e5600a802701e132360088c8c80070f5c1e980029f27377c4a74f7f9efe3e1a7c8c369128901e601d80790c320b2a182c3d707a601f422883048b6b3dec2da8f829f1f13742834f8d803603c27c5c9eb05ff3bd44c640038c22160430e860105fe000c165407987ae0f4c03c4f8387a63e0a7c4c359059a33bc7c3c3d307aa12141994f85810a00aa7c1c53107893e061ea810d06a20e442db8f7f8c5a18da7bec63d0c253dee1eb83d3089a0bf27bcc10d0721377e1eb83d51bbd38a631e839080f301e417f42c9807e0d6c1648cef0b6f0f4c1ea80bd066916d630686488aff031c015411980a60b6203dcc9300f606b408c857e88cb14cc20884648283137c2b4408f811e38a2057c17d01ae02640a085b50b6e16bc2cf811302ca02ba7bbc4e50705370620c8dc09eeb2d1c597831116753b0e2538ec28933127424c85689ee713842b4849d07093dc621881929edf05dc7b6c1790e81124624984910ad13dae28983b50a713da62bb8f629ecf03ac0768d348b6716cc2fa82aa9ecb136c26c84069a9f06046a74c9f830202a42bb846d1a35026e04d8c9f06013d8e0c0806f1a9f353c05a4f5f888e3d7a7b0c51d0a32158c6d384bf1d6e0b846674f5f8892333a7aec46d0152346a7adc4b91b4d3d6626e83829eaf10dc2b44f55830a073a6bdcd7b04793d4e14a829b116d3d460c082b09e9f353c0594f4d892a0d0279ccf3918713d2e2218e409e9305c40ab4f4788ae0c226b0c275195903a62bb8d610559038e074800501c53d1617d846d0ade118c1dc851308ee19b42f88629073a3c5e0b1832a90b70a4442d4e9186e21ee2706c0311c1932a620c8ca89a17104c7484cab882232aa33ac0370ce906d60da8d0a9deb054478b4eb582fa3bd2129c51d1d69088612982209d1f00d47474eab89d23aaa6e9c453197916fe1eb85be916302f46e942519162094447048b18492098c458425184a222aa7a1c26104c61fda79ecf431e7a23827a1c26304ce1f427a0c3650f713cfe1bc83489e7b09843f548c591be231414788409a671c9439583310e352da65b481991831022e045827f019a04ba34ac6951a660d9c1a68b429e77192c3024f3998be0d6c5a64f3796ca06646004f35987206645b94f33953e06645654a2d945a068c0cb8b7c9e632d640cb8a5099af114466b866a9e073c0c7824f2f83b2349a518cf2f033e) (ReplayFast.packedGroup 6 0x5c05142218886325a09fc13f0442168c1cc4221857e0b0416182210e2a1adc38e8ecd06fe1aac5d1856302de0aa41d8869f0e321c6c38386f502fa2e945d382fb0df216fc08b86a08443088439386c10d4a1ab43804221880600a400f83f1004a0ffc1fc8017057e0b04161838d0d723b341bf86ab09a6158c0b782a90d7e0ec42b986990d7a1ad437286b305f602a42368d570c4e156c28986c50442074432145bd8e26118c386458b857a0afc16082c30e1d04fe35480ff07120f541d982c105861bd438d8c4b0d3e1c1c0bc8099015211b439187191ace162c36f8721054e04542de813e8e47045c17d896b0b7d1aa6014801f004a005c16082c30d321acc35a86b70e4635c42c586a90d7a026419882fb15a51c8e35b801f002e00a401286b30d7e0dcc15e82c30d8a30b423180f11da11c2660e872c8df30afc76682c105860dfc0b785630762168c20183f10e321c1c38d8721098e0bec7a2846309e23152356c40307e20af4161838d098e1cd460987308d4335c435486c7057e0b0c1bf816f05823b342b183b10d4a0f42321c2bf1d9a0b04161837f02de158c1d886ab0552134c2d183b30d821af435a86bf0ae611b432182870d590e6638a86a10d9235c4394853f0e46144c37c83b3057a0b04161872508c615bc61d84a31ed61a242f88c3f07320d3461246a18e4a1a8437c870902f2026423680a906f602cc394859b0b16188c39182fb1aad304e2318c3a980b304c1a68c04987f14fc39186f905f61c22616c53f187e1af415e82c305f61c1c386833108c62b8418a8c2c987f0af416082c3187e118c6998ad30642307a61fc2bf05820b0c61f4c4b857e0b0416183890d8e14fc6b887190dea1c8438d870708c60bec61fcc4b06ea30fa60ec38b070e1ada396c71d07121b02387cc1f06ea307236dcde31ea11b66014801f004a005c35946cb85f632ba355c2bf0586168c62786ab0db60e3436c4221857e0b0c1bf82c11d9a05bc2b183b101f6313c014801f004a005c11086a50d7a1aac35a82a91ae21afc35486b30d3211b408b82fb02f202a42df46a5857e0b0c1bf82c11d9a05bc2b183b10b4600a400b838d0e5a1c3c6b880f10d961c0435280d901320bec5484221857e0b0c1bf816f05823b342b183b10b46313c36c871d0d6e1c6415483d31ae21b1c34f8177022e2e94110413d82f6045c09e4d1b8a2615c429e4d1189be36ca656c4df046d2ee6090828288cf19ac1898c9308cd2ede0ff8e1a90ef0f541e9833a905721dc4154ba988263a7246accb905991bc62b1855d0a111bb62bc88d488a305fc1308f04860701f422883028c57158c2a3458b879218aa2a0c58b0a811ba62b980a908da110c68d46e7845a064a372c3d70d691abe0d18f268d372a1c51685371e1918ae16082c31c6118966ab86250ca504fe04c813e8b471374766453f87962ea205ac6e70d36344405a8bb70dda1bc42b782bd05821b942318a77150236a418a866d0b4202c21d4c2970a7d02d616082c3016a1ba428e83c9075102d634d8bb70dda1b9c0548bb91aae18ac2d180b502fa1aba5dcc029003e009400b82fb1f6d2ede34d806f0d5d2ea609183aa974f11b43834ba581521c1a5d1c2bf058603f407f86d9189e1c5208ec11d01d6055a5d0c49d068121de14e88069057201c4158876972f14741a34b83840e15025aac1d904e92c1e148853e8f473af43d180dd0f6d2c16109827491a715e4286485b8986108a413cee310b6209c14e88d290b70a3c42d44c987da1322499c7f5071624ca044c495068d021e043808908b9292e2b385610a1929263ef82950f89291e5238b1f06ca2c92523c36706d23012522c29f118113a6081838084e31374274827094872cc41b08b2a9163031c741465b89ba0e02323cb2d06d230e2319c09f191918561a888b08b9309e470581ac8b232b546564583835e073a22dccb91d190e8e2748ebe869306dc293828a812b196c04a832106362e941868647012a0c842e48a4107462eac1778ba306922e9c1ba84270b060c6c5d282c10802116c5c18a43072e0c1c2c88b551d12176430a863305ba002419a8351160e363c0e38c708b230c8404a83a30b21290e18d8321012a2e94185865b80220c8404a85830b92290466f8647812a0c841918ba906362e941d2c3a5011b02341854349812a0c8418d8ba506462ea41cf8309064202542c185c914820c6c5d2832317520e7c0a180cb10ca023c17783f507fa0d246ca8d09039d17261d18583064202541918ba906362e9403585c9174e0e7c0a180cb05ee0c2c184808d07fa3cfc0ba45c9812a0e8c03582f7012a0c8419783a3175616ac0ce8b548b573eac69c43a38642025418d8ba519320e8a256c19716a900361a8800c87470254190832317520c6c5d283a3095a0e7c4328143039d12b604a832105da2e8c5c183a316aa10ac17a8a4100a62e9c1ba82dd0c2e176c74443a3864202541768ba30b060c8c5d4831b174a12b42ec8633039217241cb839f07462e9c2d58375090a0d3c19945c985ea172434b8019061517260e481c705ea29042e48c9d033e2e5a2e4c175011a39b42228fad19c63ea22d5cbaf160a03e4690459183322eaa2c1c321012a0c8c1ed8ba8895b025419081c11d122e0a222c45707460c3a19bc499068d0aee71486128287022418540e18746)))) (q (q (ReplayFast.packedGroup 6 0x15a2268c49b09a12ca60888b2889eb2d4427a84f318352d465e884f117992d0e1f581928dcf10e43734b29821e285258accf514a12c1e2608aed8af2151a56dc193023e04140ba4ad9829e05240ba4aa796be09d254ecbd104162c3a3accfc104e51d462488406875b0eb43a8873901ba1cda3a8c0d901b61d421d6c7450eca035c3ac4127824e0eb2518c0c90215288e20a8419169d27f635b837e92d73df41c7473b8c7a0e3a13fc27f037d1cd624d81e88e4714843914733824a00aa398ce3b1de1154e6cc855319c11cbe2bd83c907b91cb634e81ce8e57018c02f81748e5303442508e2086ab3aac1a243538e520d4c5a1836b16510d4e1a9835516611ca67838b488e4f082c7484725861a0c2c22b83ac8b67137428642af82f60a3c1578d308b5b05ec14c85b30b591c8e24c8e968e431b24284471f828a326a38ec57d1f1d075e24781d68e3707040df471987de112a38bcd2104791c562818713883a1c4675188a28e1f1cec120873e8e1b0dd43868de91b85100613c84008e1b0dd4640470b883207ec78c44b5896a0f9c67544d5801e3e32110c4d50ae60882384cfb511c21f4412f88788df7014c37d45498a321522383c1a1033e3ac2382ce390f2e0a443cc4703802232ca380c04319bd1bfe26184bb080d1bf6062821101e91bee1ba810d017a0e4431b85810c5a37aa181c31306063a3237cce3b03d91b4e369810306fd1bde26e85088deb144c1de82ac8de731ac59546ef88c63c0a33fc3bd0cfd1bae20e84ce8dcb019473b46e38892111c20346e197962f241a98bc28dbf06dc70e84068dbb028404f86b68db312547568d048cff045c6708e330cfd1b5e20e84950a06084c26646d386fa365427081e88003000400480e48993105430586050ba2198470d8fa503de14b4264413f877211b409f44338862061420e84ff01f2124422c8406816f10cc7ab4017802e02da368c0171f09148600b8520824f005c093411f802e047a367c0171ebd1b2e00b8f608d93005c7b246c7802e3d9a362c0171ad11b0e00b8daa8d83005c56c46bf802e363a2a7c0170a9d1af600b8ce48d73005c6674105802e041235bc017190500ae00b802a880f005c20346b5877211b4231856f0a2604fc344853887ff121c1ff46b386360c845b646ad83322c62355cb5114451aa61d182728d4f2a740cc8ab887e30d841f846a387721b2a21bc571160d01e618a807882c310dc0b046a1810a3e8a34fc4d91eb51a7600b80151a691a6e1b48f2a8bbf0a3477c45ad82f6371a28bcbad012a2a9a26bc57b1a8910160b5823c8803123c2ef85e087f702a46a743cf96c206645fa416783023c12013c26308860b0a00ac01502cd007635789fc802b3ec40498eef0d3e35c400a86a30e161bac37087330152361a00aceef0312009c00a8217042a05446d88f9c802b3bbc0c4801d030a0fec00a823f0802086c6648073079e118c5434401847e060c1f983fb02a205146b983cf080236c42254401830a1a6a1e7c6a70e221bbc36180a91ed1009e0c48027002a0f3c20086a101ea2e0a200c6d10da60a4436743cf9dde1004011830d080a009c1f98185079e135c5128a3105e22fec231815107961c7c26783470d29135e00e801500e50f3e777801d030a00542d683f307f6005421f844b199215f46458daf02a20f2c52387170e0a3d1438f428b8a2a0ee417d8d5e82cf059c7778fb082cf1a740b383cf0e061bf42b786b10de602a4371824d84c23d8a0b3c6fd0d3a008c200830d0de60f5c23680a9049a059c3548f5482cf06240c283a30dee009c00e8023030e00540b88173047a134c2b184df1dee0a2c37f86b30df61b742b980ff02fa0a9c28b811b02cd0936379846d07ae060c34e8189030a061c36b86a9039e05c41ee8d711b6215ac2ae87030dfe1b8c14584d7030209341598ed50db91aa62b08dae8c4b0bec31246a58a3a1522350c40507e6133a34fc189030e2ee22d6c0731e19044e0be806f022502d60bb85ad01691a665b5819714dd190e0c481871a4d18e623781ce8c4f189c1a683511621189e58a836717a916f623682c28b4705442c5c0851ac9156e26d843c8a7f00fc05e8639059911f60b68f48855b15c46ba82ac88070a6c42243ff83f637021fcc0350f850fc61b2834f18510ec61b0835f069630ba1d5c29711090e661cc829b0532215a1ccc89f053a203a161c57708f90b065768adb184e0c6c56742b1851e0ac215fcbfb181a300c1888c16857b18b43388f14827f18a42f882fb1e2e354a05ac2971a5d005e15f82c3002e0dfc0b5813f1d9a157c1ee40298afa0f7200fc3511851005e09f840307e20ffc1fc801f0d72005c6d8855a802f007c36483ff07f20fc420186b9027e00a415e801705861c5407880d918d62cac012c34b1651007e09f8029002e0e6438480f10afa02d41ee8c09054a05a41d5801f071203fc363871b0e321a7c3838ba7174a1bd408b8ec6803f00a400f8025002e1af435b86b505821aca1ccc7091b6204fe1d885a3073204fc0128017014604c40a8853f1ae2312c35b82bd05863b442de82c10e5e118c39542c185820b0c19882fb0b160d9c59a43b18b460e641d8813118961b622dfc29d1f85168e09f840307e20af416185a3076205446b884c70d2a1c7437c86f487630ec409f455b8e4e0e3438a43b1804a) (q (ReplayFast.packedGroup 6 0x2d413584df1b4e12fc26f8d86816b13045408b06804b0bcc38182f5047e01ac6ed8b49004a382c6f580b51b6223ea05ac23f00d637ac38182f51c16343474182f307b6315454883b3103a128c11f81bf038607040e281af04fe2d4405a851110ae39a45b481f9184a2a92012cddb169234342f1850104d6137c74182f30e060bd411f806b003e0ecc7058c55004902d61e58d3d19c900960df823d035e03ec6a08025166a2a441a88e7110562ff2012c0b5053e036c5908b1e803f31ac00f83630049007e635801f0de5339628084911c713156381804319ca028a5a4c2f518a92a561908a9494872d245214ddb9bb6343c4778db09bb70bcc17a885b05de343400a855b04d2343417a8ebb0436376c0d7857d0949156e25d86c116a2376c22c81c10ab61bfa6edce91037d361e3608d86908b2324471828f1089215e6ed88571c0223da13fc20f1aa63914113827f02e91be637c8ef09d2f209c2218828927b09cc0218e5f037a30a449e423d835e07140e086bb0479300e0e18c029d23010c72f872c9bb7376c42b478b8f161d141c5878e92673a4422189329d2324dc4948de90f1d3a167428c5f06a22d32742c34f06d22cfa57bc34f06d22bda6bdce5f1a1a1c0c00a8043037a041434e8fc10d82073a6b9c273002a347c6b98d7b03662d82601c6c1039e06cc5b08c029af734343818015008a347c1068105127b1a746bd48fb8a1e0c62477c045029a051c66f47dd871224f23ebc7d70fba0e1c1c587d48fbb1f741c488f48faf23ec3eb838d11dd39de28384990dc539d61fa8d090c71232e14e88ca9b0f361c35e40db81ba036c3cd4e69913e0ab443e429f853e21e4405829d111d38e62958b509c630d3c563440386ca0d3c5fe429f8806238c14f882c88070a642014b2186ce0d345904d69905220e26a0c16f1ad131c61028e1a975b00fc6a0436f808605140a58cde86af31c407a40b590161ebc44780b510d50d4e5d6835306de0d5a716c57d1e452a6613a826b0afa137c283425382d2094a548ca9115320c6c1908b269b0f06442ad4ae99b0e38b4189831515d138b66c38c3706362b2a22bc4571c590c2622983089bff3a141fe8dfe9c5b1ebc1308878819303340648174861f114c1874e29994e32d46d44e0b923231526f5c783122623644858de98aee0fea3dec25b04aa090c3de445784b609543e8445388a6115a6d5c33f0cb508ae76f8daa839b04ac11581cc9bc7099476b4dcf97ea09aa6e3c543150137060a08bd49b5b16bc0894d9988b211545a84c559d7615f42858a81028209aa23fc47f18a92a7e0208d988d672dc43598a9e9af3155c6bc4dab8bfe15a248ccedf061a0c2c2928b508d87137c361490f9232243a05ac0d90169366601c803d151d2a062b1855d0a0d1c661fb871892432a04456824f0fa9215e4118857052220c2270c4c71baa138248ac9150886244a421c92111c20a744214d8f9082247c14e88de9a1b004c6864d3b918e110c4624b099a7608140fa8b089a772e740fc8b22966b0d9c1a68a93062a2cd22d2cd3b0b49361e61187b91b072ecc0fc8b389aeb07641424d738e06011403986c51f723a7a6b4c16b02a514fe1ad853e972f14645cb4d5f882a3e92365c6cf0d95354e24b8e6882c301046d6406580ca05826a2c39f07da0c3c01083ef068d34a600a84068db705e436d4d198ae634a2233c41308cd11862b98460895315b42544cd78572335a361ced30d8533960a781490e012db6102820716392d261af8b4894872db45214cd99c7633625a4c365169132fe65f8d18985f095412d87de977308e4769810484bb3394404825d10710d5e1ab8bb9185d34d647b829f10611b1676986c49a63097c47a4d2d84b2095c3fb44e189c20df25f1c31317c521a6130870510d134663e882490f7d2a0613082490f812916529832114b921a61308d310f9d0eae1d588688bbf177c5224a0d8d6e0e02503ca81140e0c4c5064a8186420c545404bad9a322eb469683529a67032c19b4d31851e1e9a5d3cba70ad134be24a821a99eb05ec15948a38922228a672c25504c61da2670c0eb01da00aa667cf2114c1289e0cf8195144d31de63b8cb3834232be0cf8a6a96b32d640d0819516cd326e50a819715e1325e66e8a529907373c0c54b5996b206645e64c7794a2068c5e641258512049439a828481e331c40784c618aea318262acf731eee101a625cfbb1896095412e87dc9897312c3b44ba589ca2e92627cb5b03322f62625c26704c61eb25aac23b16aa08f261fcc711d9d30b60f784ca985304141394c2784ce098441c44eb8d6e04142754abd957a309618d8c76979f2f3c557832117853076140821689d710bc27547a78e0a1e9a59dc4dd02152b165628b3a982f2d8411e45238a4e148c3714c1388621cac56d4b4996da2d22391c7230ad130362b385610a11300e21e840697f7126468147a39d7a1e8c3fa45918b2232925fac57902812f5621a81928da708b42b4415d82ba1b4a5dcc36d06a52eb61a983711a31034e069802a974f360c27284068ebb1d7c39c824b0eb92e96170843c958b2b1408789fa96772b145004a999dce2cea548ca8f15320c4c5484ba397460db41b78bdc97472f5c1b88bf297070dac58b4b6d86ce0da41b18c3496c3139c271840688af115c2b44b5f990a142a5a8c4fb0a02) (ReplayFast.packedGroup 6 0x38e6054817d04ca3c2c718cf030bf616843148e9b0165384e6b880f29b773b4c11b8c7d892e101a367c6cf15d906b622781ac90c3092c12b886097d331f45eb834d17d133c60658fc490e30f2c6d744698a6e11a21aac3550e6107f60fe8e928bef17dc4384ae39aca2e8c6d74acf95c633c45674dad890e375a09dc179013204ea6d5c72b0dcd36660d18a04947728ec53f8a1d1cca2a22140c49b050215a2526ca05021a2a424ffc9ff012a29326b0c51f1a5715ec2a34cf195c638c2469c50b11a6133a503c4210a0236643a84a05940e2812456c1a1033e29d2121cdbb04aa090c4564cdb95f22dec1ad8b6e998f106c66d4cc1830a019c0154c738346287a369c1c90da5314662d838494e307d41038a4e947328e467e8a70982706545b74ac398a20c6c6114abd957a2b0a5d8cc4703f62ec2297c4730a5d3026660822902592f2e5a58321152d2cde18e8313166d281653b8a71063628120aecd9502b904ae273812a8e6730243cc456d89761b8a29cc56d0a71034e08f80d285070a0c709873296c328540d18b2295eb1c14037875291732bd40cb8a188a1b15f4286483390660a4c45c4adb809a3c7a3d4c7a915391bee1a886fa8ee337946394153802a054a361c2690d85139627287708b6715f42d941bb815606ea081c1031b551c7e0c28c128dbf061456d422187aa0882321c1690e3d100632186de84ff07d420041dd84fe215a09cc1dd16c208ec3608cf0812305bc0b98090826f04d409c8137151903360f480cd03cd04d65878bcb026a2aba610c0c51d32127c0f2426f9ac209ba541cd2b03462a0a352c57b07921a925b6c72b03252a764818b6d15392bde3dc8bc2920708040ff82031649237617382f688ef15cc23b477185c20df23adce8503322bda3a9cc210ea61dc4147875a90ff05e404c8cc690e3237441645f790fe21c441d41658aee0acc12685f702ca36b243fc3bb0786240a438c3b910692046438881110fd246e1748d94876f0edc48d4e0b9c420fdc7114a0d991a32445064c73802a37f43684c05909e1e7a3eec38d0fb929261c3874680d331cc63d806882a71b1c0a94a4186821a52201c403180912be27884ae916f290426a4353813e028401540c3809231b430f80c3050505b643e88b7052620c2022c045075612741a9415382e205b40a9482b9056081c507ca89032e2e02415c207100f068c0cc8a328f9f2924146829b0f9d177e0cc8a0e87570eac403882b0bbd0eae41583ab100d380643c882d052622ca5b2cb65032e298266cccd915a92e9e5d38380948305340a38174895b12b45204df99452066453a409181221ada53eca7d032e2dda6ebc4191bae062a6f5c21b0e621a5224fc49f1b45376e40788890776226a5d0c51d17410fc614282830aba05a41ee43b187620fc213fc705071a09fa38bcb610e2d2ffe7908bfe919f3d4c47b828d119d19be221866e98b7157c5d34c358f561eec14887ac88ff31fc1c1855f08fd127671d8ef109390fc61f88c35069a316a24ec285050612747564da7888611e25b9ca79032e2dca6c3cef11c762b5242ac09901610dee236837a8cdf19bc23c484f909e21525d3c5630ace2e9a697c0c903d11cc63988dd0868f3bc4697834698a30c541908c508f4b098c3d24d758a4e35d26b9c7690f62099443d4ad386b60c4c1908ad29a573ce46958b3f06b22cb269acbfb1acd32b606286ba8fef1fdc3ea82590f651c3e387875c98d7125c656452b9a062fba140c2810a552fc62298cc497cf113c6354ba382a235925c1cba316222e0c58e4be3948a280255dcd3515760c7c1908bf095772aec18e8ab697b72f6c6b9831d17c52f6e5ed8bf106222f9a6becbd90346294a274c1ed1ba213a26bdc0a1013e1b126b9cbd7062e2f4a6b4cedd014534d65ed8bd706462ac265dc0a3156520fe41f88d9051e230a635c4151976062a62aca5f0416284a612cf430faa099c47a4c0389320d025fec1b9014520a610b8df904391e9e075854e837302140dc845c8ddb365437647058e0a1e9c3ef828f0f9d09fe414827e966b006c59a452b88b214aa427c38b109d2f760e08a2497a30bb40344b69832a28a20ddc1bb039d2c1e5838b1106d22f725a4c3211e41107e20f8d20966b0064097872a96432d8411b4b0786ca0d9c58e4b05883a112a574c6e3154b115422c80f891f7365447d493d97a20d945e1485f82e2073a374c06f02fa1ba239dc60709e21cea376cea1070512de3768563160d12c625b83e109611ef669c82f68f53393c5cd424f9cde02a46be42498f7a093c3d682490f51093e130824f10bd24ce375849505da11c247dcc7f1d423d62379c4ff09f21bca21ccca518fe0df41bf84391d411bce35e84910dd5033606682888d3f03240f5455b9c7633121ccc8271d2e110c13fcd69117e0a5c4844045873234d443e402585de0bcc6868703002a0bd411f806b004a09cc13a8d95008a2c1410785e3127a06fc64c827f1bd62ba449987d684ff3b443f28b35152208f61a88c1f06362b1a022c2f304ea0bbc139823d002a0bd4633821b03ba108c6bd8044847b09d417982f5084635ca022cc03037d009601284dd05ea0bbc6ca826b002a1c0c7658045070605bc1be823d004a0bbc6ca826b09860bbc686801505ea156a11eca811b3a374410d402585de005417a80250d3e))) (q (ReplayFast.packedGroup 6 0x163c2d485c70b0200f400080e30262028c041822100e228ea110ce65171501c603882dd05b60ca47208221054e0a82204c6510b9e16a4105804b14d6303c3498c8b033e06f405d8bcd1e1a12746508b9c829b1054237865080ef0ba4083814700ee0bcc50e4077820e051c599800d00a601dc05c8033057206f457f8b2300fa379c6764077820e31bc1f582d1028e2ccc6ec80771b2a065c57c805f032501de0298033001a340c59f8e85090a0dd403b85c71a962c8a0a3c04b07e5041e0068317062630c41798a85001a0c5c1898c31020e351c631831b15ca065c5be82e91886053462b834f028d053602580c719160fac1f78d071b2a153c6f28192828f003418b83131862041c6a38c63090a00cc029837500ee171c6a58c14820f0034189831718620c6c572804b168a322c2108c63001a0c5c18d8ae5037a39945c740778b0218b416c82fb066500c605e8031021a0dd42d280e4801b00340838ad715862f941798706801b041c56b8323189a2b0c006804d1a8e352417982e918a60fac20483ef14fe302c61e853319da081c2e385cd0b02198c01b8c491922341c0a3814d06e6246c6408b6d16f100de1a78f14801b041c56b8ac3082a2ce40068c4905e629fc01b82e9032e30f45bc82b700a601dc0e08b8c801b0bcc53f82e9001901de0d280770c2a034411284a10df1185659c8bb31b0602ec6c0400d801a30f2083c10718460c7462686f316721854605453f821a14fa30ac367040a1ee2259c53309610fce0a88c8e820f012c64582f305d20fac1f783f3084229fc6298643189a0d84083810d032e2de42598dfd1bca1852259c10d0965041e6298c4d0a620d8459c8c8f028a052c2a68c0b040e33b444f85cd01d6027c33187f9020e12c41c589348c87190c59c86f382a232345d1464386d20434259810d032e2de402f8dfd0c2b33e46248d031b2a064a259c20b0262038c60585a70b9a33b2237c5cd0cc6173c01e820b090a185425940238046190a114c1870d8106ee2b38228831311bc0dd4139831204e2329c41d0de512be7ca8a0c88ff061423f440b881612ba2abc0a9022e0bec09d85b10c46190419585570ca505de0bb817902f61cfa09bca271e6104d609b8135156e04cc58b483f907e15dc2b8891e907f237c2b788e28d6f33fc525845c80b7016c5a682f51442065c0cf8afb0d6e2c723e7c1a31699016e02d81a314411ade41f82770382072458087cf0d6e0fa241fcb4f05ea28840e081c9107e2c042278033144606a464985c7031607bc4228e5b0a81211621881850896148c671483f83822c040e487cf05ea28840198541169e288c227818b19ce06a23e7c2251c6a328400d84a50a0a348235bc2791649016e35b8b4f05ea2d340d08b1d05ea2d346868b2500b6003c0218a9b06421cd40cc8f2107d22bec0f78e0a80b70bd45a6807300b6066457d46b785e62cc21bfc7cf1869017e6f2805f00c62b62083c02b0dca1adc083837e903f113c29b87c286df11bc69642359a1e08d41b781be846b06f40d981af11de31ec68f8e4b046a1c0c17a82f3061a0c646d88ccb197e36e45f4891517b22e6439a8bcc8b3300ec2cc4469882611a2405c15d06891f360d08c4e8e6b07d479042678e6a098413388be8e6b1f3413187c48ccb0efc77e4643880e1b040dd42298abe08a439a44b785f635343328d188967121425940b5816a190c14784b70fa1190e3e384b7896e207c1398643108a293c405481f896e02d44058269118e22cc147838d118512de41f880b0c8612dc42240b58eae20b446280b5118e207c0c0879b04ca34ec16140b5816a190c422880b10d612da05ac643108a02d4405486b905a10fc11f88c51c8220f240fc46d1079202e700886b103e0a34405486b851e0a6443548b3916620fe463838d107d22ce3218845105a22cc1498879149f130438fc6cf0169190e3218eed1059190e14e8fa68bb329ec0cf8bde86fb316c1be43e987d22d5c0cb81990c86293a2eac5410f7111a618e846887d33a741f48bbf17823a6c52784150baa19dc5dd45d587d22efc5e08e9b149e00cc20a85d91926171c0c581ef0a8217546de8bae8bb30fa45df8bc10bb22ab40e08b85089e19ac0d58bb500ea1c7c5868bba9d3b0fa45df8bc11d36293c2ec8aad006607045c2844f082a18043058c930ba219ac0d5818b176a01d42a0871f8092162c0a581450e3d3a6e1f4864385ea2efa2ecc3e9177e025432143e987d207045c28bc11cbe2ab401c840f1d1202542ec860905960bcc5d74d7b8f4e3b3a586cb0d0a820d9c3dc46439782190c2ec86091d1a2eee1788bae8c8707047448b848bab025418e8aad1cae2eea2cac39f011d03de07b8057001e190c0a58656813b01dc2ea85950cc22b3404e82971f4934c61878021066d34b628d8d6a847735ec63d823a8fef1fdc74d8d2d1a613a6e3b4826510f93a661c08e97802a1b746a04e39837a073a315c55f0c551c7e0e3871e8d9f00543674b6b8a8a150c2608e8108952cde0508c8a94833adc5204b279eea2cdc5958317164d15266dc85491a252d4e79d82ce875f11b471c438396d607ec5a9437f87060dfc2af8563075e0cda027c0ed009d396e1f783eb1cb53a4e37488e69677050459d4e9185f6166c3118d4c9d070bec6a64e6f8ade118c6d446ef88da1bba734c1cb1e11) (q (ReplayFast.packedGroup 6 0x49a2ddc5bb0f8209043d945bb84ae092c43145a78ade16ea2d2ccbd1bb22c9a2c7c57509ee07da21ecd8b087a03922c6c69b167a016a13dccc304f60454428457f989e1f3460943cf8afe0f3c19086a68aff06540d08aa106422dfa2adca8b03322a5a268c14519c2052c37244b5830e2ba2250c293053d11be0f3851f0d8215a2232c18108da02a47188166885701bc3e842818e06143a0ddcfb9038a14141068ce3195a147c10680c5037613446568c09050110a614887c6881312f4262840687fb1ebc12087be87e721847d943f182620fc43f180db0f5d0fc606b80d91111078600981e117710f8e18e8e46872f0d941b3805a86ef02ec09980de8677081401e85ec865307d465b429f86522c7c14f843f16c20ca41798b1e86530cec0e08329142a0cec72f81be86ab104c18985d30cd50cee578833b03322c8a19dc32905ea2852194c06b16c201ac0cf8c9b161e10c41628cc9148e0ca43dc82251bdd0ca61628a470ba90a7e1788b228513236447b846311e5078e1dd86248253012c6b44045808a0eac0d78e3b0aca0a240948e79053e0bc41e8831882e30bd45e84045875606bc2b2828902e205bc0b482850ace01141f784491a5e07245aa404585e20eac0d78e3b0aca0a240b480150d8207240f183d100890c962ad81be808b37f41d583f107ba3ae463a8d6500890b6e0068c3685ab0e2449f417782ee3ad439942d1909e0e241c6885885731ab457742798aee33d20aec15d19b107f6299827903f90a866f8844a83fb17ac0fe4223973e04cc5554221909a0a4441041f782f6381a0eac533082212d2083c39f10ca34c2072c6b90a9501f63318690806300c4191800d01ca351c03e82e918860bcc6428a7b001e004c0868fc5188202f41a88197033e175c5ba8bdf03de07e4705809481cb00c4174800d0646041c072807d03aa01ac6218d491a8a31041a781f7199a065c2ec81ef1762396c5ba41f7890a17343318691180d039607281d585d20bcc53d40e581ca0c8c0068369021a0ba46218c41073e3bc47e380bb0129041e1748c4681cb19d41748c0680fb0ba4599407b9a8a322c00880131bfd01c620a86350ba2062a018c00d00622a5c0388d4700fa2baa038c2e915a21054179807100a6282a038c2e915a201c41798d4914160fb4019818b0b8e324c2c082dd07c632641868aa300ea06aa038c37306ea2b7c2bf8d0680630bcc505803d082a067c55c80310c2e174403d801c8063105400682e915a20bcc5058053033e043401e82c505f200c41f2842b085201c416c837306ea0ddc56f8345155207e405d81070bba075411185e50c420c941b180e50b4e17340c54107807a35fa038c2e915a210ac55082f31416067c55c803d05aa01c42e3807b8ca2062c57581ef03f210845548c8b092e004c710407199322a8c1748ad108562a841f2842507c6324c31681ab001601d4186830b07da0ff41cb8c8b0676003c0098adf0326246c6814031821a014c01e82b7082a25cc4ba8e2505ba0dcc1ba837719322b7c5518345089e2aa40fc80bb031616342e385cf015201ec2d48d0102f2037a006c00d06260c6c0008acb020e105422682b900622a5c6a38d4905e60ba457583ef14162b44019819f157201c42e38c930bba01f40fb8aa9090e17142158aa1158217240e08aa283ef03141068e21003901f61038ac080e3352c560403180e22bac64282f3001e004c1748a0b15a2067c3578ab900ee2b7c1a8803103de07e47058aa880ef178c044891b07420f645ea4071841619441b4846f0b9e2b7c2d4863f05e6282c086869301762aa41a2837307210006038800d062600040248b2d00ee30e40de8e65171101de03b800d062600040388049165a010c53a844d033e2f64600820f037a2eac7888b8880ef0034189800100e20124596844d00ee2eac0de8b8900fa07dc600407780e200b420a800d062600040098049165a01dc0c585c71926391413b8cfd037a2e22038c00d06260004083807103de395c5968077840a3002038c10700e201dc0a4814f19bd01de6f2807280e301c400683130002105453a80330316171c649844d014601d404181ab171101c620a800d0626000453a80330316173c2d480711872041c226813102a2053c5968c0100ee06f45c4807d03ee2eac086835101be30ac05c83451b0e1cc410781091b2a0d5476e8cc080ef04c41504071801a0c4c000810700e22cb4105807714ea0da41108131180233b42e785a9054304340714221801a0c4c0008071165a041c03b8a750ca2171c64980a300ea020c5c481ad04ee173c2d4820b082a0f6c6b4846f0d2630ac05d8bab068a37441bc8d9480ef2cb41b48b2d094601dc242848718562eac1108e610a1e2e2403a86510b8e324c0d6827715aa09fe012821c8443034400a8149029e195c68b802a80ef00f46df8c0080e30fcc0834001820e376420a800d089a00041798a8905d2065c5c0819f17ee017c37382d118de0fac03b80710dda1f3c6838c5e828f37f476740779bb22a240cb81bd17022e4c02f8e23183601f40fb83e880e337645448197037a2e045c98c1b00be388c13f83e880030bcc006810700ee0ba40a686510b9619842e6866306d2051c0258dd9089a1024299869108ca0f942418001021a06f451d4001841619442e6866306d212c427985ef0b9e) (ReplayFast.packedGroup 6 0xbcc17883d512a627a46e282e913a501c600b82f3035a171c038895313d633b44dc40718b8e005c17982f1035a0ba4038805f034627d2038c957129e01b41b08ef512a9017e67681a31379005e0d6805f002e01c41b089c880e31bb400bc01700be06b4077803501a208241638071059e278c18882bc859f06b41e9858b026226fc29a8207078e116c70d42c780be03bc0d689bb040e1ee215ec1ad082e0b3c303864d07a601c41e28535137d082602f80ef002e00d40d68593035a2624038898c81df06b44e6805f139214c41eb83d3124a1a944954017802a017c02981ad07a603bc4b389cd139225342988209057a27143b88131002e0f1c4c0864f0ba2194215ec3170b69005e1e98131028a052c1e386570c92183431681fd1f0e005c4e3420981de017c18089c881df06b41b28209002a017c0d680ef13e2255415e8989008211344ef80850b1605140a5854d13761afc299820701d6227a15ec05f035a00fc17789d50c6a0bd44f740ef835a03bc4ac80410c2a0bd44fa40ef835a105c18e80ef0c9a181c1634209835a017c029897106d601040684071882e01c2077c31d1f0503460d6841700a625dc4b88071863a2d4c7c1405f80be01c40d680ef01a226041b483d50ca2171c2e7860d0c7e07f42878f79129907f604280830c8503460688ef500e103460d680ef139a104403889c7072a3e1c316867101a226044da85331e2a07bc72b40d1835a03bc1ca89c71f0e18b433889cd195626d202fc0ef035a2734208807107a605444c089b506d214cc104805f138e0af419c405f81de06b403889b502a226044e6820902620da42ca899b03fa2684050809f002a05240a78e0501a22714015830500be1b9430d898f1386183c02a4595841214cc1eb83d3007a352c65485c70b9e17344e3860d0b52198c2ca80e70d2227140058e268c2725144c6898502320c4c0014371806a00fc4a240ef81de01c41b8861312a2168c4a281ad007e3e2470289528c2706b401a85931f12184c4c28e05130d184e2d18f9686e306b41b28371006a164c2268f891f150dc60d6836512b2010422640ef80e2010c0d6836506e205446fe80ef03de1ee21b8c371035a0d94177898300da0bd44c54371835a0d94038803f1f12185417a89f513d2113470289e080e3014c0d6896700e2257401f83710c2a25d42c982f51285164e1b883d51d1e0434301444d86061864757407180a625dc038896f0c2625b422683130606183432f859280e301040298977035a0d647c38071040e2592309c39f1c2e21941ec84988b27014c4bb81ad19d625921cac34f138d01561eb83d500a90c061b081ac80db0f54278896b1bbd014e0298733139a00ec35389d9035a0d943498e8713ea180417a85810d5d014e0d683d707aa1be417482f105e601b404d805309e20e3c31b863b0b0218343258ddf06020e543df405387ae0f544eb895700a60b6430986110c9a1874180873b072b0c8c7c1409b87ae0f5404d8613072a19d44eb439587aa13c46ef838f1efe274a04dc3d50b0a18f47c3838f09e227a2036c34f00da254c0d189e880db0f5c1b0809b0e7601b4180861d0c75026e1eb894f12ae25546ef807b0c2239244a8406d86c20da420883d707aa00bc39d83011912026c30d84a70c1e0e5403682d9130601342c947bf93a201ec4ea459387ae0c6c180860d0b2632440988ddc8e771cec0d189ee8e7701ec0d189e08df306b420883d707aa1be417a82ed0e7625344e1805305b2185c30986110bb617442c2863d0c3a0c044e287bf069e0d8443a89c713923bc42ca89a11336372c4da47bf805e0f541c78f8709e6271c4d2818b032e07bc0fd898f0e52268239dc1ad06420d9435646f9835a1be44e583211f321ab237cc1ad0df200ec34946f9835a0f540d1894d05de270c6ef84f10c2618f41c7836906c21be2399c2f105e627d40d189588e630bb44e546f99302272437bc8ef1a1d1abe08c89588d5b0f5c48546a78d4e06b420b807900760f5c1e982ed0dda3a1c357860713ea278432683211f061ab44f746ed86ca06b2357c1ad00761852356c39f12191a9e0d6803b1f1227ac14a86010b021a9c4e982ed0d2627a2353cddf02321a6e4f482f512a51a4e1b286148ceb0b6402989568c87266c18289c48c2b0f5430a46359d0e189665c8dde8c2b1cec743445b8ba2193a17ec57d0ded06b60d689f8852b104c70f41ad835a0a544e782fd12f20c8430a89db08b6046230ac1ad03460bb44fb42fd852a273c17e85c70c1a0c0c4f285cf0c123a340b0831d13e638142d1869482330f5c1ea811886070c4c7bd42fd852a273c0d683d31c36065c0cf81ef133226cc0e0899f138231c40fa830300b60fa44f2858b044a308214ac29505e227da14ac1a3035b256c0d6897905e6273c19089c105ea27dc6b78c710332016c68f8998835b06b417989ce835b0bf44f28085035a0c744f98ba31c0a270402d89ed18e20d6c2e3862d0b6d06b617789db037a27044cf844f008210541eb83d505963c843e18601052a324c2c081ad000e0b6217ec3d707a6113418982fd0c1a180474645ed98322afc5c8426d84da072467145eb9bda0d022f2c8cf10fa21bc148889e8bb315946e98ef68baf0b0418d8321069e307a2eac1811e9d0f3e1e7857e8ba70efc77545c998de0bda093c02b067e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c40f78de10006274c02e807280e30154029804901ee01ca02ac053002e0f4c1ea81a312a60d340b086010c5a0cd407780b9128e084422f40518172117a01ac053069a00161af86f313cd000e01a807905a60bdc01a800505a6005c1eb83d50232000c4f4898b092a341c6ca807100aa0b6416b899700a210940c94071806a014c0018119131600144f480710b0218040b08ef506be27ba001c0711bbe16043008119000a014c00b8003130e05840d0835f135639644f3400380e2377c2c086010c2e17442068119008205841af818b03de22c407a800300a60bfc4f8411980e20d9c104803500a60584300858100aa397c4cb407180f200d44e582cf00f200d44e580710332263a038ce5f00a500d60cd803500f20bd44ac89cd0232185c2e881fd131a0d9c03841fd802e1b5c4d88bb7137d066e01a800513d500d617a803481eb014c4c28e05131100d600b841d00f200140298035138e253424a81190c22187407a89c91c0a2714182899b096a37545b584cc81eb01e402981190c2218740fe8005138e0ecc07a83c5062e26044e28dd3002e125420e82d300a601246838db9074e03e46ea80151b163b2a07ac053002e1ab41b1898101ea1b5c4c7819b134900d60028003006a0b241af82bb863a1ab201ac0030826001402981190b02180433b831d006a27744f38e0d010a2e8c4c34035806a04642c0860100a6383415d805313be262404280f4806b00d408c85810c020b340298017069638341ca8e0506010e5608c85810c02383400b861313221b5c0cd89a8869704642c08601000a014c00b89e7132638340cd89871cb226aa180c989132a1b5c0cd83d88593014c4a989551c0a254215dce051dea184a07ac0c70a9e3592001c3d707aa104c18983030006183416c86011d4901e600b842118de014a002c00500a6005c07a834b06a201e416480ef1a8e272403b89a081eb001407a862f0c1e0b2415d898100e225346ef82f513950aee07a862f0c1e0bc417982ba859318bc3078005002e351c6ef8301139503d600283d307aa16dc0778335017203d20cec19d12f503d6029801700f2012407a82111a8e268203cc053002e37644c0400587ae0f4c1ea834d00f20cd4199800507c101e61eb83d50c5e1614307860705ae0b641ef8e6680ef08446b6405380f20b2420b805300ee00ec1eb83d307aa0d341ca833506660f8600483e111aa0b621cac0770592105c03c834d00a600ec1eb83d50c5e161430786071c6e0b5a03cc2c9082e005c03c839507b6116c2088077130e0d9c03882090d350b2600b8079072a0f6c22d841100ee014c1eb82ef0592261c4a989eb021a0c843f042c9882201dc02983d7069a0b24226898c85930bbc03b805305923e04190895888b70e7c0a18cf0882f01dc208898306ce014c4ec83210d590e5620b83d7072a242a20bc41100ee0c561b3835f131101e603b8417062a0d9c03c431580a601dc18a86ac882f01dc02983d7082e278c226c3211215105e208807706ce261203cc41100ee014c4c2898d082601e2208c3c700ee0f5c1e98417121a332c20880f2882f01dc02983150642278a208c1ef1e410f661af89ac878f32640df430d874a0c3464c8d5c872b01dc0298321063e27c203bc053057a01dc1ca83d707a635c44e68155125e24342318930872b26041eb83c7072a20f21e3c3d707a60e54424884b139a0c8c23189c9079221320aac3cb0246060c0aa4395826626d203bc2bd00ed0b1e1e5830a81370df42388e0280ef0bc417982c7002e3214009800f05e20ba402983950136005c7c08071032e0d8c0d1899713de01dc4f443c586c601c21cac2f105d20bcc4ab894f1bbe185c2e8894b0673081472642c7928a068c4c542bd857a0b1a180c11906710af615e830106730bd44a64301857a005c0cf8197134a263c2188cc8858f0af44e582c7059f068c4a642c79396066468f898e857b351c00b42bb9bbe04644ab4053802e014c4ae82bb1a8e259a15dc2bb12d20af44b782cf00a6257400b83d307aa0bb4177897512861a1430086070c5a18f4707838f12c213b41088e1309950af6029895d002e0af4109896305760b1c4b442bd802e014c4ae82cf07a60f546c280f3005a04c420d82cd0c02181c306863d0c9a0af41c7897109da0f1c29684ca859f014c4ae801706be0d344b8896f1b720b3c1e580f2859f0aec4b4805312ba005c1098963058f068417689748577014c4ae8017058e184430e82cf06be0d344b882bb12dd0b3e16385810c020582163c05312ba015408c895f1a3e250a15ec05312ba005c15dc4951c2e25b4181897681df123c05f887680db1034166405380a601b44b3405386ce014c4b380ef12860bbc4b482f512ea08263128d42835b03841ec856881df014c4b380d187aa043402fc3910c7a181c0b0405385e60ba44a1807112d1005e029801700be01b617882f312ea068c4a1405f802e06b4178805f00da0bcc7c881a31f3501b602f801705e206b417982e901de03444ab806d129d03be4c5806d13050346038809b8346275a038c3d5021a0aec08c405f802e0bc4179805f035a01c4197834f013501c6174801680bf005c17982f100e21604174805f1f26255a02fc01700e2160406882e905e206b408c89d913ae0f546ef84f100be173c31f838f06c23bd44ea40d1802e) (ReplayFast.packedGroup 6 0x3cc1ea41f388da1f8206dcd7101b61f1c6b082d709821ebc07983f1053e0a643e840db87ae1a943f382d71ede036c38f87ae81b71f8c16b81ef01b617a4079805b03e616b43e843d785ae13043d780f307e212821a5c0f306950c3603783fa81e3013407842bb85760bc42858421191600442d98071002a1434364830d005205a439281b30d6d0c361eb82f10a16351c525857d0b6638b47de84211916004400983db042a12941868d3d1a6a0f421ebc2f10a1a1364716850b1a8e38ac6b882d7072a0f561f8801687a7118c2d343c586ce005a1dec18102fa1f6a1d3c3c1077a24421cacfb307e60ff21c7c45508b2338a1bccf3d1a2232fa1b8c1af037d0dae0db828486b30fac1fb84db11a50d2e1f8829e8693060419943359b3a06bc42f43338ae219ec68d40e5898a0392194c1151b2d0a5614f82011de5080e72d8d2083e3289c0cf823f18ee0bc4101829503e20ca451f429594da298470d85cf0c12010466787b9052a0c741898367140629a453285a3053d080e0cf823f18ee0bc4537820314da29bc53087b9199e0dac1ac8321062629a45338a031c0a2992194c3290392084414f81ef086229b420a803d083a005424b8407160a03e4292818b1de2173c6fd8a6686530724046431f9cd633bc0b0431788f232d442a421981e639c400b41938abe158c2b38da30d7504061f38dd6800b018c0028f7081831d143fa87d51c821fba002c231020204240c9800501820c5c64e841f0e3214ac10c87b311320e2c3b44193800a018c64e8431032608cc6d9400585e2018c00281091ee100160318f71039208cc20e817302d610c40c28005063e1c8a002c41d000a0c7e27f8d20800b00140c281010182018c1a98d40800b10740c28431046615a435c800502de08c41a480c1062e3274313821507562bda060c063038203040b9816b030a06fc1a98c3e862f07bc03181c9011a10c40c98231193a2e6a046c431030a194c389400180022d2a043c5ff011a0c2c432808702e90ae63e887ed0dea1f9a154c7d10fda19fc3f342a78aea15c44a040cf819e3b22150c1e5093e07a2064c21d0436032411381ec82b70814103805a826b373c13a409d9d0202dc17b404785520a9415388a880772cd40c9402f83462fda00bc03b163200bc00b8b10807700bc1788b10805f2c6c01d8a13066a00bc5468135013a0c4c5898085088a374c02387b9153a107407c82a0813b00ec5098b0f032e2bbc0e08afd089e3c841fc829b008710ac3b9403b80760bd458c403b805e2a340218e53087e0ae2017c02f14260bd458783210076104c7468605057202740e08afc805f0c841628093005d005e1798016826b0c5c546832914262c5c09a815b05ae0c7c1a58b10805f2a3401c8b11052a3c8400a81a3032e182c54e8b1915de174420e8d21161e06fc552802e86530bcc18b8abb026a056c16b4317962e0ccc5888b1b063a06f45878afd0082207a017c415005e065c6a5832915de016c581843118f9011e18b804716220c84189831d151a2c4c58b8e050c4d011e02d8c85008e284c1a5c2f1066b068c58c431789460c5c199c2f105e6005c58c431796222fbc5c1832106262a347028b12862b13e422980048623240c62a4305826a0b5a181c25f11d50c0626f824885ff150c2a2856885b30f043f142d78f3620b4130875700de1d5c420857707f620f2167c2cf06a20d9c53942cf942e0d3450d42c98cde3c1215ec471092a3ada15dc04b05e22d7a104c4c30b9107f65408da2833b04bc0ba419b8ad21484187403380663c4a08cc04901ef03142a78f0081eb12fc25c86c117e903be77886d881a332c46af40c796562cbc1918a8e81732fb45f08a5d0df62c6a03cc01b094901c664280130bc5017e00a86c08007000c297405d8006366a02ac0031b6d014e00185c080a3000c346403f8006195201ac0f91145005e0d18a12800b10743a84003807e00d4001800505da255a002c005002e0d9c068403f806a001400b8367007e01b4028860b021a1744638894a80a3001400b8367007e0f54301806c806b0bbc001c003000a005c1b381610c16174463889b6802f000c0298017006a37644e1403585d200d4177894c806b0ba40d18730800b000c002803513020ba44c14035857a00160018053002e001424a80350092341c028805d1dba01541bc89b680bb014c00b84951a0e00540638049005637cc0288ef519220f74268855f1d9501560298017092a341c024800307ae021404186fd1dba0de477a89a313aa26744e883110b1101460c18c90806b001401a8945131a01541d9805101e901564c6831505762622028cba90c320c0a01ac00305de260a002c003000a260c17780050006260c01a82ed131500d6002894506e2261c1a6805d006a04444bf4035802e0f4c1ea86850c0218b419a80ef017225f46a982250339001601a8051000a017c088800307aa058430086070c5a18f41c784ed00aa0bb44e9405580060f4c1ea8335066602e4240805505da269a02ac053002e084c6368d710cf10146002805f02220154029801707a60f544f489af069a084c0b086010c5a014419a405f80aa000c02f807105de275a038c2f500bf0154001895705da253a002c04100a6017400283d500bd01761ea834d07220f4c1ea86370c7a18b43038e090665015602a80530092)) (q (ReplayFast.packedGroup 6 0x65c5ad83c5069a220c5ae413d84c20bd40f5806f00ed028e1c4838d0f21023607983d281030bc400a8447083a07ac046817301f2148419580a3039613e427f82bb01020de40098049014207bc1a383d1027a0f720b9c05f039231aa040c08d039607ac27c83df037a107400a84470576028c07c832b0a420de40f786c3073a0f440108c8d010201fc1a382151b2204f60b980b5027a2ffa0b9c2bf02e6215a0e5c08d0396125c25a81be839707ac27c8237039210cc0df40a3802a13e427f81eb083a0c5422981c91b75023600a841d011a148c07c81cb00be07240e283ed092a30cc09080f304920bd41a4408d85ea07ac27f80a3039210cc7b88491003607b404681bf1af608520b9c2f107b6007a051c41d09f2005422384ff03d60bac0b980ad0156070c0e580f90922194c2908305070213a40514305837e00547a682f1063e2484182819f059d0c7e0f5843f00ee0c7c182cce1028d0bae0f5841d09f2005422382bb087e0fb432986eb049237340e2849500ee0fbc0df830505d63ba46f9831f802e189c18f430583d61bac24a82f1060a0eac2f2809f0c4e2e8c5f443ef883a13e400a8447057624cc1f6c015097615b425a8638869307ac21f801700ee043406082f10c4d0c7e08680c0860b2f245ca8bc3063e2f1215dc4b900be1af211cc1970d6508c620a8c8283d7140c20e8faf0a06107473f80150af61c541398b6b1df60d2204dcdd501350616054846d19a2355a09acabb0609028e6dc821480ef297403b82f114a6291418e83131402296452a8dd3035a01dc1788a4514022974529831314aa374c18e8a59010a111407c842f160901de20e807705760bac2258719085e028c2728d151baa05ac3978eb681470aec3f2407794a6297474686050cc23c840518a01037a294451a820503ea113c00b8a3d08d201dc52c40a39e4207bc52e8e8d0c02324c20e8e89146a294439a8a3d092e12d426640058a9a35841f78d71000a04d410b8829043a08c40514135800a15346b08d711942086c64e80a3838206fc02483db1ad1001605183ef1ac2071c2a6800503d61a7c0e08e7b037d00163158d71038206fc0028de51ee1028e2a683db193a07040df8d61038e35c40518edd02ea1964097851d026900161f783ed030a08e400286e31895028e00980210382028c0df419d8faa1f24147879e8193086c06481db1dba0672195c52319fd0ace09f866d1b5107de0fb88f285572bb42a686cf1b8d07de3fa81f710a61e3413081811ae224e42b882b30bf6168415541f787fa1e3404c81f685571e34493806f0302329a0fbc2610f1a0604195859f0bf2356c15581f712720a3c14c8937119a22742608d6086571e3403780b084a71ddc1fe88f3087e239423680a9081a35c4418809902f202cc2cd862306563a0c17c88f104a61cba206c0a911e611b41fe88f7051215bc7a28c8710fe23c4336883110e218a42ae8efe880f03ac079440181e60eb400b43fd8f062364028806f02fe244c22885fb0b42329c48543f9841e1ca21fbc7a50f310e76050809f0d85045e08b80991b6a38442d885510c820e721f9c26511c90f863c7874504ca1dda1efc00f0032063c36243d9882a28ba1e9cb2916290ede41481e6874f07bc3d44379888e194a1b5c0c51b4102be03780ae86bb05e404c83d284c7098c22180270566156427b43579ab638cc6aa43499f5a1c5a075c0eb02a236c2075c09f0296051400a804904ea30a4075869d02e90cce778821a865b071c39586de82cb09840b241cd9b560732194c29306510c7e1a6831e85b3149c1b542a78aee0a9a019c0410065078601081e085732cec2b4400388ea000a0b2c17f02c90abe1dd8556830f061c5034283802a0a0a154c463077e07ce6bc8f2c82cf3b6479784e709c6100209ec2d7074e0edc48b40db81421e9c0a5835680a3036c3f6805105ae1f446ad85f50ce60a743a081f3027a08fc3f4856f06f2128c1a4853d02ce1f9a0f9c0db0fda014416c82d6827b1f8c06d87ed00a20b5c3e88d5b0bf616e414e83c103e61f9c15482b906ba04f20f9c0db0fda014416b83c10fa2356c2fa86730be60a7415281f30e8215f43f48e7d0f8e145421b82ad055e39043f042af894615bc15741f380a20b5c06d87e30fda1fac25383c10fa20a7415682b902cf145473e87c680a31f8c1ec87e902ce07cc02841678fa2036c3f686b1047e3cf422b8cbf07ae1d042be84bb1c5a36c443886e3096a0ecc3f38d7508520d22028c0db0fda1fa41ec87d1030615bc02887410302059c01382c30bf617d43f585a10c5219cc2be83331b6221c43d783b30fce1f842618d1b01520cb414885d505a61f1c0498d931a9234f2028c7d100a206043a040518fa20a943f480db0fda15bc0138f0505861fac2fe843f0afa141c43884d30fce144c02843d98fa20a943f480db0fda15bc25184a70fd615f43a081810fc211b41eb816705863c0c2f982af887e0abc00143d7847e0de2199c0db0fda0a6c2be8db110e21f8c1d987e709560cca1a5c12103b234fa0afcd7702be154a157c4d30a0d09e61a582d681b709e425187e901b61fac2218f3d0fa235c416b8f6d0b1e1564013427987ae15341d980db1e7a1fa43e885771ae21a946b082d70fce1f1c05a8279055e17cc06a85e71db6086a1ebc0db1e7a09d46b883d585ae) (q (ReplayFast.packedGroup 6 0x28e1a88beb0346295a042c78b014608dc3a2403f96a20bfc1d083d0800702c47868003140600fc0e08a368007021453080b118ee000c0f78dd901bd021653681bd146e113c058807b081e06ac02080cd14ca0214534831d05961f0c29883f714dd03360208354810b02c40de85a3010a111414f83d303e20d9c5288a6f0f7207bc0fc8f0d147e125c11280cc83e302c41058002835706ac05880151e1a000c0f78407053e082c0fc8a6f147e140427d8497044a396c23784ce81bf29bc10581fb01be0a7a058c1ab01620bc453081eb14de0d9439387b9053e07bc0fd80df81d6012411d40b18356037c50182f114c207ac5368a6f0642342c7538f210c020a7c0fd8719192602c451f40df85e229840df8081038229bc09b836501bd06ae0f88a5081bf280c0408a6f008213b4536832107fe06fc7238a3f038206ec08840b1841a393c13b8acd037628da01fc093034a06fa001cc771e1a29b400181c1146e33a4501803f016200f41f3829e816329b46748a03089e01ec207818b0b8e173c64985810b5206ac3358007001601d45328fa307de0ba4098829f14c6037c07384271bed00fe5368ce9140601ec2078a610082386c2338be70b9e299418e860907de29a4166829f06b63814533400398ee29b403d840f1e1a06842208443038228dc1ec81c903fa1da40588003043e082415a82b714c20ba4531400394da11d4239840f129200fc2888b5114de2bb424180030daa0822058c59b0be602c471f875e843f122c2448a3f0e52299a0fecc7700f60684786840f14da11cc23a8441088607041ec8a03146e087c1348c7f14c60adc0fe8209889e17142e185c70bb6197412041fd83fa082451f41fd84d228dc106820f053e29bc3938e65090a29845328a670d4207f46e84209890e0824537421f94da07041ec8a03146e2524139821f044a28fc1f683f9091a122c01f43f999ae29941f7829f007a02ec70a818a87db166c2f980b11c7e1dfa1eccce9146d0f4e0d0807a8477187c51f415784ea09cc6798408823b05640ab811d0a9e08ea1abc0810b6505ee0bd85bf06ae0a7418d8d7687830f04760436195b608720a6c1a300f7053403d80930e363c320aec06f00a105361ec8025179901ee1ec8bcd18322b041f683ef053e05741b08c1b07a601ec0a68c0e87a70f645e68ac107da0fbc14f836118360da40ae82f314d604343508d711832390c60a4361958237640aecac102ba0f645e683ed07de0a7c60c8c0108260c7460a8e05181e0d84535810d0a7e065c457813116ce07bc5848de51bfa382a1b0c3d9179a2b041f683ef053e30640ae8c01063a30541b08c1b1c0a303c05e8dd3010a11145a883670826143c6b883d286c30f645e68ac107da0fbc14f8727180105761f6808502ba11141ec8bcd07de0a7c01e8dd318320d8460081bd06ce2e1c33e8ea718362d441fbc4c919790d861ec8bcd07da0fbc1b0829e82bb0f645e683ed07de0a7c0ae836185e60fdc535415d87b22f341f683ef053e30541b08c01074a06f474581ef16120fe40ae82ef1e190d8660a8c1b06c20ff21fbc10d00a10fbe075858a87db0f645e683ed18020fbc14f80eb191a3e8a1f7cc1907da30040068dd918360da41fe43ed983200341fe83ed06ce0a7a1f6c3d9179a0f9e075814687b30fb41ec829f07ce300460c832115820034100831d182a104c0878e05115e303a1f6c3d9053e043c02843e785e632ba1ecccb3047e347c5ac43d3826230b45d640d181a219f21d5cc4b049233fc0a043a5803e0ff21cec4ef007d08c661383f680fb352c11885cd07ce01f21cbc5331b590ac604c8814852b05ec15840e58af603942a6422d852a07fc1028016831b10641ec4067804200440d8872c803700940c68af3072e068c1ce8067003608b40e08dea845b319c00dc3ab003608b40e483a480370eac34a8f710392006c1d2827117f5019e63f839703460e740338c670757141413a40678392019c3738c7f0ad2319c13a82ed15010e5e1cb8f2914f10e9634a8a43093215a41d08a40873b0e5c323418d831a065c1cb839d074a0bd479a43a5831a065c1ce819906d20bd459642318a6608c21cecf2916e506560ca8a32871f0eac14f438187fa014406c82d686f33b94484434988c6014218fc50509fa0e3c73b431588062af41fe430598e62d2a15ec4dd05790c0e71684df010236ca15ccd9905d5038607083a5061621940a181750032008415c42eb801a3aa215fcacf0bae30ea15dc46303e5047e34e811f02e9075e78f80f2817f02fc0eb411785f6045a120c415031501e611280791c45072e12c87f282e70c0c6b940338066062a09ec0eb18d904460ad829f04161a6204dc09b10121e4c12588048137026c3cc82410f29026e12b8245103102060f5841d010234840888eab0d061074040801502220bb404d813d05e20bd469081eb00ee325c25e81ef0f720f1426b834d1a26065c5ae413d883a0204388411181021f5c21f817302fe072c088813d0fba0e341c482c308da24b209ec17301021f5c09e878a839705cc04087d705ea07ac21f807704ca072c09e83e083971f741c4892d193e1e420b9c0810fae10fc0b981cb03da08dc64f87fb070e200211bca490e9907b63f883870fe5072e0fb8745193e1fba0b9c19f01020bc417a841d1a4207ac21f80770182) (ReplayFast.packedGroup 6 0x33e0d18b6e818f39b47cf8174813715dc36d40718076142a021c0510086236c1c483fc808701c43b9805102fa3654169804311ae349446f407187fa01440218cbf071a238426e80710b6636cc17a807680e30ff402888d7071a238445580fd0ee605f465f8043004a237c6538d2500e21674169843f0b5e0bdc38e81131bb20af46a380d902aa0b5a038c77311be1ba403888e1011a20fa038c05100e21dcc0218f5d11bd01c62de830d0f0901160468045005205a40798e71037204240388a4300b60bc4255871d03a501c61c7881d1f7e1694038842119ee033c1434071818e0d7c54a8b46808b03cc73881b90afa075c02280711c5a0864286850b06b2292c0a7809b09b200ec04c8e2b07a20e3c0a08de51bfa23741058d3482832a3c548834d073e2a4a038c04503ae03cc73881b90afa04240a083d1071e14a40f18fbf09f62d440f381f100e232142108d67002208aa0f8ca91004a237400c8ede83cf3efc6f28dd9050223720f1c05b0956074e3ef838911f90506022803b153102be1808db2808b111c22483b301e639c40dc810903a60f241048141043207ac671805b008a12ac3c0883b015e1f7a0a0c177185e096c39f87990fa605043ed41d781e639c40eb8449088e074c26e857d079208242b48045053d075e079871d00760f4401d8e7d071d074e04683d0837301440dc838911b506e60dc8d95072a09ac10c41b991be235c3b982d702f20b4c0218d248283026409241098f5a21ec440875f0dd21da4084875f110221ec3d680a9112a1684336846d0ade11ec2318878824f02a40f1412581520dea084c885011b0aac01dc081037200ec04684bf0af204240fe8ba1003e0ba4637871b00c1042601d812681f30fc416b403b897212fc02f8579098212fc2a181d3024a15a426d80f9028204246b883c907b600ec78641d3897e150c2bc856903f605041e481b306de050c73a416d82da1dea084c4b9097e017c08441d19522156c1798a87063622e2084c5430af2042425f84c10249042626085430af215a426e81091ae220440dc84bf01f22d4404683c9016a3d341d58627002e10041c48c6f06a21e4c04c8ab4837313047094109897e150c2bc856909ba02342608d7102120a3414c8125104a0e240f841098a8615e42b484dd16a2050404684bf098235c40928109106506de14988bb055e22d2084c21901360a4c1c487c4811b074c260810903a212fc2bc856903f6137426d80f916a205040db8d7103ae16ec1fe808d18de37940dc8bc70a1e2b22046c401179e2abc1798099011a1e7a0ebc1250489074e084857903a22d440a084c11ae2090c10c41d1897212fc02f41b7898235c44078765112207dc26b83fd11363a440e64125828215a409281b703f504262608d710a3e1474084880f0eca21bc43e81f70aee079c2fd85b91bb60a3c08a8db507f904260e885e70be6147c2608d7102ee04240fb82451aa1074625f81d70a36147428f85430a2213046b8857901e60424122829f04ae074c13d81d1050a0f740b5819106a90a1640d87c0821303cc08442578f92035c4114245851a0a6441141d38652074c42841f1851a0a643cb41e9851a0a6412b879683cf203c14a886e82f70eec0bd41cd82f20ac2027c0a1009d01de0f58076827304e4166418f88c61f6a0b6c3310ef1055e16f8400829f1d743878257048a1db209ac4dd03e1049e2bc854a81a73ac417982ea819f124c2938d28816f079471781e681633cf409a40619e1e0d6a00acd71050235c400a84bd09ae0d046f2857b1bb2130410981eb047e0bdc46e80b70a860e9400f8084802b0054058820f097a13141098e970142027c0de80cf079a034c093806105ca2b6466981d71a523c3c22e4127879a0c8c1c2851b0ace334c22e40cf802a027c05080b1098212f42628213019e11f478782731c7206440c781d71a52049c669836e819f02c425e8015041e150c0678545029e07341d18156802b02c42bd8de5041e130400a85430d5203963698bd4802b02c42bd81bd01ca152c1fa820f098200520abc4c104e502c605881571ae237f424b81e9037a38ec0448ca482af147c0de8284821339c40b6829e81eb0b3c0d1819719b502c61358d711bfa3914084826f0cb62e5c07a40858162021200ac01502ad0c7e00a831e81cb005407240d3802a034a08fc015023d0cae00a832a86fb00542044363802a1c820cdc015033503d600a80f486a700541a9435b802a10f2093c015024d0d5e00a8ce086ab005460b4323802a314216ac01506f9024600a8090859b005459042cb802a2e9a163c01513f90ade00a84ea856b0054291423b802a1bfa11bc0150dc5087e00a86dc841700543684209802a14820fec0150d9507ee00a86c883f3005436341f1802a3b2a0ebc0150d71041600a810480570054015414d829a000a0b9cd7304ae05ca0d5c04903ad03763d8879d01ba1fba002c0810009065649483f30fdd037e3fe880305aa24ea066ca2501022d8c0ca8a5e81730d5c17e40a3810a1f9405180b10172220c5f486f3078e2aca05cc0170c4e0d8c1e285e31e9a12545eb801300420f2c6fa8cba81631f5c0fb846512461fba051c7e5010a0204179842118de0ba46458d4700e2004400b80b90146005c562810d06460c6c04c8a5914aa0b1c16840a38fae028c0fb84650fdd)))) (q (q (ReplayFast.packedGroup 6 0xf6c04581bf012637f425280c90396029421f82530aee16f42ea8788811709cc04581c3044e05d202dc03500c20f241998694800300d410e803500c20f241ed857b1ae2150c26284bd000232146ec82e9042a003c77881bf0366022c0e18d2905aa05d40958a308003016c01d80a30d0600ec02d80a3000200d40558214815f06cc1be40ab9ae20e0401d803503b202ac0fb819507c2043c3eb8c05033a02646b140ab9ae2018401d806507923d341c083b31da201c4049810f06ce0d443eb81ed183e0bec3d087cb18c21ffa038cad30479016e01a8061079215ec02d868b00761a0a02dc54300ca001c04e836f06f900060308081053e005c032803b00b600041798dd90e0d000601d801700c20a7c02d808100ca2a440d0800080b700d46b880b502ce094201ac0ab015e00d4251803b02460a7a01ac035015602bc00b807100c2016c178857b0d2a142408380b115221c22058c061079235c46fe8d61068616441234035815e01c4055806100b60bc41e483db0af635c42b18567006a1a546018d33066e0bf40a18dfd15220342057c07100c2016c17883c90af607ac34a80af0ace09c460140af80c20f2402d807103d615ec17885470a320bb45204071816202ac0388016815702ac05780d71ae20eb407c8e71022e03746d984df0485045e1d68e710fee037206bc08100b502be02d82f1015e020434a40af80b60bc4055811701ae02bc62541178c4e2c1c06bc03b1b9102ae02d81eb047e0bb46b883ad0f46018407c82f1087e0f241ed857b02ee39c4161846508d602ac34a88910fde035c42340ab9de2300c699833704de02ac009813480e302343fb405b80c20f241d98d71016201c40ab805b0946048c13c829f02aa39c406e813904ba045c09841239ae2055c03083c902461da40aa80170e1209740988299055e2402091cd7102ae01841e48123002e1c2412e8131055e04e4084825f0fb104e612c82650f69048e6b881770f4639c42b9826281bb1e8c003804108ca043406e405b80c202c40388d7102ae05dc04783c9076615ec2a38d610a22026c09c887302b22fe402d8573001a39c423982a502463c141ce85f282b31da40aa8ee1036e20e209cc29f09ea0552058c08d04e9023e030806503ae18ac0d640878426384a030c4d702b215ec6b8854d0a96146c04384c506fa01840478dfd028e085469b81910271023e0df80618a9a021c262857b1b1205640468d71011e06f404081c100c20ba418c80b107fa02d479e85490dc102c618c80b0810f0584047854d011a15ec2a58519099a10840ac8d71037a0c6404341618a9a02342bd854b0a3213342108d8b02b235c40df8bf118962f6c1ea41598a9a02340ac81bf002a09d20acc57b0a9a362c04681c104ea083c1ee840504e505567398768824709746f181e9051e1eaa068cd71010d026e1fe805105ae036402180b5071a24743c388d10135031e09982a280ef39f445f89050efe238403b883906ba135c4844077920a35c41bc89090796238447a83bf00ee048c1e5818302b23e843d385d903f238e203bc4cb1d863192003c00700d601dc06381610c1617440aa801718e20bd403d4007818e07dc063806b00ee05840038155002e182c2e88c71058a03445e7400780d6110c22082ef01a201ac03b80c702c2182c2e88155002e31c4303863d0c02160420d87b903c62f140038bc9045a031c03580770f7207bc405400787260dd406b82dd000e16620f1c155002e031c035807702c2182c2e88c71155d05560aa80c700d61ee403b415583de3942063c06b00ee05541b2835f018e1bdc5f940c780d608d40aa405b802e13cc02d40878e120f52032c1d700ca0f240a1808f039d01961ed83c90076031c0eb82ff1c3a34842a28543086a0df41858087002208cc0328c851a120bda063c03b114e075c17f85450a8610d41ed80c704663a820ebc3c910c9074e3ad81688397075c0e581d283af108c2bd85471ae20a0421d86a50af6151c28c862b1d6e1ef20e9cd7105022a1c32c857b1ae2135c6958dfd066e146c5418cc502820ff20e5c6f301d63a542a640b7844a02da0c7c18f0fbd06e60fa83e882e72a1c2998169900e283a0aac3c500ed039607281ce828300340d1819914560c4c514413182e635cc0e587d281a3010402cc7031cba397c287805900ae060c56c8e390ac20f7203bc07705ea010203bc07700820504098828115620554068801682ab01dc0aa8040828301dc02081411562397c2bf414180ee01040a081559a3e15fa0a0cbd9002e024c0df8039012632645e18bd31566165c19c40d182662f0a03bc2f30083297402084a3019a070406881be808303445008041062201dc6748a3480ef01dc5ee40418082294c6de80d102271c6c51240d18082294c1788a5b144a000c0688a5f0a1613c41038769043a046410b40d180823764529407780820bc4529404194ba01dc52c831d0082000c29b811301a20f8c51a820703820332089c07706be296203bc2c500ee2f8c0898a5f06ca0b1403b8be307f901de379807682270b1425181130e36033203bc2c5002e294c03b8be30e363a9c066407794a6005c03b8a5906da05041f1407794a601dc3938a5e80ef294c03b8113062629547028a5714b6294c0a08de082270ff43798112828308140014113878a294a07eca710005) (q (ReplayFast.packedGroup 6 0x8da052c0a50fb502be015833f058d0066029809d001e00641718135013701dc01ac09b006a1f6c3cc80650fa502ae3c0806511d9014e02987db11f20e240fb4053813a05dc00080a501561e0441d88fd00de03fc42a859b0b3e1684311866d00a60e24144405380021e0447680a91b5235342aa82f900a60454460812d068a359a055c0a5013a05dc05587750eaa0f0c231856f08da11ec3338673075239f43b740ab88c615bc03780ab1c5220ba055c09906ba049473e88b4814b02740bb8001006a1f7c3cc8099024a1f4a051c2e71a720fd465e8140813b0f2c6d8887100ee15ac2ae8d5905f2026c01a87db0fa6110c0c2409b871a07dc3bb86e911c90246289812680ab0154737408f842e2e6c013408784020a7a036c215045a009a031c17d0249016e54e821d004d015609f866c806b00043a7805100aa1d2401a873702f61cfa02ac05500021d3a02ac0511cfa1cf401a8737052e1d143a5873f02ee0aa201ac74500021d3c02a80270e7e0a6c031803500b612ac0368749076a0ab411f8591029d01b61e580010e9e015401384ab1b62021a031c0010e9e145439e80350e890156028874b00021d3c23180550afa1d1402d83bf00c600d426e873d10e2145433287490d121a04036811b0be2179c197827d1b3e196c74c81a505f2087c076809080ab1d343a2874b00a2118c2b78063006a3acc39e86810d0e19a43a1846d08ee13bc02a40878e9614b426583cb0ba6014202dc74b0692018c39f874b0e8611b4074808709461d1c02d857d00c61cfc1eb887111421d22043c74700b615f401a873d0a2a018c3a5856f0a761a242f8868f10e21d2202dc3870e9900d6031873f1cfa1d241da81211b3a144401a80270956016c15640638e7e0a4439e829b004e00d60c181211a7e36740d781df0aca02146d281cf00c600d2042c0ad06a6054a036c74b0ade057c39f4065839a16843368d18804f0424013808508a201b2013c5fb0b4201940138001010e205c44781cd112d021e2fc8669010a009c04382d71cde2032043c08500ca2234036802707020592042c06d004e019400088a510260a7404285fb0b72222c04c83c103ed021600088a5004e204c14e85711ea20192036c0010f761edc01380650f26223402840278002009c3dd809d112d009e04380650302009c449888705522242013c06d0ed201940c0808508da009a036c571010e01946d883b3013602a40368065030207cc047846308ad026e032818111260aec44340878306019400080871126225c3d88577052221b4443812108c6028c04d885d035e34fc2b2826b1b22029412640a380ca224c0c0876902620b22043c001010e1eec04ec88f0002229403283af08ca1da411f824b0606219a043c57100ca02a40008087049a0dfa043c57100ca02a4043809b047e023c036409b86562172047c0650ae211940ae83fa810f01943b480851e9601943b481811bc61c2476281250d6a024c66587b4810b15c403280a900db09343db406582121ce43b3826102fe00043b587610dde1d8a030ccff01021bc202dc23f10ba06bc124856303c20f7c01ac353037d001e0038040805b39a460140138e3a2372000cd7100c20ecc1e4805b1ac2023404d805b00c200b400080350af60f24009808d1ae20f6c379823f04e632940df81c301e20afc042405b8002021c0164035800201841e4857b1ae218ac646830e805b00046b88e13005a351c1b0402d800201847098d71011e15ec1e48013011a343c37980351ac20c5401680b518f20afc61240358a86027405781be805b00040308d71011e15ec1e48013011a1bcc6b08315159e02d46128ab28027344c6dc85190a8d000603080350002016c00a802d0af6004c1e480ef0146083c13b81eb00ca08fc0f7852d00da02ac20780bf01620d4405e40bf853e2d042f08b0a8163062c2e785a90b8e177405880bd95c23044099833a816302f405f822301cd02ae0698c5d169604341a880c080db00d4000805b002a01b4016c02d190a2a7a036c03503de09042e685ef0b8e17742bd80610002016c00983c901de028c13b820f002a0194296806d157a2a4403882a30f7204cc28b80bf158d01b60f58065001a005417980ab034601b2055c1ef048217342f781eb041e349c13b852d03820534063801c8147083c682816f098a00ec16c82cb0fc901b64fd8a190636287a009c0350002016c1078061002a12f426281eb00ca07bc1e483db1ae206fc0e080a307fa01b41798c850022004c1148089025e070c17f8175045e005417483fd041e07ac055800d16fe31145de870d18b902ae009800f18d20ff410781eb03de103c0c585c70b9e18b431f81d1081e02ac1b9810a81570e44086800313fe3c6c6e18ca3141101b678e8a9f157a2a44175818b0b9e182403685170176328c79940a3806a016c0008061002a06fc03283c907b6028c05580710112070c0654071952201c476840ab80c235c402d803b07920ecc04d40a3806a016c0008061002a06fc0e0806500760f241d98d7105e632140098089013607ac045c1d1003a2a1c18d835114f9016e030805b000200d41ed857b1ae2086c6b08659011637f409482270949022e00080350436023403083c907b635c404581be80b735c403083c90002016c01a8d610af6151c28c8659043602340bb81f7047e) (ReplayFast.packedGroup 6 0xb47a080cc804700440038023033e2bd449e8af68047000c43480408027008c0178012808f001c0a6402f804e001c13582251e1a0814415802b018a392c09e83708057001c015402380260834107801b000e07bc3dc804519aa0bda009c047002603140178e4b035e06fc0118c6c805f009c008800704aa010463b8207005d011e0f780470422007c3dc8007078a0d9c0d0819f1439011e10e800717ba289408c81be808b01140cb80ce808b001c6fc402b8056068c2ef4043800e29dc0cb8b70806b001c5b24017835606fa009c007004e004c00b820518ed00b60038c9719ba2da200fc007003d0096647863306ad004e0ff8086800f0bcc0098d1f008607bc02c800705ea3c8401283ce800f004c68f802d006a004c68e80571a3e01ac0e28011004a160c003857f001e0084133828f046100d602c81be8027010c009827e805b0bd40164013808a020400980250afd004e040804500b2010c0f78035186e004c565403580d600d2022c04303de016403580470102011401ac1a10069011e02181ef00361ee2022cf210f720d9c5e54043804e01ac02181ff0069010e728802700d60a7c1008035804a001a016c2f31e6d00ae57c81971439008601581bd0e3600ac0e282ed00ce00841ab80ad001e008401582f506ae01a401a841d01da1c6445b82b7005900d6007844b085e10b4010802b01da1c64040802d805a20a403386c4805b307419a402b8042003c38c8081037e05440a2814b1b5e023c2af855d023a368c1db4021801e1c643898021011e06bc7274021804206fa007c081089200d40308c0d005a15f41b18dc10056003c5fe403f91960882016c081181a019c016857d15c600aa01ac02d0102018442e808f018a00d418181e4806b02040168035181a07e471c802a806b00b40e380db005702040478081181a01841e3802b0afa126a016c08100b500a60b98f0c804706f41a982a103260f7a010c049192a023a00fc8ad1af900660d78826800b00146904013838233a45c440118086006400980110002007c3be88e911fe0ef43ed890f00de001c1398275120e1df4653859b0c820d2c14588bc803f004c0088001003e008401187de804300040088013003e118c6d3866d00421dd409f877a804300040088013003e008474987d8804300040088013003e118c6d386670ce612dc28983b90a72129c472401f92120de448088eb0ade0aca00cc013002200042fb80190052007c48489010efe0244475401f888602ac2318da70cda199c2dc85a10be2188433984a9003e02640328179062e02cc19388e700de058c289839b02761184457401f8eea1a8c3bd40198efa20dc48388e911fe1a8c322859f0399004e010801f1bb200640108de51cba004c00c8021003e00b42518de5019a0c0c34b402d9bca0a040f582f70f7a028c543401f8026006401080111bfa00b400083d106860ec400f402d9bca15f47d1807f01060bc4540850b1d760392014c837107620bc02a88348043000400880190bee004c2be83d1003e011401480210b1a0ec468784d5009a36f46468d490d862d0c5164021868617ac60180211cf20c62014c3d10bee128c7a68029005a02645738add031e0e24691846311f900b63be878102da118c62c4029906e20ec41786b51069007e3bb88310132007a00cc013000215f400881831b62038400c802d005200d4251803f03ee23dc47286b511e100fe01f88ef05e601c201fc2b91a8e1c6c0454035802215f40c18db101c200040148013003200b428580250e362a1c00e81690512003418d834f03322dda014c011030615f400980011b62038400c802d0126054404f80a102921c0400f80291bb22cdc0e983eb065900a63de80f480330bc400c809302a2007c040801b8036016a00fc1f70eee23dc47280630fa90066178808104a60b041b482bf1c7a2a42009c57d0022137418480130172009400c844703d60bc4176825311f60b0450283650471006626e857d06121c7415c82e90579004e008857d000202e401280190026007c6fe802905da3d640b583d107b900a6012871d05ee2a1c04485aa803f060c6d8809f0142087c0a481351a2a0cb41768a86802702e400c802509ba00442be83090026060c6d8809f0142087c0a481351a2a0cb417681408033012c02340139bfa3b3c6fe800100220f441448045068e007a008c0530002027404d84dd006a143438e80250022130c02280f300b900460298001013a026c01a871d09ba14342be8019002210e419e805f099e370401f82690a4a00a40b5847e8023000404e80530136004c00884dd006a143438e8919004a2a1c1448141008a3e8c25d81bf00be2e940c3403580a6027404d84dd0afa112422382090ad20bb4238833d00bd00ae224823700be35aa011c9070f021ba44764013813a026c029804700020064039809d09ba12bc05c81030056029401a82e102ee0bb40098023149a0c1c11d804500bb39c4144830480470bb4169809300ba0114134885b097631fc011405d83ee1ddc12788e4808f0bc4642871c806b0064039809d02ee014c0008d95015e00d403b857d1eb203ec0b580b907ba08fc052847107660cf41d08bd501620a240da804700ba118c3be883711d222f4413806f01b202a408a8cfa80bb1e0441d88ed118201bc06c80a9022a0172058ca870312))) (q (ReplayFast.packedGroup 5 0x141788047001602340088017037a376410d80eb0096379414188270ea62bd46f4803e802f0024005808d004e13b41788047047e001400381bf0e3606cc0d781c5150e007401c8ccd0b9e17342e586630cc2008c0128213005205a400b8dd7090e0252012c08d04363e8467240238072004400280b5104e1d4c57a8019012a118c2bb8d4f0132025c05d86cd014e161a005c00b004e008c00280eb1bb2086a011c04b004e00146f28dd9004a086a005c1bf000e0bc401381c1000a002c6b88023042600a435480de804735c4002821b1a8210843ac84c68017001c1788a87003a33342e586610b9a198c2e385810072105401380050016084c026802902d200dc00b8095090e1c2c6eb840b070e00c46488c8116f5005e0038169150e011c02881d5071a008a005cccd0b9e16a401c82f1008e009c002821b0056108409982d7012a0ddc174801705a10026002800703de002c203802f03d6002407e81970e360e0a017c00b008e00246a381ef080e06fc0088275051a0a6c38d81af007623240228007150e0c8400e400b800a150400581eb03462c22007c19f001d00b600381a10346010200cc0190ea605943824023800e2a1c0b48029020233aa010c00107a1006e7068b26802f00042704013800e000c0ff8040801f07d45cc400b800a001c001820503ea2842004c005040e06e2002c005092e00240054005801200141b5800505e20024013815b008d002e0028e2b00763632004c00f041e083400481bd002200140f782f1008e002c5538a81002621746508c6e8027083c1788a81038e07240de857d1bca0392005c00702d200ac54386ab06d200f4328844f0b8e173c64985a90c6206a40058e62801f00240028dd9000e00141788a25009603dc02d4009800e003c1068c6903de083c00282f1031a062c2e586610b9a198c2e785a90b8e160438d804702d200ac5438029003a04cc1b481d5194612c4348807d01c60024221838b07ca0b74018400f800a0bc40038112800b001401380130102003c38c80170382080c02d8021074e030c0df400f800a004c00b800f0026001438d81c70102016c06280db18d9005e0028013004e020400b801b037639540df401b800e044200bc007026e081c066400f816e0ad41364005800a003c1398007002602040028cc703de083401985cd0cc6006c2768505088e1ee400b81c919c60ad403c4017800e00d45b984b30085003e0098081000a07bc106801b03b6076411382250f72000401a80070036215c027808503062f4408f40058026020410e8005001e008438c83b7035e005a002c0070026020410e81ef03b2003c0108023000a) (q (ReplayFast.packedGroup 4 0xc00080050102023a001c003001200046a3801f1c36171c649800718ee289401680050e3607040e3804901b6162c6b28de5050601d405a800d0bda069c5c840098002001403640038002001404740018012009c002800b0002000c0088269000a001c63f801501d6086c0f582f6802b001c6f28696800700040058009004e00140018011802207ac1f3821a8023001c54380451e421ee41b3814107de00aa001c007001600240008003004e027c0278f2504e6071c0c881830dbd000e0008009004e001400881eb00050046003800b00123c740138001008e005c10980330b9e18242e38c93002a128c0de8005002205dc00c801d0f72380c0ee812d064a1274010801b059d00760238005000e007413b82d9064a28e40d182da803b001c1cc8af514e900661538d8f04c6210a00bc027000a000e0a3821a8003002c0048007037e38640e0800109da06c40e2801703d6331c0c585cf0c12000c00c8f210f72141427e81eb0892111c18f819b057d00660028007095a010c1cb8b728003009c0df81c1000a005c0f5821b000203b40e082730362070c082817106ad000601381bf0382005c0f580071c32331c0c585cf0c12000c002821b01aa00440d780010031000e0038003006a3a3c34c4017800e2a1c00e8b490089002e0048027047e) (ReplayFast.packedGroup 0 0x18001000a001c0408b9a800f000c0008005005a004c007807a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21345 : (runProg 6 (evenMask 217) (s21345,get4 s21345 0) p21345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u108 := (R u44 Z2242 44)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u87 := (R (R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96) u120 120)
  have u86 := (R (R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s21345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5054 u76 76) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1302 18),Z6719,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u113 Z2536 113),(R Z7694 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3632⟩,⟨⟨(R u65 Z225 65),(R (R Z5539 u96 96) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1491,(R Z6861 u118 118),Z1491,Z1491⟩,Z2912,Z3873⟩,⟨⟨(R u79 Z550 79),(R Z5745 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1894,Z7081,Z1894,Z1894⟩,Z3110,(R Z4616 u102 102)⟩,⟨⟨(R u15 Z766 15),Z6131,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7396,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3318,(R (R Z4858 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5130 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1364,Z6747,Z1364,Z1364⟩,⟨(R u113 Z2575 113),Z7744,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3677⟩,⟨⟨(R u86 Z290 86),Z5579,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1522 u22 22),Z6929,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u113 Z2958 113),(R Z4028 u72 72)⟩,⟨⟨(R u79 Z647 79),(R Z5816 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1943,(R Z7122 u94 94),Z1943,Z1943⟩,(R u127 Z3162 127),(R Z4672 u106 106)⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z6411,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2327,(R Z7587 u94 94),Z2327,Z2327⟩,Z3397,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5162 u102 102) u120 120),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1395,Z6808,Z1395,Z1395⟩,⟨(R u20 Z2654 20),Z7784,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3733⟩,⟨⟨(R u65 Z434 65),(R Z5662 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6989 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3004,(R Z4116 u76 76)⟩,⟨⟨Z696,(R Z5872 u120 120),Z696,Z696⟩,⟨(R Z2130 u106 106),(R Z7161 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3203,(R (R (R Z4742 u72 72) u76 76) u102 102)⟩,⟨⟨(R u88 (R u87 Z1156 87) 88),(R Z6531 u94 94),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2367,(R Z7632 u118 118),Z2367,Z2367⟩,Z3464,(R (R Z4984 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5512 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1411 20),(R Z6829 u94 94),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2764,(R Z7842 u118 118),Z2764,Z2764⟩,Z3813⟩,⟨⟨Z481,(R (R Z5723 u96 96) u102 102),Z481,Z481⟩,⟨(R u100 Z1799 100),(R Z7025 u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z3056 127),(R Z4502 u120 120)⟩,⟨⟨(R u15 Z728 15),Z6051,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z2148 44),(R Z7341 u118 118),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3250 127),(R (R Z4817 u72 72) u102 102)⟩,⟨⟨Z1273,Z6619,Z1273,Z1273⟩,⟨(R u49 Z2511 49),(R Z7658 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3559,(R (R (R Z5021 u76 76) u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5104 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1307,Z6725,Z1307,Z1307⟩,⟨Z2541,(R Z7708 u94 94),Z2541,Z2541⟩,Z3639⟩,⟨⟨(R u65 Z233 65),(R (R Z5552 u102 102) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6882,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u49 Z2926 49),Z3878⟩,⟨⟨(R u79 Z557 79),(R Z5752 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1918 u102 102) u103 103),Z7104,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,(R Z3120 u108 108),(R Z4628 u103 103)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6155,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2246 44),Z7450,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3326,(R (R (R Z4876 u72 72) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5136,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1371,Z6769,Z1371,Z1371⟩,⟨(R u49 Z2608 49),Z7755,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3686⟩,⟨⟨(R u15 Z309 15),(R Z5587 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6968,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2978,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z658 79),(R (R Z5821 u103 103) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1989,Z7131,Z1989,Z1989⟩,(R u127 Z3166 127),Z4692⟩,⟨⟨(R (R (R Z1045 u17 17) u22 22) u23 23),Z6463,(R (R (R Z1045 u17 17) u22 22) u23 23),(R (R (R Z1045 u17 17) u22 22) u23 23)⟩,⟨(R Z2342 u111 111),Z7593,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3418,(R Z4966 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5167 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1399 20),Z6814,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u100 Z2687 100),Z7805,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3742⟩,⟨⟨(R u65 Z446 65),(R Z5679 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1734 u36 36),Z6997,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z3013,Z4168⟩,⟨⟨Z706,(R Z5985 u94 94),Z706,Z706⟩,⟨Z2135,Z7169,Z2135,Z2135⟩,(R Z3226 u94 94),(R (R Z4746 u72 72) u76 76)⟩,⟨⟨(R u88 (R u87 Z1162 87) 88),Z6555,(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R u112 Z2377 112),(R Z7637 u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3489,(R (R Z4995 u76 76) u106 106)⟩⟩,⟨⟨⟨Z139,(R Z5521 u96 96),Z139,Z139⟩,⟨Z1424,(R Z6835 u94 94),Z1424,Z1424⟩,(R Z2778 u22 22),Z3829⟩,⟨⟨Z485,(R (R (R Z5729 u96 96) u103 103) u120 120),Z485,Z485⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7034 u118 118),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u127 Z3063 127),(R Z4536 u96 96)⟩,⟨⟨(R u79 Z742 79),Z6067,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 Z2152 44),(R (R Z7351 u94 94) u118 118),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z4824 u72 72)⟩,⟨⟨Z1285,Z6663,Z1285,Z1285⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7674,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3595,(R (R (R Z5026 u76 76) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5109,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1324,Z6735,Z1324,Z1324⟩,⟨(R u49 Z2546 49),(R (R Z7721 u94 94) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3645⟩,⟨⟨Z244,(R (R Z5559 u103 103) u106 106),Z244,Z244⟩,⟨Z1504,Z6893,Z1504,Z1504⟩,(R u113 Z2940 113),Z3882⟩,⟨⟨(R u44 Z585 44),(R (R Z5797 u102 102) u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1929,Z7108,Z1929,Z1929⟩,Z3124,(R Z4646 u103 103)⟩,⟨⟨(R u87 Z961 87),Z6263,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z7486 u118 118),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,Z3359,(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5141 u96 96) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1381,(R Z6777 u118 118),Z1381,Z1381⟩,⟨(R u113 Z2624 113),Z7763,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3703⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5623 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1630 u24 24),Z6972,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2988,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨Z671,(R Z5831 u103 103),Z671,Z671⟩,⟨Z2084,Z7136,Z2084,Z2084⟩,Z3194,(R Z4724 u120 120)⟩,⟨⟨(R u87 (R u86 Z1052 86) 87),(R Z6487 u118 118),(R u87 (R u86 Z1052 86) 87),(R u87 (R u86 Z1052 86) 87)⟩,⟨(R Z2347 u111 111),Z7602,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3451,(R (R Z4971 u76 76) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z5173 u106 106),Z88,Z88⟩,⟨(R u20 Z1403 20),(R Z6818 u94 94),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2719 49),(R Z7815 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨(R u65 Z452 65),Z5700,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z7006,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R Z3017 u106 106),(R Z4378 u96 96)⟩,⟨⟨Z715,Z5999,Z715,Z715⟩,⟨(R u44 Z2140 44),Z7304,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u63 Z3232 63),(R Z4754 u72 72)⟩,⟨⟨Z1235,Z6571,Z1235,Z1235⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7642 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3496,(R (R (R Z5003 u76 76) u96 96) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5526,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6840,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u127 (R u87 Z2850 87) 127),Z3842⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5733 u96 96) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z7057 u94 94),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u44 Z3085 44),(R Z4552 u96 96)⟩,⟨⟨(R u79 Z748 79),Z6087,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2156,(R Z7360 u118 118),Z2156,Z2156⟩,(R u63 Z3268 63),(R Z4848 u72 72)⟩,⟨⟨(R u18 Z1290 18),(R Z6695 u118 118),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u113 Z2528 113),(R Z7683 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3613,(R (R Z5030 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5116 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1338 u82 82),Z6740,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7730 u94 94) u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3661⟩,⟨⟨Z262,(R Z5566 u106 106),Z262,Z262⟩,⟨Z1512,(R Z6899 u118 118),Z1512,Z1512⟩,(R u113 Z2952 113),(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u15 Z630 15),(R Z5805 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1933,Z7115,Z1933,Z1933⟩,(R u127 Z3151 127),(R Z4656 u106 106)⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z6291,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2316,Z7575,Z2316,Z2316⟩,Z3380,(R (R Z4910 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5146 u96 96),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1390 u95 95),Z6783,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2635 113),Z7767,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3726⟩,⟨⟨Z406,(R Z5657 u96 96),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6979,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2992,(R Z4098 u76 76)⟩,⟨⟨Z691,(R (R Z5851 u106 106) u120 120),Z691,Z691⟩,⟨Z2108,Z7149,Z2108,Z2108⟩,Z3198,(R (R Z4737 u72 72) u76 76)⟩,⟨⟨(R u86 Z1059 86),(R Z6511 u94 94),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2356,Z7627,Z2356,Z2356⟩,Z3456,(R Z4977 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5181,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1407,Z6825,Z1407,Z1407⟩,⟨(R u113 Z2744 113),(R Z7838 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩,⟨⟨Z472,(R (R (R Z5718 u96 96) u102 102) u106 106),Z472,Z472⟩,⟨(R Z1787 u36 36),(R Z7014 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z3045 127),(R Z4444 u106 106)⟩,⟨⟨(R Z721 u94 94),(R Z6023 u118 118),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2144,(R Z7332 u94 94),Z2144,Z2144⟩,(R u63 Z3241 63),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨Z1262,(R Z6595 u118 118),Z1262,Z1262⟩,⟨(R u112 (R u104 Z2494 104) 112),Z7649,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3524,(R (R Z5007 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5533 u96 96) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,Z6847,Z1452,Z1452⟩,(R (R Z2882 u24 24) u40 40),Z3861⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5740 u96 96) u120 120),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1871,Z7065,Z1871,Z1871⟩,Z3099,(R Z4600 u102 102)⟩,⟨⟨(R u15 Z760 15),Z6099,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2230,Z7374,Z2230,Z2230⟩,(R u127 Z3291 127),(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R u18 Z1296 18),(R Z6711 u118 118),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u113 Z2532 113),(R Z7687 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3617,(R (R Z5041 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5056 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z1303 18),(R Z6720 u94 94),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u113 Z2537 113),(R (R Z7695 u94 94) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633⟩,⟨⟨(R u65 Z226 65),(R Z5540 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z6873,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u49 Z2917 49),Z3874⟩,⟨⟨(R u79 Z551 79),(R Z5746 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1896,Z7095,Z1896,Z1896⟩,Z3112,(R Z4618 u102 102)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z6135,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7413,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3320,(R (R (R Z4869 u72 72) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5131 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1366,Z6764,Z1366,Z1366⟩,⟨(R (R Z2593 u82 82) u118 118),Z7745,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3680⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5584 u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1525 u22 22),Z6943,(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2965,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z648 79),(R (R Z5817 u103 103) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1944,(R Z7125 u94 94),Z1944,Z1944⟩,(R u127 Z3163 127),Z4676⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z6415,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2329,Z7588,Z2329,Z2329⟩,Z3399,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5163 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1396 20),Z6809,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u20 Z2665 20),Z7791,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3735⟩,⟨⟨(R u65 Z437 65),(R (R Z5673 u102 102) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6990 u94 94) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3006,(R Z4118 u76 76)⟩,⟨⟨Z697,Z5955,Z697,Z697⟩,⟨(R Z2131 u106 106),Z7162,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3209,(R (R (R Z4743 u72 72) u76 76) u103 103)⟩,⟨⟨(R u88 (R u87 Z1158 87) 88),Z6535,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨Z2368,(R Z7633 u94 94),Z2368,Z2368⟩,Z3465,(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5514 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1412 20),(R Z6830 u94 94),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2767,Z7850,Z2767,Z2767⟩,Z3823⟩,⟨⟨Z482,(R (R Z5724 u96 96) u102 102),Z482,Z482⟩,⟨(R u100 Z1800 100),Z7026,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3057 127),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R u15 Z732 15),Z6055,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z2149 44),Z7342,(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3253 127),(R (R Z4818 u72 72) u103 103)⟩,⟨⟨Z1274,(R Z6623 u118 118),Z1274,Z1274⟩,⟨(R u49 Z2514 49),Z7663,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575,(R (R (R Z5022 u76 76) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5106 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z1308 18),Z6728,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u49 Z2543 49),(R Z7709 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3641⟩,⟨⟨(R u65 Z237 65),(R (R Z5556 u102 102) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1499 u95 95),Z6885,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2927 49),Z3879⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5789 u102 102) u103 103) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z7105 u118 118),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R Z3121 u108 108),(R (R Z4638 u103 103) u120 120)⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z6159,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u44 Z2252 44),Z7458,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3327,(R (R Z4883 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5137,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1375,Z6771,Z1375,Z1375⟩,⟨(R u49 Z2610 49),Z7756,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3688⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z5599 u96 96) u102 102),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z1627 u24 24),(R Z6969 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2984,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z659 79),(R (R Z5822 u103 103) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2001 u40 40),Z7133,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3175,(R Z4700 u120 120)⟩,⟨⟨(R (R (R Z1046 u17 17) u22 22) u23 23),Z6471,(R (R (R Z1046 u17 17) u22 22) u23 23),(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,⟨(R Z2343 u111 111),Z7594,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3420,(R Z4967 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5169 u103 103) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1400,Z6815,Z1400,Z1400⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z7806 u118 118),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3745⟩,⟨⟨(R u65 Z447 65),(R Z5686 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1735 u36 36),Z6998,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z3014 u106 106),Z4184⟩,⟨⟨Z708,(R Z5987 u94 94),Z708,Z708⟩,⟨(R u44 Z2137 44),(R Z7170 u118 118),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R (R Z3227 u94 94) u118 118),(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R u88 (R u87 Z1165 87) 88),Z6559,(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨(R u112 Z2378 112),(R Z7639 u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3491,(R Z4997 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5523 u102 102),Z141,Z141⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6836 u94 94),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z2806,Z3830⟩,⟨⟨Z491,(R (R Z5730 u96 96) u103 103),Z491,Z491⟩,⟨(R u100 Z1847 100),Z7035,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z3068,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u79 Z743 79),Z6069,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2153,(R Z7352 u94 94),Z2153,Z2153⟩,Z3264,(R Z4825 u72 72)⟩,⟨⟨Z1286,(R Z6667 u118 118),Z1286,Z1286⟩,⟨(R u113 Z2525 113),Z7675,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3598,(R (R Z5027 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5112 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1330,Z6736,Z1330,Z1330⟩,⟨(R u49 Z2547 49),(R Z7722 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3647⟩,⟨⟨Z247,(R (R Z5563 u103 103) u120 120),Z247,Z247⟩,⟨Z1506,Z6895,Z1506,Z1506⟩,(R u113 Z2943 113),Z3884⟩,⟨⟨Z586,(R (R (R Z5799 u102 102) u106 106) u120 120),Z586,Z586⟩,⟨Z1930,Z7110,Z1930,Z1930⟩,(R u63 Z3127 63),(R Z4648 u103 103)⟩,⟨⟨(R Z967 u84 84),Z6271,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z7487,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3372,(R Z4907 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5142 u96 96),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1387,Z6778,Z1387,Z1387⟩,⟨(R u113 Z2632 113),(R Z7764 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3704⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5654 u96 96) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1631 u24 24),Z6974,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2989,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨Z688,(R (R Z5840 u106 106) u120 120),Z688,Z688⟩,⟨Z2104,Z7142,Z2104,Z2104⟩,Z3195,(R Z4726 u120 120)⟩,⟨⟨(R u87 (R u86 Z1053 86) 87),Z6491,(R u87 (R u86 Z1053 86) 87),(R u87 (R u86 Z1053 86) 87)⟩,⟨Z2348,Z7609,Z2348,Z2348⟩,Z3452,(R (R Z4972 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5175 u106 106) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1404,Z6819,Z1404,Z1404⟩,⟨(R u113 Z2738 113),Z7816,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨Z455,(R Z5706 u120 120),Z455,Z455⟩,⟨Z1765,Z7010,Z1765,Z1765⟩,Z3018,Z4418⟩,⟨⟨(R Z718 u94 94),Z6007,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2141,(R Z7321 u94 94),Z2141,Z2141⟩,(R u63 Z3234 63),(R Z4756 u72 72)⟩,⟨⟨Z1236,Z6579,Z1236,Z1236⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7644,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3517,(R (R (R Z5004 u76 76) u96 96) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5529 u120 120),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6842,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z2860,Z3847⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5735 u96 96) u106 106) u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7058,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u44 Z3087 44),(R (R Z4590 u102 102) u103 103)⟩,⟨⟨(R u79 Z751 79),Z6089,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2189,Z7361,Z2189,Z2189⟩,(R u63 Z3269 63),(R (R (R Z4850 u72 72) u96 96) u102 102)⟩,⟨⟨Z1292,Z6699,Z1292,Z1292⟩,⟨(R u113 Z2529 113),Z7684,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3614,(R (R Z5034 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5120 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6742,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7731 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3663⟩,⟨⟨(R Z270 u22 22),(R Z5567 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1513,Z6900,Z1513,Z1513⟩,(R u113 Z2953 113),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u15 Z634 15),(R Z5810 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1934,(R Z7116 u118 118),Z1934,Z1934⟩,(R u127 Z3152 127),(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R u20 Z978 20),Z6311,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2318,Z7577,Z2318,Z2318⟩,Z3392,(R (R Z4912 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5147 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1392 u95 95),Z6790,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2636 113),(R Z7768 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3727⟩,⟨⟨(R u1 Z414 1),(R Z5658 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6980 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2995,(R Z4100 u76 76)⟩,⟨⟨Z693,(R Z5852 u106 106),Z693,Z693⟩,⟨Z2109,(R Z7150 u118 118),Z2109,Z2109⟩,Z3199,(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R u87 Z1065 87),(R Z6519 u94 94),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2357,Z7629,Z2357,Z2357⟩,Z3458,(R Z4978 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5191 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1408 20),Z6826,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2745 113),Z7839,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩,⟨⟨Z475,(R (R Z5719 u96 96) u102 102),Z475,Z475⟩,⟨(R Z1788 u36 36),Z7015,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3049 127),Z4464⟩,⟨⟨(R Z722 u94 94),Z6027,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2145,Z7333,Z2145,Z2145⟩,(R u63 Z3247 63),(R Z4767 u72 72)⟩,⟨⟨Z1264,Z6599,Z1264,Z1264⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7650 u118 118),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3525,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5534 u96 96) u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1470,Z6853,Z1470,Z1470⟩,(R (R Z2883 u24 24) u40 40),Z3864⟩,⟨⟨Z512,(R Z5741 u96 96),Z512,Z512⟩,⟨Z1873,Z7067,Z1873,Z1873⟩,Z3101,(R Z4602 u102 102)⟩,⟨⟨(R u15 Z761 15),Z6107,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2235,Z7385,Z2235,Z2235⟩,(R u127 (R u112 Z3293 112) 127),(R (R Z4854 u72 72) u96 96)⟩,⟨⟨(R u18 Z1297 18),Z6713,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u113 Z2533 113),(R Z7689 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3618,(R (R Z5044 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5102,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1305 18),Z6721,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u113 Z2538 113),(R Z7696 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3635⟩,⟨⟨(R u65 Z227 65),(R Z5541 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6878,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u49 Z2920 49),Z3875⟩,⟨⟨(R u79 Z555 79),(R (R Z5750 u96 96) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1897,(R Z7096 u94 94),Z1897,Z1897⟩,Z3115,(R (R Z4622 u103 103) u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6139,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2241 u111 111),Z7422,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3324,(R (R (R Z4873 u72 72) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5132,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1369,Z6767,Z1369,Z1369⟩,⟨Z2594,(R Z7746 u118 118),Z2594,Z2594⟩,Z3682⟩,⟨⟨Z300,(R Z5585 u120 120),Z300,Z300⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6960 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2976,(R Z4044 u72 72)⟩,⟨⟨(R u79 Z656 79),(R (R Z5818 u103 103) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1946 u40 40),(R Z7127 u94 94),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u127 Z3164 127),(R Z4684 u120 120)⟩,⟨⟨Z1023,Z6455,Z1023,Z1023⟩,⟨Z2330,Z7589,Z2330,Z2330⟩,Z3412,(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5164 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1397,Z6810,Z1397,Z1397⟩,⟨(R Z2668 u36 36),(R Z7794 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3738⟩,⟨⟨(R u65 Z440 65),(R (R Z5677 u102 102) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1712,Z6993,Z1712,Z1712⟩,Z3009,(R Z4120 u76 76)⟩,⟨⟨Z702,Z5959,Z702,Z702⟩,⟨(R Z2133 u106 106),Z7167,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3215,(R (R (R Z4744 u72 72) u76 76) u106 106)⟩,⟨⟨(R u88 (R u87 Z1159 87) 88),Z6539,(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨(R Z2369 u48 48),(R Z7634 u94 94),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3467,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5519,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1413,(R Z6831 u94 94),Z1413,Z1413⟩,⟨(R Z2775 u22 22),(R Z7851 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3826⟩,⟨⟨Z483,(R (R (R Z5725 u96 96) u103 103) u106 106),Z483,Z483⟩,⟨Z1811,Z7031,Z1811,Z1811⟩,(R u127 Z3061 127),(R (R Z4520 u96 96) u102 102)⟩,⟨⟨(R u15 Z735 15),(R Z6059 u94 94),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z2150 44),(R Z7343 u94 94),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3254 127),(R (R Z4819 u72 72) u106 106)⟩,⟨⟨Z1282,Z6627,Z1282,Z1282⟩,⟨(R u49 Z2515 49),Z7664,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3578,(R (R Z5023 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z5107 u103 103),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1317,(R Z6729 u118 118),Z1317,Z1317⟩,⟨(R u49 Z2544 49),(R (R Z7710 u94 94) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3642⟩,⟨⟨(R u65 Z238 65),(R Z5557 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1501,Z6889,Z1501,Z1501⟩,(R u49 Z2930 49),Z3880⟩,⟨⟨(R u44 Z580 44),(R (R Z5791 u102 102) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7106,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R Z3122 u108 108),(R (R Z4640 u103 103) u120 120)⟩,⟨⟨Z917,(R Z6163 u118 118),Z917,Z917⟩,⟨(R u44 Z2258 44),Z7465,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3352,(R (R (R Z4886 u72 72) u106 106) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z5139 u96 96) u102 102),Z35,Z35⟩,⟨Z1376,Z6775,Z1376,Z1376⟩,⟨(R u113 Z2621 113),(R Z7757 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3697⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z5601 u96 96) u106 106),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1628 u24 24),Z6970,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2986,(R Z4076 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z5826 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2002 u40 40),Z7134,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3177,Z4704⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6479,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2344 u111 111),(R Z7595 u118 118),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3433,(R (R Z4968 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5171 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1401,(R Z6816 u118 118),Z1401,Z1401⟩,⟨(R u49 Z2706 49),Z7812,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3746⟩,⟨⟨(R u65 Z449 65),(R (R Z5690 u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1736 u36 36),(R Z6999 u118 118),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z3015 u106 106),Z4187⟩,⟨⟨Z710,Z5991,Z710,Z710⟩,⟨(R u44 Z2138 44),Z7171,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R (R Z3228 u94 94) u118 118),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R u87 Z1174 87),(R Z6563 u118 118),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2384,(R Z7640 u94 94),Z2384,Z2384⟩,Z3493,(R Z5000 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z5524 u103 103),Z146,Z146⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6837 u94 94) u118 118),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R u63 Z2814 63),Z3831⟩,⟨⟨Z502,(R (R Z5731 u96 96) u103 103),Z502,Z502⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z7036 u118 118),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z3071,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R u79 Z744 79),Z6071,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2154,Z7354,Z2154,Z2154⟩,(R u63 Z3265 63),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨Z1287,Z6671,Z1287,Z1287⟩,⟨(R u113 Z2526 113),(R Z7676 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3601,(R (R Z5028 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5113,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z6737 u94 94),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7727 u94 94),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3649⟩,⟨⟨Z249,(R Z5564 u103 103),Z249,Z249⟩,⟨Z1507,Z6897,Z1507,Z1507⟩,(R u113 Z2946 113),Z3885⟩,⟨⟨(R u15 Z621 15),(R (R Z5800 u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1931,Z7112,Z1931,Z1931⟩,(R u63 Z3128 63),(R Z4652 u106 106)⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z6279,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R Z7567 u94 94),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,Z3375,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5143 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1388 u95 95),Z6781,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2633 113),Z7765,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3706⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5655 u96 96) u103 103),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6976,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2990,(R (R Z4092 u76 76) u103 103)⟩,⟨⟨Z689,(R Z5842 u106 106),Z689,Z689⟩,⟨Z2105,Z7146,Z2105,Z2105⟩,Z3196,Z4732⟩,⟨⟨(R u86 Z1057 86),(R Z6495 u94 94),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2354,Z7611,Z2354,Z2354⟩,Z3454,(R Z4974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5176 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1405 20),Z6821,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2739 113),(R Z7817 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3765⟩,⟨⟨Z459,Z5707,Z459,Z459⟩,⟨Z1782,Z7012,Z1782,Z1782⟩,(R u63 Z3024 63),Z4419⟩,⟨⟨Z719,Z6015,Z719,Z719⟩,⟨Z2142,Z7322,Z2142,Z2142⟩,(R u63 Z3236 63),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R Z1259 u17 17),Z6587,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7646,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3521,(R (R (R Z5005 u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨Z194,Z5530,Z194,Z194⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6845,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,Z2870,Z3848⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5736 u96 96) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z7060,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u44 Z3091 44),(R (R Z4596 u102 102) u106 106)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z6091,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u44 Z2191 44),Z7367,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3271 63),(R (R (R Z4851 u72 72) u96 96) u103 103)⟩,⟨⟨(R u18 Z1293 18),(R Z6703 u118 118),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u113 Z2530 113),(R Z7685 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3615,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5127 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6745,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2569 113),Z7733,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3665⟩,⟨⟨(R Z272 u22 22),(R (R Z5569 u106 106) u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1516,Z6920,Z1516,Z1516⟩,(R u113 Z2955 113),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R u79 Z645 79),(R (R Z5814 u102 102) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1941,Z7117,Z1941,Z1941⟩,(R u127 Z3153 127),(R Z4668 u106 106)⟩,⟨⟨(R u20 Z980 20),Z6315,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2319,(R Z7585 u94 94),Z2319,Z2319⟩,Z3394,(R (R Z4913 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5157 u102 102) u103 103),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1393 u95 95),Z6806,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2645,Z7773,Z2645,Z2645⟩,Z3729⟩,⟨⟨(R u1 Z415 1),(R (R Z5660 u96 96) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6982 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2998,(R Z4104 u76 76)⟩,⟨⟨Z694,(R Z5860 u120 120),Z694,Z694⟩,⟨Z2121,Z7159,Z2121,Z2121⟩,Z3200,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6523 u94 94),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2358,(R Z7630 u118 118),Z2358,Z2358⟩,Z3462,(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5192,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1409 20),(R Z6827 u118 118),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2750 u118 118),(R Z7840 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3794⟩,⟨⟨Z478,(R (R Z5720 u96 96) u102 102),Z478,Z478⟩,⟨(R Z1789 u36 36),Z7023,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3050 127),(R Z4478 u102 102)⟩,⟨⟨(R Z723 u94 94),Z6031,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2146,Z7337,Z2146,Z2146⟩,(R u127 Z3248 127),(R Z4813 u72 72)⟩,⟨⟨Z1265,Z6607,Z1265,Z1265⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z7651,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3553,(R (R Z5010 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5535 u96 96) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1471,Z6857,Z1471,Z1471⟩,(R (R Z2884 u24 24) u40 40),Z3866⟩,⟨⟨(R u15 Z518 15),(R Z5742 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1892,Z7070,Z1892,Z1892⟩,Z3106,(R (R Z4610 u102 102) u120 120)⟩,⟨⟨(R u15 Z763 15),Z6119,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7392,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 (R u112 Z3296 112) 127),(R (R (R Z4856 u72 72) u96 96) u120 120)⟩,⟨⟨Z1298,Z6715,Z1298,Z1298⟩,⟨(R u113 Z2534 113),(R Z7691 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619,(R Z5046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5103,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z1306 18),Z6723,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u113 Z2540 113),(R Z7702 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3637⟩,⟨⟨(R u65 Z232 65),(R (R Z5551 u102 102) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6881 u118 118),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u49 Z2921 49),Z3877⟩,⟨⟨(R u79 Z556 79),(R (R Z5751 u96 96) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1917,Z7097,Z1917,Z1917⟩,(R Z3118 u108 108),(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6147,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2245 44),(R Z7441 u94 94),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3325,(R (R Z4874 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5135 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1370,(R Z6768 u94 94),Z1370,Z1370⟩,⟨(R u49 Z2597 49),Z7747,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3684⟩,⟨⟨(R u15 Z305 15),Z5586,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6961,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2977,(R Z4046 u72 72)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1950 u40 40),Z7129,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z3165 127),Z4688⟩,⟨⟨(R (R (R Z1044 u17 17) u22 22) u23 23),Z6459,(R (R (R Z1044 u17 17) u22 22) u23 23),(R (R (R Z1044 u17 17) u22 22) u23 23)⟩,⟨Z2338,Z7591,Z2338,Z2338⟩,Z3417,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5165 u103 103) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1398,Z6812,Z1398,Z1398⟩,⟨(R u100 Z2681 100),Z7795,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3739⟩,⟨⟨(R u65 Z441 65),(R Z5678 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1733 u36 36),Z6995,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R Z3012 u106 106),(R Z4164 u106 106)⟩,⟨⟨Z704,Z5979,Z704,Z704⟩,⟨(R Z2134 u106 106),(R Z7168 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R (R Z3225 u94 94) u118 118),(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R u88 (R u87 Z1161 87) 88),Z6547,(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R Z2371 u48 48),(R Z7635 u94 94),(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3488,(R (R Z4993 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5520,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1414 20),(R Z6833 u94 94),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2776 u22 22),(R Z7852 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3827⟩,⟨⟨Z484,(R (R Z5727 u96 96) u103 103),Z484,Z484⟩,⟨(R Z1817 u103 103),(R Z7032 u118 118),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u127 Z3062 127),(R (R Z4524 u96 96) u103 103)⟩,⟨⟨(R u15 Z741 15),Z6063,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z2151 44),(R Z7350 u94 94),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3257 127),(R (R Z4823 u72 72) u120 120)⟩,⟨⟨Z1283,Z6659,Z1283,Z1283⟩,⟨(R u49 Z2518 49),(R Z7665 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3589,(R (R Z5024 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5108 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1318,Z6732,Z1318,Z1318⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7720 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3644⟩,⟨⟨(R u65 Z239 65),(R Z5558 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1503,Z6891,Z1503,Z1503⟩,(R u49 Z2932 49),Z3881⟩,⟨⟨(R u44 Z581 44),(R (R Z5796 u102 102) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1922 u102 102),(R Z7107 u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z3123 u108 108),(R Z4644 u103 103)⟩,⟨⟨(R u87 Z960 87),Z6255,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z7483,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,Z3357,(R (R Z4887 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5140 u96 96) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1377,Z6776,Z1377,Z1377⟩,⟨(R u113 Z2622 113),Z7758,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3699⟩,⟨⟨(R Z375 u40 40),(R Z5606 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1629,(R Z6971 u94 94),Z1629,Z1629⟩,Z2987,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z669,(R (R Z5829 u103 103) u120 120),Z669,Z669⟩,⟨Z2083,(R Z7135 u118 118),Z2083,Z2083⟩,Z3182,Z4708⟩,⟨⟨(R u87 (R u86 Z1051 86) 87),Z6483,(R u87 (R u86 Z1051 86) 87),(R u87 (R u86 Z1051 86) 87)⟩,⟨(R Z2345 u111 111),Z7596,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3434,(R (R Z4970 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5172 u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u20 Z1402 20),Z6817,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2707 49),(R Z7813 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3749⟩,⟨⟨(R u65 Z450 65),(R Z5692 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1737,Z7000,Z1737,Z1737⟩,(R Z3016 u106 106),Z4374⟩,⟨⟨Z712,Z5995,Z712,Z712⟩,⟨(R u44 Z2139 44),(R Z7172 u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R (R Z3229 u94 94) u118 118),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R (R u87 Z1181 87) u95 95),Z6567,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u112 Z2390 112),(R (R Z7641 u94 94) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3495,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5525 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6838 u94 94),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u127 (R u87 Z2847 87) 127),Z3832⟩,⟨⟨(R Z506 u76 76),(R (R Z5732 u96 96) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7056,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u44 Z3079 44),(R Z4550 u96 96)⟩,⟨⟨(R u79 Z747 79),Z6079,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2155,Z7359,Z2155,Z2155⟩,(R u63 Z3266 63),(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z1288,Z6691,Z1288,Z1288⟩,⟨(R u113 Z2527 113),Z7677,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3602,(R (R (R Z5029 u76 76) u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6738,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z7728 u94 94) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3651⟩,⟨⟨Z251,(R Z5565 u103 103),Z251,Z251⟩,⟨Z1510,Z6898,Z1510,Z1510⟩,(R u113 Z2947 113),Z3886⟩,⟨⟨(R u15 Z622 15),(R (R Z5801 u102 102) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1932,Z7114,Z1932,Z1932⟩,(R u63 Z3140 63),(R Z4654 u106 106)⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z6283,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2295,Z7568,Z2295,Z2295⟩,Z3378,(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5145 u96 96) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1389 u95 95),(R Z6782 u94 94),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2634 113),(R Z7766 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3725⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5656 u96 96) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6978,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2991,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z690,(R (R Z5850 u106 106) u120 120),Z690,Z690⟩,⟨Z2107,Z7148,Z2107,Z2107⟩,Z3197,(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u86 Z1058 86),(R Z6499 u94 94),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2355,Z7620,Z2355,Z2355⟩,Z3455,(R (R Z4976 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5177 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1406,Z6823,Z1406,Z1406⟩,⟨(R u113 Z2743 113),Z7837,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3767⟩,⟨⟨Z471,(R (R (R Z5717 u96 96) u102 102) u103 103),Z471,Z471⟩,⟨(R Z1786 u36 36),Z7013,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3025 63),(R Z4434 u102 102)⟩,⟨⟨(R Z720 u94 94),Z6019,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2143,Z7331,Z2143,Z2143⟩,(R u63 Z3238 63),(R (R Z4759 u72 72) u102 102)⟩,⟨⟨(R Z1260 u17 17),Z6591,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7648,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3522,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5531,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,(R Z6846 u118 118),Z1447,Z1447⟩,(R Z2880 u40 40),Z3854⟩,⟨⟨(R Z510 u106 106),(R (R Z5737 u96 96) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R u100 Z1868 100) u108 108),Z7062,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z3093,(R Z4598 u102 102)⟩,⟨⟨(R u15 Z759 15),(R Z6095 u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 Z2198 44),Z7371,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u63 Z3273 63),(R (R (R Z4852 u72 72) u96 96) u106 106)⟩,⟨⟨Z1294,Z6707,Z1294,Z1294⟩,⟨(R u113 Z2531 113),Z7686,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3616,(R (R Z5040 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5129 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,(R Z6746 u118 118),Z1341,Z1341⟩,⟨(R u113 Z2570 113),Z7742,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3668⟩,⟨⟨(R u86 Z281 86),(R Z5571 u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1519,Z6922,Z1519,Z1519⟩,(R u113 Z2956 113),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u79 Z646 79),(R (R Z5815 u102 102) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1942,(R Z7118 u94 94),Z1942,Z1942⟩,(R u127 Z3154 127),(R Z4670 u106 106)⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z6347,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2326,(R (R Z7586 u94 94) u118 118),Z2326,Z2326⟩,Z3395,(R (R Z4914 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5158 u102 102) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1394,(R Z6807 u94 94),Z1394,Z1394⟩,⟨Z2647,(R Z7774 u118 118),Z2647,Z2647⟩,Z3730⟩,⟨⟨(R u1 Z426 1),(R Z5661 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6984 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3002,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z695,Z5862,Z695,Z695⟩,⟨Z2122,Z7160,Z2122,Z2122⟩,Z3201,(R (R (R Z4740 u72 72) u76 76) u96 96)⟩,⟨⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R Z6527 u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2365,Z7631,Z2365,Z2365⟩,Z3463,(R (R Z4982 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5510 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,Z6828,Z1410,Z1410⟩,⟨Z2755,Z7841,Z2755,Z2755⟩,Z3810⟩,⟨⟨Z480,(R (R (R Z5722 u96 96) u102 102) u120 120),Z480,Z480⟩,⟨Z1791,Z7024,Z1791,Z1791⟩,(R u127 Z3051 127),(R Z4488 u106 106)⟩,⟨⟨(R u15 Z726 15),Z6039,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z2147 44),Z7340,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3249 127),(R (R Z4815 u72 72) u96 96)⟩,⟨⟨Z1267,Z6615,Z1267,Z1267⟩,⟨(R u49 Z2509 49),Z7657,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3557,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5536 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1490,Z6860,Z1490,Z1490⟩,(R (R Z2885 u24 24) u40 40),Z3868⟩,⟨⟨(R u15 Z519 15),(R (R Z5744 u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1893,Z7079,Z1893,Z1893⟩,Z3108,(R Z4614 u102 102)⟩,⟨⟨(R u15 Z764 15),Z6123,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7395 u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3317,(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R u18 Z1299 18),Z6718,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u113 Z2535 113),(R Z7693 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620,(R Z5049 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21345 ok21345)
