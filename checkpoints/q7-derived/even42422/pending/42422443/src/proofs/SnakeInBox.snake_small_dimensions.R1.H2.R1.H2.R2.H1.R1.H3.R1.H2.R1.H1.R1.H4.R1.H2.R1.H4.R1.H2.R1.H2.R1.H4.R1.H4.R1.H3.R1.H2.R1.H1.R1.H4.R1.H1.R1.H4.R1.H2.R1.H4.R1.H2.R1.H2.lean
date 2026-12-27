import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s27687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055820) (lf 57349) (lf 57349)) (node (lf 11342766215) (lf 6375899144) (lf 11342766215) (lf 11342766215)) (node (lf 138003542139035) (lf 120953259130888) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958111) (lf 101162049650744) (lf 1958111) (lf 1958111))) (node (node (lf 1155085) (lf 8043744265628499492880) (lf 1155085) (lf 1155085)) (node (lf 7583637521) (lf 1004403882979688484) (lf 7583637521) (lf 7583637521)) (node (lf 1597603) (lf 6272631656766815633428) (lf 1597603) (lf 1597603)) (node (lf 3260715) (lf 1062970465587003462) (lf 3260715) (lf 3260715))) (node (node (lf 1237015) (lf 819740899189112860) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 122609640030276) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449960527) (lf 9002920916466635718676) (lf 7449960527) (lf 7449960527)) (lf 3375457)) (node (node (lf 720662262378037388) (lf 981884780768084022) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 59928551710733) (lf 945837291111350280) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926621122665) (lf 91264028999718) (lf 70926621122665) (lf 70926621122665)) (lf 107212048171024))) (node (node (node (lf 1597579) (lf 1135026965952036954) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 666609717040283660) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241869853) (lf 9002677717688710758412) (lf 6241869853) (lf 6241869853)) (node (lf 141304157634800) (lf 115454224400444) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 702640716170477700) (lf 702645111196188696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606357) (lf 91265841004582) (lf 12416606357) (lf 12416606357)) (node (lf 134156258156708) (lf 765693305211404308) (lf 134156258156708) (lf 134156258156708)) (node (lf 3391803) (lf 1098993765584797778) (lf 3391803) (lf 3391803))) (node (node (lf 7896026202252887867526) (lf 8855401011470265925660) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 137451504287898) (lf 129749620613190) (lf 137451504287898) (lf 137451504287898)) (node (lf 16175194349) (lf 747687705076613156) (lf 16175194349) (lf 16175194349)) (lf 3260777)) (node (node (lf 1319055) (lf 9298276008120105762874) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 1098968476816801800) (lf 1728595) (lf 1728595)) (node (lf 114248065300118170422165562) (lf 93463186538538) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 1116999920173121560))) (node (node (node (lf 11074183301) (lf 6862891436130552741904) (lf 11074183301) (lf 11074183301)) (node (lf 11342758052) (lf 1004418175020449804) (lf 11342758052) (lf 11342758052)) (node (lf 138553297944732) (lf 828739304229896204) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326217) (lf 1098999263142838332) (lf 3326217) (lf 3326217))) (node (node (lf 2214731785) (lf 9297978751853001097240) (lf 2214731785) (lf 2214731785)) (node (lf 31339772796967) (lf 1062947375842844722) (lf 31339772796967) (lf 31339772796967)) (node (lf 13282196226605860044840) (lf 828743699860488212) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3260741)) (node (node (lf 1269787) (lf 837761894768394280) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 1062964968028889170) (lf 680003) (lf 680003)) (node (lf 16309182643) (lf 90166933291044) (lf 16309182643) (lf 16309182643)) (lf 3342709)) (node (node (lf 6509830169) (lf 1135043453861691468) (lf 6509830169) (lf 6509830169)) (node (lf 7852417093) (lf 101159767834632) (lf 7852417093) (lf 7852417093)) (node (lf 114852675792889672658419804) (lf 1098976173398392882) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 963877533915988008))) (node (node (node (lf 9740061028098951421958) (lf 7896026197850478526480) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15906152589) (lf 81370236354580) (lf 15906152589) (lf 15906152589)) (node (lf 876645) (lf 909804095509413900) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 1062964968028782660) (lf 3490079) (lf 3490079))) (node (node (lf 12013756563) (lf 981868288093667352) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685179542) (lf 6375899196) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68727060930637) (lf 81368558632980) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)) (node (node (lf 51129237020685) (lf 9150566937645734903848) (lf 51129237020685) (lf 51129237020685)) (node (lf 99739700883462732043010058) (lf 747674506507681800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147479) (lf 909817291662245924) (lf 8121147479) (lf 8121147479)) (lf 3539325)) (node (node (lf 1351717) (lf 1135026961187078234) (lf 1351717) (lf 1351717)) (node (lf 2040023) (lf 111055641018376) (lf 2040023) (lf 2040023)) (node (lf 1153060609204256988) (lf 101159633649720) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 1135014320695902262)))) (node (node (node (node (lf 155655) (lf 113256140750883) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 111057050353672) (lf 15503646887) (lf 15503646887)) (node (lf 9224371956933029675210) (lf 134148204068872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 909828286778523704) (lf 8658067569) (lf 8658067569))) (node (node (lf 81000833945388945089052676) (lf 9150566924451595370512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11289920813158002606098) (lf 122606552924196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852597349) (lf 7453223277486374420500) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 8117513259410799607882) (lf 3162419) (lf 3162419))) (node (node (lf 5838659603) (lf 837755299040804892) (lf 5838659603) (lf 5838659603)) (node (lf 1116994424628641944) (lf 14966128708) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16175194319) (lf 9002956945263654748180) (lf 16175194319) (lf 16175194319)) (lf 3490145)) (node (node (lf 990878240020267148) (lf 9150666024534118629430) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59929625468941) (lf 1098959680723648520) (lf 59929625468941) (lf 59929625468941)) (node (lf 13872528070710259417144) (lf 945847186716393510) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1135014318145765392))) (node (node (node (lf 872488965) (lf 1117024662070427760) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 765688908842614796) (lf 2751766537) (lf 2751766537)) (node (lf 8389402717) (lf 8707601870102859120652) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 134148203774012) (lf 3219847) (lf 3219847))) (node (node (lf 9731956871) (lf 6715371531134182948888) (lf 9731956871) (lf 9731956871)) (node (lf 16443138197) (lf 93464864260138) (lf 16443138197) (lf 16443138197)) (node (lf 7047274567) (lf 765693307493105684) (lf 7047274567) (lf 7047274567)) (node (lf 3277117) (lf 9003074078436385194076) (lf 3277117) (lf 3277117))) (node (node (lf 10330428900450345598996) (lf 1116978477548699676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 1004418179181199434) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852679251) (lf 8117369123332002562084) (lf 7852679251) (lf 7852679251)) (lf 3195245)) (node (node (lf 1826971) (lf 117654187327564) (lf 1826971) (lf 1826971)) (node (lf 102158438020456222074355730) (lf 91264163037192) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980598971) (lf 93465468239914) (lf 16980598971) (lf 16980598971)) (lf 878304192388087836))) (node (node (node (lf 4764803079) (lf 9150287701274697891856) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965346338) (lf 122604942589964) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 794719) (lf 945832893065166860) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 111055641034820) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 9297996766251510611992) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968597014) (lf 101161445670968) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7315742763) (lf 8117396136133673811988) (lf 7315742763) (lf 7315742763)) (lf 3211591)) (node (node (lf 10537361555) (lf 9297996775047603634216) (lf 10537361555) (lf 10537361555)) (node (lf 5167947781) (lf 120953259155548) (lf 5167947781) (lf 5167947781)) (node (lf 8389599349) (lf 909817289648930852) (lf 8389599349) (lf 8389599349)) (lf 3449251)) (node (node (lf 10805813401) (lf 9150548944137946316878) (lf 10805813401) (lf 10805813401)) (node (lf 6241689621) (lf 101162049536008) (lf 6241689621) (lf 6241689621)) (node (lf 114852675792886373586534460) (lf 97863514751026) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1080971124227833896))) (node (node (node (lf 5033271307) (lf 837748701971038224) (lf 5033271307) (lf 5033271307)) (node (lf 15839084684) (lf 909808494965243924) (lf 15839084684) (lf 15839084684)) (node (lf 106994141370981130044981282) (lf 8117477196528920117260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 1098999263142838340) (lf 3227941) (lf 3227941))) (node (node (lf 1220629) (lf 1134990677303361560) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 115455096930364) (lf 3825655833) (lf 3825655833)) (node (lf 13429734148749317144652) (lf 81370840334356) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375445)) (node (node (lf 85837127537679366701088780) (lf 9150666016837537234984) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 909804095508938760) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 945846088681275428) (lf 7986667575) (lf 7986667575)) (lf 3506559)) (node (node (lf 10773348921001831055364) (lf 1135039055815114848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16644751512) (lf 129749620391944) (lf 16644751512) (lf 16644751512)) (node (lf 974959) (lf 101162049568824) (lf 974959) (lf 974959)) (lf 981891933633462330)))) (node (node (node (node (lf 1106053) (lf 1135020368882270286) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 120952655151112) (lf 1384489) (lf 1384489)) (node (lf 9224371956382669815962) (lf 6789068428839538032652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034785) (lf 990893080071340088) (lf 8658034785) (lf 8658034785))) (node (node (lf 9887797112474236461060) (lf 1134986279256850448) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16308953267) (lf 1004418176631062564) (lf 16308953267) (lf 16308953267)) (node (lf 7315693637) (lf 9002749779680795328532) (lf 7315693637) (lf 7315693637)) (node (lf 3309875) (lf 8707854105766852788298) (lf 3309875) (lf 3309875))) (node (node (lf 10268893319) (lf 963856087936237596) (lf 10268893319) (lf 10268893319)) (node (lf 11584825526706189451290) (lf 134155384815684) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16040911055) (lf 1062930883168501780) (lf 16040911055) (lf 16040911055)) (lf 3195235)) (node (node (lf 270351) (lf 1135009369000869946) (lf 270351) (lf 270351)) (node (lf 12322920488879339945998) (lf 90163980304392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17249018101) (lf 1062940778772873254) (lf 17249018101) (lf 17249018101)) (lf 878304192119652376))) (node (node (node (lf 1409392645) (lf 6198790635077291409424) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 122604942229516) (lf 57727112224777) (lf 57727112224777)) (node (lf 68725987057693) (lf 765688907030675468) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 111057654333500) (lf 3318163) (lf 3318163))) (node (node (lf 13892706443) (lf 756688306724732952) (lf 13892706443) (lf 13892706443)) (node (lf 16443023509) (lf 1062942977796333610) (lf 16443023509) (lf 16443023509)) (node (lf 16577781927) (lf 801722102096216084) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 101715094462613) (lf 6863008542915004121128) (lf 101715094462613) (lf 101715094462613)) (node (lf 499745) (lf 1062960569982378058) (lf 499745) (lf 499745)) (node (lf 16577896691) (lf 828752495953510436) (lf 16577896691) (lf 16577896691)) (lf 3342701)) (node (node (lf 999887088542466190) (lf 119853210615884) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1089990970954113218) (lf 1098971775351734280) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846250171) (lf 9002920928561263624234) (lf 16846250171) (lf 16846250171)) (lf 107212853477404))) (node (node (node (lf 91269532598407) (lf 756683907336044560) (lf 91269532598407) (lf 91269532598407)) (node (lf 1400971) (lf 1099000914021089292) (lf 1400971) (lf 1400971)) (node (lf 1827035) (lf 1098955282677465100) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 129749620408388) (lf 3326229) (lf 3326229))) (node (node (lf 5570207763) (lf 83569326784536) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 945857083193573432) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846266603) (lf 81368424349716) (lf 16846266603) (lf 16846266603)) (lf 3342663)) (node (node (lf 12550627475) (lf 1116985074618302504) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 1098999263142862940) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712114419) (lf 1062939679261229092) (lf 16712114419) (lf 16712114419)) (lf 3187075)) (node (node (lf 303139) (lf 1135020364117311566) (lf 303139) (lf 303139)) (node (lf 1531287651155066900) (lf 4698112008) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 141304224719085) (lf 9002920932959310135346) (lf 141304224719085) (lf 141304224719085)) (lf 878304194132918326))) (node (node (node (lf 11476770955) (lf 963849490866470928) (lf 11476770955) (lf 11476770955)) (node (lf 16040419495) (lf 990873288258060308) (lf 16040419495) (lf 16040419495)) (node (lf 1876163) (lf 8117513225325939146764) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 990902974870536262) (lf 3162407) (lf 3162407))) (node (node (lf 86321931657363) (lf 6715371533333206204444) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639529) (lf 129757338239036) (lf 8120639529) (lf 8120639529)) (node (lf 16175177963) (lf 945837291111759892) (lf 16175177963) (lf 16175177963)) (lf 3424599)) (node (node (lf 85837127663781805736230924) (lf 8855274924974350483510) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053955576127045770) (lf 1098955282677071880) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130743) (lf 9003001990056021557284) (lf 16712130743) (lf 16712130743)) (lf 878285499884830736)) (node (node (lf 15369314469) (lf 122604941836296) (lf 15369314469) (lf 15369314469)) (node (lf 50033349713947) (lf 134148203790344) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105591) (lf 909828284765208632) (lf 2105591) (lf 2105591)) (lf 1135014320964337722)))) (node (node (node (node (lf 1138823) (lf 1135024766928781398) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 129749620613128) (lf 57727112241189) (lf 57727112241189)) (node (lf 68725987057755) (lf 7748299120674179547148) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056865) (lf 1098979471933636664) (lf 1056865) (lf 1056865))) (node (node (lf 86321394720901) (lf 6198808653873847435288) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 1062939679261450276) (lf 102816619585683) (lf 102816619585683)) (node (lf 6778560549) (lf 9002758786880050085908) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 9003074068540780544074) (lf 3424567) (lf 3424567))) (node (node (lf 14429642899) (lf 1116978477548535836) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 122609640030278) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584211049) (lf 6789149506826970382372) (lf 7584211049) (lf 7584211049)) (lf 3342691)) (node (node (lf 778263) (lf 1080966172667281466) (lf 778263) (lf 778263)) (node (lf 1974479) (lf 945846087204503560) (lf 1974479) (lf 1974479)) (node (lf 2056315) (lf 1062940778773151782) (lf 2056315) (lf 2056315)) (lf 981891931351760920))) (node (node (node (lf 4630683653) (lf 684626314640162832) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 122604942311436) (lf 57728185999369) (lf 57728185999369)) (node (lf 68725718491165) (lf 828739301277106188) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 115455700910140) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 819738700165857304) (lf 1187857) (lf 1187857)) (node (lf 1098979476094877844) (lf 909824987639660594) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 66528037642341) (lf 801722104512135188) (lf 66528037642341) (lf 66528037642341)) (lf 3547567)) (node (node (lf 10805780629) (lf 819747497601056808) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 990907373118521426) (lf 1597507) (lf 1597507)) (node (lf 16577880275) (lf 828752498369429540) (lf 16577880275) (lf 16577880275)) (lf 3178869)) (node (node (lf 270365) (lf 136347495694412) (lf 270365) (lf 270365)) (node (lf 8929206034056095482002) (lf 990889780730806280) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366109) (lf 9003074050948594499626) (lf 68727329366109) (lf 68727329366109)) (lf 878301994170105896))) (node (node (node (lf 79790579942186610048679940) (lf 8855193839290336739344) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 801722103908155412) (lf 12550758539) (lf 12550758539)) (node (lf 12987084341976450695200) (lf 990868890010025996) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440925) (lf 1062960569982206020) (lf 3440925) (lf 3440925))) (node (node (lf 12013707411) (lf 7896134288639582126104) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 122607895380024) (lf 135801968418967) (lf 135801968418967)) (node (lf 16846250187) (lf 990873288056471572) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 14698373275) (lf 8855401018067335692328) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 134148204068959) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712114405) (lf 90166933372964) (lf 16712114405) (lf 16712114405)) (lf 3391869)) (node (node (lf 1351843) (lf 1080981565830070358) (lf 1351843) (lf 1351843)) (node (lf 16577650899) (lf 6979813384) (lf 16577650899) (lf 16577650899)) (node (lf 1153060609606975724) (lf 8707854092572713254962) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 981891933365026870))) (node (node (node (lf 11476885643) (lf 1116971880478769168) (lf 11476885643) (lf 11476885643)) (node (lf 15973269646) (lf 1062930883168428052) (lf 15973269646) (lf 15973269646)) (node (lf 1990891) (lf 9003001976861882023948) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 115455700910150) (lf 3326247) (lf 3326247))) (node (node (lf 10537345173) (lf 756690505747988508) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 14965850180) (lf 12416639129) (lf 12416639129)) (node (lf 16980484325) (lf 1098959680724058132) (lf 16980484325) (lf 16980484325)) (lf 3391835)) (node (node (lf 88521223348365) (lf 1116992771199696950) (lf 88521223348365) (lf 88521223348365)) (node (lf 59928551710789) (lf 81367887151112) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781943) (lf 828753594928267302) (lf 16577781943) (lf 16577781943)) (lf 878304191582781456)) (node (node (lf 1368103) (lf 122606552645640) (lf 1368103) (lf 1368103)) (node (lf 138003542139091) (lf 1098989367538040840) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 1062950674377506872) (lf 2056431) (lf 2056431)) (lf 10939531340))))) (node (node (node (node (node (lf 90117) (lf 138551552344140) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 14965833736) (lf 15503532199) (lf 15503532199)) (node (lf 138003407855819) (lf 1062970465587003400) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058960071049438) (lf 1062950674377523256) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 15944059559947) (lf 8855401004873196158992) (lf 15944059559947) (lf 15944059559947)) (node (lf 925713) (lf 90166329376804) (lf 925713) (lf 925713)) (node (lf 8929278100447367282850) (lf 6789140490831622602772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 1098999263142838342) (lf 3309867) (lf 3309867))) (node (node (lf 1677910023) (lf 8855256896282189807644) (lf 1677910023) (lf 1677910023)) (node (lf 12416524441) (lf 120952655151172) (lf 12416524441) (lf 12416524441)) (node (lf 7449927759) (lf 8117513229723985657876) (lf 7449927759) (lf 7449927759)) (lf 3408225)) (node (node (lf 8117288054694580748428) (lf 1080963973644025910) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59929625468997) (lf 990873288056143880) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528306077753) (lf 91266444918822) (lf 66528306077753) (lf 66528306077753)) (lf 1080971122617221136))) (node (node (node (lf 1597587) (lf 131954482479200) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 1004384090159480844) (lf 57728185999399) (lf 57728185999399)) (node (lf 68725718605901) (lf 738667309266403340) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 120952453627964) (lf 3162371) (lf 3162371))) (node (node (lf 1171471) (lf 8855139800492854706200) (lf 1171471) (lf 1171471)) (node (lf 16443187379) (lf 122606687125542) (lf 16443187379) (lf 16443187379)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 9003074072938827055186) (lf 3506491) (lf 3506491))) (node (node (lf 1253401) (lf 981870487116922908) (lf 1253401) (lf 1253401)) (node (lf 137451504222362) (lf 129757338239046) (lf 137451504222362) (lf 137451504222362)) (node (lf 17248952557) (lf 8707610890496253411364) (lf 17248952557) (lf 17248952557)) (lf 3309929)) (node (node (lf 1826977) (lf 963883575726948428) (lf 1826977) (lf 1826977)) (node (lf 6107619411) (lf 828753594659684360) (lf 6107619411) (lf 6107619411)) (node (lf 16980599027) (lf 909820588183814186) (lf 16980599027) (lf 16980599027)) (lf 1135014318682636312))) (node (node (node (lf 90169886736517) (lf 702640711807500304) (lf 90169886736517) (lf 90169886736517)) (node (lf 12349415590) (lf 990868890211549196) (lf 12349415590) (lf 12349415590)) (node (lf 138553297944732) (lf 8707691942095406694412) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178765) (lf 129749620686908) (lf 3178765) (lf 3178765))) (node (node (lf 9731956877) (lf 837753098675372056) (lf 9731956877) (lf 9731956877)) (node (lf 11437233557518980268054) (lf 1062972119552196658) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 13282196226605860028456) (lf 828743699994705940) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3293509)) (node (node (lf 3959660571) (lf 837761896110571560) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 1062972121699680338) (lf 1663171) (lf 1663171)) (node (lf 9224480056519836713138) (lf 1062939679261163556) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3252619)) (node (node (lf 270353) (lf 8043744299713359953998) (lf 270353) (lf 270353)) (node (lf 5570600981) (lf 909828284765110280) (lf 5570600981) (lf 5570600981)) (node (lf 114852675792889672658419772) (lf 97861233049650) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 981891932425502760))) (node (node (node (lf 9740061028098951421956) (lf 8855256889685120040976) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11409850508) (lf 122605479165972) (lf 11409850508) (lf 11409850508)) (node (lf 876647) (lf 990868890010042380) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 1098993765584617540) (lf 3522847) (lf 3522847))) (node (node (lf 14161240211) (lf 9150566928849641881624) (lf 14161240211) (lf 14161240211)) (node (lf 1107986125593821334) (lf 14965850172) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68726792429645) (lf 909808493555908628) (lf 68726792429645) (lf 68726792429645)) (lf 3162451)) (node (node (lf 51131384569877) (lf 1080956277062631464) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291179273090748661770) (lf 828739301008310280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 8707773020082839044132) (lf 8121147447) (lf 8121147447)) (lf 3359103)) (node (node (lf 1315073083908046852) (lf 9298239996915272777818) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1761433) (lf 115454224400392) (lf 1761433) (lf 1761433)) (node (lf 1056863) (lf 909828284765143096) (lf 1056863) (lf 1056863)) (lf 107214866579514)))) (node (node (node (node (lf 155659) (lf 113262784675918) (lf 155659) (lf 155659)) (node (lf 15503515783) (lf 122609103093768) (lf 15503515783) (lf 15503515783)) (node (lf 8191345281055680184474) (lf 1099008059235991560) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067553) (lf 8707773031077955321912) (lf 8658067553) (lf 8658067553))) (node (node (lf 9887797105876965343236) (lf 9298140877041540218896) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289920815357025861650) (lf 909817291058266148) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7047258181) (lf 7748371182666264117268) (lf 7047258181) (lf 7047258181)) (node (lf 3195187) (lf 945866979402203210) (lf 3195187) (lf 3195187))) (node (node (lf 5838659591) (lf 8855274910680699322396) (lf 5838659591) (lf 5838659591)) (node (lf 33539064487979) (lf 129749620613188) (lf 33539064487979) (lf 33539064487979)) (node (lf 1974511) (lf 990873288862040084) (lf 1974511) (lf 1974511)) (lf 3514795)) (node (node (lf 990879889489035404) (lf 102261024456762) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12249052438445024641036) (lf 747687700647411720) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13872528070710125199416) (lf 1062940778772856870) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 878287699444989976))) (node (node (node (lf 1409359877) (lf 1135039060579942512) (lf 1409359877) (lf 1409359877)) (node (lf 7046766629) (lf 801717705861644300) (lf 7046766629) (lf 7046766629)) (node (lf 6510321693) (lf 6789149493632830849036) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 120952453644348) (lf 3227907) (lf 3227907))) (node (node (lf 1187983) (lf 6862945483724127797272) (lf 1187983) (lf 1187983)) (node (lf 12416491669) (lf 909820589593149482) (lf 12416491669) (lf 12416491669)) (node (lf 7047274535) (lf 8707628896098669903892) (lf 7047274535) (lf 7047274535)) (node (lf 3326269) (lf 1099008059235991656) (lf 3326269) (lf 3326269))) (node (node (lf 10330428896601853558792) (lf 1134992876326617116) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107741) (lf 990902975072010314) (lf 8389107741) (lf 8389107741)) (node (lf 7852679219) (lf 801730900605157412) (lf 7852679219) (lf 7852679219)) (lf 3244397)) (node (node (lf 1237135) (lf 1080981565829988428) (lf 1237135) (lf 1237135)) (node (lf 133605361377491) (lf 91266444738568) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315739) (lf 1062942977796112426) (lf 16846315739) (lf 16846315739)) (lf 107212853313564))) (node (node (node (lf 4765048839) (lf 9297861653864642740240) (lf 4765048839) (lf 4765048839)) (node (lf 1342130965958639626) (lf 1062926485121916940) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 778331) (lf 990868890009960460) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 115454224416836) (lf 3178773) (lf 3178773))) (node (node (lf 1543675923) (lf 927825091357147160) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 122607895101496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8255266891) (lf 828743702276407316) (lf 8255266891) (lf 8255266891)) (lf 3227975)) (node (node (lf 10537361547) (lf 981877083783921704) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 122610311299164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121131109) (lf 945846087204765732) (lf 8121131109) (lf 8121131109)) (lf 3506553)) (node (node (lf 10805813393) (lf 981897974907617358) (lf 10805813393) (lf 10805813393)) (node (lf 7852498965) (lf 1062950674377408520) (lf 7852498965) (lf 7852498965)) (node (lf 139105067245805) (lf 1062947375842623538) (lf 139105067245805) (lf 139105067245805)) (lf 1116985077504344104))) (node (node (node (lf 5033517067) (lf 8855274904083629555728) (lf 5033517067) (lf 5033517067)) (node (lf 129753781928076) (lf 1004413777510744084) (lf 129753781928076) (lf 129753781928076)) (node (lf 1892581) (lf 909804097522712588) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 129749620686916) (lf 3260709) (lf 3260709))) (node (node (lf 1677893651) (lf 9150666008041444212760) (lf 1677893651) (lf 1677893651)) (node (lf 8120639543) (lf 122610311200828) (lf 8120639543) (lf 8120639543)) (node (lf 13429788193594314408012) (lf 1062930883168206868) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3424597)) (node (node (lf 85837127663781805736280084) (lf 9298239969427482083368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314768011) (lf 990868890009567240) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712130803) (lf 9002956954059747770404) (lf 16712130803) (lf 16712130803)) (lf 13086851107)) (node (node (lf 1315106069256880132) (lf 1135043453861691488) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1794139) (lf 134148203773960) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 1062950674377441336) (lf 974943) (lf 974943)) (lf 107214866743354)))) (node (node (node (node (lf 1138821) (lf 981902379597906006) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 122610311200776) (lf 2751782949) (lf 2751782949)) (node (lf 1810525) (lf 666609714691473420) (lf 1810525) (lf 1810525)) (node (lf 1056889) (lf 8707854095871248138296) (lf 1056889) (lf 1056889))) (node (node (lf 86321394720907) (lf 9150666003643397701648) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550824083) (lf 990882084351082532) (lf 12550824083) (lf 12550824083)) (node (lf 7315693605) (lf 747678906567671828) (lf 7315693605) (lf 7315693605)) (node (lf 3326259) (lf 9003002010946742485066) (lf 3326259) (lf 3326259))) (node (node (lf 12282175639) (lf 981870486714155036) (lf 12282175639) (lf 12282175639)) (node (lf 11585104750433446281258) (lf 111057050353734) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1958119) (lf 1098959680724336660) (lf 1958119) (lf 1958119)) (lf 3228003)) (node (node (lf 778273) (lf 927843784262795322) (lf 778273) (lf 778273)) (node (lf 16040714443) (lf 90164517175304) (lf 16040714443) (lf 16040714443)) (node (lf 16712114361) (lf 1098969576328708134) (lf 16712114361) (lf 16712114361)) (lf 89620398833688))) (node (node (node (lf 2483134469) (lf 6715299469142098378768) (lf 2483134469) (lf 2483134469)) (node (lf 3825541129) (lf 76972189843468) (lf 3825541129) (lf 3825541129)) (node (lf 8389369933) (lf 9002776796880513089548) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 1062960569982206012) (lf 3326211) (lf 3326211))) (node (node (lf 1171591) (lf 8855193843688383250456) (lf 1171591) (lf 1171591)) (node (lf 101167016476820) (lf 1004403883919212594) (lf 101167016476820) (lf 101167016476820)) (node (lf 135255904018598) (lf 7453286327881157722132) (lf 135255904018598) (lf 135255904018598)) (lf 3440961)) (node (node (lf 10268893333) (lf 819747496258879528) (lf 10268893333) (lf 10268893333)) (node (lf 1056829) (lf 1062972121162809418) (lf 1056829) (lf 1056829)) (node (lf 16846332147) (lf 7453313358275015016484) (lf 16846332147) (lf 16846332147)) (lf 3285391)) (node (node (lf 1318945) (lf 1080983764853276748) (lf 1318945) (lf 1318945)) (node (lf 981902380672499858) (lf 97860561813512) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846119099) (lf 9003001993354556440618) (lf 16846119099) (lf 16846119099)) (lf 1080971123422527516))) (node (node (node (lf 13745036271623) (lf 7895963147455695224848) (lf 13745036271623) (lf 13745036271623)) (node (lf 1925291) (lf 738671709124853780) (lf 1925291) (lf 1925291)) (node (lf 1827031) (lf 76970512121868) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 134148203790404) (lf 3424537) (lf 3424537))) (node (node (lf 5570453523) (lf 1080947480969445400) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 1004418177973239864) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906726091) (lf 81368558567444) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 14698111123) (lf 1134999473396219944) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 1099000919389798492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980549875) (lf 1098968476817063972) (lf 16980549875) (lf 16980549875)) (lf 3219847)) (node (node (lf 319523) (lf 981902372954128470) (lf 319523) (lf 319523)) (node (lf 1761367) (lf 111055640952840) (lf 1761367) (lf 1761367)) (node (lf 141304224719069) (lf 945853785262669874) (lf 141304224719069) (lf 141304224719069)) (lf 107214598144054))) (node (node (node (lf 13624254603) (lf 981863889644388368) (lf 13624254603) (lf 13624254603)) (node (lf 11409866894) (lf 1004423673115541524) (lf 11409866894) (lf 11409866894)) (node (lf 1925351) (lf 9002956940865608237068) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 111057654333510) (lf 3211559) (lf 3211559))) (node (node (lf 10268876947) (lf 6862945485923151052828) (lf 10268876947) (lf 10268876947)) (node (lf 8120639513) (lf 134148203995196) (lf 8120639513) (lf 8120639513)) (node (lf 16980484331) (lf 990873288056553492) (lf 16980484331) (lf 16980484331)) (lf 3473751)) (node (node (lf 86322065875085) (lf 963870381587398710) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173196812426) (lf 738671705165299720) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880279) (lf 1062939679261524004) (lf 16577880279) (lf 16577880279)) (lf 878287698908119056)) (node (node (lf 15369314469) (lf 81370235961352) (lf 15369314469) (lf 15369314469)) (node (lf 104576584825608357357961242) (lf 990902974870536200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 945857082321043512) (lf 2105583) (lf 2105583)) (lf 113262784528460)))) (node (node (node (node (lf 1204359) (lf 119859854442586) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 129757338238984) (lf 3825541159) (lf 3825541159)) (node (lf 53332555816989) (lf 8117234002149041668108) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050873) (lf 9003074058645175894072) (lf 17249050873) (lf 17249050873))) (node (node (lf 9731940485) (lf 6715317487938654404632) (lf 9731940485) (lf 9731940485)) (node (lf 133602945163411) (lf 1062972118612672548) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443613413) (lf 6567806583544469602324) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 990907373722501202) (lf 3506487) (lf 3506487))) (node (node (lf 12282159239) (lf 1134992876326453276) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 120952655151174) (lf 138001260109979) (lf 138001260109979)) (node (lf 70926084186217) (lf 747687702660694052) (lf 70926084186217) (lf 70926084186217)) (lf 3178857)) (node (node (lf 10551960966120767406094) (lf 1116994970223116346) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1695889) (lf 990882084149297160) (lf 1695889) (lf 1695889)) (node (lf 8389615707) (lf 9002812842170206535722) (lf 8389615707) (lf 8389615707)) (lf 107212585041944))) (node (node (node (lf 4630814725) (lf 8855121781696298680336) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 909804096918732812) (lf 101716168335525) (lf 101716168335525)) (node (lf 139103053766813) (lf 828739301813977100) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 1098993765584617532) (lf 3227913) (lf 3227913))) (node (node (lf 1140973581) (lf 819738701508034584) (lf 1140973581) (lf 1140973581)) (node (lf 134152365310100) (lf 1004413779524010034) (lf 134152365310100) (lf 134152365310100)) (node (lf 66528037642281) (lf 8707664924895688933396) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 12416393365) (lf 8855256902879259574312) (lf 12416393365) (lf 12416393365)) (node (lf 565315) (lf 1004423677276291154) (lf 565315) (lf 565315)) (node (lf 16577880243) (lf 8707691955289546227748) (lf 16577880243) (lf 16577880243)) (lf 3195253)) (node (node (lf 6509830173) (lf 138546787385420) (lf 6509830173) (lf 6509830173)) (node (lf 6241804357) (lf 1098976173398310920) (lf 6241804357) (lf 6241804357)) (node (lf 68727329366077) (lf 8117396152626348228658) (lf 68727329366077) (lf 68727329366077)) (lf 878304193193394216))) (node (node (node (lf 9739988966106397196292) (lf 9150341744470226436112) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11476967565) (lf 1004400583371014164) (lf 11476967565) (lf 11476967565)) (node (lf 12987084341976450695200) (lf 76972793823244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490077) (lf 1098989367538040900) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 927825092565123096) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 1062950674377728056) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15772246187) (lf 81370840268820) (lf 15772246187) (lf 15772246187)) (lf 3342667)) (node (node (lf 8043618171440365453450) (lf 9298122875837170237480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 43435877294091) (lf 134155384815720) (lf 43435877294091) (lf 43435877294091)) (node (lf 16980549861) (lf 1062939679261245476) (lf 16980549861) (lf 16980549861)) (lf 3416479)) (node (node (lf 1368227) (lf 1135024762163822678) (lf 1368227) (lf 1368227)) (node (lf 14430134423) (lf 129749620326408) (lf 14430134423) (lf 14430134423)) (node (lf 1153060609606975708) (lf 9003001997752602951730) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 107214598307894))) (node (node (node (lf 13624369291) (lf 1134986279256686608) (lf 13624369291) (lf 13624369291)) (node (lf 130853293572238) (lf 1062972117538930708) (lf 130853293572238) (lf 130853293572238)) (node (lf 1925315) (lf 1062926485121990668) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 1062964968028782662) (lf 3162411) (lf 3162411))) (node (node (lf 10268876933) (lf 8855193845887406506012) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 111057050353732) (lf 16711622839) (lf 16711622839)) (node (lf 1135039063399416036) (lf 8117477200926966628372) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473755)) (node (node (lf 121506840682645) (lf 1135007169977614390) (lf 121506840682645) (lf 121506840682645)) (node (lf 42336231399437) (lf 81368424022024) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 828753595465138214) (lf 16577650871) (lf 16577650871)) (lf 107212048007184)) (node (node (lf 10847144904496058220550) (lf 122607492284424) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510733439131) (lf 990907372917112840) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 1098979471933341752) (lf 2056415) (lf 2056415)) (lf 13087014988))))) (node (node (node (node (node (lf 155653) (lf 963883583041880142) (lf 155653) (lf 155653)) (node (lf 127004935774343) (lf 6375915528) (lf 127004935774343) (lf 127004935774343)) (node (lf 120410684874907) (lf 1098999263142838280) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 1098979471933358136) (lf 2105473) (lf 2105473))) (node (node (lf 42333143965709) (lf 981863890047156240) (lf 42333143965709) (lf 42333143965709)) (node (lf 167133283942416) (lf 122606552907812) (lf 167133283942416) (lf 167133283942416)) (node (lf 1876069) (lf 738671706776043540) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 129749620686918) (lf 3326251) (lf 3326251))) (node (node (lf 3691192343) (lf 9150404801462079504412) (lf 3691192343) (lf 3691192343)) (node (lf 16711622825) (lf 122610311200836) (lf 16711622825) (lf 16711622825)) (node (lf 16175194347) (lf 945837292588253204) (lf 16175194347) (lf 16175194347)) (lf 3440993)) (node (node (lf 990879889489084564) (lf 1116992771199860790) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 51132458639373) (lf 81370839941128) (lf 51132458639373) (lf 51132458639373)) (node (lf 13872528070710259515496) (lf 1098969576328626214) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1116982327450206224))) (node (node (node (lf 7158066364012550996100) (lf 136352529055840) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 738667311078342668) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725718605853) (lf 7453223273088327909388) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 6979878972) (lf 3187075) (lf 3187075))) (node (node (lf 5301739535) (lf 9150287705672744402968) (lf 5301739535) (lf 5301739535)) (node (lf 12013838485) (lf 122606687141926) (lf 12013838485) (lf 12013838485)) (node (lf 7449944167) (lf 7748398204264028389396) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 1062970465587101788) (lf 3522875) (lf 3522875))) (node (node (lf 31337759285257) (lf 9298140883638609985564) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 134148203995206) (lf 4094124061) (lf 4094124061)) (node (lf 140753663541484) (lf 765702101170208804) (lf 140753663541484) (lf 140753663541484)) (lf 3342697)) (node (node (lf 1269911) (lf 113256140750924) (lf 1269911) (lf 1269911)) (node (lf 7718232147) (lf 91263491948552) (lf 7718232147) (lf 7718232147)) (node (lf 16980599019) (lf 945849385739649066) (lf 16980599019) (lf 16980599019)) (lf 878294296783290396))) (node (node (node (lf 1105927) (lf 702640713149677584) (lf 1105927) (lf 1105927)) (node (lf 12349415588) (lf 1004423672578670604) (lf 12349415588) (lf 12349415588)) (node (lf 138553297944732) (lf 9002839847275296391180) (lf 138553297944732) (lf 138553297944732)) (node (lf 3244301) (lf 134148204068924) (lf 3244301) (lf 3244301))) (node (node (lf 10805715085) (lf 8855274908481676066840) (lf 10805715085) (lf 10805715085)) (node (lf 11437512781245968695334) (lf 101161445654584) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1925227) (lf 7453313349478921994260) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 6107144219) (lf 8855274917277769089064) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 1098993765584724050) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 1098968476816998436) (lf 2007157) (lf 2007157)) (lf 3375481)) (node (node (lf 6509830161) (lf 963883576398102606) (lf 6509830161) (lf 6509830161)) (node (lf 7852417045) (lf 945857082320945160) (lf 7852417045) (lf 7852417045)) (node (lf 114852675792889672658288700) (lf 945853783786160178) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 92369916264488))) (node (node (node (lf 1138699) (lf 9150404794865009737744) (lf 1138699) (lf 1138699)) (node (lf 15839084708) (lf 81370236370964) (lf 15839084708) (lf 15839084708)) (node (lf 942183) (lf 1062926485121712140) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 120953259130948) (lf 3178789) (lf 3178789))) (node (node (lf 14161436819) (lf 1080947480969609240) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 111057050353724) (lf 1515577) (lf 1515577)) (node (lf 110016824881924623630630988) (lf 945837291111743508) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195219)) (node (node (lf 51131384569869) (lf 1116985074618466344) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233316286277107722) (lf 76969840574472) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986896951) (lf 9002920925262728740900) (lf 7986896951) (lf 7986896951)) (lf 3383707)) (node (node (lf 1315106069458231330) (lf 9298276025712291807322) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16711868569) (lf 120952453627912) (lf 16711868569) (lf 16711868569)) (node (lf 1007735) (lf 945857082320977976) (lf 1007735) (lf 1007735)) (lf 927848738104918074)))) (node (node (node (node (lf 548875) (lf 1080977173353726030) (lf 548875) (lf 548875)) (node (lf 127005875298439) (lf 115455096930312) (lf 127005875298439) (lf 127005875298439)) (node (lf 9224371956933029675162) (lf 6272559594774731063308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056893) (lf 8117513249515194957880) (lf 1056893) (lf 1056893))) (node (node (lf 9887797112474236461066) (lf 1080943082923098128) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12550856883) (lf 1004413778584485924) (lf 12550856883) (lf 12550856883)) (node (lf 7047258149) (lf 8117306064141126238228) (lf 7047258149) (lf 7047258149)) (node (lf 3227955) (lf 9002956974950468698186) (lf 3227955) (lf 3227955))) (node (node (lf 5838921751) (lf 9150422815860589019164) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 129757338239044) (lf 33539064487963) (lf 33539064487963)) (node (lf 16040943823) (lf 8707854076080038838292) (lf 16040943823) (lf 16040943823)) (lf 3539297)) (node (node (lf 270363) (lf 1080966172667117626) (lf 270363) (lf 270363)) (node (lf 12249124504285601153036) (lf 801730896981164040) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712130805) (lf 1098969576328691750) (lf 16712130805) (lf 16712130805)) (lf 878294296514854936))) (node (node (node (lf 2483101701) (lf 1135043458626453624) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1004403881369075724) (lf 31338833158153) (lf 31338833158153)) (node (lf 68725987057741) (lf 8117315066942334484492) (lf 68725987057741) (lf 68725987057741)) (node (lf 3285391) (lf 134148203790396) (lf 3285391) (lf 3285391))) (node (node (lf 13892722831) (lf 756688305382555672) (lf 13892722831) (lf 13892722831)) (node (lf 16443187365) (lf 945849386612178986) (lf 16443187365) (lf 16443187365)) (node (lf 6912794663) (lf 9002776801278559600660) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 10330428900450345598984) (lf 9298239962830412316700) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1423205656064114716) (lf 1004423676739420234) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 8255332435) (lf 9002812838871671652388) (lf 8255332435) (lf 8255332435)) (lf 3260781)) (node (node (lf 1826967) (lf 1117010363385823308) (lf 1826967) (lf 1826967)) (node (lf 120410953375891) (lf 1062940778772611080) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315707) (lf 1098971775351947306) (lf 16846315707) (lf 16846315707)) (lf 963877533110681628))) (node (node (node (lf 11208351879) (lf 6715371526736136437776) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 1062972117002059788) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 778327) (lf 76972793757708) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 120952453644356) (lf 3277077) (lf 3277077))) (node (node (lf 1812111379) (lf 963853888912982040) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 909828286174543928) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181262891) (lf 8707691946493453205524) (lf 7181262891) (lf 7181262891)) (lf 3260743)) (node (node (lf 12550643867) (lf 92365419806760) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 1062970465587028060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13724936103172250681444) (lf 990882084149559332) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539321)) (node (node (lf 10805780625) (lf 1080977167783559246) (lf 10805780625) (lf 10805780625)) (node (lf 7852302357) (lf 1098979471933243400) (lf 7852302357) (lf 7852302357)) (node (lf 139105067245789) (lf 1098976173398458418) (lf 139105067245789) (lf 139105067245789)) (lf 1116999921246863400))) (node (node (node (lf 9597722763) (lf 9150422809263519252496) (lf 9597722763) (lf 9597722763)) (node (lf 15839035532) (lf 945837291984273428) (lf 15839035532) (lf 15839035532)) (node (lf 1925349) (lf 8707773006888699510796) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 134148204068932) (lf 3309861) (lf 3309861))) (node (node (lf 1946361877) (lf 9298239960631389061144) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136281) (lf 14966128700) (lf 66524279136281) (lf 66524279136281)) (node (lf 13429788191944845590604) (lf 1098959680724041748) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359063)) (node (node (lf 85837127663781805736280076) (lf 9298275998224501112872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173398212802) (lf 76972793364488) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130791) (lf 990882084955062308) (lf 16712130791) (lf 16712130791)) (lf 119859854393379)) (node (node (lf 1384613) (lf 9298276037806919712880) (lf 1384613) (lf 1384613)) (node (lf 51133398278219) (lf 115454224416776) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889000144529899614) (lf 1098979471933276216) (lf 14093889000144529899614) (lf 14093889000144529899614)) (lf 1080971125435793466)))) (node (node (node (node (lf 1204357) (lf 117660831187030) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 6980100104) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510321755) (lf 666609715228344332) (lf 6510321755) (lf 6510321755)) (node (lf 8657969249) (lf 9003002001051137835064) (lf 8657969249) (lf 8657969249))) (node (node (lf 9731940491) (lf 9298239956233342550032) (lf 9731940491) (lf 9731940491)) (node (lf 16308986035) (lf 1004423674189283364) (lf 16308986035) (lf 16308986035)) (node (lf 7852564549) (lf 747678906701889556) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 1062960569982451786) (lf 3359031) (lf 3359031))) (node (node (lf 14429659287) (lf 85768350040092) (lf 14429659287) (lf 14429659287)) (node (lf 11585104750433446281242) (lf 122609103093830) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1958095) (lf 9003074038853966594068) (lf 1958095) (lf 1958095)) (lf 3260771)) (node (node (lf 221207) (lf 8855401027962940342330) (lf 221207) (lf 221207)) (node (lf 13893197967) (lf 90164651393032) (lf 13893197967) (lf 13893197967)) (node (lf 17249018041) (lf 909818391173873702) (lf 17249018041) (lf 17249018041)) (lf 107212584878104))) (node (node (node (lf 4630618117) (lf 684626313297985552) (lf 4630618117) (lf 4630618117)) (node (lf 7046897705) (lf 122604942295052) (lf 7046897705) (lf 7046897705)) (node (lf 6241755165) (lf 801717704049704972) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 1098989367538040892) (lf 3350935) (lf 3350935))) (node (node (lf 13892706439) (lf 9150341748868272947224) (lf 13892706439) (lf 13892706439)) (node (lf 134152768077988) (lf 97862910771250) (lf 134152768077988) (lf 134152768077988)) (node (lf 66528037642343) (lf 7748434233061047418900) (lf 66528037642343) (lf 66528037642343)) (lf 3506497)) (node (node (lf 12416393367) (lf 7600878305864728363048) (lf 12416393367) (lf 12416393367)) (node (lf 466977) (lf 1098989367538212938) (lf 466977) (lf 466977)) (node (lf 16443662547) (lf 7748461263454904713252) (lf 16443662547) (lf 16443662547)) (lf 3457393)) (node (node (lf 2214830105) (lf 1135026961187029068) (lf 2214830105) (lf 2214830105)) (node (lf 1089988771729391762) (lf 97861098684424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298289549712696230074) (lf 1062942977796407338) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1116999920441557020))) (node (node (node (lf 22541129293831) (lf 8043537100045640073232) (lf 22541129293831) (lf 22541129293831)) (node (lf 12550758539) (lf 1004392886789505044) (lf 12550758539) (lf 12550758539)) (node (lf 1827023) (lf 909804095509397516) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 990902974870536260) (lf 3490073) (lf 3490073))) (node (node (lf 10134659219) (lf 1116976278525280280) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 990893079467360312) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906726059) (lf 909808493555843092) (lf 15906726059) (lf 15906726059)) (lf 3195211)) (node (node (lf 12550627467) (lf 927833888658145320) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 129749620686943) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104933028069) (lf 909817289648947236) (lf 139104933028069) (lf 139104933028069)) (lf 3244411)) (node (node (lf 352291) (lf 8855419057754612645974) (lf 352291) (lf 352291)) (node (lf 12618104422856248672278) (lf 115454224334856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224653533) (lf 9002956961756329164850) (lf 141304224653533) (lf 141304224653533)) (lf 927848737836482614))) (node (node (node (lf 11476787339) (lf 79171280273424) (lf 11476787339) (lf 11476787339)) (node (lf 15973302438) (lf 81370840555540) (lf 15973302438) (lf 15973302438)) (node (lf 1990887) (lf 990868890815528972) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1098989367538040902) (lf 3227943) (lf 3227943))) (node (node (lf 10537312403) (lf 756690504405811228) (lf 10537312403) (lf 10537312403)) (node (lf 66524279021593) (lf 134155384815676) (lf 66524279021593) (lf 66524279021593)) (node (lf 16175177957) (lf 81370840350740) (lf 16175177957) (lf 16175177957)) (lf 3490135)) (node (node (lf 121506572230805) (lf 100062001201206) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058124478159274122) (lf 765693303332175880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880247) (lf 1098968476817358884) (lf 16577880247) (lf 16577880247)) (lf 878294295977984016)) (node (node (lf 1351813) (lf 122605478772744) (lf 1351813) (lf 1351813)) (node (lf 104576584825608357357895706) (lf 111057654333448) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 990893079265837112) (lf 2105567) (lf 2105567)) (lf 117660831105100)))) (node (node (node (node (lf 1597575) (lf 1080983770423492698) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 134148203995144) (lf 2751782921) (lf 2751782921)) (node (lf 6241869901) (lf 666609717644263436) (lf 6241869901) (lf 6241869901)) (node (lf 17249050865) (lf 4698177596) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537279629) (lf 6862891440528599253016) (lf 10537279629) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 1098968476817285156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15906676901) (lf 765693304540315668) (lf 15906676901) (lf 15906676901)) (node (lf 3522871) (lf 8707854110164899299410) (lf 3522871) (lf 3522871))) (node (node (lf 14429642887) (lf 7896134290838605381660) (lf 14429642887) (lf 14429642887)) (node (lf 102816283967642) (lf 122610311200838) (lf 102816283967642) (lf 102816283967642)) (node (lf 7584194665) (lf 747687702794911780) (lf 7584194665) (lf 7584194665)) (lf 3211625)) (node (node (lf 1319067) (lf 1135009369001033786) (lf 1319067) (lf 1319067)) (node (lf 1974417) (lf 90166933094408) (lf 1974417) (lf 1974417)) (node (lf 8389615675) (lf 9002839863767970807850) (lf 8389615675) (lf 8389615675)) (lf 1080971123154092056))) (node (node (node (lf 10000375941) (lf 9150269686876188377104) (lf 10000375941) (lf 10000375941)) (node (lf 101166412513444) (lf 1004413776973873164) (lf 101166412513444) (lf 101166412513444)) (node (lf 16913244378) (lf 7453313345080875483148) (lf 16913244378) (lf 16913244378)) (node (lf 3260681) (lf 120953259130940) (lf 3260681) (lf 3260681))) (node (node (lf 1140973577) (lf 8855256894083166552088) (lf 1140973577) (lf 1140973577)) (node (lf 134152767963284) (lf 990889780932476978) (lf 134152767963284) (lf 134152767963284)) (node (lf 13282160193960349040680) (lf 9002812830075578630164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195205)) (node (node (lf 12416458905) (lf 9150404808059149271080) (lf 12416458905) (lf 12416458905)) (node (lf 581699) (lf 115455701016658) (lf 581699) (lf 581699)) (node (lf 16846315731) (lf 90164651589668) (lf 16846315731) (lf 16846315731)) (lf 3277173)) (node (node (lf 2214797329) (lf 1117024657037197388) (lf 2214797329) (lf 2214797329)) (node (lf 7852499027) (lf 101159096745992) (lf 7852499027) (lf 7852499027)) (node (lf 68727329235005) (lf 9002839868166017318962) (lf 68727329235005) (lf 68727329235005)) (lf 107213658619944))) (node (node (node (lf 9740061023700435124228) (lf 9297915697060171284496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906201765) (lf 828743701672427540) (lf 15906201765) (lf 15906201765)) (node (lf 1585337444088922144) (lf 1062926485121695756) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522845) (lf 990907372917112900) (lf 3522845) (lf 3522845))) (node (node (lf 12013723795) (lf 8043744270026546003992) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277862) (lf 1062972119954849848) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224444023324234301610) (lf 1062930883168141332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391821)) (node (node (lf 1286173) (lf 981877084186689576) (lf 1286173) (lf 1286173)) (node (lf 58829174300683) (lf 1099008059235991647) (lf 58829174300683) (lf 58829174300683)) (node (lf 1135043461982863588) (lf 1098968476817080356) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3441021)) (node (node (lf 1400995) (lf 1080983764853325914) (lf 1400995) (lf 1400995)) (node (lf 16577650839) (lf 134148203708424) (lf 16577650839) (lf 16577650839)) (node (lf 1153060609606910172) (lf 1098976173398753330) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 1080971125167358006))) (node (node (node (lf 13624500363) (lf 7896134284241535614992) (lf 13624500363) (lf 13624500363)) (node (lf 335889) (lf 1099000914557960212) (lf 335889) (lf 335889)) (node (lf 1990851) (lf 1098955282677825548) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 1098993765584617542) (lf 3195179) (lf 3195179))) (node (node (lf 10537312389) (lf 9150341751067296202780) (lf 10537312389) (lf 10537312389)) (node (lf 101717107875993) (lf 122609103093828) (lf 101717107875993) (lf 101717107875993)) (node (lf 1957999) (lf 909808495569223700) (lf 1957999) (lf 1957999)) (lf 3490139)) (node (node (lf 121506840682637) (lf 927841585239539766) (lf 121506840682637) (lf 121506840682637)) (node (lf 59929625469003) (lf 81368558239752) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150697582724241866934) (lf 828753595599355942) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963877532305375248)) (node (node (lf 88859811120682653817520134) (lf 101161445556232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138003542139083) (lf 115455700910088) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 909828284765225016) (lf 2023663) (lf 2023663)) (lf 131954482479180))))) (node (node (node (node (node (lf 90119) (lf 981897981551394894) (lf 90119) (lf 90119)) (node (lf 12282290311) (lf 14965850120) (lf 12282290311) (lf 12282290311)) (node (lf 138003407790235) (lf 129749620686856) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 8117477220718175928376) (lf 8658067577) (lf 8658067577))) (node (node (lf 9887580933094851559428) (lf 8855419019271705673744) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 90166329393188) (lf 1466419) (lf 1466419)) (node (lf 7315726437) (lf 738671707312914452) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 1099008059235991622) (lf 3244337) (lf 3244337))) (node (node (lf 5838675991) (lf 837755297698627612) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 6980100164) (lf 16711622809) (lf 16711622809)) (node (lf 16175194343) (lf 8707809040083765051412) (lf 16175194343) (lf 16175194343)) (lf 3473761)) (node (node (lf 990879889489084556) (lf 1135007169977778230) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 59928551661581) (lf 1062930883167813640) (lf 59928551661581) (lf 59928551661581)) (node (lf 13872528070710259515448) (lf 91264163282982) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116999919636250640))) (node (node (node (lf 1089541) (lf 138551552344160) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 1004392886252634124) (lf 3825541157) (lf 3825541157)) (node (lf 6510321741) (lf 8117306059743079727116) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 129749620391996) (lf 3195139) (lf 3195139))) (node (node (lf 9731956875) (lf 9297861658262689251352) (lf 9731956875) (lf 9731956875)) (node (lf 16443138213) (lf 1099000915765919782) (lf 16443138213) (lf 16443138213)) (node (lf 7986815079) (lf 8117333085738890510356) (lf 7986815079) (lf 7986815079)) (node (lf 3178813) (lf 1098999263142936668) (lf 3178813) (lf 3178813))) (node (node (lf 10330320810210796666888) (lf 1080949679992864796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107771) (lf 134155384815686) (lf 8389107771) (lf 8389107771)) (node (lf 1990771) (lf 9002776810074652622884) (lf 1990771) (lf 1990771)) (lf 3178861)) (node (node (lf 1269903) (lf 981902372551442508) (lf 1269903) (lf 1269903)) (node (lf 5839151123) (lf 91264028819464) (lf 5839151123) (lf 5839151123)) (node (lf 16980599003) (lf 990885382684442666) (lf 16980599003) (lf 16980599003)) (lf 878301993364799516))) (node (node (node (lf 2617319431) (lf 8855139796094808195088) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 76972794044428) (lf 1400875) (lf 1400875)) (node (lf 16913244316) (lf 76970377838604) (lf 16913244316) (lf 16913244316)) (node (lf 3293453) (lf 1099008059235991612) (lf 3293453) (lf 3293453))) (node (node (lf 87970662170764) (lf 9150422813661565763608) (lf 87970662170764) (lf 87970662170764)) (node (lf 11437512781245968695318) (lf 122607895085112) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7315742795) (lf 7748461254658811691028) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 6107389979) (lf 9150422822457658785832) (lf 6107389979) (lf 6107389979)) (node (lf 6778626117) (lf 1099000918718709842) (lf 6778626117) (lf 6778626117)) (node (lf 8121131123) (lf 90164651655204) (lf 8121131123) (lf 8121131123)) (lf 3424633)) (node (node (lf 794657) (lf 8855401038958056620110) (lf 794657) (lf 794657)) (node (lf 7852499013) (lf 990893079265738760) (lf 7852499013) (lf 7852499013)) (node (lf 114852675792889672121417788) (lf 990889780730953778) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 107213658783784))) (node (node (node (lf 2885787659) (lf 837748700628860944) (lf 2885787659) (lf 2885787659)) (node (lf 129753781928076) (lf 122605479182356) (lf 129753781928076) (lf 129753781928076)) (node (lf 942187) (lf 1098955282677547020) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 1062970465587003460) (lf 3195173) (lf 3195173))) (node (node (lf 7748434236364146507923) (lf 1116976278525444120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 122609103093820) (lf 3825655849) (lf 3825655849)) (node (lf 13429788193594314408036) (lf 990873288056537108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139)) (node (node (lf 85835946946058649289785356) (lf 1134999473396383784) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291233317385788735498) (lf 76970377445384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798647) (lf 8117513238520078680100) (lf 7986798647) (lf 7986798647)) (lf 3408255)) (node (node (lf 10773348921001831055364) (lf 1117024657037197408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 2039961) (lf 6979878920) (lf 2039961) (lf 2039961)) (node (lf 1007727) (lf 990893079265771576) (lf 1007727) (lf 1007727)) (lf 963877535123947578)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117005970372755534) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 122609640030216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9224371956933029609626) (lf 6567707499954620760076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034801) (lf 9002956965054864048184) (lf 8658034801) (lf 8658034801))) (node (node (lf 9887797112474035109892) (lf 1116971880478933008) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 945846088077295652) (lf 12282388627) (lf 12282388627)) (node (lf 7852630117) (lf 738671709728833556) (lf 7852630117) (lf 7852630117)) (node (lf 3277107) (lf 990902975675990090) (lf 3277107) (lf 3277107))) (node (node (lf 10268893331) (lf 927827290380402716) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232307) (lf 134148203995204) (lf 67624059232307) (lf 67624059232307)) (node (lf 1958123) (lf 9003001981259928535060) (lf 1958123) (lf 1958123)) (lf 3162467)) (node (node (lf 270359) (lf 1116994970222952506) (lf 270359) (lf 270359)) (node (lf 1695823) (lf 828752495148040200) (lf 1695823) (lf 1695823)) (node (lf 16712130745) (lf 909818389160575014) (lf 16712130745) (lf 16712130745)) (lf 878301993096364056))) (node (node (node (lf 4630585349) (lf 5756068777307456864272) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 76972189777932) (lf 57728185999397) (lf 57728185999397)) (node (lf 53332555702301) (lf 747674510937079820) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293443) (lf 990902974870536252) (lf 3293443) (lf 3293443))) (node (node (lf 1171595) (lf 7600815246673852039192) (lf 1171595) (lf 1171595)) (node (lf 16443187349) (lf 1004423674591936554) (lf 16443187349) (lf 16443187349)) (node (lf 16040911015) (lf 801722101559345172) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 10330428900450345582600) (lf 9298275991627431346204) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 499769) (lf 122609103339594) (lf 499769) (lf 499769)) (node (lf 7718199347) (lf 828752495416639524) (lf 7718199347) (lf 7718199347)) (lf 3309933)) (node (node (lf 1826959) (lf 1135024762163740748) (lf 1826959) (lf 1826959)) (node (lf 133605092909203) (lf 93463052107784) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250203) (lf 990885382684459050) (lf 16846250203) (lf 16846250203)) (lf 981891931620196380))) (node (node (node (lf 11208417415) (lf 6862945479326081286160) (lf 11208417415) (lf 11208417415)) (node (lf 1532075) (lf 1098955282677751820) (lf 1532075) (lf 1532075)) (node (lf 778319) (lf 1062926485121630220) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 6979895364) (lf 3293461) (lf 3293461))) (node (node (lf 3422724115) (lf 981868287690899480) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 1004413779926663224) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040960235) (lf 9002839851673342902292) (lf 16040960235) (lf 16040960235)) (lf 3293511)) (node (node (lf 14698127515) (lf 1080956277062467624) (lf 14698127515) (lf 14698127515)) (node (lf 12027664488512300269574) (lf 1062972122370768988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104933028083) (lf 90166933356580) (lf 139104933028083) (lf 139104933028083)) (lf 3162491)) (node (node (lf 88521156264080) (lf 1117005965339394126) (lf 88521156264080) (lf 88521156264080)) (node (lf 1531287651155066948) (lf 4563894280) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 139105067180253) (lf 1098976173398474802) (lf 139105067180253) (lf 139105067180253)) (lf 1135014319756378152))) (node (node (node (lf 10403029131) (lf 9297996761853464100880) (lf 10403029131) (lf 10403029131)) (node (lf 11476983951) (lf 1004418175557320724) (lf 11476983951) (lf 11476983951)) (node (lf 1990885) (lf 9002920912068589207564) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 1099008059235991620) (lf 3326245) (lf 3326245))) (node (node (lf 10182728842672787832836) (lf 9298275989428408090648) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3825541145) (lf 129749620613180) (lf 3825541145) (lf 3825541145)) (node (lf 13429788193594314358860) (lf 909808493555925012) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3408215)) (node (node (lf 85837127663780156267462668) (lf 837769591349788726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 981897982089117834) (lf 1062926485121237000) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130775) (lf 8707854084876131860516) (lf 16712130775) (lf 16712130775)) (lf 138551552344099)) (node (node (lf 11342749829) (lf 76972189384712) (lf 11342749829) (lf 11342749829)) (node (lf 67626072694859) (lf 120952453644296) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 101159767932984) (lf 2105595) (lf 2105595)) (lf 1116999922454822970)))) (node (node (node (node (lf 1597573) (lf 1080981571400237142) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 14966128648) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332555817037) (lf 7453151215494289850380) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056881) (lf 1062950674377801784) (lf 1056881) (lf 1056881))) (node (node (lf 10537246859) (lf 9298275985030361579536) (lf 10537246859) (lf 10537246859)) (node (lf 16308920467) (lf 90166933577764) (lf 16308920467) (lf 16308920467)) (node (lf 7852564517) (lf 7748380189865518874644) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 1098989367538286666) (lf 3408183) (lf 3408183))) (node (node (lf 12282159251) (lf 1080949679992700956) (lf 12282159251) (lf 12282159251)) (node (lf 11585104750433446215706) (lf 115455096930374) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1974385) (lf 6567788577942053109796) (lf 1974385) (lf 1974385)) (lf 3309923)) (node (node (lf 221199) (lf 981886979791339578) (lf 221199) (lf 221199)) (node (lf 1071978770998050958) (lf 909817289648668680) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153058410315284664) (lf 9002956955159259398182) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 927848735823216664))) (node (node (node (lf 2483200005) (lf 7895891089861657165840) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 76972189859852) (lf 7046766601) (lf 7046766601)) (node (lf 8389369885) (lf 9002812825677532119052) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 990907372917112892) (lf 3178761) (lf 3178761))) (node (node (lf 1695887) (lf 9297915701458217795608) (lf 1695887) (lf 1695887)) (node (lf 134152768077972) (lf 122607492431922) (lf 134152768077972) (lf 134152768077972)) (node (lf 66527500754985) (lf 8117369114535909539860) (lf 66527500754985) (lf 66527500754985)) (lf 3522881)) (node (node (lf 101715631349909) (lf 7896026211044618059816) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441222253529727008) (lf 1099000918181838922) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16443662515) (lf 8117396144929766834212) (lf 16443662515) (lf 16443662515)) (lf 3482023)) (node (node (lf 2214830097) (lf 131948912312396) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970752647314) (lf 945853783786012680) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072701) (lf 1098971775352242218) (lf 2072701) (lf 2072701)) (lf 1135014318951071772))) (node (node (node (lf 22541666230281) (lf 756683908678221840) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772115115) (lf 765693306889125908) (lf 15772115115) (lf 15772115115)) (node (lf 1585337444088922204) (lf 945832893065232396) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3391773) (lf 111057654333508) (lf 3391773) (lf 3391773))) (node (node (lf 10403094675) (lf 1134990677303197720) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 101162049855544) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040943819) (lf 945837291111677972) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 14698111115) (lf 8855364989270316662824) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 129757338239080) (lf 1663051) (lf 1663051)) (node (lf 16980582645) (lf 990882084149575716) (lf 16980582645) (lf 16980582645)) (lf 3375485)) (node (node (lf 417827) (lf 9150566962934502342742) (lf 417827) (lf 417827)) (node (lf 12618104422856248573974) (lf 120952453562376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664527069) (lf 990889781536456754) (lf 139104664527069) (lf 139104664527069)) (lf 963877534855512118))) (node (node (node (lf 13624270987) (lf 1080943082922934288) (lf 13624270987) (lf 13624270987)) (node (lf 15973302414) (lf 122605479460884) (lf 15973302414) (lf 15973302414)) (node (lf 1892547) (lf 8707854071681992327180) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 990907372917112902) (lf 3309863) (lf 3309863))) (node (node (lf 86321931657349) (lf 7895963154052764991516) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639145) (lf 6375915588) (lf 12416639145) (lf 12416639145)) (node (lf 16980517101) (lf 1062930883168223252) (lf 16980517101) (lf 16980517101)) (lf 3359067)) (node (node (lf 121506572230797) (lf 1080963973643862070) (lf 121506572230797) (lf 121506572230797)) (node (lf 51132458688581) (lf 828743699054886920) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781975) (lf 9003074047650059616292) (lf 16577781975) (lf 16577781975)) (lf 878301992559493136)) (node (node (lf 1876133) (lf 90166329114632) (lf 1876133) (lf 1876133)) (node (lf 121510733439179) (lf 1062960569982205960) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 101162049634360) (lf 2056439) (lf 2056439)) (lf 119859854393420)))) (node (node (node (node (lf 1204363) (lf 1117012567442522202) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 134155384815624) (lf 7046766631) (lf 7046766631)) (node (lf 8389369947) (lf 8707529812508821061644) (lf 8389369947) (lf 8389369947)) (node (lf 17249018097) (lf 111055641018428) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537246853) (lf 702645109854011416) (lf 10537246853) (lf 10537246853)) (node (lf 12416606373) (lf 1099000915631702052) (lf 12416606373) (lf 12416606373)) (node (lf 16443547813) (lf 765693305077186580) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 9003002015344788996178) (lf 3359035) (lf 3359035))) (node (node (lf 14429905047) (lf 927827291588378652) (lf 14429905047) (lf 14429905047)) (node (lf 137451504287914) (lf 6980100166) (lf 137451504287914) (lf 137451504287914)) (node (lf 13577380161132323242088) (lf 7453232293481722200100) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228009)) (node (node (lf 1319063) (lf 9298239979323086733370) (lf 1319063) (lf 1319063)) (node (lf 16107815056) (lf 1062939679260966920) (lf 16107815056) (lf 16107815056)) (node (lf 8255135803) (lf 93463052255274) (lf 8255135803) (lf 8255135803)) (lf 1116982327987077144))) (node (node (node (lf 11074117765) (lf 6198808649475800924176) (lf 11074117765) (lf 11074117765)) (node (lf 101166412513444) (lf 945832893937762316) (lf 101166412513444) (lf 101166412513444)) (node (lf 14832844956) (lf 8117396131735627300876) (lf 14832844956) (lf 14832844956)) (node (lf 3293449) (lf 1062970465587003452) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 9150404799263056248856) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1004423675128807474) (lf 1499191) (lf 1499191)) (node (lf 13282196222757368004648) (lf 828743699323617300) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227973)) (node (node (lf 828750302635278484) (lf 9297978760649094119464) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 614467) (lf 122609640210514) (lf 614467) (lf 614467)) (node (lf 16846315699) (lf 990882084149493796) (lf 16846315699) (lf 16846315699)) (lf 3309941)) (node (node (lf 270361) (lf 1135039055815114828) (lf 270361) (lf 270361)) (node (lf 6241804309) (lf 101159633616904) (lf 6241804309) (lf 6241804309)) (node (lf 68726792364093) (lf 97861098766386) (lf 68726792364093) (lf 68726792364093)) (lf 927848736896958504))) (node (node (node (lf 9740061028098481635332) (lf 819734302119346192) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906201741) (lf 1004403881905946644) (lf 15906201741) (lf 15906201741)) (node (lf 843877) (lf 1098955282677530636) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 115455700910148) (lf 3359007) (lf 3359007))) (node (node (lf 14161207443) (lf 9150548914451132366872) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685277846) (lf 1099000916973879352) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1941613) (lf 1098959680723976212) (lf 1941613) (lf 1941613)) (lf 3359055)) (node (node (lf 33537050976269) (lf 8855419032465845207080) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233317385855918146) (lf 1099008066416705644) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2023543) (lf 8117477209723059650596) (lf 2023543) (lf 2023543)) (lf 3506557)) (node (node (lf 1466531) (lf 1117012562409160794) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 4698177544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1139548161054703836) (lf 9003074055346641010738) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1116999922186387510))) (node (node (node (lf 7453250302387237781643) (lf 9150512881256066826256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925737) (lf 1004400584444756004) (lf 925737) (lf 925737)) (node (lf 1990819) (lf 9003074034455920082956) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 120953259130950) (lf 3244331) (lf 3244331))) (node (node (lf 702645114753925252) (lf 9297915703657241051164) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136901614297257) (lf 115455096930372) (lf 136901614297257) (lf 136901614297257)) (node (lf 7584211023) (lf 8707773011286746021908) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 121506572181645) (lf 8855401025763917086774) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458688525) (lf 909808493555515400) (lf 51132458688525) (lf 51132458688525)) (node (lf 2039929) (lf 828753597881057318) (lf 2039929) (lf 2039929)) (lf 981891930814890000)) (node (node (lf 12282306727) (lf 122607894986760) (lf 12282306727) (lf 12282306727)) (node (lf 121510733373595) (lf 1098993765584617480) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 990893079265853496) (lf 2023647) (lf 2023647)) (lf 136347495530563))))))
set_option maxRecDepth 524288 in
private def p27687 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8a2f6c7670bd91c663b485ec8e2f1d8c2f645a18e9e168238ac7550b4111a638a84688e271c4c23447118e2211a2387c70f08d1198e38c84688cc31c5c234419b8cc2066a32fc663033518ce32f819a801f18cc007462f8c5e003a315c62b001d189e313800e8c47188c00743f388960fca1eac44d07a90f5e22683d686c30cfc1b04365867e0d921afc33f06bd3eae224845888af112422b4f97838e3e4a277c45109dd3d8e0ee8f629eaf0d147ab4f61838a116a796c4cd1e593c3e1a18f0e9e2f150478b4f0186863c02782c3431e093bee19e8efa9d8f10ec763439788aa0e5a204c45108110dd61a1837486df0d0c1b7436d86860db21d8c3450761083e0ed820e87730d141dc43b3868a0eca1efc45307bd0a760ef829c86e30d0c1b8437386860dca1dbc345076d10462288410881b1144206440b88a2102a207c451081d0c061808f969ea70d147a9448189023d827d4c1291f4f1c14329c7490ca53e9610784af04ed3e8e1fd81b08deb1c2c37a46998e921a627d0c50b0a493e7e127831c993305340c0473f8d861cfa649cc9319313e7625885969f37077c2d485a305393e6605980af00493e5e2b88f9582260b7a7c9c4490c3211626c4c619085603b47b98f091f21325e2d3843b0bb50ed61a283b49927324c64b83cd1b11324e1e283c119253e460dc83251f1f050c0b54f8d878a39727c5c3cd078a397a7c4c157014e06c2377c611089a3e041d186f70df21d943ad87010dde11640c783d49f0f18442158f859ee63e0e0dd870d02d6197635c865c9f03051c2cf83a307e53dfe0e6813e9efb16a418f4f7b9e8a352c64383bf1a991176224845c9ef3141c28284829eef044c16d4f758e0a1d1e3a487469ee711240dd842b08b122a617882f305d622a27b8c2f105e61e327b7c09d031131be1bc838718dd3d666878e6907863a7a1dac541076924f649e8f589ecb3d943da4d978296025c0c04d8d8c3a13dc2ec4c999932365c1e18d8c9c7729f45a383c31621337e66f8e3b078638a21dac0e507693db67b68929084e24627b6c42b086a26e27b5c8d5010a20f27b4c325118d3d9e3e682ef0f4131266248c130786311a7b2c3250fdd3d8e1a184db09053d8623b801d041d3d7e0ce81a5027d3d76264806708d2092c38c86858d5a1a1249ec2ef05d224f27adc1a3035a04fa7acc8bf05ce22d27abc0db076d3d5622983e89ea7114422983b09ea312c425786029e9f093c18f428983ae0a227a6c1c9027d3d2e1a280db07693d261e18e369e8f16a41904f459e8a322c1dd8c8c9e8b0f241e18d669e872464192898e9e830d141da4f3f83b2127427984829e7b12a402484bf1e77017c79cc7230c7f1bfc31f4eb98bfe3ae279bc2ef0f293cd62d483229e67122c25f4f3184ea31de289850f090531b60ea8067049931a66348c6d18b20de463b4c6d98d231b41bb8c5c98db0df4634cc6d18d20e0c62a49b3936626fc20c89b69e5f0dfc1bd8e669e5b0754035824c8d871bfc361464f8dfe193a328c6ad0ca13cae5fd8c0507822f92794c46d08de16d2793c60d066d116e224861508b5178604e80970bc201340124f25891e3c8e01681ea9e43123c2dd84ec9e3f3c1c30d86029e3b01ac12546898ea21a2278dcf1b092e124c7374f1b9aa2123c6a94f198906153c27d4f1781ca0ee278ac02f0696016c789c6390d793c46017834a85370094088829b05bd3c3e039836e9e1b114c7648025029206c2785c44908b605a4784c7030caf1d6c32b4f078b4a168c2414f0580e60dc2781c14507e93c0603983729dff1ad4384c70b0e113bf62cf81470629062e22885b30c0506260c4819d03153ba62348ee909d907a624681e89df712b402583529df3079c77bc05d0ea7199c31cc7530c7107ae0e881ea9deb0124091805e9de716a43014ef18462079a777c6250d753bb611581e69dd711a4774c7270ea21c3a773c34b09da3b8e35f872b8e861caa33dcee30cf53b962bd811f05bd3b8e3a886ba9dc3125c0f5464d8cd61ccc3264edf8b6e13cc2a6852709053b7632a870b0e953b6e0d0819f04f217f41704ed98a1609e276bc1050ac60b242c486950eca1d12277c5a7081913ae1a18ed688c313bc23084ea9daf136c03e83709da7337c1568cbe8b6316c418f4eb188c612f2369c0d701aa06c2338ced30ce119e622a8515072d17860b98179012e06c406a86788bbf177c2f785e08cf3076c050802502e605e475846358c6a19e2367c6ff0d9d19f633e867a8d8f1d4436946258c4a1b1a76ac6c71da71d4438d4ed18ea219ea373c4c9098e368a316c62d0dcd1c7625483508c5318a438e468f8c5a1a3a364c6290d9118c631886828db31b4c33ec7510e4d18c631886d88ce719cc3a9867c9d9f1d443384ecd8d1a19fe3a1867e9d9712ac25f4ec98232047401241118236045c012410f8222043c0124ec78b4e053c20647578d3e1d943ab4ec584a209da761cc3f017e2f1a760c19f034a061a75fcebf1bea0dec7034ebf86fe0e146f84ebd9d7a382c1c38df09d7b0e041bd8df89d770d0c75d8e33070e387a75dc38106f6389a75cc17502f606c275bc1a1034e061a627ceb7189e0e1471f4eb7870e0e0c62541e783a2079a75ac7f707461fd2759c345068638a471a8e3b1c820ddc1f687f69d63013c0d84eaf847609b2756c1c7066d) (q (ReplayFast.packedGroup 6 0x111a866c3f70761431601d90c503cd432e024805ea19300dc092822d20f1190e3218086a18f14d47a550c58cce18a484550c38092049402f50c1a17207a237ec38f0df942fe33690bd8d860d2a85dc43d07ee0f7a85cc4a90cce18a485bc51d097942d601681e8a1671c3c33281e4a1633ff425e50af91aa0ba44bc4fff891a3ffc0f450ad8ea6017a855c6c90c4d20ce1758832a153134c78050a780320282852c4a90699428e1fb8f00a14301ac2668364a13f0fdc21e509d8d361954094509b8a6a157284cc0e50a820a7284bc4d309f53ef60408fbca12b1cac27350938a3a13a23b3c4910ecd42461858c6d899231b2847c6450cd14236254804903f9422e2548f329eaf14d47ab50898b3a1c5a843c6950d5d42160ee81db04e90ebe1d783dea00314fc80045c78b3a171a762c0251f323b12841c03703c5420604281b702d941fe13b827904a6080c241507d9eea162a83dc5f10bfa14921ebc561020e0f5a83cc05f20ef1d4c0f350758382415e82b81289e33182c78c40a7814e02a401250738286167418a50718ad20434164506f886205b2836c1070ac20f52835c4390ec141a614385450575419e60382291ae51d861948760a0cb419411b82291a7141965e4822b171d418e38287070e8e1cd42c485e90a3d1a7622e905d0d3a1c32830c111004a0a3c16f505f8eaa261a825c2ed20950b2e14382caa0bb0bb4082856305911bd62b090530e961c2437a845d031e0f5282dc59d09fe1c5a82cc11f07bd415e7d3845ca0ab166c78e50538ac2161a825c10520953a4663487491caa0e1c74840df81c6037c0d85051885a10bc20b8924a09f413c2168431113d413e46b842f114d4136082810712e5412e3088fe583823f92824c14d064540c60869030a08f1a843585045829a3d1a821c14d1e6941061278322a07f02cc1038278a07b011c0e950338a2a40ca81dc1ab05c53c0e0dd8f02a05f40bc0b55039a07224a421c89b8a07310c421689189e333eac78c85c49e3b182c78e50379f3209e281ac3450686102a0cbc4fd032d40ce05b8278a06315a4163502f8cb61a8a3b0c1430b3a1d840b6465d8cba1712816c6290e2140a60ff827504e617f4814502b84f240a60d582e09ebb02dc7ae50278116409632486c4a04718a435e50219e323eaa806c1bb01da40347b9501f82b20c8280ec0ed02d1406e37c8702a033196c35a50178bf23f0280ac6ed0e02117214cc20705320092809c1cb013a031a79ac24f1e69404605580c6a01f03a40944fed82863fb20a4c149029600927f6c3291fd940367d3812ea01717c42fb85dca013023c27687318c921cc2803c61d09ee1492802c5730c05400e2d68321200314ec3014fff897e3ff631486669fe305347f84ffb806a023a7fcc24f1f82069c79a4ff782860c940b64fc9836e3c0c1948fc89feb187427b8fa09fe7093c2f785f30646069c7e04ff1849e3fbe7e085f906453fb62ce83169fd7071c30c845c9fd31cf43584fe781ee03c40124fb185c206ac76c41978146065c7d84fe588ba3e9c0964fe38c521ca27f0c1f904813f7e0b68fdd8cae1c0c7c94fdb8cde1b127ecc1cd1f8e3f5e0d5813e9fab167c1ac83f49fa7094c26e4fd182220b827e7c5b308213f3627a84829f97026c04a80249f9316740a184310c1606ec38087030d3e195c39e831702da171c76f80670992021427487271da2092a7e3c1cd018d3f1601e80a09f8702ac7e0c24f04ed3ed62708609087205142cd83590b8e3ed41fa47618b8e197632e87609f7f051c2cf83169f7b091c1334fbb82260b827dcc14f081d3ede0cb84ff07213ed6356875e9f6703b40b54fb1862e091c13b4faf8d6a1c2422e4fad815609da7d2c16d1e123eaa7c4c5a7081d3e060a2859b1ee30e8c1f94f678a1609da7aec51504ed3cbe2cd83f29e3b3eac2e38f198e7a1c0a78ac7091f2d3c4634286629e171c5c38046ff8b361bfa781c60b08623eaa773c6a30c1610c43848faa9dc3142c13a46a58d4a1c3276fc5c5091e171a76bc4f91dbd178601e85e0927b07547ae476989363c623b3c33b1dcd1d960ed8fa48ddf1584377476383763c2a3adc33b1e291d660ed8f9888b3184422c475585da3b5a3a8c4511f111d3e2258f808e930e0479747439ee23d9a39bc8a912791c7619d8f108e17133478e46ff88963c0a37ec33d0e391ae601b8ee083d307440f44367891a3bb20f1c1d103c509260ea8248849b0754126424b83aa092a1a9c33f06cd0d3619e834c83fb0cf41a941d383a607f20fdc1d303f50d8e19f836283cb07440f2428b83ae0a2a1a5c33b06950d3e19e834e86a30cf41a84355867a0d521d4c34107510fd622583f48723113c1c8465f8d72197a35bc6b90d6d1a9635c86a48d3b1ae434e419b8e16066a32dc70b0cb51ab638586fc8cab1c2c32a400f8d5a003a355c6ad0d5519be356866e8c931ab432446418d5a1902349c6ad0d2518be37f862e8c8f1bfc32347358e6e1cd2370c7370dc11bae3a486ea8de31d24378473d8eb61d6237cc75b0df11b763ad86dc8d431d6c35047178eca1c5a319c7650c651bde3b286f68ddb1d9437646df8eca1b7a34fc7650d3d1a563b286948e671ccc39e46a98e661aa238ac7430e291b5e3a186d68d0f1d0c34346458e8619122d0c7510b411c3e3a8870e8c471d4431146e38ea2) (ReplayFast.packedGroup 6 0x286c0638237017e214c1d188548c7711441088a1b017e2c5402e863b0c8a2cfc0434a77968e29da5abc1d5099a1c4c33f870a94ef020453b4b4b81720e7a5a3c9a709ee2722441c925134e162c30085f509be14944418381098e01a4243845121261cbc3238b46910744b404081af08a6068c2288b290a3a031c50580bf11052d1e0478b3f82ba10fa56cc5b70881221e2558ad89107221c1d18882965f12347784b1580922c8a544c5630e2d271e2548a88924b24944d3c9a7138e29f453983c714c52c262548a6695db04ec7aa4abf89522c524e3c9c7134e2afc8968aed078e2d1a576c9c7134e0eec55f4ad9808e08940fd4ab3854a0aac5594abfa25a2c441de8b00949312a457c49d7a25a2cea4e3c9a716a644b459d83c1160926ae2548b1c934f162c4e389d714922c141bd80350b16122c8998b3b00d218042fa8453134e2d3c55f83a30a3a14944d54abf898e122c1b289af8d8e1aec1a549a7a2662cec2a2808109be2b644d789a705622a524d7c453034606a41f783a3135226bc30585c10ebe1c247b981871221269e040845308a2269c4da83a5034606a4228818715d6244c19490f905522afa56cc4f714ef06bc0d18455018e0e7a524c9d700d20dfc524848b006a0d2c3628649011e268e2288421134529261bf91330102068c0d4845116020fb44d8842b030e244a50bc035011e1924362834a93af44cc5948b2d07762bf24e3d13314e629bc1dd8a62934710ac4d8487d8932440241bc45108aa3c3a2c5c87d08a6162c09183e90b2620da43ecb0910fa2d6a46ecf750b11162e46e8b3f0b16275a46ec58b16962c2489683c914ed21f61e683c1134629da2c5cb0908a210fc2c58a4902fe271c53b458b88a210fc21e88dd161212442c58b2f098e137c034803510f926b62fd85f508a2176421e48dd935a2cfc896913311ba29da4d6ca17135a2d6a50bcb5713aa275e5a583bb161127562eb89c8935b0f045844925810222060d181a908a244da2c5c58b167e0ee6229845108aa0dbc1b6801f08f20ee22c5c45108aa162c7878a488b17068c0d48081135a061c8958b57135a2d2c440858b08a22bb42df816507462492440d12b110226b64d68a77225627544e485fb0bea0ac42ec49d5938644ac040826a90fb16dc5ab815d10fa40224e4c4510879270e228845500fa136c1ba49ad87862c224d1d12d167d24762db843c90fb2d5c584887d06f22cba46ecb5b079a2c222e1cfe90b8523662298451225d22062fd85f50bb921c62ab83e88b17162c41bcad9065e2bb22c5c58b073a114c2288455106e27144e989a906b22cbc43e8b08906f20dc438845505ca114c22881c511b2268c4e18417027629dc229845507ce3e4c58488811391236641b82e511ba04ec2288453134e21c40e28a7707ce2c244d6841511b1237643881c505ca114c228813b07ce29dc584887d165e0d641bb89d711b33e4c440c3cd0c2241f243ec45108aa3c3c8958a49070e2d5a438c45508a61144438887d11b222022c5c455073e20dc46e82e508a6114448e89a713a6185409d83e714ee2c244eb8427079a162c7ba8456923b114c2288455123a271446c89a8923b247453b8b09138f0f341e18b5b22662cfa48ec8dd0c2a271c20a845508a23c3c597891d06b202040748453169605fc4ea8910923b0204074845308aa268c20b8b4b02fe24744eac1450ec5271e0d781a3018d2376229845108aa271c4d589d511b30d645978f0f225629245ab8387161120de46c8a49106e285a46cc45508a6236422888dd1e1e23341ac8b2e906f02040d784530346031c05f8836a26341dc031512d88a6114489a5127a24e00bc4f851298b2e3d52893ca492262449c524848b0bea17fc89c8a23225a3d542bf859722520ac43928a270cde079a896d1391446114c228912d144e0ac40798a5107660f045205139879a0f0c5288a41226714d47a9512d83ce19b431f912ca24f44c42458453034606a42289133144e079c33686670d8618a41a591290afe44ac1f491270276291489bc181087d44d606d83b2a2670aac1568a23079a2942898c23713e144be1a28f16a25b048c4f890cb147144ae228845509a60db2894d08b1471449e1bb83851479172630585c8a24b16cc0ac8322a2471124214854908b23dd42c34ef38c3a3bca890c2fd05c1408e81184bca23f037c7a050b7846e42da88ec04b03f5446e2d38408a233134c1b8511789b60dca88ac12307d1444e09e81350361444621e814f088d443e21e8447221b053c208436380d2131c1b14351895201241a8510b859a083a81ec4ab2079442625484be86c70e041b15107870e0d2a882c5f70be2440e2ad85d8a0b315ec82c5101807607aa87fc033005a2d9a87ec25502aa0c7287cc0d3051643e40f5467583f60a143438674a1f70a2487cc6890cc943de1bc84c709d91d36005828a8d271adc3a6466385161a4c33150f58d121a9a879c46d08f21572878c901064a25ba877c015003e0282876c4c909da0ca479650eb80ba3ce425e50e9895212f27f1c4bd1fc613a2873c7532105439629a8f40a17f42fc0f34f11899a3c4479650e387c63d02870c47309f51bce37086f2a1bf126c2ae847909f543761ad862ea1b7036414e50d9820e414c86bcedd0251435628b84bca1a7134c78250d18936175c2ae50cf82ba))) (q (q (ReplayFast.packedGroup 6 0x2f0c1bc8bbe95e3419411382351739092e264824a95d70fdc1b94ae7882a3e5a4e3c48b0076271a571c563058d2b761279124959f01c403682769597007c00a80c502fa0282206c14f08192b0e1199064957f0f1c1e68d0a955f12ac0fd4aa7837e04a2551c41b1f552a7e0dc81c3037e20ba54dc1c7037e239a516ca2d07060de47174a2d9c460df470f4a23837a07044474a1b89b601f421d8372940f143424149fb80f60ffc1b949f9828a06ec0b649e583723fda4eac61120a5249630881c1202a41b21bac92513aa2c341ba8a2293ab24944ea8a8510aa2abc5014925924a27944fc822f13f527e64ea89251472122c1ba863b1446289c526803b2181279649289f913ca28b24fdc9e513aa289a4f2c3750c75249651c892506ea122c1f68367144644b44f28b4315222b4c01d822f218124964ea89251472122c1ba8367144627941548a9b15ba2b0c01d822f0a5e034c0f390c505d643ea492c92513f327941ba8366924b249411a823713fd249649289d586ea0fb2492ca3906ea0d9c492802f007627e2492c3bb09160cf442a892513aa18944fd870f03a2075c50d49fb90aa0e9429781fd00920aa44fd49d588a219940f389ab1529249624584c5098e24948608a8c86eb0dd48998a07006e123451c8453153e2c0450183bf04623bc4582866d13aa18fc2c9911521952a7e8998037091a114c1e18a0f157e08c477885930cda0fa431f8ef486eb281c01b8a3910aa114c228845515462c441e28b0107663d4c064801f0a4e11e41ba8afd153e280a551ca07006e03a451c885508a6114422a83cd1c760ecc7a980c9003e149c23c8375166e287c54fc48d03a20cf40248ef10cca1894311870f06ba0d42503cacb159e281c5428a77879a2a7a503c0e908a611445038aa3079a38ec53b8aa69547114c2288aa3160229de11d83b31ea6006c23a8a76959f2b2c51c913316022a442458039055a2afe56980e9141e3d6c55f4acb94720f0c1df83c5150a2c4458282ad13ab2b2c24389d516192b2e501802b01d23d6c5638abf9eaa08e4092857f1e792ace1a88aa58d9e19b253fc02b218529162fa84530bfe3d6c5224a3994fe2c645528b27078a28e2557c02d091a42dc392866f165d2a96552836713ca2b2c1978ae2954b29fc58c83c315f129fe53f9133164d29fe53f83cd15f129fe8968366947318ec51c836708a244b458c8af9077626ac58e4a7da162079a524d0d5073d215642a8a4894ef083c17c82fb07d121562548855079a0f0c593913316312156254885506ce44b44f28b1907822c9a52dc6bf0e5613924d5c17f087d2156254885511b226ac52d885505520d9a537ca230bb9296e254885511b22c9c52483c11631281e2fa85ff0b2e114c0748f5b07d1271e11781e690ab21545848f5b0bea17fc7aa8597095244cc4d5cb190786292242ac1ad0bfe0b7c25584a91596117c25180e91386271c11788550246281c01681e70cda18fc552805f008a0914107485589522b2c07489c3138e08bc31d8a3914a226ac42a8a5b0076292252dc45f03ce19b43618a4908be114422a834b06f23c3c55f4a518bea114c2ff8a458b2e0fa2520c231216928c6767863694470d9c1f6912d13562a444ea8a8507762a5250dc2a914fd27962c98aec935b190436849ab8b1626b44d5857f091a292411589e3897e1c9433781e4935726b42bf863b0b16114489390a9045600ec24681e70cda199c3618629069612fc55f89d506ee26aa4d6c9ad0cc22be42c58a03005a12340f3866d0c7e3d5477a8a02935b19842c5848d06ce44b431d84510076449c0f390a90cda18fc361834b13aa26b41dd8b1d1eaa048c8658a12935b2cec1bb8b288cc308ac2c5436787da18ec2c58a2314aa198453d89ad091a298c01d89e30d8a19bc1b349e388a242a4535834b06ee275453949ad87da298c53e845108a60f0453783451e2e0aea492c45108aa01cc1ba466187da295431d8a230b16298c22884550cc23c3c5354661891a00ec1bc834b0d8a19bc77643ed9386162c49283ed04c229ec531848b226629bc584845108aa3c3c53584c706f20d041538a5b03ae14bc33086c30e3a27d21f6c9c3124a0fb41308a7a87db137c4d683ec93870fb449289b382fe114421f49258c76288c1558a2d065e28c21f6c5fb0bea24942ee89c3124a0fb415889b316be2d4c2df8af4936726cc2dc85bd15e126ce5a785bb15d50fb64e189250c76162c30085fb0bea06a429289b307da29145a7825b0a3a2bac5578323133e0cbc1858ab2936718040d7845113c61474526825b04ed0fb64d9851d149a20dc89683ec936711444f4841713650fb659983ed1685270e539892514f618ec511858b0c0217ec2fa845108aa3c3c535837d0bba149428e89b2924b18ec4928261144524961588924934f449c51a4925924a162c2fd85f5034606a42ff82a505560c842cb82611462061c5288a2d0b063d0a492c92504c22912492c2b10bf617d42ed89250b1617fc22882ab0b2e09845188a51145a44b42de858314820fb44f24925a256162c2fd85f50bfe11445968ae705620aac2ed8b370b2e2b3c2de858313d6105c4f2488381a614bc331463b8c76270c30081af04ed21562548b228c7718ec01a8029140518ee4d38925110629dc5998069225a2d0c2c5863b010206bc22981a308a2) (ReplayFast.packedGroup 6 0x3e8e1ed8fa29c5b17e42fe8e2c91370bac44d47df85d21f7a8fdc04b0ce940862189020a3f30a3487e5055829a415419051f7893613ea8fac55305220ad28f9c1ed04d947c630b8336a3df184c19b51eba3d6246c8f6c327120d47ae8b18325132147a606d80fe8587041416151e789c23aa28f2c37b19d53bb62708eeca3c7138478e40a9815201428f0c4a91de9477e02491dd805a3be28edc2eb11793bde0168ef703c547668438982a16b067c85a51d78152046c02851d58aa636320f8c1f10941474e0ee81d904cd47462499130a39f07b41818244a39b135c1b851cb80de01b40d851b7821e46dc01251c9a0362d7a7a3c28d1e8e471e0d282dea38b007c07f51c3a31e0aea8e0c2f3085e424a8d0c0ed086e182c8d051bf85e646c28dec42b22e53c2e2248f0b154546ee2178fa4a2eb113c84446a58376050c8a986a5062128c60e091750e0a1d1c3088a3095c7154c2a148dd81da3e1a34dd1750ac2237232acae30d361a5438486550e8a116409483cb0b0d46e608f90590a1e144c2fe8345231e31dc0ed82e2a36f03cc09f518b85f2462a8dac3ab0a851a4e0dc832b1e4e1a4c8cd51b3889e2d7c2cf86f8a24706d48918336a36303b40df832b086e3c9c891c6b30d6a194c32d9122a35f04142b190d6a1eb43d419651ad8bf217cc2ed501f852a407a8d5cee507d10d060eb8340a3530c9c85b4fa79f4e3eaa8d3c14d234b0a3419051a383b6077c16e51a1836a3eac38287030ca6195c891d12302511be637c85eca33f2cb41948143205d46760168ef71481281e2888a06a337181c2a48586824f10ac0768f931f4e049a8ccc2ad0bb1465e01e80fea32b00bc8b351938bf217cc2ec519183fe0bdc121506d83fe0bfc1214aaf955e18da518c10520961a74518906ca31f077c1a285410905463614882dea06315a408685f90bfa1bc434c9030a3170a447ca4fa9838203b47d48f729fcb04140e08fe4a0af041c4929053078a415a1f9c59f028e0fca8c4c1dd03b61c1a818c3d520620e8414385429fcb11747f28705043a41c2578cac315e1461e0a783b6a307182c8c15185864e16742a485c4a30710b422b51819e821042845c1c1084e0f348b94e2d882206941ef4c7b838204148b946719c5a39147148d8518f619c484543138b3a0c4a810d0210b8d42e617990b8842708ac1098baaa2ff08dc10e82291a4145f6076816ea2f740b4874517988763ee286bd0d70b0d45de1728244a2eb184422e51739f523e4a8b8c28d1dc945be08f82e2a2db08a464745c9a04217228b5c10d07a928c651890569f073e0c7d54937820a041c49b5169838206f442b5167809242344d6805ca2cb0e8c1ea498985e60ba44c4516388620cac849516185ee0af28afc2eb20d908fe0ff82f7047d45761468f46a2b7353c1148be6a2b30414571462780ba18e43135157850e2b8a8aac6110d3b070434e51538c2a11728a8c61508ad41de83b8058a29f12a47ff5139a27243a28a6c04920fb41f4874514b8da604828a4c56305da16228a3c6150a3e1172898c02d2261451630c8fe49dbb03840d8412d9dba04b275ecebd188630ec1bc8c3ca28716fc2dd8e14a283301c5fa838116d919ce63d86730e1544fe2568354a27b05640a883b6a27700b452080491ded44e638d8ecf18f544de08f82e0a24f00ec0f3511d8ab61282881c5f90be6177285fc03b217d425684a866898f712b488e418f9d2a31ec1bd8e6a831b06e41958f2682e30734808416f82de06340b8412f8bf217cc881412b825e063c0955123832a05aa890c2eb12752abe7678aaea23f447c5e4821f1745447e11b821d1afd358e45982e9127530a66a88c2906f6358a88ac3a3124935be4b1894f164618640e386b50e12109c7d540918122358c6a883771add442e5c5821f1739430e02790c2a20312ac44390ff8ce212f2843c613037e421a4bfc107020a25fa87dc5631e2d28c60158a30a1f333a455f8d129dd73bac27350f78c22070422e50d58c7e1a0a862c3790e3919de33b86cf1df5430e169820e972f0de45cb50718d3241c2843d05d210e0cda860c02b172542e60df907ea16f071c83f50b58356031a849cf971dff3bfc591507f8c323ebe7d78b22a0fb3ce402e50738a2a0e7a785c59f1e151c5638a8712968f07fc5a3506f872613aa836c5630b1102460488d4d06fa3522048c3790706357a046c0910006023282ac2a103013dd6017805d1e273c4c38e47359eea1172383c0ab04e5147e38387350a3d40f611b8bbca04709c411f5015a02a35241c08c22a02b0e1c1bc8c24a01309c4120419d833a069c0634ff79cde3a641bd8c7e9fd300bc518c047110e28c402e4fd5839606027c0c3931e093d6e29580cf05153d56811834a910711bc23582cd2216006c14e45e183b617821a0c34111053d4e899911e9e230cfc7884ec5a10a3b1279ecc7720fd0a660ef8298853711f414d4f178c0e448a77ac487216d3bc624890b89ddb106482a4ec789164312756c1bb20dd2a8e0dd8aa293f3106c4fc4e3b806e079a70fc49121ed2d7e0a38fd496b710847c0445988921162584c4991611268e21a89a2969f089481e4b4782264482597c03b21fd0ebe2b983ae965b0ca4839470b83aa1c2a35cc1d10d712c8e30c8eac938703a44e14b1588a23b1a584c03b06952be6245871c95eb)) (q (ReplayFast.packedGroup 6 0x46e43834bcd8d2e098464082bd056a03640ef85f90be6176c209825f013a025404d84cf010202e407f812307c60e6c1da843f1e0a449420881411a422bc4257901f245601145e68d2500c22e845c983c11731349631b863d1da21ccc6928ed71aca1c2c6934ed7892a0f0476b8d690b0634d25e6cef721aa2f341978bdca1ab125c0f2866b0e663b5c86a83c1178a0cbc5ea50d5a4862f9a80fc7bb0f8e49443d24c8184be32043834ef7805a47243a981e2990313e48dc80c30c02031434b84af218606c426781db1f02097c27c809d012a026c13080b90bf217cc2ed924d05f60c1c240820f0906011400d901f02b60fec07f8b811dee493c91a802f1902435402e524d899e097c04e8261073649325c5cb8b061149360618601018a12bc86181b11f0202e47d1843f02460be409d83fb041e01149268b80a4a306ec1928fdea49b3bdc926924f846e353c6b483c11ae9493603086371da232046924c89892a35d2640cc810e163222640cd27079a3202692cd250e16352277bc2291ded48be45682f312a1331e6608ccf0782331a7edc87d1fb62c22908c26503ba31da8dcc6970aae154c2fe81db095e484424091b9245e0fa2922c2bd14460ad2690c5f90be6176412f87069a330af45c5c2cd0575085668c8215173a2e2c1118b8e842b34841178215175534869228bc89a33346411c8221045a3482925c1db18ed34669258d19044a34e2925c231042e35fa924c491091635ca923c48d09261264735473f892a153439f871ca48b08645d1524397d6160c5df5241895608647ff523f89f204ba7f4c2251fd148f691e83cd0786383a91ecdfb078a37ca91dc0cf01a22eda5c0d23b16f62e041e08b88a47748ec1e683c317fd48ee5f583c517c548e61e18d6aa46f0f7c1f45231807a47a28c0d231230210fa91acd4b190e0f146a94c8999120f346b25233928a0c9447d51c38bae10fc918841101fe470a918c5d7087e104406d80e5057548be17c81131f2a0aa47bf5121a24225a2916c8f9064a250a903c541240d482e01b8b7aa3f7124c0f351c9805a018a8d7c4911e351a5e8e785f30d2e17e48f9812f0bb2177404e8557231302ac8c485150a1e17f41f4843f1f4642d41ef8345075631da0f9c1f322393e8e21f83e90c0203147828fa3192d42fe07681b511370bb48d7483390660bcc44d501d9a060f0467350098bf217cc15685da95c717e42fe8ae28d2f473c0f680ab20261a5c80482629f670dec497c499217d1e1617582f311711a5e8c485150a26142c26780b901023c140f6809b012a097c38381f903fe0804915892f048a0b943c28fb3068a137c2fc85fd1112184c80e85450bae10241f483df02021a5c8a987050e8e161c2b1878f1f521e9a34bc7b10ff610d434b501d868a17e42f98c970bb51a5e405881b0f361fec3ed835920ba0e3436e8696992f325c1f44fb390461e7490587dc992f38b421f4a2381b203fa497c5f30bfa0c144504929836a4072484c5f30bfa22862ab8596911f179418b4889838e06fc0dc88a090ff21fc193832b121121fe4ce8325125521b612782951ef920ce48282e911491f7e12782648f0b24bc28a850b15361f7c82189a111261e1c3c2887f111e21e44368617106621262898eff0aa64842419c5f90be6176c64b8413111247247d547dfa322142c3ef883d1126223c41988651092185c0828fa88fbf24bc3ef8928933717e42f985dd1dfe0d1490447df83da02ac8c4851305ca1f7c77f92110aa60ad414b902304e6098c1008fca9253462454d85130a1617e42f98a231252239c4f388250c2e3bfc908901f0aa6266c2ed83250286104c19b86b50cb63eca511c1ed0156462454d85150a2617e430c8a2304ca09cc13184df0402020404d809523f648ac3da87ef1eca48b4400522b8bf217f401292110aa60a5c15d91ff81b6150a8fdd1fb224a009440f8801101e105c1ac8fab071a1b743814eff8bf217cc2ec812f0aa631da511c271243526860559012925f464428585f9125e20f444988971066288c30b89a11dfe21b48d4c24f20913bfe8d4888e9343225c44791ff10923eac1958efe925f2684055918903da142c2fc9013242a11c490d824504e20804172826301023f2c8fd890d125d47ee0a88322a07312b48fd49a183da48a490d492f953624bc30690391e4e1ad4384865b1f5648aa497c9eb138224bc4d0922d964610bc80c89e4a45724a44f2899aa45309c413247df8fbe1e82486d229064e0cac4865229925e0c944d0522783de0912912cbcd017e311239ac6110e6a27528ddc4d707260db278cc1c523753b9e0dd8ee71fd931a62a484291e311d266348e910e920e241c28e58a37702148dd522383ba0764131404b8096074a096c107025a414a910c46f2429487e21b8fb2a43b13842e3501f8bf217cc2a985db203e10fa6f1cde11bd60de46f1521b83da090290cc07104c946ce20e91b2a42f0c9c1958840a42b133c27d52138bf217cc13085d8a423133c907c4f90905483639e85c0a41718447f0869ca413104421f51d58bf2475427b812f1ef11a6e308869aa40f03941db520581f23d32901c9e5203247ba900c5f90bfa471e14691c7064144fe025913e906748041798832a40320f4174886482df196c0b748618ac22182853c011214d47fe4478897086221228fec0f50301) (ReplayFast.packedGroup 6 0x22e05f808a907300c40af808e897f06fc0e188388583448c2ec4289899213b20e9c4ab0582088c25f871b1d9e1a240e980090511275e30081af231919863308a9507da2c144eb83c314e62d4a59dc1d500ce188a539d1331675284e05f8d808cc32c145398517142612642c5866110aa2c768588a4094e7284c58e8499007611541cf80b904523be24ebc3cd0782275c5394dd5a04e1c7258ec0491639172630585c8996b375465e83c1196937561e683c31ba9493e0a980e695cf12341188a411ffa44223a7c41515ce406c3a752398a26180a0c3c1cb013a061a7d2c1bb1f49055e0ab9238a49b0bac3ae874723351a4e1758692a49705642d98320a4932d041e18b0a8cbb19748405243833e06028e9c3430936474a91cc1530049406680c8336a46306ac1ef522f834e1042915c5a708213f3e0ac8fcea45316ac2d78482a38b004c8e252238c3a17621b0c44f08960d828e9c4d3090526be01a89af23a54846227844b00d613341a9520f803603fa1b0c6cb0c4a1b5c35d836100060d2a8e9c44f0896474a904c44f0896131c1af50a5889e113485251fd845e38ea8e9c06906c14726312908ca38701241a751bd8cde29028dcc02900b946be2dd848f09cd46662b88602a31b07e413c4fcd89e23f3288bc07d222d40be0a1902f1fd9462e6868ceb06ee33fa8c4c0b3041d45e6275917906e114e629e85390c0546062b986030a7a0f7a6a5c3bd1a95359e1e08d66a2ff3b548745179815e09da3abc59d1fda1d5c2e251738a6614c4301515981ea03f47cc456b8ada15ac241513783da0af2891c4f3241d018e182806183da0912000c06300020182750c3bb078e3a82885c85b050625a286ac1db04f541f607c81888c9b00dc0f3864d01dd40c673283bf1cbd407e29a83b0a01319647364fb38a6e0a727d1c1a1034e02747ea91fd01fa029a7c0c4d906d93cfe2fc85ef0a493bfe04082689def0dd42c54d8180921474243823720f9359619388f291770bbc17388ba925b0c9c496442593ba27a421289268ddf10543774c8b8932492262bc17f24612db626f91ae932b15d48c6498585da45624c1c575231525c62d39178924315ec89b43af89ae3e0208cc119075d198e0eb86629213360417382f112f1240e91782f105de23523a1c74311e921b64c68325122d1d0e19289408e83205c1d1881c8e7721b463b4671878a315a32ccea10786344a293c52724723242293c3c1079a322a097c39d025d12be17888e682d70b9c1788984825f04bc0b8816a89030c944c5416b825e17e42f985fd02d617642ab90b523a61d0477f416b895e04bc48482fb05ca488c0ce85f90be6155c2ed841309f2149c34b83e10ce2097415583231faa222413f873b130627644728927133212048188143064a03b432c816a8e7709fc85b86190e761d0c7f289031b1225c23a1c9211b12265239dc8a3064a2312257c6970a4e13e439d81d904ba04bc6b290b5033a17e419184af0be602ac24090130aa646242ed44af8d2e1d0c2fe82df095e0a947ea827f16da208a6b2c73b025e067427c82ab20123f548c44b6d84fe42dc3f683250f651cee293812f0ce3098c1388d208a4f149c0978170895f17f425745278a4e19c409790b5121207642fe8b6d0e751d0e2fe87370e8612be8c682e1095e3cfa39dc5f90be6176c2938671121207dc0559013231119c629381f703b204bc34b8d65055a0a7c155900904ba3df40ce8fd51112104c172918905f60f8439d867109031c1c2408c768e7722c444c88ab064a42da338c73b11f2258c91686708e773e4c38290b70c321cec08290311f5223da39dc931064a23c2293c12f04da149c09785fd121242d491181710e762db64248741868a48da39dc5f90be6176c29382b5025e133c1cd826309d6067427c85130156463c80992088d4b0a347be451f8c2a147c7d54527825e149c13646718c2e361231ed05907d1149e0978263073613ac13886a50afe155c18383e10bf217cc2ed8413025e098c0ce84f9099e137c34b85b7017213f428980ab049e031c80981b3087e46048e184110a4e009c02183a101d219c431e873b173a2db45f38fb317e91cee244854d0e821cec337862903d212fc2548b948c7b3bdc31e922d228e48ca31ece31189a38941bd863c8ce319c49168f930e0a1bac1e84ef78912153439c87410e763b3c3378629110e07a48848d1c8d4b04bc13182712446067427c86971dee0a847ea8287048e02ac12780c7039a0c241488c770f921e943dd87c7064a1a9277bc12f216a1a5c2fe82e302e20c225b0cb6d04462d8276bc8ad05d224ca6c2c0ed224536064a882eb12652eb66c08c0704462eb26c0c239044236626b2c5f90be64662693c1bb01da46f2692c1c122e51cfe49c82eb12c918f639f804700ba18dc31e8ecf0e6607ec22f8f750a9a38a2640c3c707762ffa39fcd850e7e36025e6cd67191a0f146b8412f9a4e04bc12d87069337043c7bf412f8be62f342fc8c810bba104c04e8697025e154c692808115e2099490881dd06861f7c80f81411335349e6408557179a04bc2f985f90bba027434b85531a4a17f491482a724960e6c061847b09023e547d14d25979a04bc04086972206104c6408553055a48a404e8265242207741a187df1336050480f8d21a2fe084c8854c81a3262f3627c825f179a)))) (q (q (q (ReplayFast.packedGroup 6 0x4b164008787010a1ed404082831052142c41286191d22109c0e28f930e061cf41a18345105a171c3f78fcf1f8210f475b4e918f0e0a0c41484df1e7e4954944880f104a20043c38427038a3e4c38086f70042005c1a192c3087a207c7488b5f014246a43f752c386860d14208911108113b5676a9108a58311f4238855d100220a41a2882d1dba10cc2708e9d9d3a399c1e08ea8a57f04bc59152bd86861d243fd40ad868602b2551c611154548ae1a2856124550c4e123828706254aee14682b2a5730bc48b14fd5833a3f5294fc3450ac2158c94f52b785e60632950c343068a4a827c7c3291f1d20161a287d520b2201295ac563130a45bc2c349d58c220d142c389d52457158c91547ad868a15842b187ac9027204c82c87d8a41b483438152b38c32183441340ad815a0e5a958c4ff0a3d1bfe1ac86fea55f06a430151278932449a766c57105b90a2e185828b1d9a3cb2956c14d06394aae068864c8753113422583a89eef3ddc3e452a9825e3eb2953c4c706f213a290ec28d05ba0b6c2fb921ca18b124486247f389fe4a243f94f139e26017a7bbc7bd09c21f3a79bcf370f79012e256804a9db717dc2ec42fd82260bf40ff8f771db604fc152823ca4571f8482c8818a0370d0c1a2922a96b710c40dd860b16b6406c7d552a5825e3f0a951c2d5041d4a863cc8fcf0f214a7e3ed905910294a763088456a5374a6c412861510514a6e307861110451eb63d390590f594a661a1834522353c762ce8f1ca52f31e405f8c04a52b093c13452939d6e3d9a948c3c31d394a3e71c8e3d07763892944c51525114a367d0928b84ba3b82944c343016e0e5a943c3451bea38341e08e14a50b0d0c1a287c30f821ef43df83a306b23a22941c1a5033e0612940ce9b0786342a284c3430a120e5a81ac14f206949fe219841d104119e605b8678a4fb072407c8184a4db0a3454a5015a4da2532614d015185149ee13e8874a4f310dc48a5277864e31a2823cfed208e0632932d265129d49d6301840324dd49ce2ea85cf0c0549c624d925ea4df14e41db526d91ea458c4a945c7864e171a78ec43103763c72935c3f90b69133e26784d10c0549a62148952a4cf458c41f50e188d64382932c28310a1442e13f910aa4c7251c193896c912b09f444a5261849e098a92fcc770906135413b483b907622ca92dc5ef0a85267e26784d51f5924b62ac84a0921724b4485832b133d24b6192892ca39b40cc8e6925aa4bb09fc13e8876a4b713ac13a483b84fa20ea885c831050622ca6a8c535076d322e9238c8b1aa2121c6a745558a9e15542414893a21609fc13e8892a4b340cc2755251871e13aa90cc3f7088524f623c893ca34b00e41a5516f8a560a2a89dc48b09563d52802c53523a5400e04b91c49ed70bac4264f69a43209b23a6c30b0e9a093276fc5d7212d3ab62eb91f6964702ac13c46f38ac2041c27f80a507221bcc1ea41d38a56074a54dc57b22dd284e1fb9206927b094c79848ef855a0a9c77248eb870e37241c38dc3176a239e0148a1291c713641fe837291bf445c7ae836e91ab01dc1ca836e918f0ffc0ba843e917f14d41fb83b6906707fc13c479f9c820f3471145b38b664692180c28d060119f6276867d1e591cee0a1832902d91bee118913a8acf09fc141885c885f0fdc7ab42cb8ace1bec7e182cb1ed21cea165c2cb11d61bec46a8567015609e413f88b503fe239c9289093085e1cea37dc2cb24b223aa271c45320090b2e7fa88ef11ce1bec16588a508620cac78187030cae3dac47142cb8df620f413e88b51536239c47785670f42057416581a104f23f0410088c70b3a0c9c41981ed23e605f40bc809f11aa3b1421680c91e3a34fc66c84e30c990b2e37d883d04fa22d447782cb0df620f4473827d116a0a0c4758a9b11de182c46a842d1f561c3435b81af034e159c3d0879f03da0904122820304de0b941328b231f9a148c1939003118d0b2e54d88e70c16159c3d0879f04f209dc7e081f903fe080412888c7117e167419381ed106647cc04f88d51e1a3b1421688df01ea3eac849810d0ad21c14172869905960aca419c4df11aa10b478e46fb8df61cee4d088a48df723bc47385670156497413b46e1a0020a7234bc46f09f5159e2b388e687eb48fc39d419186b2167c0a38b5f07ea1bec0c886e10721159e2b3925b11dd159e28588eb24b2142c475856704fe22d22b3c697114a49743838f030e1a1adc3818657086206ec0ff832b1e4e20cc0f682628acb1a7c218859d02863fb419490890b8e3b7c75685650ace24f292ec247049e3b9c46346978a1623ac2fc91a9118e2a6c141827f0d2e0c9c2ce883d116a3c7404e84df23e5496e28588eb025e4966141883ca4af050c18846978a1623ac141883d04fe22d447392570d2e23ba92bc42d11a9495628592538c3a14924fcc1ed0fbd20ce040809d1066238e4f289f9118e2b7447152518e6e45de0f69176a47b2624475465f820a197a90ec1a50641463620b835907eb3eac80d83f4a29708841128588a1ab182490e50b187f20ec2663d23d198d1e5690390588f271e543c98024a11f12340f25025a29606c2046d0250119409e248848b092a3aaa644c48b191100ce01981eb211e021a77cc2ef11d53b7623d847109f52d4e0ee90d4960b045c76e8a958ae20b7a539c1490301) (ReplayFast.packedGroup 6 0x1e1c307876f08ae1c043828747050614643a584b9099514663c3860f028e16642d487170ef20e6c27f87e489971dbc3c385a10e3238fc2a2832f0b0d12e63c3860f0cba051c3c4876f08ae1c143a382830e0211242db833906860d142a385850b0e12e428c84b5065e1c5c2d08e371c5e0fbc29684cb0eda1c522a3c65d0506151c2d0c75f087d151e2a287870c1e19740a387890ede115c141874b089216dc2ed85a1065e151c7f9875c8b430d142a5ce23078238da2a3c7870a8e152c2a2827f05061c04307814706720d1483192870a3212d438b879b024604ec3f98f2b16ae132c8988001179a18dc12e86250b4236bc1ac83508f371e1c2a3854b00460ce400b834507d203fc82c87f30612132c0f68f7b03a242ca3c5c5f70bb51dbe213841d10351d2e28e865d0f0e183c0a3876f0a8a16143a5870908ae1e263f58283254a1e023b7c4df0cba177c21f82830ebf410c3aec14713421de232ec7870c1e11f42388343068a157476e865d1f9e49fc21e86ef104e115c38287470e3214742c4832f0f351c661a28e9c8ddf15248f3465d88fa11c42ae87870c1e051c1a187eb0fe210b42a484e11d3239bc754816f087a166496145c79cca316c1bf8e568b3f167c2e346078b82167e78a875e82df10b41bc920d2305051e3c381470b3e10cc0b7847b253e181c23d9185249a1f6a2e2cff718de396c1c08c5e82df171432e903502dd19761a290590b3e051c21987870a92181c38c844707d2044c23d9185102a1d743a3905305ca48122e2c1470f0e152423e84710e3215742e283271d65171638c843c82df05bc3c3814708f61ec22cfc787028e1fec23dc59d038e49da0a3c71910061c641a2814720b220643c3847b10421bbc413447b8e3205bc3db8445068a051c82c88190f0e0d0c228910d029e209c2fb861108ae1c143a3847b0f4607240898b4703621f3c055827d0f1111ee0e3861105e6415a222c413206a49fa0a3c719104e1c640b787b7088a1e1c91584490c22171441084150dde206423d87010e2e13f42cf8811015a200c1cc81468b3f1054377881908f6167c38045c58f0e184422487190fc205bc3db844524561dbc19c90352512104c40884570e0a1c043a3871709fe1404281882b05d6457c4ea854b0a8e1c441ce86290f1209f425e459f8dee2d7c401447b88b207041f187a2888b0d0c1a285990b3e4434410416f8e3219742ce83290f161974194859d0e32057423d84450f4e11f4238855d0f0e181c1a183450a923a4c74f8e690b8a0dec1e1816f0ebd197638c847b0f4e1e1c91588031042167c413861115463c2c38084fd0dee2d7c40880ad0cb91e9e21a8437100511ee0ae8719088e4b0c2cc865d064a1e2c23d879b86861dce5168e331c4e0ddc71f447b88e211ec1ce84fa8cbb0c94010801702ba02843b984df02861c643c3878b0f36209c3c084350c0e152432e479b828618440dd8f1920421e223c5c7870ff6200c0dd8c688ee71c640ae84470f0e0d0c95e87490376200c1948c688e331e1c38c929908261e2c3cd87ad0f4e1dca3d6c08103720c9417892028f371e2c38c92990826406c0a087870f5a020430981b9064a27947d286570f8e1ac43da83370f360bac17e87da8f5b1dcc38c87a7833a406a3c5c7730e324a642098345162a1e1c3d887ad0f4a1e1c3d880b9068a473c3c583e905e6416451887a68f5b184422b87050e8e1eb41ce87b28f5b1eb425d82f10b111dce40083450e322c543b98021002e028440782830f65203e13e91f30f4920060108719002e0d1458a80a110021dec13e82830f7a47cc3fe48018f0e184c0108719002e0d1458a80a12532104c80d814103720c9440080e91f061e04141827d104647cc3e34801864a06e40108719002e0d1458a80a12532104c80d81410f0e11f4400878121263f7c17282f10eea3aec868913690030d140428c488fe70d0c1a28e551d120f0c67d47b58c260bcc6c247a1814209a238ccff50e311e661d1916a8e334a6c3c383450f32051c3fd87fd0fe61fdc3bd86ef089210542cf8f610f421fd20a3c14725121c620c8c3e30f39051e94d814703222074141877e8f334a6c1cd87190f6a268405581470322206c3d78427038e050c1928d891fbe1e640408fc68fdf0d142b0856310251ed6227929b0f0e0d143fd87fd0fe61fdc37781c7082a167c3fa84590f4341643808a890fa506463d0841703211e863c3929f2365051e2f384ff104620740e3814723191c6694d87871016203440384490dde10542cf880508ae158c38287090e321d1c28c915e8f0f0d0c4128801084e1e1c3d087b51052454438087030dee1cf441687ef103e4354407482d8f6a0d0c1a28fcf105a10f4960482da0861e8240fc82510021ed4414842722a21c0437b87a10f0e0d0c193880f905a25c440f8b5f0736203a3dac39d0f0d1e8663c88250f6a1e1c400842706860d147cb87030cae3a4421f8fcf20361fbc7b281a51b123e4484987a101d20b947bf4e91904a20042138c790f0e3e5c38086f72532207c09780ad101e2d7c7fc87ee98f31e1c223839d25811f3662c8c71078231e23c3c7871d2220944008427038a3e4c381873d0dba195c1a183452512203c30c87cd071a0d6440f8fcf0fde27942e387b512e220b23e6c78704fa1f34141882901024b148f9c4f723e5)) (q (ReplayFast.packedGroup 6 0x5c30f85710046142c30185970a4a172c0a39065071709747b34147868a41641a1878d0f8e1ef40a384271f9e10f494242e18ad21e62011c10905c2008c00b83e70f1a0d6613e877085c30ce41ce82e086730f9c00b42e180461e3413f879c82db48047e140ad8c3e165a011c023002e0b942b8821f20da4acc177816d073a02b40918f371eee1eec3e387cf084e167a11ec3e1002d087e30d88a082db05b4011c01705d20bbc011416d802e02b417781470c3e41b43ba82830f91051e00b83e1068a018c3dd87c10f8e36243a786190f4a1f0c81a8b1508261f3c2cf84df1f423dda085c1ed047902b617482ef015a1ee4084c063002d02b600b82e5051a49b40d28f9e8047018c3dc40218ae20b8200bc78700420bcc00b80ad0f56008c10f9045050e00841ac87870212008c10f85a9015a469c3e94109838218442b181050ca9008e05681470fc5005e05681470fc6008c0108123002e057407f835903821e1c30880ad06860d147e7843f01da10ac6818ce707d20f0482c889b0fa5020e0178f12804302b40a38787004600740108339002e0d0c1a287e30ed61fec1f787931f9e10541f187f502da15841c5877b038a116438286f10dd60e8c1ea87ab087e0284084810b1cba31c401a80830c56188c32286bb1c6e0d2c41c849507a10e2e00e8017015a008c010879307c61fd43fd83ef082a0e2c1d187051f2d0e8e05681470fc6053410f87870ac20fbc378879922ba1f4a1c5c01d002e02b401180210f2602e43c383e30fea15840b687fb07de105430883450686051c3f18fcf0f5610fc5518e771cba2fec38280490eb61d1c24a848b0b0905b6056816c843f087c1acc0ad0ff5087e1a2835920b2087c1f882f907d1087e1d1821f0b360fba10fc787074610a494e87050e8e466c1788611043e1614381873d0e020e2c22780ad0b821c5c24384ff0a02140c7f143f1868a41640a387870abe15843f3828d1f2a0fa21acc787074610a494e87050e8e0d6405687d28747087c3c383450686051c3f88fcf1042105494e87050e8e275417286f1245611f4238855d05d61f8482c881907463a7c1ea844107d20404902421f843e1e1a1f7c0ad028e0d0c1a287e31f9e1fda1c5d289028e1e1c1a1834510221f944058fcf08524a7440387050e021bc43a386f706b220142b083a307aa065479743598ac60bac8cd416d82da3ad210fc549015a200a0c8c3c11ced05be00480ee82db02b40a38343068a3f3c3f140ad82de05b40a3878708fa11c41a18345015a15740c8843d088e3f3c96187eb0fe2166430885490c0e3a3472d8c6f078605fc680419186860d1472a8e8907823a4a0b6c16d02df104c3b79299088905b60b680ad9fea02b20b6c787028e0d141a1816d1f9e1fac30884570e061cf405692c30fe216642f785f90a92170426f852482db02b41cc80ad028e1e1c0c8861108ae1c143a3816d0fca201c0b7843f087a16a410f8545234e1f5417ec56307e1087e2d48d8c82df1e1c308847d08e2087c2ae88110a92166c0b78e68843f051c3f280ad0c3a16a427b85dc82db1e1c30884570e0a1d1c34c816d015a051c1ac87ef0fd20bf43ec821f07161ebc1f785a90c3a176c2a283f185d6161a1f7c7870fde1a4c410438b828e0e2c3f4421f8fb2051c3f487870fde18441a2843f087a4114143915f05d60b1407c8587043e15143e18303198d0e2e0a6927c85fb0d6405682fd073a1dfa17ec35902da09f417e87c282db02b40a3839902da1e5c1ac92a082db1e1c0568399032205b41c58359222a20121c5c3450c7a1f620c8c81b06b2202a0b6c78705da158c0568517028e0d14308845720961a7463d870501d61a643a392b52292161c8a5868b09120f141e6862921d2392a056c1470f0e0d0c1a2816d0fda3f3c40e844b083a4a6c41181910e8241643ee856308ae1c04386838b07de0fc41ac8717101a13f4056839707c61e0c051879d038a197a1c5c78702da4a6c41183450686051c3f68fcf03221d0440e841d08ae1c143a3852d0e061b7434c90590fba132c72a838b087a02042d49045050e2614175879d1be204f482a419182da0d1428c881720b21f74411929b09960d0c0a387ed1f9e207420e878708ae1c1434c87470a5a397421e9045050e26140c8452d868a41643ee856307c61e7408282ed2116161a28cc16d10464a6c26583450686051c3f68fcf103a10743c385610a32115c49286f50e0a1e7417286f10dd60f541e8810101d23d3228cc561068a0d0c7e7881d0a9220ac2d491a70fba1e6437687011f2d132e0b6882302da0d141a181470fda3f3c40e87b3083a1e1c3088f730e021bdc1a283431f9e2074944880d0dfe20ac952839e888b1e9c21984450f6d12e675f8c3e82db051c3c3847d08e20d0c1a2816d0ac2158c25c8fcf099649fc2ae8edd245610f437744cb8f0e05b41a28343028e15842b184b91f9e1fbc2f2855f0f12132c3eb83df034a3cd2265c7870c1e109c22b87010dbe0d1482c82830efa0e6c40281c706b23edc8c644b9868a1f9c82c87d082db1e1c307814706860d1432e87890972109c22b83eb1f9e2c5480d87050e061ea40a087470cae06ec26582e5065e42040b68f8711ba1de404080e91fb21e42265c1470f0e183c2c484bb0f7607b4141823f239e1f4451892a0897319740a387890892) (ReplayFast.packedGroup 6 0x10f421f85d702ba060441b8753024a1e04326421786ce06b45318125042d0d9e1ba87a30f2d06b61ba878d150a0d9c1ba878d144e06b43c8859314ee18ea3c8c3750f1a06b457687a314a91e361b381ad035e19843c6879115da22023c6c367035e19843c680e911011e363cd836786ce114e50187a513ea0f341e18a1f2266283a1b3c375035a162c42a84530f261e943c683670f4e08c41f4857f1ffd1e9e542845307d2164c53b47a5835e26cc33047938b161e4c0d68375024604ec3c683670f4608c48568a408f472a141e18a91226629da22ac4990f2608c48ee80b90932115442a82311482199c3148a488f3b199c31490e8835b1e7456380e90b1606b4522479d86ea2a044ff845314be1e441f48123158e1e7456f82178b163bdc10b8a408f3b44b41e08ad28f2315fc016858b10aa08c47ff45fb85e220f21bac9c306ea17ec52243ed943e283c1e08a0286eb162c2fd83ed138606b4563879d07da04941ba82250f2600ac3c8479d8bf60fb44e18a03035b0dd489981ad0786283a0d6c039034606b409f885508a61e4c11283e90afe3ccc391863f00be04941e18ad28bf71e8c2fd85f5055a1e723c0c0cf01a21e041bc8b428f47270c13081af110219823cec5d9035e2724330475394c629ac1bc8a7a842f1d4c10b479b8c7627c210bc02d008e085c02f479993ae3bda3cbc1af0cc211441f683670c7626ac5134791955e017a3c6c78d007200bc4fa478d94c600ac501478188a6114455d912f165106be3c081af082617ec2fa81a30352176c0c284130f19106643d841910e51e3e4a98419129506be0d784510f0f1e1c4d8841f13751e3607485fb0bea29ba3c3c429082a26d23c1c10720e9106e20d891b0832244a20dc41b086226d23c0c1af08a21e04300c42b082a244a0d7c783035e1154300837f06ee1e1c4d3839f0172280c2c5878f04c22a123c1d12b0f0518060d7845515fa0e7c05c8a0b0b163fa43c78375151a2cdc1e583ec835f18042fa85250f1a115422881af06da2bf43c6845508a206bc1b683850f2228f23c9c04914711e462c5848b08aa11441b688550a2e0984546822b007629f23c7c6fb14711e363c6837706fa2c323c6c37f134e09842c5885506ee145c5018a850452123458e4789a37a1c920d7c78709aa06bc7b345298a5214ac58088d9156d1e1e3c1878716660ddc586478787060df457e478388a211547878783161a0e2451a478387060e14526478188a2268c48a841d12451dfe117822d22811df67f085008ef70cac193889c8ef30c9c8494777885a424a2acc5590aa2120a3bad08d04723b522d9c1590b651dc60e48f5f030102d605a80248cef1db412b9105090517ce04f80970c79130e2d385d8898317f42f98596809719dc025445f8986117c2604017802e497a3b7c01724e1155600b85548edb005c891476b802e40da3b4c01710911d7e00b893c8583005c160475d802e48a20abc01702ad1d6e00b8a728293005c0a44759802e3e8a2b5c0170ad51d3e00b91588e97005c7e84741802e3f3238cc01723a91c5e00b91b68e2b005c50346ff802e3b12053c017014d1bd600b8f3c8ddf005c83046ed802e3f9a375c01718ed0a6600b82988d3b005c7e54693802e1d62345c0171ef119d600b8f308bc3005c2f04663802e3c7a32fc0170ed1197600b8f0c8cab005c7834111802e0442087c017021d18f600b8ec8804b005c0124483802e120a315c1072289181e0ef81db05f63b322eec0cf0a56198a2cfc60d0b3d170621186fe88ff0dec4d7429b88fe0a6a2d0c2fb24d9166e29e90b08b13142c4194585893232222b6c48d23f912fe0e384be8ad3005c2388f988abf0bcc8ec4127836a049a2a3c1b5243d14b6118919c8a3314d47a9450983aa3c4214dc5750535084e11482128a0702d4028450185d2421a265c8eb1869061e21d818688fb0c1415a4477a1ee0bb41f7870488e3076c0ee870708e20e7c0ed81dd1dc111c605b851516a511160ef81dd1ef90fd600b83f48883496438343f1802e266a1f7c563020a194c34c8747025226142c380e920d10f562c685910c050f460bf83a380e63f121acc049095a087433a434588c6296a1a1c5210a4645ca19cc3c907863832186c56d09650b1e0d081a7030908f62108437085627820a3c4110816169c2234023a4ba499200ed10b1075005e00e8283002e008c13f80630ee9008e0a3801d0c2e005c1f3823d0046018c163878d0f82041c7d489a10f490b1e13f801c828f005c00e806304fe1f1a084c61f1f4102967e081a71f3d007600b80630212008c0a380a5003a1f7411e8339102e1e74411810d2289007600b861f003a11dc107928d1a41029600b83e70149051e00b83e70212008c11e80a5028e0e743ce87dd102e208c4bf856903821ff42138f930e0a1a6410e82c8828f0424163823d028d0b1e3c780570eed051e1ac802300ae1df43c086191fc9029611e810900460d0c1a2878d0f921ee43e087c7073a0414226856903821dd41cc87bd0f7e109c0528f930e0a1c0437886990c661e6416387c320fe3f3c18687ba8213005c17d834520b2051c40b83390f3a041c08487c90046208c30c827d1f521e0c4d087b2828f042419c80170ae2008c30f83a300422a540fc92890a16165c7d08ef70c06172c1539065028d0e8e0d58509035a))) (q (q (ReplayFast.packedGroup 6 0x1daa33ac4710ed111b6236875e8b5f11c437a45ad88e219d2286c5ad155d096628685ae815f02bc12c453f82261e6a18dc53f06352cde2388482966700bc6ea4b298c1e418a593c329205d2c6611291008ddf468c3774b1189ea11c43a0868b09652c3614882b2960b3b94104918e907b20f44a64aa385de2a8a3ebc7d7172208dc6a04afd85be468c08844af895e2bf2413c3bf104e398a580c903202912be17784ae95fb259417988b095db2f5c11b8e3c8e97468c3a54adf9bde40e46bd4ad3886a2b1e219892a95770de470348c985de1dec4644ab7a3d621fa557c295063d20f641e895295470b9c45c4a91a16e2532546cbc7046e3842544d03d1bd12a165df8387179529de4dc8f43216d1d663ac901294e729dc53942eb92620bac4a34a8189d6098a464c2ef114f229c4644833906622da53dca0b14d529de1958325129129ce6b288fe94df054434e4a6b92ce22c48d888f893d726ec8d88914930f261c3be89ea8b8718342e18f2694cf177c261c4c3087d298e4a6896711f20cac3b94a4d949a2f5a52fc4eb04c9102629c840894b7296c5b4837916dd296e1c3837b17ed20967ac88251f1a1e02524c4271491295606f869c94a318f40284a4d9c7a34fc5738e2a914f0c944534a49885210ac48d4a45845235b251ec60b241a3eaa411c82306e928e61948f1c813301ec1b74093812602640124425829e109251ac3f9087928c607a80fd00491096957814d084928b65168a311a8208b45ec4a31845e08e45c84a2d9bd234bc1188bbc8447088c5ec82211b05088e11c82231749289e07d80f30049141e1fe843c8a0b141428385590981287e69f8bd7046238f250dc1a500fe04423c7c78f1299275e21689d686370c6c070829c941f2f1c70882311a6d282e45882e91271281e1dc80fe94070a3441d49ff8c0226c421089148c03109c30049f5886a23e24f8c42b084e23d22c5c58b0ab9275e21c88f893ab15dc25949c997ba2f3c1e68b788aab11c42aa85d8938700b483b4829879220a24dac8fd05d623c24d9c225095643fc5a749af8222043c18447bd844a1ef2235c46b08ea15724d5c93f05d625b2489c1cd12263dfa453c77b114d269e2c5845305750c6618c863a93471e14857499b901a3e524c4c105213a41724bfd03b1db1252e4a1859d12cd24f624a849916da35da489c0fb0e2d23762fb84dd1019109626785b48243006409041cb8a723d020d4c1a90849060e0e5818291b3031406181b091431234326488184ea09dc026882a90e715c417d821e906f20dc418485584de0b8a424c50b08e2187c2b58374907b23d4773894090770be47ca483785d22132419c2e9127d20b647f88b712da259c8e08952905711441074829900e3aa2413c3c90f0120963c083cd1eb1208e27185770905208643c88350a02217a40fc4a922f520763ae91b490370f0c1e68c729033037c7a04817982a30841e08c18902b479467f4813982a307c1bc8c16902320441e483cb1bf520466fa83cd1c29203e1e38cc8901b15e42ba8482901713641ba4807879a0f2c7334121803e0482402c58f0b2a0dd2401c2370f8104fe0d081ab0f4a04fa400c4710caa1faa3fec1c903011fee017848b2299165e2b585968fef04cc09c81b083a7160c24481d28feb1fac3f9c5f7043d1fc623881a703421d3c0c047ef89624a8a3f6c3c71c891fae2ab87e98c3617623f3c20f029204440d847e58bee17bc2cb47e387c60c2222ac17d02ee06c20c5c455031610f23f0c02b1b011f761e983e88fb70a4c01247d990f2152443d47d7845608a45ec43ed8ad60fb23eac5d10b151f4e50d87d1872e0e7a3e7c62506a21f261c7839e8f8f12343c4c78921d11f0e7ae839e8f83122c7aa47bf846e122c88047bd808e12ac87547bb829206c23dcc0d900491ede0d381ab01cd1ed609783ec88131d7420447b39312476c91e47b1892e38ea388c4c50e2119f6264867c881f1d7420747af853e09b20aac1550f5b054401247ab85d20bcc4bc47a983423f5a3d3d125240d1e9607980fb0ad11e8e0e680ab036116be1b485af245e0e5a3cdc2f92409096612c81551fdd1e66114822b18111e5e2b4827a8f27013c02681b08f2308e453f478d89123b2a3c0c7810f1a34241e38ce48f1b0eec1de8cec8f034074687475380f206c21a1c49303c9068e0d1834287ab068c1ea44cf8346133a370c1a324e91b4e0d1926e8cd7068c939466383464092330c1a3222518ee0d186e08c07068c91c45ff83462c122fac1a3230117860d191ca8a73068c29c458b834645ca294c1a3233111560d18ef288a7068c80040df8346037a228c1a31ea1106e0d185e087db068c33143b983461b4a1bac1a30c0506c60d181b086cf0b94578421783720c9480c8f90835b2fcc5f0838516d106a6828841a8347068c0d48367035a089c0d18a030f320d9c497837b07da0ee450541af845e3ffa0d4c45313e1068e0d181ad06ce08b401682e50352449c336863f035e294409190cb164d06be0d68367045a068c17285f50bfe0f041e681af024644a20d7d1270cda18fc01690cb163244b453341a988a206bc330843d0b6e068c0d68367045a00b45888529092e079c33587330a9a160c2c541a386ce068c07487a50b1618ec22a8a34834706bc3309133035a0d9c11681a30352114410b8499125e) (ReplayFast.packedGroup 6 0x42346314ba79ace2e9c6a545c786fe2cbc43e81eb091a171a6bdcf2b1ace08c46404d718a723d2a6b5cea11ad523fe47f8437086a254a47fc8ff086623d26a5cd4b1aa535ae72f83bd1cd91fb63f68e249acf35c46b38d4c99033a9c73283c11d35152e2a58e4097c732045f183bd17d531d62f889b497e72fcc4b34c41a24a481c18f831d0a7a44f23cfc79f19b12abe7328c7506f63a3a4ffc9ff083a10d4491440b829e102a495caaf061108f643f9125047a24ac20f8922965312ec5944c3b877206c440e815a985b00449074bc985421e9c3c04bad8866109c4b34ba7878e0eec6b54b6198260dec66a49b58bee17f441147a78f4e42624d5c8c3064e235a452c37b070e3a5240dc2f11149205e1468a030bee0c7a240c48112291bb63768f4c89d3382c274422d845a08e46b647bfa0123e2c68283c119d10d663ae841081ef0d641f380f6842b43a425e84ab175103de1ac821501ee08541ac84710ee32d843b840f781ee03c46bd4761a4d22532338c817103619c462f42eb920a26d2110c3d906e9011e02384ab1cc5085610a84f724aa08561218359073a11c410a8d7d0442137c27884f51876242470389ab0e7e26d44eb860b038e02143b08c4105d508866be821504860d645e4839d0a2e41ec7dd89091c0e26ac4da89d7010a111c62c8c2d18ea1efc5b5421586b22f2410a8221223e2e9c945824320f62eb47dd8387121135f61218bc9223e40541cc8447097213ac770490585e20b9c4824c2b949249e44dd4bc986b22f241ce8c2b1f8934ce5de80bf18710dae1b580249883093c7704bc198822f021b4c369087d195632a85d8988303e45b04c3b901a3eea615c139026617825e4c3590f523b625e0c0f90ee12d8604f80970ea7043c7a6407580ea1d4a2fdc5fb16c11b861ec86e0974702fc5f24b639e0a2aea1acc35916c613c4238861f09ea165c2388505061a15625b1c10906b12c661ca81b08b7b450c70d85bd1c252bd642e8327109d2046925843c8f830474281435988e20d6412187370f8213c427a880d1f611f061ac82430e6e41ec7d843598a2e447c3e0835915ea2efc4088c3a95eb122c57a8ba322722f0257ac48b15ea02fc58c8c2a95eb00bc24587fb0f7a35f21accbc91afe310470080bf06b11f06770825f0f811de642b885d0ef2213a3e3c857107e217451c884e8f832d8c3e08df91dc11f065b187c104b63b823e0c399223e3b84645851709d61f0457a87c71bee34c43c48dee97f705fc7e247c786f238246fe87c71a652d8e88f82430a2e37a47d08ee1049e18745fd894095bf42dc42b48c190ae499c42e4811817e230456f480f902233044078cce950b2a145b14e0b9dc60d2a621c94d12a623d451c8940943706ac50d43898712310c1c283871c25310e6218383187d37e675e839909d537c682491251f012aee6fc8df107062aea701c5f7096537e66fc8e1306ee382a6f4cde9177a37846bc802f22751f067018e1717961f1c69d434586960d143e0482f838a06ec4174e69834e0142731cf3b0979397684988569cb7027c04b874a9be337d41be8df09cab178405043899bf237d41c48c3a9c9707dc25045fb85de17ea17ac90d05ea1dea719c50b16a538be15a90db05792e9e10d8233174d388607a841a9af7142c37a48c1977e08746bd48a7a12a079a3bdc77b114d20ce46088329c0f3dac42d4c2f8a2a02dc13d4b6190620bcc42d42219c0e2d8411c8221185d385640682dc96970e3c5a54e0d805e00e45bb4e0798822d8c1128c2a9bf7069c13d4dd581ba0a726d7c3b9232d363613082bc9b0b18ec910829c983306c406f8c189b0747e43d6831c9aef2644192891a9acb29cc48584bb121926364c68327137d357e7bd8fdb1c4633441df8e2093d727ac468486991220c9c4344a7d93160c9c4dd45278a4e48d210cc48d043212ac53e409982ae02626a4c3b50f01350621281809a5f34bc62c8163182934be0b2815f19cd32260d2924298e7055c2084c3d8d3a037415d48dd8bfa23723cac79507d1209e06e8024904b275432a4781904a1e041e588268cbf172c228865e89733afc25c8c8906ee30f2409c813102b20541c0838719c5038626b836c81bb038406e81b0969f135c1b944c38986111a113c227125d202e87c8c73169d135e26b880a89b3135c26c880487670fdc1d94d03849e1c1a582cb0520b104ae09581c11f4d14a6294882a99133afc61d4c7989f2165a63bc9f114f531ce87c8abf07923a9a638c61b0b2d31be30d85da91830bbc17388c098d313ac1344c4989e620346124c2790460fa2612c12f0cd5308e21d818898330fec1db479b84a61e6a60bc5710ddd2fee193895297ef0fa47728a1320b12d5e5fb8b5711652fde1788ef8926b17f42fc85430e2922be45782e912692fce1938942979b16342c884cf23ed2dbe5518ed696db19e41cf49b784fe26da5b4c1dd01ca426412a802496bf1bac13c499f933e3eb409784fa96af0bcc4b44b53a07e1bfa5a7ce6d079639925a3c917136e458c4df4b43886223b2557ca9b07d11e6e10484828edf044416d476b922e0cac4df469788f21a5a3b4c22b1ffd18c6385863121410dfe3b4876b1a9a0dfc611476b86ee0dec6134769984a35241c28d5e802f11c400b475f88e21dba3adc4710eb50bf630982fc87eb11141fa46f5a10a)) (q (ReplayFast.packedGroup 6 0xaf40fa849d056e11c4437438d962a0e3244ec18904be027c50f486f8d2e27b41478b4690830a3c1488b6886370c6c12e82611082073c7114841863609741308e368a7723cc420805711390c6e019831b05790e360d6839e863700cc15a8b2f06360a44146853b088e0e3443749d794e62c0441689d71bcd21be5788a73160220b44eb8e410cd71524449438d888e0f8c7a5838d0a9628b447f453b88e221ba18dc033056a036418d862114ee361218dc033165e0c6c1bf8e2f08ea30b410787a2863700cc15a87a507c61fdc18d853b21c21a5c310857d20e60dd229dc033056a04cc07d81391caa0f8c1da812301b200cc15a847104c60dfc57882511c5e009429d8045158e41cc3354b6989f22d1e3758b52965f00cc122825d0f852ca61c986e0958f2e9c59781e30cda18fc02f8aaf97c63caa2fac26304a217d253bc0af049e3f141314883910621e2437c4f909e620348fa876d0a260824815484b9afe09da417d169105d052e90b886f064a212a03fc14b00fd102623a8408949b21ec14189be943f2b3c13b82c70141281e141923293db13ec870869708da462400b49b5849e143413186eb053e02924c3c50d1b060834241490d8dd60a3c37a48e996d208148c748958ace22544b5440fa26a053c20746dd84021b7244bc2010dfd220e14189bc8b0b0f2c7464497892e16146a984891a9d1fb631083e9136a0f7a3eac2510ebd016601680588f9b20d414188d28f4740cc1cf47998f3235d411b8ba08ebf15a413946dd84e21bfa2fac2010049171e11b822b1735169e0e084768b0f18442c3457391fa021442d452d846e08ac5c94507970602fc60d445d970202fc33843f593da0a0c44b438d94e635946b58d7a86ff0fd47fc41ad9eba445c33c4103805e00e45b940338ebe097c019819d216a1e8c3af824f006626841c6825f033a02e426a825d09be0b941cd84eb035a111c27d91f702060f842ca8eb31a4209c44028eb5028e3ca2081c2e507d20f4c0818c43168e2adc53b84bb0fda287a0d6c1ad0b1e164c1f0861b0afe13e4019875f04be0e6c275824f13420e340ce825d03ba04bc3da8e9b1d6a128c7c48601149a35ec3a18aaf06fe2cbc7ff41ad80661d7c12f839b09d62684444824f071a067405c825d03ba137c172830907d231241e98f89035a180453b845d143e2a4222ec6130e8612044368b2908b90e36182838d0ebe097412f803309aa47dc1cd84eb042242d40ce80b905ca26843d1824f088e0fa41e98103156e29dc6a28549216e26ea081c37f0b8e19943128103086a109c5634103955e3a4c081837b16d61bec631438d8ebe0974120803304e20e321f6cc250baa26d21c6c25f073613ac27c825d048213540ee820307da13e405585af0faa0904100819d216a1e8c4d0821101720fa408c83d30bea15cc37f85d51bde009c30081ad071a24bc242ce931cc90e364c38b9a835b18041bf85c7155e199474986251ace2abc081837b1a95040e0d6908d1ce100ce839875f16da169c26a91f721c201f484b825f04ba093c8e680331106430c1cf839505763a840818d7d00462e9c1c684579af608ac6b5438d975a152c57a812b9e5602fc3e64103827618841f4830920b2036c37040338ebe2db403e91cd03fe0804127839f072a0e3c2d39097090a445c26a91f704be097426f803305ca0c0c1828103140e0622081c3e90c4208440e78e01057603a41dc86ff004e1b845d381e30cca040c7ed8625156e38745e783511c49040e10881030a96292421988e882070d5c486887f0ef6184c52484571a4a04ac381810102061b740d8838d080a02fc8ee8ba680670e7c1ca9097090a47dc3fe8507088e2bac1fe862107d205741ba83dd1d72149c3388b81017e14b400380329d6b0ed46b882ba9d6729cc85b8a6a9d4337e422345a7873e1d7c0ee85a71a5640ca2d3c39f09f21d7c26a825f04ba2db4819906f073e445c1ca85a71d4220147598135027604f41f182bb1a2e3522759c1dd07d20c2482c83ab0f353a86402911703ba0c0c12083e9104617c46f7c201040616bc08c881d1bde1bfa74ecdf91859281e07a80fd0dfd209e0ee826f04020944413475f8f861d7c383499f8f021e7c6208a728ebf267c74e87c3013a098450380c30d2e43843af82bb1a32111c5e44a079d3a1f0c04e809b0276030c0628a069d3f025c04f802493ff38844ff499f89f2267c3e14d2b8b9617442a98d2a93ff43bc09d91968a5b1efc5c0852d0a4d180630089fe95672acc5204e9d8f86098c24e899e9d373124612858f0611261e6ab91671ad923a64c388e89d27393437d8be4881f3d2c89a8475081d0a064858a730ace0a0490b4e9187920f1c7694e8d878e3342171d0fd05c53a260d381a1030116b613a85ad04e617f42fc856901b247fa731c56904ed01de03b91189c6f3d7471181cd073d388e80887c29c2f449487e8372816b01a459940b1816202d2700c0dd0c751e2e2f8878a9bfb38dc66c83c31c4534ae228876c9a2f27ec58c47fd888e444409d87fc971b34ac68b8225171937e60bd81750361141e2c7839f0a2a19e4402866b0a0d14f62e7853d24d537be1508042989313e46244de980fe18f26bfcae30dd535f634b83e11e950b8e08882e2892f161424b848d1cd935166a2892f1c5120962fc88249acf109c4ff4d4b96d6) (ReplayFast.packedGroup 6 0x4a3a18cc8c915d90b8e22387b7151a1e3a14ac49b0346157212ac1f92435081684d80e682d73e4c51e870512b641c449f414b91fe37f209bc5210a4601fc24d85930b1502b67828a8080ff02b403f84f7002d04c618e90fd0f5904ae09b803d026203e472a407f840a107c27881ed04c2097427a80ad08e201fc0a59125188210f40b5820d04aa41f4300812a84ab0fa439b830918ea0f7c7618ec10c010836426885710ba216c7038563038e3c5a0b5c20504ba052c8928c4104fa10f412a8aaf046e32020a5c07f040a07b413080ad09be052c22381a5041a292443f816b15120aac2c28e911c5108362688aec834b111c47f820c8297107c10281f509e2098412e84f5015a11c40d285230a424a4c23883e918ea052c21e41a58d2e2f020a5c82307fa0fe40d2407f840a07d412e841f09e213d4238880d00fe0a344c382e280ff107c10281f509e207b4130825d09ea02b403f814a841b1f1c5398358829711c4223820d052a0b9417c87b7133e2bb40a592970a0e0f3450f429588e20adc148828f0d16398a106c2ab054a3b944cd83e880ff107c2388205015a14fc27a84f1101a07d4130825d052a0a7c1528291051e03dc3a0820d004a01fc1f442958a7e098412e91ab0556115a12ac295110a095443a4295882e106212ac4231121081618c841f08e202b4102825505760f8c1da85170a461484229874109460e3424b8b810a4e2c743df425585760af427884f507d20c2463a8d1905222c42102c31905760af420f8471243645842a584470f4e0a543a0820504aa097c5e4425588e2098c12a87da8f6f292456989ea8f4f152c18c91610576426422387808a9702b48e783e90632458415d841f0a96426412787a68a9713d4278847118ea152c27a84f108e231d42f983de8a9732241ef43198632152c8778fc500de01b43fb91968a97107c18c84f109ea02b4131824f0a96111c40e83e302760ad457883b50f6d2076131844708e20fa40e78c75103a0c2439b8af113ad20768e283e9023e2074150892b04de082461d879a903b03dc2fac9950f35152e238921b239e09141f491c5039e0a8463a89b504c6111c238820304de16bc1dc881d0c02056c0d883db0256052c2a54319883e13c427a80ad08e203e407a83e918ea148c2fa888b06120ad407b841b0a42098c18c83749117107c07e80f51c6517d623880fd01ea486c12289ff0be921261ba84b30eb9105e216841711150d661ac8bd68f1f2f1c6ff8df51c223b0c3fd40f181e2106a34bc13b0ffa062222bce891ecd01fe0c48c89217601fa20fc0ad002d103639f8f8705d50d6605f8c4a815b0d64056840989ee00ca1acc359081210341f383e1015a0bec20f825d04c206243c0880b1882115c11b89c909a309f40a5445798ee267a20fcd4905750e2e115823716e50d66056869709ea11c430f9111087a10241f0857f0a420e641c5826121a63ad41ac84a308ad0e2e30f847109ea13c42b5818b088e15fc744841f0e820dd425184d10716115e3df838d13c6149a204c849015a1034155869709e213d4238861f07ce15ac1f0857f0a420e6422b89ff2006434c5888fc50812103c3c7445785560b942bf847104c613ac5b48eb5136a115c7594b6988e2103c205878e909302b4155869709e213d423883e707c2111c21e911102fe05ec131852105f621243ae830d04de1e4c3314697806602b22d5c23b1dc1107e21e85ab1009103618280ad88e22da40564191a0062fea056c0ad0d2e0adc1f08d48815b11c4056869700c60f9c3f284c10322010412e82a5063e398c00f801b01ea036c5288281155e4a3c2a5823718ed06463f2869700c60f842bf82b515e20ed45578191174e35ac52086670c52117c2b384370852107c47c840d12b91a5e2388697015b13d4278856b01591a5e34b8b6d212e127415e4697888e10f434b8bcd0fca0f847a5910c979b134c84b849d088e05fc131807d09d613040bd8d1701aa0ad407e87b9009e1bd25d1cb7919b608c46424b6b8c2a1e0a117ca49047908b61168c01045e2e6a5b4c7e5168e31ba3dbc8ff0f2f29cc2a5478f8322115c20e878e84f709ec3db879680ff3a2403f49e3891a278a5b0cb6119a12d7e5e690de832306445d3441d884e107421989e083232abc6408ae71c9a06447414b4789e6175463c41a5834a0f7a597c1db1a552b1e2758df0830f053c0c34a5185f6305a29ec47116bd1346268853c88db11c423647b983be1ee22b2c60b0ac91f9e0ed87e687df0bb41f7467780222942222c4450ced0b0623882c08aab186c2aa473f82d61cfa401c02f1005103e207846f1e951f6e15d80430fb506960d281ab1bd123ce40688f294ef03942a087c082cb286c0b28163182128b637d8bd6943f2e8c62c4a1b997e379c0b08c3893db03541ef48f394360b7a420c2f70635115e22b8ba6871b1efc293823117010c6e0ff8920802f00cc18d847117820c6c42080fd01ea005c1c6826104ba15a4711827702f646b23e0c5690dd609da1c6c31b002e0ad43e085410719005e34b90e110820c6c07a80fd11e612742b4801691e71a5c3e0c31b108203d407e84710f82098c128824f004a38bc437d03f040e17f43a547c181ea03f42388e21012e00941cf87c107d1210618d8471226e0af415b826103ea21bc611920710821cdc663486fa26e))))) (q (q (q (ReplayFast.packedGroup 6 0xc841f0885286430e7419083d7a4aa2172190c39d0212142c29283d7106241ec79f839d10ae3fac382869910b616dc428842d0642381c501847b109d0c864608779029a216c8d3884d1c0e0c84086915687af0e740df81230a2e181430f885710b617ec7f587830d361cd4315870500561224378914d07ad13360169078892f0e7403f42918522125c266812f04d209b40fb81f508e205645918b5307d204643cd44cd8522125c1dc826d03ee42d413487af073a1884238815904a624ac3f6879b04e214e224bc3b902b20c22242c52d1cde39646758dcb1b560cfc266830b0bb910d68aa893285230ee40ac8309015611c404d80c5052207dc12d87071f5a0b542fc8434852311c415d84a11a320a4448644358a861baa211c05d1e724422200c5f124b50ee62038401055609b420082ab0482030c06283b908e2080434e44018802101e1ce80328803100406280c303da09040ed8201187910060f68eaf04810fc628e8c0085d72cb4462428587b62062117c33d0092189a0e6d045102105660ac80f9039a02740ac41cd9faa05620b8c5df0c4105661428471239e0f9c0e6839d01720e6c0b88081012a026c061810f07e206c40748141045e2bc41ff815905d61a1c200832f0d150bae47a894d13e21d8a0acc171013611c404a8285018607341f883b9088e04bc0ac825f1cc505660b880c3039a0a1404d8471012a0fc408781b1087e05641ce83e7239e0e6c1178af107fe0bac1c6840712110ffe30989690c2a2592175c171039a0f9c8e782850136030c238809507e2043c0d88413028203a404083ff080e0bac3b1873e87ff05c406181cd013611c404a810f036210fc0ac83ff08260a141ce83e7239e0e6c1f88717015208bc57881f9028203a404083e31bc648cc916840722a21d8c38288f720e223c2117c141077203a4040847104c2096c15882a503ee108c42585df045e10d41d78e62886b13c421a8908845f2a241178a8c886b2aec482873f086a162a211c1410102212c2ef88ff090a298c21186190ec623d2242c8ff1e0a3c3c20285b10f2d108e23884f114c62aec30c876305d5100669b8bc71bfe1bec708431994b60c621c6c74315210a161cd839d006604d409d83e307ce07340918471092e09b4132809b0186236427582f9071a146420084230c0202e41424423871a0f9c09d839d0066125c09a826d11b2030c1f181cd0a3211c404d839b04ca13ac17c840108460b9409180b902b2121455b887f084e0a12242c7731abd108e1cd826509d6048c05c911b0c020a162428f7b250208ac1424401887e111c20085d3084604bc2a984510afa1eb21c6c39d0066125c13680c308e204ec1f181cd024602e415d83b501ba1a74022838c892f04d48e787e102e2030c46c825b053e07dc1f382ad073a00cc09d8497055a0a7c0fb813b05ca212c748879e8fc30f9c8e782ad053e07dc1ce8033026a04ec05c87e102e2030c46c825b092f212c2ef82770bf20c7c24b484b88e210fc22383fb109520ee3df823717011f867128cd11c4e38743f08bce8a8711c4166820714aa150a343c9f113e90a16893866d0cd24a0431f868700020a1428e8c02890b12146a6482f9cca14747334407839a044c80880951226081c8eb407b80f6101c957481d8bae2d1a3edcbd507822f3a200c401087d1e9e1d68146892f3594405438d892e0e343d385268f8f0ed415c47ad8ba6173495747a793862e023c7c93d1e351a5e6f28ded07823782345ce2b1c7a28b469f45c79bea0ce466441d3974a2f745de81d3176508b61168a0e880f101c1b945c398ea0f7a2c5c6190ec5161628e894e8a97409c296c52d1cda123c735452d890e122473745078416120a282cb97173d13d645283811cad13c646e883a814b171c05244d18d3a42d222bc325123d031e34e80c688a7158c4304425905e45a44584423882239a4639441f8bb2380c32a441980da3d9a20bcdab00ce3172205c33d103d0efe296915a86b30e0c1bc8cfa86332fa45f0838116cd0b8e0ff9032852b215c214885c847b128c24141a58936162a0c5c33b067a39220b5c3bf1be5052e3ce81e6826f1124226844f138902965228c0080ff01fc05284f7165e1e8a052c0a516be01fa052c0a5026e0182052c07f014a0f9c14a40a5826e13c403f849b09be11c407b80a505622bc414a861f0ad615441f0850507aa3d2c1cc80ad029603f407a8e21084a05ac2058eb71f8216d20b5c17b0f261bfa0a5d1c51f8a098c12781a4814b04dc07b84f10a2e01fc24d854509be11c414a861f0ad615441f0850507aa16641cc80a5084a08f41598af1015a0ed40b5818b030a102c0d985b5051a20cc50584290295062e159842501ee137c209818b012e05f404f87930dde20dc50581c50295062e26f80431a8206cc171814a82d72bc42cc889d084a03dc0fc84df0826062c3bc8319012e05f404f87930dde05ac4b38bf3097e170a0b5c1c502d50c6615980f703f2137c0218d411a6606cc5f9816b05c70a3c719423d84ba098422b414b906628f450540a58b3207e42a284df111202941598af1076a08f40a5828d106631dc51e8a7a8297111c539814a847b22243db8eb314d60a340b540a5888e126c26f847104ba0a9c13081f505c602940d285b5047a0c642018a4911e622ea11ec447034a0c64524823d046a) (q (ReplayFast.packedGroup 6 0x35601e80971c421dba03dc2a505560144158841904b60984238803d01f601ec0988281112a168c06a8e4717ba08cc6b1851d1c89035606a85ad17ae38fc1198d6309c2008a2d6c5b9078e389a06acc5701aa08cc3ed45a38902315c34b40fb80a2106471080fa88c700bc2314131826202cc03a441988320aac71080f68833096c20c8fc489cb237457e44b382b203fa240c5bd1bda379c2dc8dea881b094413885fd204607bc3a542df807e0af214dce611cde0f14675429587720912018c0670062033c0af8b3b0c85088e10784751ba90506882880c827316ec30a413384fe223207dc0fb03ee0ac402085ad049e094412d807b05560a940ec846d1c2a0074074813301ea1d3c012911f02722fcc30c90750cee24da09ccbbd1a6635e410e82951cb904ce1408bbd1a6635e410e88c081f707dc15880410b5a093c03d82ab054a07642368e150e6e03ec1588041055603d426086f481f70a0411180d5906e0a0c6b1407b83b20aac072813304a607dc1588041054a01ec616825123d203ec241825d0e7e12cc099804105560ac48e28c2d23d201fc39f86ef01fe035c06a826f07be1392099c041238a01fc3d040fb8b460a6c20085d904ba220203dc6eb23d22b8a03ad0171e9d014609c813302b203ec07c82b105560a941f382df0f4a06c40a0847100fe01d4513889307c603a4028820700f617c42fb85fd0e7e3d3c6b88281081a1a5a03dc15901f603e415882ab054a04cc09c83e705be01fc3d2807b036105c6544823504662f6203dc159073e395471b86790a2a094c463817100f50b7e03f8f3f20f6488c16f8399088e395413484eb0e9224247a7901503822a2203ac5e100ea09a20e0c1c1064a12022d3c07f0fe9120624088c302b220ac43344818b4e1d0c17b90f1060a3d0c30981c1090204141728fa88e871d0c0e0832504fa219c1ce827f10d9169e0e083250f6a1fb46bb85a710ce495440c45a7873a21b403085a68f6b01fc3f68d77255209740308af10e8515ae23885570c361fd427c84f30b2d07063f68d77038224644158843073a21b4408856b060a169a2b5c4710fda35dc27981c1123213e42b5861b0aae20ac421812f16463e743da41c19056210c1ce886d02b2227c0e08914905720643f68ff51aed2066141886c838307042d3c27f0e8507060f682f30c32169c0e090f110822442408c5570c36299a401c15900451fb619591ec8fc30024029864c8f87056409c81331ca91bce05c869d008a4772354d10921d20d4484686f321950c7e3f0831f0d5230da18fcddd063e14746ef87e10a2e02e412f87c2863f0c7c6968ddd1b9e1e245dd47e1863e34b46ee8bbb0df6373a3e9c04923711e2624682310f111e76246879d1c751ebe2468231009213323d6c2fb1529023e1a5808f0d7d1e7e0ec81f703ea094414d879a863f0c7c6de832f1b811aa605f8bba863f0c7c340c49700650c7e6e682ab197a370418f8c3702be377c24888eb197a285c0348067079237446cd8cb51bb619161fb9116863f377418f8dcc89d343a479c90ca863f377c28e8bbb007e0aac65e802b1b820764231838306f2376c6e883af00e6238c0f6825b063e13a4050817702fa20144d781b111aa0fdc65a44e9873a0a4404e87e91215118e28e84871006118c274408f80ce19fc322872b18da023c19482888c2b424418586810d520cb22d2c039006a308213dcb4f003e1b4a135c5a51fa503f623886eb06e9039607280fd04d60adc2e685d30aa60acc0fb871708e209ec228848313423e8412987c284f7039438b87f507d203f413582b70b9a174c15981f503ee11c433a837510460f64129827a84d70184072843b01fa1c5c3fa861503c2447415e85530ba617341f4879f0f5a11c433a882304a609ac26e8c2f1e1d1eb6415801b20860a723b1c3e90ec61cda30ac0e50876481c07e87ad0f5e0a9c30a47af81fa1c5c3fa873f07d20f7c23885f319111eb6072843b00c21c5c3fa87950e6d1e7e1f487638af619d41ba4615990634c41e18d3481cb1c5c07e80e5058e177c281c55b0aa616ba072c71724aa03f47b78189073e039412d8f5c81cb03f40c48097013e1c5c80587f501ca1cdc72d82070ddd039607e82b31ede0e7c0c48097013e1c5c2ef855b0aa64a0c80587f508e2185455d80e5004a0994281820b1ec5039607292368c2b03f47b7802281fb1c5c07e80f50f3e177c88182b10c2a027471080f70ec60e7a30ac7170c2a1e7e38b9255134211c407e80f5073e02c438b817f04da09a415891930fa5197e30d865f18e11e5e6fc85de8f07464c92947798cf249541cf477384de09923b1c47101620e5c92c82648e7f17c476d4717934201fa34dc493114d198e0f6873686b3462c1ac8ce706fa338a315ccb306f232c2313c285036118562ef82b104d9180613782408b17035446c457d80fe177a2a1c069142d14e607e80428a5b01fc1364145828a3dc228cc17f1b5d070630c81c1124a1cd41e28782849b132412644f1838e06fc46844e5839e198a1ebc48f0d1a1a3c344872b08d21ce42728321896a1532106c39d041a0c8442d420d8afe0e7442b907b09e208341728e071f2a0a34427847b07ad0836278839d0afe41ec92a8295041a280c3bc44f1873a15fc42885fb073a215c213857f1e7e3e8430e87791182469c1064321873a) (ReplayFast.packedGroup 6 0x132431190a307ee11e446a90cd076e18f456580e30361188e15682ab03aa051c2dd848f19e21efc254851d1dd50d0615582ad028e096c1e784f503aa123c64f84c906160e946708ce5068212a43df44f583aa16ec26f85df0f02310427a8ce7193e0c2c4c88427133913d61e38ca7061607b44a48d0b046e2e0a1e7c2ad05560a7c65881d5196a0f1c1d28cb6828f0ab415581d5053e051c66d8cd116f232bc29581d7079e132412d8c9c879f0cec24782370a3a334c254902d0841051e1558cd10556304c0a38c9d00ce2de415681d5091e0e1c05f8b32828f0aac6098b7919a20e1c15682ab03aa123c05f8147016a33520a3c3c719b2136c03e8aeb0782335a075cb8718160f345f440cd832a1c0c32b892881970bec010405983da29ca013c66b1129005627a83790702316c02c809b00b2009c259849309ea0de40f586690e56005473684c71c4a46bc28b8b6c802b13d41bc84b303c20efc27a8379002a397c259869700b200f46748be7004e124c0f584c70cd21cac33286c7019603342238763087e16dc2ad855300d6051c34d8da9034e197c28b87d0819b19940e8815d01d64aaa00ac4f506f212cc02c803d19d22f9c00a8027092607ac06686650c4a074419f862321c9033600480cf1b920a8c8648df68197026c02cc0590966124c27a837917ce00b40f586690e5619b431f86650d8e1a5c0658be7005a078405c83bf00ba012472740cb814201943b140598966124c27a837917ce00b40f586770d2e0df40bf8ce917ce0574114866d0c7e19940168e6d160e0744075864d2556002406580cd079e016437480c1017a18ca075c625067e048c09280eb1bee164c1f4862387a6393c024862306b60d3a33bc4f506f21a5c25986770e8633a23b1c4c7088e10fc2db83eb09ce0d4c28b87c88e87124c2638f8b0e86111c21f85b707d61ae433286690d8e1cac27385170ec60e7c050838f00ca0d4a3b1cbe703c2031406183bf01be11c4379474397ce131c7128f250cd21cac8d78517013a2db233bc6770d2d162e2c591968e7f3da4050469789ea0de41be8e64896713d41bc837d1cca13d41c083791a9e316c01f869719d205fc028858b09651c3e21d92068d2f13d41bc838118b6389434b82ad1c4a096c6d48e6d05160a7c6e4428b819e14ac1454697865e37da27ac69718d6137c27a46d38ba6111a34bc6970246395c1c18e8f0d1633f401c873f02ba1c3c6b0887d0cda193c1e680ef1d2e0f0c06486d28e1f395c3458cfd0e1e3a5c24f83e307ce0f0c745901f12e2426a39fce5707063a3c34b81590d1633f4877873f07861b4e745853521c51a5e72b83831d1e137c36986970ef2111a39fc3cd1d2d1a5e72b83831d1e05f40ae868b19fa00e426f873f1d2e2fd41e186971d1614d43a18d6110fa199433686250c9e1d8c1f48f410b260324704812501dd1d8e74b874307a639cc77d87731b291d0e71882ad065e382239fce5707063a3c387c68b079a33f2369ce5707063a3c3458cfd018a030c34bc3cd07863a5c745853509ca3062345c03d0cef05fc33b80ff0b17035c2c590ee8cef05fc01e87c28cbf0774375465589224a9a210c48b21d10516210814483170cfc0c540ad873a02b22b2c4490ac90d16243834483971b840e5464383be29da307c4710f8117d617689888b6316c470b45d588e219522e7cb05124114960ee879a8a330f6486644f78bae3362271c3050fe913561ce826d015a098a220c07f0a490b062938519174d02a608e80a8815b2684056815903ba197c27c82c11646183c22091ad09ee10fc1f483ab192d0b0612f90b50cbe097432184f9015a056426a81dd04e20e6c1c6803322f231c42fa84b90b9e175422882c109c60fa22fac1dd0bea1cda32fc03304ba091412789a10172111c5788a7311fe1a2a321c0ad052905960b28a1b187e057c664460f815614f2056c15904ba00cc122825f09aa3ab48fb838d0b960e6c05685d10c1e1d8c25c460f89aa155c8fb44f7806620721c6c4f700660e322fbc90310e62dba1c6c06108e201fc0ac871709ee13e427992bf06fe197c3da890315120e322f0c0ab0b5d0e9e30b860d137d0e9685183f708f223541db8acb01bd07565c48cf91a26075468a8ced074a08be017851d1b022d2c2de41d59a260754648807f017217845c441d5874a00cc5c48ccf046633b40178d1304c209746108cad017e075403385a506f60e146808d0f19f2459c11783d301920e9c1d98d088b4b122c2d245e18df633e21d2cb89092e34541d28c211a26239c67c45d9870e118a2d2cf75000e2cca1d2c3a51a02125c68a8b891a2633b41bc8462874b125c68a85a51922096c65684c903aa01cc6898487171208dc28b8ced0676118c1c18d0f19f243a42de84a90e360e3c387862506de42341fb83a51a11169668985a51711052e01d848d0456052a2dec48b046e45fc1a845a58a2e1e2467c41bd8462012401684cd03ce47745738789037a199430790d92391023e2d28387011d16e626983f715d646ec00f83b70da611bc2ea8523212d16b602490ab21190e5e716910d072e17dc91845a3a14e0134027845489cb14d414244198c7a170a135c935072d03560bf85de80f7143c135405183da11c415581f7054a01ec06a825b00a2098401e83a3238a1392098c2f311f903ee2d889872439))) (q (q (ReplayFast.packedGroup 6 0x541c183cf1d4d0dbe156808f011a0934340800305560e740ac83b9013a02541b78e6d002a0e0c75388e305220ebc402436f846e147447d80ed11650936046825b011a0ab414f83b7011e0224075836f01860e740f69013049a08dc2c2424d9cda36dc1268e970b6207021b7c1ed10a208dc7368db70616093443385b11d2d02360758089011e1a0400182ad0a9600ac1b7815f07ae0e1c046871c87af39b44738e5286df31f46c08c6681d7022404783b70d020ab405f836f18be124463e851d08c6171463380eb0b7a4944619436f84b6023c04483b7055a0aac1b78e6d1b6e093474b880b079f0e9432c424da18a19ec126436f8a3a023c11b8681055a152c05c825b007e0224001802b076e033c0ec83cf1b5a118c1c1837906de36cc6d890e900e60ebc391822f0142238c0f688050c9e41ec0ae83a5135e03bc0919236879f152c075836f9ca6118c1c183791d0639d41d283c31cf903ae264830b0a3a08dc874871b1da20922044c089055a1a047238e29055603ac1c3838306f231447208e35074a337a075c089055a391471486811c8e118c047408980060f347128003011e03ac1b783cd01110896112878c86df1a041b740eb8d0203ac1b7c003079a389a075c48f076e14ac00183cd01d61324712808f076e075c11b851d08163872075cc4704b6367a047c681011e0ab415580ea811f0ab40478bdd00060f345e7408f876e1a0400183d7011e16ec1e6836f16ce057c30a83cb175e2f94322831906822f821b7c003011e0edc1e683d706de058c5f2825b175e0a2c1d28be086df023c2dd83b700060f3412d8baf065b0c2c1ab408f87ae000c14f82ad0556023c1e7803f17d600e4248832d02ba058c602825b176213241b791a50ece1aec35f85b71da21cac876921917f10dbe1bc8bf900e60fdc1b7839b01410cb65f584910792301421191a50d8a1aac1f9832d24962472211c379074a2fe21f9c90703da268403e8940811f2dc40af8beb011e2ec424883870792285c60280690c8a2fe21ebc2ad05562e021e7c3b7055a0c2c12d8bb083f70124256821d03f50ede14f82ad0d02000c1db83f31b950ede14f82ad063e000c1db829f055a0c7c00183cf079a2ed21e7c29f055a0c7c1eb85bb091e0f3c34080030556108c22f857f052214741e28dc508c230d426580bf10ee49543ec44618a3a08dc12d83a50dce139c394862921d2370a22fc29f055a0c7c1eb85bb091e08dc28e845f0e421c7c399872b0a9a119c8d7442380060a7c15683f3879a0c7a1ebc29f055a0c7c00183cd1b7d0f3e156829f063e000c1e783cd1b8d0f3e14f82ad063e0f2c00143b7879a37221abd0f51eb50d0626380691e421cc441c424d861601ac126408991ce3872007c6510c9203bc007805301110c3e71e8ea70b763a9213dc0ed0ef5023e248808e827339446d0813918a5051e13e8a0680fb09f443340038d02000a002c0490845000e15682ab03aa000c14f800519d60f1c68683c10b1e1654683814700fa33fc26c90a280fb344466e8cbb04b601f20a3cd11170e08dc6758c1f017e169440a808b87ee46ec13d4005800a0aac00186811a22337414f8cbb055a0754675825b00fa33fc1e083c71a0e0e94686407d99560c2c0ea84890a5614242548cf6800b0ab415581d500061a046888489170e307c0148237017e0a4467b80490fa6453431b85170c4a1bf41cf4003855a0aac0ea848f028e16ec1878005070e00d40018e0b08c1000e18782ad055607540a385bb011600141e08035070e000c1ab848f0ece0d2c26284c90d761b1436086bd0c4a190439986290a9a01f46508ca916ea12ec35485a480fb0ab4155807d0a3a1efc5758abe800b0aac14f8005181e0c3c00182ad03aa051c2dd8341181a1324311830b079e0e0c33886a718360cb41a2c3f7167d0d061558005061e000c15681d5222e19c41e383f718350c8613f8952861f0c3c155800518290c3e1558ce916f6239c670408b855a0aac0ea829f0a5632c423382ad0556075424781470b760a7c002852b181e23ac276872f006a42f2001c2ab09be001440982ad03aa051c2dd800308260f1c0c485df1a5e246a001c2ab09be0014409800319c633f42318b7e80070aac26f800510260ab40ea81470b76123c26384ed0e5e191c0018c1500d2022c5bd4003855a0aac0ea81470b76137c0028813098e000c01a876680070ab415581d5091e051c2dd84c709da1c9c3639209000a0a7c60780031839022e014808a800b0d0415682ab03aa051c14f8005002a18ac12d852b0b76123c1878ce3193e1b9c18583cf0a121c9c39c8321235d0c3e1bc8ca309920f3c39382898a3a46ba002c3b708260d0415682ab03aa051c2dd848f053e096c27a80050512188c3938ed10e1632ca002ca571936328c64f8003867614ac0eb85bb091e131c70f83d71dd21c9c39684a5094e1b1c399854d0782160425b84b5068a000c002836522de0c3c37c83f28c4716ec24784c905121c9c1e7ced10d120f3a27accb919fa32a4185867c879f14ac3a643b7855a0d04155814709be177c0ea85bb06b207b44a9827f09be0d640ea85bb09be177c4df839d10f607b413e895286830aac156814704b60f3c27a81d506820f041db83a519490ede15682ab03aa0d041e0833b00e6051c12d83cf09ea14ac0eb803f03b2) (ReplayFast.packedGroup 6 0x70203ec2890516075c1ce927b0c3a17bc13e887b2572210c8d4847b00f90a2e145861d0be2075c2bf894d12a60aac4818a0305350aae4a6861d12a617bc80a91a9053711ec4a0428b8c3a0e740eb857f12120a2c30e839d24f6071c13e887b21f6217a145c57f121221444a689531266071487d4289873a01fc7d04227849a0a24218822685130a2447a424d936e2532113c321137d089648c898f1f9227020ebc1d712a2089413e8878844b075c4a8839d04fe26f20ebc1d7044a0e7411389a1049a26dc144827f05de26fc3b591a0851309fc48b424d82b20e74124c27f11a5089e1128159115a02ac80988f5036a254c4a68431044e3c0c07687030cae3e3c4a0901505ca48045b742278156404c7d68fc1048e20f2112c023041b01fc08441d783ae401c0eb820d00463eb4056824702b202ac7fc90130bee0704112894f115a23d44a08617036a050c19b86af0d3e0c5c2cc87ea844b3fe405590130382086e0b880030fad075e28581d7041b26f413f895083af0e34289850f0bf215520c5c39d00fe41ea0a8cfbd1fd9051e8b68b8481d70f8c1da40e781d634840a38bab0436039a0a3cd21046a039a075cd210466039e001911e804b03ac15d400f99a22de4238800f028e05446428cdd19b617646098463070633641bc8cd5075e00fc03980a102ee096c0f691cd0b46009446f83f704ee3d740d5837101ce11cc147820e82a3336c0f08ba3001e33745208ef119a5051e05c8b7919a2336c017800f19ba3604669400f99a21a040078cbf044e32141308c1316f208cc05f85a519b5003e03f80b9073a2de40a38c1309aa00a424e8cd30092054402e86410e4a33443408b6119b60e1465f9097091613dc00781d482a308cc0198cbe828f01fc05c8b7904c23344642822909321a048988cbf05de0bcc0168cd3229e336a057c24f04ee09cc10085f9015e29bc1914139849e0c740d38074815f11c412780af0646098c0a881ef004a08043af40eb80060ada060cff31f41023e2eb8b5e80cf019c2d6408d89aa14b2044c5630b0d01be395865480d7033c07740318b9a174c228400f8b0608e4884400d935a1f4a001c003011a03b40ae808f001e022400685bb00d600c401f8681055a07b428e8237016a0284037806d0cc222cc3c188b6816b0e740ac88b2811b0234001800f076e022400683cd079602d46d3808d0006003c1e2808f076e14ac006806b079a3694247803103ae147411b83a51b42062c373881e816b16ec196408d84b600c2035c06b001e003401883b7000602347ad868d0cfe096c6d484c9049102360188089076e0c2c12d8da8801b003c00183cd001901ae00783cd0005003634082ad0a9600c41db800f0a56075c00182ab1cd601ac7ad86910d1e201c14d800d011a01cc5758e51098a12a419e8468811b000c047802b076e033c0eb86811cb20cfc31780491ca1003615582ad0d020a6c0078003100e0edc0358f5b0d221b3c047800d1ca212a41a885dd098a0d748518e5880d702241db86810616096c6d5405389d63962018c6810062000c1db808f0112003c15683cd053e0aac7288053079a201c14d808d1cd600ac06781d7067a16b41e9806a811b105c03486451cb101ae14d88071ca239ac0af802b0b3601ac14883e902461ff407792230f9e192a035ce6b1ca212a4024833d0afe16542c7880501163964242827100d2362c31787230449014e1e68c5c8063022400785bb055a0edc00182ab0062014c0af861500d60f347c5880b1b52191472b4053879a316a018c089001e16ec34082ad0a960edc0478003055600c402983cd186202341858c55079619c41ab834518b102361458c3080a716ec01580cf02be0f1430a83cd079636946d380531b4601ae1c0834080a714ac0eb83f70272014c1e983b30762007c23c837280a712a419e85ad211a0194364871106e500c60448681011e000c018815f03da147405f8237041a0f5c4d088fa806302240078681055a152c1db852b0006075c15583cb079a19c462c864518aa0cfc26380310e261cac14440318952314a007c0890006023c1db80cf03ae1a04156808d00a600c47558c7f02be39bc00783c907863aa4751805987ee10fa007ce6f067631fc0158e990b8a01a400786c515f100c60468681055a014c15581891cde000c0448c7f011e0edc2a583c31d4602fc737833b18fe01643228e871b72012401840599cde31fc74c85c50169014e0468089011e000c1db80cf03ae1a0414f82ad05ca0164029814704b636e4956830b03da39bc19d802b1d5608dc4a3884f07860f240608ea31d523a1c1d289431d321cd403585ac80a701640468681055a39bc19d80890006023c01583b7019e075c14f8305060e3aac1e183c91d463aa41d281cd1d32096c6dc830b00d602747968683046e18bc4558053109d01661568681011a0224047829f04b603ac0618eab255201d411b805881d702241db82ad011a1a0412d8db9061603ac01f808f053e0284037806d03da198487e853a828f0ab434082ab052103ae0468681055a000c1db808f0112058c754815d04b636e4185829f01d6111c40884c30c3a0aac0f681471d560a4411b884e81d7492c7be8442811b02340758003011e00ac34082ad0556152c126836f079e08dc28e8d810f7a0f5c11d8d9287af083442c43cf9cda)) (q (ReplayFast.packedGroup 6 0x1241a786250d7600a458782dd8922441a165c44f089a470a164cb0f143a124c15c8b24858b0de490442bb889e112c263837906be1b1c35d8b08857300ec227844d045201240f38aa5069d052e28e814a856f096c011838316a200fc03983af056e3eb405042b782fe07541d283c316890aae1cd807e85171dfc18c823905150a6e0ac839d05de0b9c45e428b8966063a12ac1ed04c90926238856904a2043c0d842279306205c2228a02844b1494184420d87e2300a0ffc749004507be1c3802283bb182483541d982860c520e0c1c102b201c4050825b0246489c2238af111fe093c5398bd71c7a34fc3d78e2a838303e40ee809f00e21d4a0dac2870a8a03a40124197813a065c0e08446832f06d40f6809d012a096c0fa81f703b207bc0ff850d032d07fe0ac81ff01561c1c616876483ff07640ff80250aa2065a0ffc2a721321e020f7c0030ae229440ebc2070e9507060da826100061fd20dac1d903ee096c00181f5012a07b40ac8737022226540cbc6eb1f5903ee12d81f503ee000c0ec828d01f5043675e8022820302b403f4023836a142c80381b50a160404011810d03fe162481f8ee10342062c4bf824103de096c152875a821b09240cb81f903820b940da850b073a043401183030882208430281c3066e1acc34c81d703863eba0ebc9b911a241744ba41c186620ccc011823b036a142c1ce810d060611047f98a7d038226ac23b898f064e27020e0c97b064e25ba0dac10d0202008c12489a103ae1f340df88830c2606d40f682f70646417428085f507de1a5407487050e8a0bf42a282410066009475789f904ca027c413817d0bbe26348a98a7c836b07e40cb40138026089a0cbd21b0045059e4c282fd050e15140124101820204360318022820307040868167041a0e7408083a7044a095414581b502860a6c4bd8979209a25cc2ce92b7089a158435a86af0336422434f819685370704106839d0202059c086822504aa0a2c0da83a700460a6c34f86af066e0b9415d429b841a008c0ff8b230bfa1c1c1238255073a04040b3810d03820894145814306220a1c17b82dc85170e9c01189171236240448c8911037e0b8c17991ef089a1584487905b0d5d0956106802304aa07fc3838b2305ee103212ac10d041a008c057896e844b04341068023044a02bc011884112dd089614581c1044a04340b3820d073a04041d3802304aa06fc19b89010d5e07fc54d869f06261c1a12ac28b038208940b38254851704340808023108225ea12ac143031a1ad411fc65b0a8d089601182e506361eaa0e0c10d041a0e7408083a702b2008c44f88d31172235c17181ff05fe232c38382cb089e13fc123824f118616747f6869f0d421abc2f6818d0ac20b9418d88cc821b08340ac810d113e06e408088d7073a059c1d38023015e230c0e08063059507061ce815911a60afc2b1878503821abc8f841c18d3e05647f682471eba3eb446584fd22e904360e0825300460834174839d02020e9c0df8167066e1acc34c8653021a041423881ed060a408c59181f904060b0c2ac8287057203a455341c185d208341ce8101074e06fc0b383370d661a6438381f905860a1c0118fad0a1e144c086847103da156423e4167841a008c05781c0821b0ba40df820d073a04041d383370d6a1abc384869f021a1c1c123824f02ce43dc1454167923227047f6898e821b0ba41068105073a04041d381bf066e1acc34c86b10e7a1ad432d86af03f2140416182c91232270414385e90ffe02ac03a898f0aca26e2080c20d02b2008c23880af038208940f692a9257e135412380ad03f20804040869d09c6040444f8501123104060ac82bf13460e7412a88d30596230c0dc91f10ac6050c35986b50d5e08fc34c865b0d3e040408682c502ce3efc466828701d2233c14cc3ad249d09560ac82bf13460e740da81050a0209544c78143047d09568f8831c847f1acc35786990d3e223c16442258046083405781c102b207b495492bf09aa02b40ff808109c6268c4b78901117225e40a181b923de1ad432d80ed02cd0836106837f0382008c0f6838d04da3da47e2823f001d0836112820d149a0a64124802306060c143e6829b10be21e419582550a010a6e106802304920c0c3e681ed060a089415582830ed60a6a11fc20d0532008c1248303056d089612482f700450836011919103ae08344d182251fea1eda112c02303da03041068517047e3fd4112423f83ae03040e08023065a23443be823f12e90cb606081c103ae142c28b832d217220d44618fc9200e235a196c89f05e6424a0a8c7030cae1c0434f81510e75030603f80c086470aac42f42ff80460bfc12443218aa6156c24140af815611c4057431d92ee14044de42bba05207fc2068b22856f03b43e642ab850625da14dc77d13790a6648b82831085092601182490489089643c822513710a2e4c589151fda26ea126c1c90f7509260f68022844f007c3ea41d7a39e008a03ec8970de9008e03e880303ae15fc481807d049a42dc03e81d70afe008c26f807f071a02ac809828b1f86089c3b58b01049a13c427e84bb0a3d008e124807d004609a2124c07d03ae0a6c7ae8265073e093401f80ab012a0a2c383807503f20a6415582b722aa092215bc27f12ed0aae0eb843511590a6e03e8023849e008c145c0ab2026) (ReplayFast.packedGroup 6 0x10ec0e68263a49229e20e6c3370019060e2278449134a112c4e5814f00ce08f40c18497073d0406224844f034a01dc00689a506f60e1c1318b31092e023a033c1a500ee0034227844900ce0bfc1bd838704c62cc415485d71572111c0e68ae505c6264c080830b15550bfe2278449134a0b8e033867884c7069403b837b070a2caa08ac1a500ee0dec1c3807f1661034e879837080cf019c069823d089e112408a89a4833300342a2844f0326178c22483e307c2236c44d89ce822b019c069823d05fe0b8c006844b08920e4c1ca811503323d5c82c898083330bfc074800d0a8a17ac0c981990bc611244ba90591dca100c20283d50fee0b944dc90d711a104561ca839300ce034c11e800d022a3d5c201840501d200342a281930bc611241ea87f71372226c468411580ce034c11e82ff01d200342a281930bc6112408a83df0ade26e444d83e311a1045603380d3047a112407482ff001a15140c985e3022a234444d83e11371034e00682ab01a5061e24d85d10a4613ea069c4eb0562098a033c8c700ce0e541c9832d01d21fdc18a818701a50c5600685450896064c2f18449136223444ba83fd11360f544dc40d3801a10bc17181a5062a01da033c00d085e0b8c03b81a5006a0cec227844d089213ac40489a5070e061c5908b4115822ac45aa8a1901a6019a19bc4d3092e47da196c00d085e0cb482c8136865b0034217905905c6069403b844d08920e6c4d4807f062b0e1c5908b4115820c460d186e50d920252171c2a9001908f60d28077070e0e145a64085810a22120d2c1a514c22bdc5008095160e1b44320866f0f2229045628003150506960d280768397126c24b8ede834b2bdc58390a50d961b5c0d28afb0c4a1c6c2548a01030e3bd45854187801a134c24b8b5f055601fc1b6837102b2061c8e241a5889e48441b18aa902022c2a04ad0a50596285203bca33148e0034011807714960e0c5218a3713de0b2c366862d0396288404a8a3f055228ac0d1c52f01a60ea203bc023001a126c0e58a21069201dc5af8a470a42148c0d18471034a0ac42bf858d144a1da4267823c80ef003424d81cb1442175c2e585d1148611c41bb83bb147628fc2699005218e3d5c4118511080a01dc1b887f7081203948e242c986ee008a0e5c1cb14860f2451941cb94660f0c51f8a47012b003429a8a37214a1b2c36b802914960b1451d88bf07ee433400f843d07b2174c5a740298a6a175c5af90d1146a14841ea400d839600340148095062a0c441648a3316162c0c1e583bd14c22bfc0288a8305c6199479242e38c4a1b1c1718afb06fa4822171c0db0746106c57b82e315410b261888315012a072c0068029078e0b245a68a4300a22a4c79286650c4a0b2c58d432394ea014454b4315812a0c5419181cb1466298406180c502b2404c6d7432382b2072c01483c707820b245218b39007a030c80991e8863b0e0c0114315812a00a418a83cb16050c5601480e905910c4604a800d1402008c508838314310256014800d062a2c2c188809515c216ec238868b14c2113c225844d0892027404b809f063a27444f089db0c7a11541e280b1075a2bfa18ec00d0896112421d88850f060a0c4ee4095862a0c443458a6100520034585848f012a00fc5008a83088e16dc18e86690e560f1457f83a515f6131c273851d160d0c7601482290f61025622385b7062a0c443458a6100520034585848f089e112c18e8afb098e0c8c032806d06a61b6c363866f0e4e025435c84e71506145c90987d0864710fc18a83110d16298401480a1018a030c1e28aff07f6189c1d5839b026d0c7618a83110d16298401483a5078a2bfa18ac3110d160c4418a802907820c741e683a514d90c760148495001a0f3418dc9f314f229a4165837906c10c5601483cd14c90c4e017803913e50c460e58a3303960c4451f83c100510c460e58313062228ea189c1cb145e112c22483f70c8a284c5148c4114560c2c4cb43118396003452584c706f20b1436387270396003452580291e4228ba17fc44d089226a2171c44f089a44fa0e5c00d03962c2c57b8b0711ce28020e5c2e3039600a424a847f001a0bfc59883cd078e29e45a680db07ee0ecc46a843d087e0f6c3cb42ff892a11fc01a838705ba1aec31290a516260bfc1e38b1a85ff112c22483f713610b8e01a800d163e2d5450a82dd1dde0b2a0e5c029006a0f040068b4105ba1aec3128b17214a2cf2006c68100520b8c00681ca85d3135403f41cb958a0cbc570400d878e0ba45218023078e0f0459c82c901b60dec595800d0a42148c0e5400d963600cc56a8a11046602fc00682ca85d30f041748a3f0b7228ec0808a2924221b543648a37214a291a174c3c105d2008c1bd8101155a16e455542e987820ba457485b900460dec57242e9848e0f041e6826300fe0e74019802306f60ba41978ad085d3056423885b914d2010406d91e9014e404a171c07f04c2125c2278449052a0e6c4e6827f12a90b261e383cd14e100a650e8b2516b200a454e90a5237a1b42014c02916ba125c0148b5d093a113c225844904ba01fc1558af3139644944c982c9212e061c22b42c980522d741308a4f00462cd41bd8b0e856f0de490486d90ca900a65928a1d05922a74227844d00920d3c36586d70052293c58782c5056e2cd2014c44f089a)))) (q (q (q (ReplayFast.packedGroup 6 0x38cc0a4811701ea0a3c04240f185e20bcc45b40db9176282a06ac10722c903462e685d306e9032e14381d8815b02b47d640a7892e042204ac20714a1024e1ba875d169d0216102802480ef00b49054043813e010a036c4eb1ecd019e55d8022809b0b5c258820f003618ea019c4710dd5001e003819a801b268403f800d00660394026806d00cd0136238800d04da027c01980e51ed2043c22a817f0f51003601980e5001a11c415887708067003415680330812268492a87a2806700cc204826d02fa027c1328f69001a268401885a304de140c026406d84da099488192531342072407882c7030a053c88b87d080cf440c9298066806700342a9855b055e0b1c29e8409000609b404f800d055e4a0c16382650ab6154c2388033049a094c28340338ab6155c2a9850304490036019800d134201b403b80170bbd01de21d81ac80db26841cf406793421e8a006c9a100fe003430d81f10baa464c00684710406107a02ec4b90045013613787e6801b11c4006803597820392006c00d00671c5c3c1400d80660034001826c801b027c4d0800d00fe1e0a006c04d004a01740be8177006a000c00689a10066099488e806700ee1fa42d4806d1ba901de01a805d134200cc0018265012e11c44d7845500db09bc3d1406788ea0a5c40082490611017601a84090bbd01364d0805c806b00344d0803500a205fc07a80d5056a3e6c63785db0c3a005a01ac2bd04c2464c12d82770f520392006c471001a00d4033804d004a0a3c2b4404d80da05fc518878b009a1d2a033c00d08e21d3c17d82f9001a06840d38025030a10ec3ca4035801a06ac0d081a7007a00fc29f80251a32061415e82d10e1e032c91b400d806a003401e82de801b11c400680350292019c03b811f010a05fc01283e905b2087a042c11f0f16087c1f4407788aa06c42ef81791b19019e089824c806b268401a805d80fe035201ac9a1004a0b3c22a857c801b046c22a87170bbd001e01a8af7006a00340338007055e2992003c03507862c5c00383c91635001e01a800d0a6a019c2c9805d150e001c86883a516420aec589406780ba00d45438b1f000e0034564806716361a2c53283c30ada2c5c3328029074a1b1c03b4067806a025401a800d01262c7c042805d150e08c400390c700ce24bc1c1807f1641024e01a83bb162d01de58982c51641017601a8af701260174053800d006a001c53283c3162e0e940148b1300ee2c82053c035163600d402e809587922992049c035163d021601a8a0480ef147415b406781b600f40ac91e908e205cc0bc8093014e04740d8405d8562003201ac03500ba2bfc0338a8f09320ae45064067806a01740338b41141a0b2c312871b23c22cf2033c261000d017602e8a0105961b4431a86cb0dae019c58586250e3647845834067801a14d4003825f155207ec9088aa115f6076c85484d323a6100c0c3845080bb019c0068077012a285436886410cde01748938ad7055a2a5a03bc067001a285403b8ad7055a08a454b40778466285202ec049005e001c02e8a7f224e02e4191406780ee4294368866f001a021403389f7055e271c4fe408580ee429436586d70da219bc00680071482021452983c915260e940148a8b058a2a62042d0a50da219bc52080770046001c3458a9307060ddc54c8a8b0556434a03bd0a50da21904245800d089a0ab4158831300ce01dc52e877504720bcc8654077a14a1b2c36b86d10c820034003879107922b541d28029159a0b1456d4067a14a1b2c36b800d000e27cc1e48a11074a00a450482c5143100d601a806714c20c4455a80d1089e113403b8a83010a00dc0f586650c4a1b8c1d48465140201241aa4085891a2c1a03bc2a70019019e01a806703461b9436482cb1401019e00682a9156900d61dd83c307420c44003803505961b44337806700ee296453881df010a00fc5208a52810b0b2c31286bb15f2122c003844f0892021482c8115026e04040cc897c826f00342a2844b0326178c224898107c60f84470889b13bd0456165862509521c6c00684470bae3bd453c410184b205f41cb8d1700e618f2042c007001a112c2268449026e274c1cc839b011e276453c831b09c201cc4ed8b15014101de003800d0d160aa455e4067800e29d43458b48806b001c4f9868b1421001e2258449000e00d4491844f139601dc1cd8085136100d601a8007001a113c22684490202019c3fc89a9134a045429a83f9088e1b4c1ec8375247e1c5208ac449089a26a41f188d120b225d400685450bc60f8485f89b880cf01dc08081a5070e00d4033811502c229e40af8aee82c3072c006411580ee06941bd806714d2057c5724101800e113c224891f02020e6c422410180ee06942248007122a0e1c01a80670172045403f83f704c500d601a81590736001c03381a500ee113c224891f134a236c1c280ed14e100d60808007089201fc11e80351229040603b81ef034900d6033807714f205845a6400780ce062408082ab0202019c0d28077001a112c22684490736001c4e989b1070e045453c8393087a17342e9837507b24922003c1010736001c08a8022800f05740338077034a00d4227844d07ee060c248838705ba1aec3128a17000e0d3c53283c3162d060e03382628203019c0d28077089e112c22489cb020226941c3818307ee) (ReplayFast.packedGroup 6 0x294205ac0cd064e251406a88fb016a01fc09c8ff10fbe0a4c0fa856881ab033419580bb116603b4007815d01aa25140208a230271035606680bb116646fc08f860d02ba4714616843701da085c6b1804114a103364b5800d11f602ec45980b510b2258c6c48129128a0b941038d62817702ec47d896301aa257c20a80b510b207140e480f9019a25ac1f3811f08b211ec2a48705128a1d1c64c82fd01f624ea066c0bb0199035605d88fb12c603e40e4800d12d6053c0c0842908e22b746cb809f128a043c19381b1212602cc17286ec817702d442c815d033202ec4a2814312c60ffc91980d4817702ec4ac837f12d6258c5ad819c833302ec4ac896308560664180893b1f2e1c1437882e1033b2b744af4199928a258c05a8859060e3f242d3896a817706744b58963085605741f280bb22420dfc0cc40bb833a25ac0db896308563e5c38186570e021b7c34f861902ba02d442c82031dca25149198287028627940ec92571dfa3c6405d85e7048e18c47ae839112ad06de4b1842b016a0574172800300fe1f7c0cc419d92c63c0c38686b7033a0b940c6419d92c602d442c81b71f9225148b8893b07ca047c89090fa820f093c40b40d59e32253a066c00d11f502d64b180b502b2186406682e51ac6268447d8d891ee62514382870122e21bc437b80d512b1033605a81bf08e2253c0a2875911f606640769163019a31ec4b58081127606748ae40d5816a041c30c81591b1203547d4894512be16cc6b141879f223c247cb4011802200640eb4119a11e21f48418ce8813b000c04e826c816343943e340ad815a0e740ac8b5f0ba2172c23880b10eda21c42bb8602816302b41ce8b5f08e20564298854f0a6a02ac1f492370232067c10f40ad830e0e740589215015902c60c3840702b20e7405c84df093a091411783d307c202b44d084fd15e222242238179023e089c05880f10e6e12bc8a3854922e235942e44221946a0882117c40702b202b426083e8830f101c0c391ad0159089e7088bc71bfe46546fa422582b204bc613421f823a031a093c127017e3f748be417f8f7e149c9208c9282f329245698c2a828b1a1c0068bac81ab05142f280d482e70b945e0808481f70be407d92ba81eb08dc1158b9e81630e7405a88fb237e25aa04ec051012600f4050807f1ed1024e07c81730126029c1f44093812605cc07c83e8812702740b9859302f2014425080970b1e165401e82a108e205fc1cf80f51c4202c40498d710726103a049c93504d60c340494179813a01fa0b9c17902e611c42f9874f0361080e1018a02809b17c40264205802221ba03bc03b00ed01ee279807a83e306ac0f8405580aa1f820a9c1530f4d050623881408307000c0c141ff83561392095c159025507c60cf828483770bd4539416982d2342c67483bb1a0905a681883c92501047e4b280c1823e23f4102896d0182251c0b489690b3a0ca40dd81fe82d3047c47e80c1128e050c102896d0652182c1ce816910b50306102811f03e20e74060885a840b0dfc10242079e8e1a942bc8575088908164a8811f11fa10ac4a3820512d206ec22d87030cae081c2b989e4840f251c08f88fd02b2362445a42058f961c6480342038af2089a094c6191ee603b421581bb201a02fc09441699e32254208fc11f02d107fe4a881fb885a478a0b4c9a11125047e006896d023e25440b48777010a1f2c5e041698f96498c09c8ff1052602cc74f87f0823f0034172811f24c604e4127850b00064984149809f1cc504a638287030ca6195c094819502d103362158d27019a3e4a060c0b90182224a0f8c96911fa25b44b2828310b605640f884e11206458a0f8c96911fa25b44b2828310b6056419581b916023bb43bb8a3912c21cdc2d9894683bf2fac1bd8bf883bb0af40209244829b05341468f9e83b713840ee41a7834e099a0e6ca9f112a072c0e688fb050620fa0e6c437164d072e4278283128906b60d58854834f13ac0ff41a58932477a0d1c939127e3b9c4984041808200f41368041007a0ba20d0c61f073d066e820824f1bf506664b192332125064e2c885d32135061e0ac8471030e20741f4418789f213cc23883ec8307081c3cf416b8b8e0ce40b541038076040a0bbc039006e43020b0c3891e1e2aea0afc03721ce017a0a4ce210e9e09e20a3c0151d49038e071918681bb0af401280dd059e0a7209bcbad0ec1047e4b689650eee254208bc11709a1046e09f8278822b381c1788114800f050c00386a3062d01b60368fb8822b216c17388648227239c70d40d39982332c08d80d3199a0454608811300460dec66284d31d5a044c0698ccd0b72331a08dc11518222ddc28b80bf046e1fec6614115822a320c0698ccd16ee332c118849900fe02e48ef8cc2822b034c1308ccc81a738345bb8ccb01a61af431491e11985044e0898c111992008c1c28cc08227332466081131982332415590d305923312089c31d1999034e248834b02260754660838706f20e0c6088cc5199201cc47183af07aa330c5bb8ccb09be147411785bd24a60e3c06941138a8a3304663880f070e0de460883a519890426129860e82030e2c0a34085a2ee029c17280f705ca003439b8207041211c4042810104a228c458682b30e820a3c74f826c8203142c238827704ca06ac4ca8740810b081c23881f703ea)) (q (ReplayFast.packedGroup 6 0x2a4008800508e205642ab83e900c604bc4ea83210ab62094477873703ea0a9c04d89a10156026402e825b09b90266008815900c600142ab83e911de1cdc0fa839b08e20264057819f03fe13bc0b08022815f05640088063000a155c39b88d901fa008a055c8250ba610fc424815707ba0f64208924f06d5026e00289a102b20ac42c5826c800b026c07d8004813700440c78011000a1a042ef868b000a1a041484005815a0e6c002809b04d213ac086409b8022026c097825b1f590016056839b013600140318197011e02ac63485c50516160c08f40ab98d205aa04dc9a102b2077203ac4f92239018e0f68295002202b40f980110aa61782008c011134207b426a8023013602b413280c50186018c03a839b09d601841dc82af04821b7452480df088e051c1ac8081905e14749484011800a004403a80c11342056404088b701e242e487b8a730e0a04e432986990e8e0a34087893e8103004403a80c1134205640408a730656226417990f70e0a04e432986990e8e0a3408788f08103004403a80c11342056485c889922c60b9445480ab02da0202055c075002211ec0604081915642e4060406380220e7404b80af00220e7404b80751342056448580812126018c8c887b2810300441ce80971342242c03a8159209e42e40318f6c802302ac13f80750c3226840ac888901023eac84987010d3e0042055c27f13420e744858fc3049e143401981f7015a1f7a008c471042205641ce82e505362d5c17785710022228c47681170f5a168414382ea810309fc03a89a102b20e74040827f073a26840d48add121642dc03a408185de2d0c4514075817201d4070896680eb02e44d080e111f204840c686af0d3e1acc34c86b5065602c40ac888900ea1a0400187df12863fb412382690102076c4a64075817202ac32d81591162268447c80c71272032c14380751286050c2a340cb82b222c41618b2d03f2340c4a140c781721f144d088f9018e15c400881170b421eb44a580cb1285048605c89a101c223e419587c502b222c406382e501b615c400881170b421eb44a1828702862cb411f86a281c309fc05840c7816209fc4d080b10172031c0ac84af11f20634358873d06560e6c4aa8b011f6a10e486a895d15ba250a063c27f12cd02e60f680b1134202ac23880af10fe018434083b9055e1354120800f018a080406380df088e05e47a4882e81630e744f480b103da0e744d0892706560564472806313ce018417b8fe10abd02c61ce89e91342249c0ac88e5012e0bbc0c686b50d5e196c356869f015a0e6c4e68023087217044ee8add13323fb44f282471dfd00be0fa8538800b063c1ce89a100c602b41cd83e1088e05e400282fb005e025c011820d105e05dc1a380b1032e02e485a85a114e502c617d860702b2069c06180c50b1617fc05886f31e8902e60cb8c4e805f0bec5788a8d032e42d43d683b5054e0a943c04005831e26840bc8447073602b4031857f02b203840028185151a2a8c0908832800b05e4223815911120e7405c8097004629ec106882f02ee00bc41988af09c24ac41a380051d0103860c789a102f2111c1f0839b015a018c0ac839d0006164c2ca858f014a025c01181a7105e03142c580e106b2202c28e8828831f02b40068810830b02b422381791c263a9411c8c0282ef384428e8e1281eb03d4833412189c20a6a070c15901c2135c1b881210ea105ae00a818e82cf1494591414f8ad21eea07fc0ff23d227b41f4414d890e3ac434d412980821ee2087c1bf020a403c0b340fd80fe0e2207dc00301e71a0413640ef82d6034a06ac177190d02ee3fb80f302b5023e0ac8902810f03e40e4814f030900e63408268802f11c45e0400b907e215c218885c8013194401c806b001603bc00483c30c82005c5db80bb046e374a00bc6410cde00e4328806b07920f0c07780090192002c1e6831f010e023c06a801710fa2e3206ac651007203bc06483cd00d6002c18f866f0c820f241e18009010e023c074801701aa164c57840d58a6a22fc6a883f921ca0f640f890d101aa111c01180fb08aa010c34940fb90fa30a206ac55b0ba603f2047c49f1aa20fe4872853503260f6407e408780722ee402f80871a520ab41198dba810f29046eb405b854608b2005c00b054e1904337865107920f0c01c80ef0012032400582a315e2005e893808e801719bc0058039079a190443e8ba11aba1e64865400b807219440778009079201ac320800b07860f345ff80e9002e196400182391c1d002e01c865101de002400583cd07921924320868500b6098412d829f01aa021c1258bb0810f0f34043824b1b39021e01c808681ab0f3401c8c0b1c36021e119805e80b70f3401c805b1ff6021c1bd9297142602fc5fc405b96e2016c02f829f04664892066c3790045023e01c805f173a2e6c5cc848b117e43941e98b95095207f431286bb0e36469425e85050a2e023a05dc05f176d005e1e6831f079a00e4074805f18122e04602848b0a820ed49038a1303e20f4c1f083fb17f22fc425481fd0c4a1aec38d91a5097a077c1bc851716e2302c46c801680ff02b403f40b59036226204bc0bb012e02d46b18d6e812f02d406680bb12c610a484982e516ae03344b1842901aa23ec2b8814d002225142cf84df012e09b413481f504a2294204bc09f012e) (ReplayFast.packedGroup 6 0x2240da9074800f001c00180070b261a042bf801305f61f7c136809304ca009403b909907c235240bf817d02ea09bc1114013814e008404b8103000e0c1c00e80a7012e001c17280ed07c206845b580128043001c340809d000e00841df83cd020100862c9879880270a0c05a40078026001c2c685910c060f5428780fc8027001c2fc801308da0c3407e40138026029c02c401f8206025a009cf5d04a6093c00385330fe616d4128857f002603f4251820b0cf205ec20183fd0312096c03b8f7b01de06bc0b440139eba094c12780070a661fcc2da824707ce029c0b8867907fa008c219812f003a086c0148de7024a063a005c12f02e2025c0c988ff0eae040a003c3e70982004c00381f703ea007c0108ff30982002c00381f503ee004c00f80211eba0632005c0070026029c00581330ad605c4128826f04ba086c0978095085205ec051804f1bf1025600384c1002607d400f80950015028e2408235061d025601290991075008626087e51102094c084400b814e064c2608013000e07d400f856b001629cc010401f812a007c5a94021814e025c08181430ad6025c08181710c12007447f8a7b01da3e12005c01309821f940058f5d04ee02cc0c685288017001c00980a70ad605c4128826f030609740058013000e060c12d856b004a426422e8111023a045a005c09702f6013c74e848105060472003c013014e00742b5817109822bc404b82b5057a0a1c074804101b22d4c73186ff048e094c127804f032638bc84c846f02ce24dc0b080071c420232003c59d14e6040c0148007233e02f400540138982004c13c80b300420ad409482bc8043029c2b5817101ce13043f2819b0326167413c81ab0042028c13a8247012e007412d87f102ae29cc08181a3020a001a0d0c2830135040e14180ac81ab1cdc8e381ba81a308c45208ffd029900ce13785ae8037006c7fa868100060abc2ad85530aae322c1f4830300ee003406380c521ca035401987ef01a2008c02c838f1ef605a40f5822b0cca025c0a286250a3a08341a88e8081ab3fd4819805880d3070c0344077820601dc06a401b80061a0400d8264833b2e0c0de8cf280373fd42ab85530ab60164819852500361f8a099c27d026501be04883591c761e743348e4d1ce201bc74041919eba0162002c0050321053e238814e8333001439f400b800a002a0b9c47102e50276002809c832f11c41904193800a072a0c7c0050399063600281a0829311c40a4418588e23a7a0c0c4710ea505ee2388a3082ef00141eb4027800a009a0aac47102a905d600285a282e3001444a4051800a01420b6c471083104ce002813282cf11c42e14161800a12fa0acc00508a5055e002842482a711c463a4131800a0fd2097c005050104860028bfa822b001408a411d800a20da08bc00515bd04460028af4821f0014434410d800a17ea084c4710b2d03f6238855881e311c42f940e3800a0f42070c0051f89037e0028892803b001400e40db800a159a065c47102ad031e00290a6818b001487740c388e21972060c4710221028600280a0817300140e740b5800a214a058c00510a102be002884c815b001441f40ab800a21aa054c005109d026e0028856811700144234069800a2112032c00510c50166002839e806b083c2bd86ee80532f3c0548b6500521a0404d402981562e4401482a5054e02bc007402981562e440fb81f503da00d45de808f00ca2f5401482b123d22f742c183e7016100a60548b6500b22f4c034837b00ca2f54047848b001e00941e48bd7234a02b40148bda80b301945ea8059001e00941e4853517ae064c045405980ca2f540558b9105622f741e3805917ad01960558b9107820f0c05c8bdc806b02ac5c880b5001e11c401a815d011e122c0548b6501822f741e083c717aa2f5c0ba817b054a074c3c98a3100ca285c1bd843d07ee2f4a060c0ab172202d405cc2b1001d02d62388035178205745de80ab1722023c24580a916ca03a40c48c8908260f0c1e68bd517ba14d4071849f054e15740c0819303da2a540d9808b1066036c5e985c90702150a058c171023d02be1e68bdc8117146404540ad898e1aec35f86c70e560d9470f83eb15b102ae0f0808d0153023c0548b9100fe2f6c5e7814b17a102a6054802301562f4c1bc8bce8157137c12d8003177a00fc047800508e201cc050851d02e205cc12a8096815309845ed409b83de2f6a04cc48d090e350a047c023011e38941c38c4d000a008c04783831c7a00540398bfb001e0e941e18e38811f01fc721406781a2111a031c07f04d1017605a82ef0261016e25484ab1b0d006e0f68503165e1dca008ce7b19ee0f147434005815a056400880050aa6155c2ad8063025e006c001830902ce099200dc09b002200142a985570ab604bc4d0815908e20fa41cd801b05660994275805b0b9a174c21f822506ea054c12b857b0539016e0ac8011000a0e6c00d826509d6018c1ce85571916026c159847100ce12bc5ab8737011e0a3c21387490122016c379820c8037056400880050aae0fa41cd8063025e23bc39b805d0036083c239803122f2019a00dc00502b200442ab83e911de07d423885530ab6006c04c85cd0ba60424112409982b20044002855707d2047400d80630e6e402c1ef8d5100ce1014057405d82b20044002855707d2))) (q (q (ReplayFast.packedGroup 6 0x5a008cfb30565001606c807f0b6e00ac0018c8b001a03ec05c8037000a006c1c78679016e40cc03b83a50166084416087bf1702079c5598667002218a428e814c805701d406c83e900562fdc03d85ce8057039406c807507d201fc01c803f03da07d400f801d04a603b40a980ff005500fe0ee8037007e19e2034c59d03f6008a033c24f0071019609f80ba807300e41344063877e0f24052400b801e09a2000c00100150186000809680bf00040c940278002009a02ec00102e1016e000813280b30004098405580022d5a027c00101910076000801c809b0004485404b80021882023c001015501160008064807f000402c90330ba617342288197001a00041b48058800b04ac0024039801e099201bc00100b100d606082da8057198c069401f803e000413f827d0115007e000801e804307b4003400f8002096c0c84009875a1b82000c0230012000401c807f0a2e0c640b5823702ee02fc0078c8b18523c8c3c486690e5601c2007c00300460024007800100fe3af2007c009000200e403f800f004208e43a4818b000e142c08f85830b8a019c00b80848043002400080e2801f0004004807f063100261cc84eb00c6000601180390002029c01a830900060024169800f00fe0efc07a8383009d003e1cc8035000200e405380030612002400782d300fe322c28b8145007a099413780210111003e03f8a5e801300d401c80a700020c2415f8003073201fc0738a5f00fe322c00780370056002201bc07f1d0a36643ee804a805701fc28b89b31b221e24691400f80fe322c28b8015001226cc00784bd21d2016c1bc8d8e801f1c9438f866f0e56079468f86551a35002603f8517042a1c9433781e50a0a2e4a000c03505f20c1c7fa80390002002488884470cc2010c235918901cd00267fa8009000200d400180a48013104c0bc80870195000601a812b05f2000c0918ff5007201fc28b8001001e00ac5cf8b9516e6121c8748725026e2e4c5cd90cf001100ae01c803502563fd428b848d005600dc10c81e90cce18a409b90e9097a2fbc5d484a302ea083a015c48d00fe145c5be8b8721d23ff41a1400f800200d409580031fea2e145ce807f180e2f9c49783c907860054600909f17f9000600780350256000c0918ff500fe00040158d731ab2323c0248c8b1a9e020c1e183c9002a35a484f8d6c80573fd403f802d0056432c31c8667248e079a015ccf51d0a124c0af91d100aa05740b184471cfd000601c8035001e04ac17c812300fe145c015802d091a1ebc0f482190cda199c31f862900be000425e80450946083c6c88c9500aa0cac068402b806a04ac001807700720e6401a82f90006048c7fa807f0a2e00ac6ad8487008e347401f847309463c1425e8d550e461b0c8628d46807f083c0ba81371aad00ae03f8517219619043928c8b21d1003e01a812b0006048c03f85170052023c00780990056086c01f84e91a7900fe10d8039006a008c0a280290256003c015808f02463fd43d781e91c5619b4223864f02be05740b74035814e3fd42858035038204fc13b403580720a24302818b017a3fd401a806900fe013406a805d007e12bc086802302f20d9c3ef8fab1e3220b40a88195024e22aa026c04d051200d47fa90f300fe0e643698060806b01342858acf013e0254011806d01ee3fd4879803507323c1201acff508d600e403f8abb02ea00d41f4404d809a142c567803f00da010415e406d81420254042403f8a162b3c01f80ee80c32d8c011404d809a142c5678ff501c2111c407404d8a162b3c04f8095009a052415e404d8072027c285825b00a23b8413b80dd035607dc012804d0c8648da01cc1ed048a037c01c825b0b5500e603f80df007a3fd401c82110a2e0e640308179088e0994645802309d601ba030c07f01be00f41cc8061058e02f403680df07323c3c7fa80cb00fe322c01e80390422145c037802280c3024c09a80df00c20902049c0df0482024c030c45504de0182049c0df073201fc01e80a71fea02f40d583e907b6443c7828ac708f243cc05a403d812600f4028819881df05cc05040df83da0232038c07f0a2e3184629865518c9018603f826480733fd401180bd00c201fc07e8e6b007203bc74a8377028e037c12d8071024234441e68447221e4444755817d0a6a180431340df8422099411d80de807301fc011839900c205ac275803881fb008c00a80ef873213ac03f825481c701fc0b540df802a3a146da8e950ce6366206ec0bd235103365df80cd00fe2f2a066c0dd01be01445c780cd178e0e0c7ed40cd81ba037c07180cd1785037e06e80d300460de41c18bc3178e0f0c1d28bc481bb137c542802281b300342ab861b00fe299a06bc27f034101d60fb8074805f027c01740cb883a1e1a026c5fd0099006600c82048193001c06f40bd80fe3cfa05ac19f01b902ce0018b8a8147057413d4027800e009a04ac0f90301010e006804301f200940758399000601fc79f82650f0213ac8874043826a0c0c183800300fe072407c815d02460094075800d004e1efc02185271076075406488a080872e043c780430a4e053c1148045099901e602080f90fee01e406b80cb02aa056a034c1b9038e01a2044c06f028d013e03f80e704ca09b4052826f00433fd422a8446802743dc38287470d3218441768105130a) (ReplayFast.packedGroup 6 0xfc08380db015201a404d400984860062001c009000601fc01380cd03da004c027801d01ce09fc11b821d00ae184c3aa8045000b060c01c40038002002403f800507d2000c15180fb0072002c12080230036003404f80f104e209bc03e84550532445c023400d8096008c1f480c5088e05e401b8047007600540178b2901020132005c0130612039c10d810105a60b540d6806308aa002c00940058012000c012800f05ee01fc13683e91c9609047b4803900460014006809f009600440be804709b623a40b6400580060094004800f00fe090401c80b90022012c03f800480230bdc008827104de3802008c0030fbd003e01a83088013473c015801700560024007807f252a007c00087a9002200e40b2824704a600a40cb8675006209e2015c003001301fc013830300fe009c004800d07c6019c038805d009e0be4015815906623c5c0874027819a00f40208ac3048a009a004c07f239e0024066803d00822b0c013400b8fbe00b2004c08d07c60004004800b008603148724009804a03ac0044029803e0174014916300b500260048526808f0024048404380123dea020c0091a7100f60048d3a8077002469f402f801235b200ac0091919004601280eb198d002e00d8446801301fc00081e1001200441594009802a00240f087df0016001c172807100aa03ec01c801b048e04440158028802b0784004800b0046001c008822b01ea084c00a826d0072009400d826f04a60efc1c180a513f61984030402d803e01c413f8325008d00a602e801f208e017a004c00903c20912004c001005a00243408b8700520c0c182805501f6006c1e48061180500b600080090d02008c1088029224e199c31486650c4a19b4181830505ca078402a8545011a006c030802d1a220f24752402d8c7e00ec24c833b0022074401683c307923a046ec81a500922acc06790dd0d5100b60de8cf6805300443408029004600f40048be9005a08440f18e6b1b9633ac067866d03a20954728833d00922acc317838f06b6014a014c0090d022fa462e80bf1cd61bec7284009800201b410881e100ee47ec3328041001200bc02a801b060a0c0c01480510a8a008c879837900860f0c33386290c4a124c172801100e60dc4780838f2496028c02c83a517fa48ec5f6864d08423b1c254834d0a36058409640598422078403b91fb001200bc0288c0102962fba021c01b06060c145c18b7f00e60ebc471804b088e0dd401b83e9222205f41ee8b18805f002410881e100ee47ec333862909262f9c28e8be721d22f7a004c0410422078403b91fb0cda1b0c332862506060c140218055005e006c0288b09002a01cc1d78059078643cc1b88f01071e012c1f483d30012470c73c405980360c0c18280611a1500be0f0805500860104108807723f619b43618303060a2be477890c50706006c879802f07860164030c447006e0fa4888817d0cf20e5407881b080b3012c7388e77075e3c0400483e8805f010c02a8305008208440f0807723f619b43618af90706431477882410a8a124c18182e5033a05d400d844719de00dc1f4817d005e01cc1ca80c280ab004401240518cda1b0c1c18b088087010c02081e106060c1400880250482014402c80551cc901660f0824103f20bdc0088dc9011e0094020821100ee47ec336864f060a16fc0b1806b0666006c0118059084e417a028c1e104820044012804106060c140288055806e0fa400d81750a2a012c223843d04420614078924e80a308440f0807723f6199c314805123c2393428e85bf01a101468f08e1c80870044012854509260b9467481bd19c101060f080f2804f147403040118022009c0f08681042200d402087df213101060f08011077e009c1518799078208a41158bfc804f0784578401180a2004c0f080110d020be4151813d008603cc01c87df004e09bc0638222804f0144009801105460be434080010232199476781e10fbe4264020401180fe014400081e1057a14dc02a801300ca009c13687df018a0042032c1e1057a082403f826d0072094c0cb81c080ab004c09f81e10a7a09cc24d911d038209b2028c1e1048a0a8c34084a104820c141508303007209c401989a70096001600285de8083324c3df8887170100d617c82cd0031009e00b81e115e2004a00cc0e70027006402a801d0026009c179804e804f01840a2807f0506424c03381108033018414180b08027003400e806101b2047c06b806121720a0c00f832506fe02a2000c01300320004122401980e20004074807f0fbe006407c813b003e2bc404d80a90856061a00cc00100fe1f7c038804f003a004c578809b015242e41928111001a02b2009c07f0139002e01e826c8003004c00181ed027e1fdc152813900e2001c0fb80f90562014403f800b048e01e412882530032019408a80cd0002082c0378b37004e177c2ea83fb0801000603f804f0c26046c8c980e7004e0002009c07b00fe0a94001804101d2042c005800704a200d4027801d0e6e01d403880cd043a026c00980ae80f701fc07481f903da002c0c1807582c2013c00e85f500e202bc13f804480e309f4141806080df381470c8113188901b633c80368023004415e404d849e0132015c21b005642dc02ac0d700c100ae01580550506043201fc2f9130600e412981411f7601d4292402b85ca)) (q (ReplayFast.packedGroup 1 0x1544019400780060c14003400587ce000e00182e50016002403f800d000a198a006caf1048a004a005c00300fe473c0278071065e0cd4178811502ee) (ReplayFast.packedGroup 0 0x2000c0108005000e002403f803900062bc415e892d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27687 : (runProg 6 (evenMask 217) (s27687,get4 s27687 0) p27687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h42 h86 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s27687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4616 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z949 87),(R (R Z5991 u68 68) u98 98),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2331,(R (R Z6878 u68 68) u116 116),Z2331,Z2331⟩,⟨(R u127 Z3260 127),(R (R Z7657 u99 99) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z247,Z4889,Z247,Z247⟩,⟨(R u24 Z1201 24),Z6188,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 Z2539 113),Z7038,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3522,(R Z7792 u99 99),Z3522,Z3522⟩⟩,⟨⟨Z512,(R Z5118 u102 102),Z512,Z512⟩,⟨Z1430,(R Z6548 u98 98),Z1430,Z1430⟩,⟨(R u63 Z2820 63),Z7151,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3758⟩,⟨⟨(R Z718 u94 94),(R Z5643 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1934,(R Z6742 u68 68),Z1934,Z1934⟩,⟨Z3082,(R (R Z7343 u94 94) u98 98),Z3082,Z3082⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,Z6031,Z978,Z978⟩,⟨(R u42 Z2355 42),Z6900,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7691 u94 94) u98 98),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4917 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1317 90),(R Z6255 u98 98),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7073 u99 99),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3591,(R Z7841 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z562,Z5180,Z562,Z562⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6595 u99 99),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u104 Z2888 104),(R Z7185 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3797⟩,⟨⟨(R u79 Z744 79),Z5707,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,(R Z6763 u68 68),Z2083,Z2083⟩,⟨Z3149,(R (R Z7444 u98 98) u99 99),Z3149,Z3149⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z6080,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6979 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3359,(R Z7729 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u24 Z370 24),Z4990,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1343,Z6443,Z1343,Z1343⟩,⟨(R Z2672 u36 36),(R Z7108 u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3637⟩,⟨⟨Z618,(R Z5249 u102 102),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6667,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2958 113),(R (R Z7245 u94 94) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩,⟨⟨(R u15 Z765 15),(R Z5816 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u42 Z2144 42),(R (R Z6820 u68 68) u99 99),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3198,(R Z7587 u94 94),Z3198,Z3198⟩,Z4232⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4832,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u86 Z1121 86),(R Z6131 u98 98),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u49 Z2510 49),(R Z7001 u99 99),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R Z7757 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z449 65),(R Z5047 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1392 u95 95),(R (R Z6495 u94 94) u98 98),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2767,(R (R Z7128 u98 98) u99 99),Z2767,Z2767⟩,Z3684⟩,⟨⟨Z689,Z5305,Z689,Z689⟩,⟨Z1893,(R Z6715 u68 68),Z1893,Z1893⟩,⟨(R u63 Z3024 63),(R Z7269 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3879⟩,⟨⟨Z864,(R Z5865 u112 112),Z864,Z864⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6840 u68 68) u98 98),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3229 u94 94),(R (R Z7633 u94 94) u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4633 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z961 87),(R Z5999 u68 68),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2342,(R (R Z6882 u68 68) u116 116),Z2342,Z2342⟩,⟨(R u63 Z3266 63),(R Z7664 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z269,Z4896,Z269,Z269⟩,⟨(R Z1259 u26 26),(R Z6200 u99 99),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2543 49),Z7045,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,Z7804,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z525 15),(R Z5134 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1445 u96 96),(R (R Z6560 u98 98) u116 116),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u127 Z2840 127),Z7162,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩,⟨⟨(R Z722 u94 94),Z5650,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1944,(R Z6747 u68 68),Z1944,Z1944⟩,⟨(R Z3096 u44 44),(R Z7356 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4724,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z982 24),Z6043,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u42 Z2360 42),Z6915,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3320,(R (R Z7696 u94 94) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z331 79),Z4924,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1324 90),(R Z6311 u98 98),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2597 49),(R Z7079 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3602,Z7851,Z3602,Z3602⟩⟩,⟨⟨(R Z588 u44 44),(R Z5188 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,Z6608,Z1510,Z1510⟩,⟨(R u49 Z2920 49),Z7223,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3811⟩,⟨⟨(R u79 Z750 79),(R (R Z5803 u102 102) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2109,(R (R Z6770 u68 68) u99 99),Z2109,Z2109⟩,⟨(R u127 Z3154 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4766,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1045 u22 22) u23 23),(R Z6092 u116 116),(R (R Z1045 u22 22) u23 23),(R (R Z1045 u22 22) u23 23)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6986 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,(R (R Z7733 u98 98) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z406,Z5001,Z406,Z406⟩,⟨(R Z1366 u31 31),(R Z6459 u99 99),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2707 49),Z7114,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩,⟨⟨(R u79 Z645 79),Z5257,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u42 Z1730 42),(R Z6691 u116 116),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u42 Z2977 42),(R Z7249 u98 98),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3861⟩,⟨⟨(R u79 Z785 79),Z5826,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u42 Z2154 42),(R (R Z6826 u68 68) u116 116),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3203,(R (R Z7594 u98 98) u116 116),Z3203,Z3203⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4845 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z6139,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u49 Z2524 49),Z7012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R Z7765 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z459,(R Z5053 u112 112),Z459,Z459⟩,⟨(R u32 Z1400 32),(R Z6511 u94 94),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2776 u22 22),(R (R Z7134 u98 98) u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3707⟩,⟨⟨Z693,Z5310,Z693,Z693⟩,⟨Z1911,(R Z6723 u68 68),Z1911,Z1911⟩,⟨(R u63 Z3037 63),(R Z7280 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩,⟨⟨(R Z888 u26 26),(R Z5870 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R Z6846 u68 68) u98 98),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z7640 u94 94) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4648,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R Z6015 u68 68),Z970,Z970⟩,⟨Z2347,Z6889,Z2347,Z2347⟩,⟨(R u63 Z3270 63),(R Z7682 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4900 u112 112),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1265 90),Z6212,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2547 49),Z7052,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3560,Z7813,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z543 79),(R Z5159 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1468 u31 31),(R Z6568 u98 98),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u127 Z2849 127),(R Z7170 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3767⟩,⟨⟨(R u15 Z728 15),(R Z5679 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2001 u40 40),(R (R Z6753 u68 68) u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u108 Z3109 108),(R Z7368 u99 99),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4734,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z6060 u94 94),Z986,Z986⟩,⟨Z2364,(R Z6936 u98 98),Z2364,Z2364⟩,⟨Z3326,(R (R Z7709 u94 94) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z341 79),(R Z4933 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1334 90),Z6343,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2635 113),(R Z7097 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨Z594,Z5235,Z594,Z594⟩,⟨(R u32 (R u24 Z1620 24) 32),Z6623,(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u113 Z2940 113),(R Z7228 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5807 u102 102) u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2130 u106 106),(R Z6792 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3165 127),Z7467,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4775 u102 102),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u87 (R u86 Z1052 86) 87),Z6100,(R u87 (R u86 Z1052 86) 87),(R u87 (R u86 Z1052 86) 87)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6991 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,(R (R Z7739 u98 98) u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5025 u102 102) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,Z6471,Z1371,Z1371⟩,⟨(R u113 Z2731 113),(R (R Z7118 u94 94) u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3651⟩,⟨⟨(R u79 Z656 79),(R Z5283 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),Z6699,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u90 Z2995 90),(R Z7255 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5834 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R (R Z6830 u68 68) u94 94) u99 99),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨Z3214,Z7611,Z3214,Z3214⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4870 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1168 87),Z6155,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u113 Z2528 113),Z7023,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R Z7772 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z486,Z5060,Z486,Z486⟩,⟨(R u32 Z1412 32),(R Z6528 u94 94),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u86 Z2783 86),(R Z7139 u99 99),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3719⟩,⟨⟨Z697,Z5595,Z697,Z697⟩,⟨(R Z1920 u102 102),(R Z6730 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3051 127),Z7289,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3976⟩,⟨⟨(R u86 Z903 86),(R Z5956 u68 68),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2313,(R (R Z6855 u68 68) u99 99),Z2313,Z2313⟩,⟨(R u127 Z3249 127),(R Z7644 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,(R Z6023 u68 68),Z974,Z974⟩,⟨Z2351,Z6895,Z2351,Z2351⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7686 u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z284,Z4904,Z284,Z284⟩,⟨Z1273,Z6227,Z1273,Z1273⟩,⟨(R u49 Z2551 49),Z7067,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,Z7817,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z551 79),(R Z5163 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z6580 u99 99),Z1491,Z1491⟩,⟨(R u24 Z2866 24),Z7176,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3774⟩,⟨⟨(R u15 Z737 15),(R Z5702 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6758 u68 68),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3124,(R Z7395 u116 116),Z3124,Z3124⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4747 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z6068 u99 99),Z990,Z990⟩,⟨Z2368,(R Z6971 u94 94),Z2368,Z2368⟩,⟨Z3352,(R (R Z7720 u94 94) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z353,(R Z4982 u102 102),Z353,Z353⟩,⟨(R u90 Z1338 90),Z6419,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2658,(R Z7104 u116 116),Z2658,Z2658⟩,Z3620⟩,⟨⟨(R u108 Z604 108),(R Z5243 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1659,Z6659,Z1659,Z1659⟩,⟨(R u113 Z2952 113),(R Z7235 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5812 u102 102) u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2135,(R Z6814 u68 68),Z2135,Z2135⟩,⟨Z3194,Z7488,Z3194,Z3194⟩,Z4204⟩⟩,⟨⟨⟨Z162,Z4781,Z162,Z162⟩,⟨(R u87 Z1063 87),Z6119,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R Z2477 u44 44),(R Z6997 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3454,(R Z7746 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z440 65),Z5030,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z6484 u116 116),Z1383,Z1383⟩,⟨(R u113 Z2743 113),(R Z7124 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩,⟨⟨(R u79 Z660 79),Z5300,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,(R Z6707 u116 116),Z1873,Z1873⟩,⟨(R u90 Z3006 90),(R (R Z7262 u99 99) u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5857 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 Z2218 108),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3225 u94 94),Z7628,(R Z3225 u94 94),(R Z3225 u94 94)⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4874 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z6163,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u113 Z2534 113),Z7033,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3506,(R (R Z7784 u99 99) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u90 Z497 90),(R Z5069 u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1423 90),(R (R Z6536 u98 98) u99 99),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u86 Z2797 86),(R Z7144 u99 99),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3735⟩,⟨⟨Z708,(R Z5623 u102 102),Z708,Z708⟩,⟨Z1930,(R (R Z6737 u68 68) u94 94),Z1930,Z1930⟩,⟨(R u127 Z3062 127),(R Z7332 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4004⟩,⟨⟨Z917,(R Z5964 u68 68),Z917,Z917⟩,⟨Z2327,(R Z6862 u68 68),Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R Z7650 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4606 u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4620 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z950 87),(R (R Z5992 u68 68) u98 98),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2338,(R Z6879 u68 68),Z2338,Z2338⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7658 u99 99),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z249,Z4891,Z249,Z249⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z6195 u98 98),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u113 Z2540 113),Z7041,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,(R Z7793 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z517 15),Z5124,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1434 90),(R Z6555 u98 98),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u63 Z2823 63),Z7159,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3759⟩,⟨⟨Z719,(R Z5647 u112 112),Z719,Z719⟩,⟨Z1941,(R Z6744 u68 68),Z1941,Z1941⟩,⟨Z3086,(R (R Z7350 u94 94) u116 116),Z3086,Z3086⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4712 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z6032,Z979,Z979⟩,⟨Z2356,(R Z6907 u98 98),Z2356,Z2356⟩,⟨Z3317,(R (R Z7693 u94 94) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z300,Z4918,Z300,Z300⟩,⟨(R u90 Z1318 90),(R Z6256 u98 98),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2594,Z7074,Z2594,Z2594⟩,⟨Z3595,Z7842,Z3595,Z3595⟩⟩,⟨⟨Z565,(R Z5183 u112 112),Z565,Z565⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6596 u99 99),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u104 Z2899 104),Z7186,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3799⟩,⟨⟨(R u79 Z746 79),(R Z5790 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u42 Z2084 42),(R Z6767 u68 68),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3151 127),(R Z7445 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4120⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4759 u102 102),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z6087,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6980,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3372,(R (R Z7730 u94 94) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u104 Z383 104),(R Z4993 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1362 u31 31),Z6444,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2673 u36 36),(R Z7109 u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3639⟩,⟨⟨(R u15 Z621 15),(R Z5254 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2961,(R Z7246 u94 94),Z2961,Z2961⟩,Z3854⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5823,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u42 Z2145 42),(R Z6821 u68 68),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3199,(R (R Z7588 u98 98) u99 99),Z3199,Z3199⟩,Z4236⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4835,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R (R u86 Z1123 86) u88 88) u94 94),(R Z6132 u98 98),(R (R (R u86 Z1123 86) u88 88) u94 94),(R (R (R u86 Z1123 86) u88 88) u94 94)⟩,⟨(R u49 Z2514 49),(R Z7005 u99 99),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R Z7758 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z450 65),Z5049,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1393 u95 95),(R (R Z6500 u94 94) u99 99),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2770,(R Z7129 u98 98),Z2770,Z2770⟩,Z3697⟩,⟨⟨Z690,(R Z5307 u112 112),Z690,Z690⟩,⟨Z1894,(R Z6719 u68 68),Z1894,Z1894⟩,⟨(R u63 Z3025 63),Z7270,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5867,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6842 u68 68) u98 98),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3235 63),(R Z7635 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4480 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4636 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z962 87),(R Z6000 u68 68),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2343,(R Z6883 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3267 63),Z7665,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4897,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1260 u26 26),Z6203,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2544 49),Z7047,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3555,(R Z7805 u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z530 15),Z5135,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1452,(R Z6563 u98 98),Z1452,Z1452⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7167 u116 116),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3763⟩,⟨⟨(R Z723 u94 94),(R (R Z5676 u102 102) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1946 u40 40),(R Z6748 u68 68),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z3097 u44 44),(R Z7360 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4728,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z983 24),Z6051,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u42 Z2361 42),Z6920,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3321,(R (R Z7701 u94 94) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4925,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u90 Z1328 90),Z6319,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2598 49),Z7080,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3604,(R Z7852 u116 116),Z3604,Z3604⟩⟩,⟨⟨(R Z589 u44 44),(R Z5189 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1516 32),Z6615,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2921 49),(R Z7224 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩,⟨⟨(R u79 Z751 79),(R Z5804 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2121,(R (R Z6776 u68 68) u116 116),Z2121,Z2121⟩,⟨(R u127 Z3162 127),(R Z7451 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1046 u22 22) u23 23),Z6095,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6988 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,(R (R Z7735 u98 98) u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z408 1),(R Z5021 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1367 u31 31),(R Z6460 u99 99),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u49 Z2717 49),(R Z7115 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3645⟩,⟨⟨(R u79 Z646 79),(R Z5280 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u36 36),(R Z6692 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u42 Z2979 42),(R Z7251 u98 98),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3863⟩,⟨⟨(R u79 Z786 79),(R Z5828 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2155 42),(R Z6827 u68 68),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3208,(R Z7595 u98 98),Z3208,Z3208⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4846,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z6140,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u113 Z2525 113),(R Z7013 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,(R (R Z7766 u98 98) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u42 Z463 42),Z5054,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u32 Z1401 32),(R Z6520 u94 94),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2777 u22 22),(R Z7135 u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3710⟩,⟨⟨Z694,Z5311,Z694,Z694⟩,⟨Z1917,(R Z6727 u68 68),Z1917,Z1917⟩,⟨(R u127 Z3045 127),Z7282,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3938 u102 102)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5871 u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2295,(R (R Z6847 u68 68) u98 98),Z2295,Z2295⟩,⟨(R u63 Z3242 63),(R Z7641 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4500 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4676,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z971 24),(R Z6016 u68 68),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2348,(R Z6890 u94 94),Z2348,Z2348⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7683,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z275,Z4901,Z275,Z275⟩,⟨(R u90 Z1267 90),Z6219,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2548 49),(R Z7058 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3561,Z7814,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z544 79),(R Z5160 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1469 u31 31),(R Z6571 u99 99),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7171 u116 116),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3769⟩,⟨⟨(R u15 Z730 15),(R Z5683 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2006 104),(R (R Z6754 u68 68) u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u108 Z3113 108),(R Z7369 u99 99),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z987 24),(R Z6063 u98 98),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u42 Z2365 42),Z6945,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3327,(R Z7710 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4934,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R u90 Z1335 90) u94 94),Z6404,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7099,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3616⟩,⟨⟨(R u108 Z595 108),(R Z5238 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u32 (R u24 Z1621 24) 32),Z6624,(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u113 Z2943 113),Z7230,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩,⟨⟨Z758,(R Z5808 u102 102),Z758,Z758⟩,⟨(R Z2131 u106 106),(R (R Z6807 u68 68) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3166 127),Z7485,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4180⟩⟩,⟨⟨⟨Z146,Z4778,Z146,Z146⟩,⟨(R u87 (R u86 Z1053 86) 87),Z6103,(R u87 (R u86 Z1053 86) 87),(R u87 (R u86 Z1053 86) 87)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6992 u98 98) u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,(R (R Z7740 u98 98) u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z426 1),(R Z5026 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z6472,Z1375,Z1375⟩,⟨(R u113 Z2732 113),(R (R Z7119 u94 94) u99 99),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3661⟩,⟨⟨(R u79 Z657 79),(R Z5284 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),Z6700,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u90 Z2998 90),(R Z7256 u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5853 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2189,(R (R Z6831 u68 68) u94 94),Z2189,Z2189⟩,⟨Z3215,(R Z7620 u116 116),Z3215,Z3215⟩,(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4871 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z6156,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u113 Z2530 113),Z7026,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R (R Z7773 u99 99) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u90 Z488 90),Z5061,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u32 Z1413 32),(R Z6531 u94 94),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u86 Z2788 86),(R Z7141 u99 99),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3721⟩,⟨⟨Z702,(R Z5619 u102 102),Z702,Z702⟩,⟨(R Z1922 u102 102),(R Z6731 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3056 127),(R Z7290 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3980⟩,⟨⟨(R u90 Z905 90),(R Z5959 u68 68),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2318,(R Z6859 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z7646 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4592 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4696 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z975 24),(R Z6024 u68 68),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2352,Z6897,Z2352,Z2352⟩,⟨(R u127 Z3291 127),Z7687,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4908,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1277,Z6228,Z1277,Z1277⟩,⟨(R u113 Z2572 113),Z7069,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3578,(R Z7837 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z555 79),(R Z5164 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R Z6587 u99 99),Z1492,Z1492⟩,⟨Z2870,(R Z7178 u98 98),Z2870,Z2870⟩,Z3793⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5703 u112 112),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6760 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3127 63),Z7422,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4748,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,Z6071,Z998,Z998⟩,⟨Z2384,(R Z6972 u98 98),Z2384,Z2384⟩,⟨Z3353,(R Z7722 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u24 Z356 24),(R Z4987 u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R u90 Z1339 90) u94 94),Z6420,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2665,Z7105,Z2665,Z2665⟩,Z3632⟩,⟨⟨(R u108 Z607 108),Z5244,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6660,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2953 113),Z7236,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3843⟩,⟨⟨(R u15 Z762 15),(R (R Z5813 u102 102) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2141 42),(R Z6817 u68 68),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3195,Z7574,Z3195,Z3195⟩,Z4208⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4782,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 Z1108 86),Z6120,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2478 u40 40),(R (R Z6998 u98 98) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3456,(R Z7747 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z441 65),(R Z5032 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1388 u95 95),Z6487,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2745 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3670⟩,⟨⟨Z669,Z5302,Z669,Z669⟩,⟨Z1875,(R Z6708 u116 116),Z1875,Z1875⟩,⟨(R u90 Z3009 90),(R Z7263 u99 99),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5859 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2219 108),(R (R Z6837 u68 68) u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3226 u94 94),Z7629,(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4875 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z6164,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u113 Z2535 113),(R Z7034 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R Z7785 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u90 Z499 90),Z5070,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1424 90),(R Z6539 u98 98),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2800 u102 102),Z7148,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3738⟩,⟨⟨Z710,(R Z5624 u102 102),Z710,Z710⟩,⟨Z1931,(R (R Z6738 u68 68) u98 98),Z1931,Z1931⟩,⟨(R u127 Z3063 127),(R Z7333 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4016 u102 102)⟩,⟨⟨(R Z940 u23 23),(R Z5980 u68 68),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2328,(R Z6870 u68 68),Z2328,Z2328⟩,⟨(R u127 Z3255 127),(R Z7651 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z4608 u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4628,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z953,(R (R Z5995 u68 68) u99 99),Z953,Z953⟩,⟨Z2339,(R Z6880 u68 68),Z2339,Z2339⟩,⟨Z3264,(R Z7659 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z262,(R Z4894 u112 112),Z262,Z262⟩,⟨(R u24 (R (R Z1205 u22 22) u23 23) 24),(R Z6196 u98 98),(R u24 (R (R Z1205 u22 22) u23 23) 24),(R u24 (R (R Z1205 u22 22) u23 23) 24)⟩,⟨Z2541,(R Z7042 u94 94),Z2541,Z2541⟩,⟨Z3525,(R (R Z7794 u99 99) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z518 15),Z5125,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1435 90),(R Z6556 u98 98),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u127 Z2834 127),(R Z7160 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩,⟨⟨(R Z720 u94 94),(R Z5648 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1942,(R (R Z6745 u68 68) u116 116),Z1942,Z1942⟩,⟨(R Z3092 u44 44),(R Z7352 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4716 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,Z6035,Z980,Z980⟩,⟨Z2358,Z6909,Z2358,Z2358⟩,⟨Z3318,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z309 15),Z4919,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1322 90),(R Z6260 u99 99),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2595 49),Z7076,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3596,(R Z7849 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z579,Z5186,Z579,Z579⟩,⟨(R u32 Z1503 32),(R Z6599 u99 99),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7192 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3800⟩,⟨⟨(R u79 Z747 79),(R (R Z5792 u102 102) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u42 Z2086 42),(R (R Z6768 u68 68) u94 94),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3152 127),(R Z7447 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4124⟩⟩,⟨⟨⟨Z88,(R Z4764 u112 112),Z88,Z88⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z6088,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6981,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3375,(R (R Z7731 u94 94) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u104 Z394 104),Z4999,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1363 u31 31),(R Z6455 u98 98),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2700,Z7110,Z2700,Z2700⟩,Z3641⟩,⟨⟨(R u15 Z622 15),Z5255,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6671,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2965,(R Z7247 u94 94),Z2965,Z2965⟩,Z3858⟩,⟨⟨(R u15 Z767 15),(R Z5824 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2146 42),(R Z6823 u68 68),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3200,(R Z7591 u98 98),Z3200,Z3200⟩,(R Z4238 u112 112)⟩⟩,⟨⟨⟨Z194,Z4836,Z194,Z194⟩,⟨(R (R (R u86 Z1124 86) u88 88) u94 94),(R Z6135 u99 99),(R (R (R u86 Z1124 86) u88 88) u94 94),(R (R (R u86 Z1124 86) u88 88) u94 94)⟩,⟨(R u49 Z2515 49),(R Z7007 u99 99),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R (R Z7763 u98 98) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z452 65),(R Z5051 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z6503 u94 94),Z1394,Z1394⟩,⟨Z2774,(R Z7131 u98 98),Z2774,Z2774⟩,Z3699⟩,⟨⟨Z691,(R Z5308 u112 112),Z691,Z691⟩,⟨Z1896,(R (R Z6720 u68 68) u94 94),Z1896,Z1896⟩,⟨(R u63 Z3031 63),Z7271,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3881⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5868,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u108 Z2278 108),(R (R Z6844 u68 68) u98 98),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3237 63),(R Z7637 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4640,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z963,(R Z6007 u68 68),Z963,Z963⟩,⟨Z2344,Z6886,Z2344,Z2344⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7674,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4898 u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1262 90),Z6204,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2545 49),Z7049,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3557,Z7807,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z531 15),Z5136,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,(R Z6564 u98 98),Z1453,Z1453⟩,⟨(R u127 Z2846 127),Z7168,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩,⟨⟨(R u15 Z726 15),(R Z5677 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1948 u40 40),(R Z6751 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u108 Z3100 108),(R Z7361 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4732,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z6056,Z984,Z984⟩,⟨Z2362,Z6928,Z2362,Z2362⟩,⟨Z3324,(R (R Z7704 u94 94) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z335 79),(R Z4928 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1329 90),Z6327,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u49 Z2610 49),Z7081,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R Z590 u44 44),Z5191,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6616,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2929 49),Z7226,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3814⟩,⟨⟨(R u79 Z753 79),(R Z5805 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2122,(R Z6777 u68 68),Z2122,Z2122⟩,⟨(R u127 Z3163 127),(R Z7452 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4771,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z6096,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6989 u94 94) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,(R (R Z7737 u98 98) u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z411 1),(R Z5023 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1369,Z6463,Z1369,Z1369⟩,⟨(R u49 Z2719 49),Z7116,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩,⟨⟨(R u79 Z647 79),(R (R Z5281 u102 102) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),Z6695,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2987 u26 26),(R Z7253 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3864⟩,⟨⟨(R u79 Z789 79),(R Z5832 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 Z2156 42),(R Z6828 u68 68),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3209,(R Z7596 u98 98),Z3209,Z3209⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u94 94),Z6147,(R (R (R u86 Z1128 86) u88 88) u94 94),(R (R (R u86 Z1128 86) u88 88) u94 94)⟩,⟨(R u113 Z2526 113),Z7014,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,(R (R Z7767 u98 98) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u42 Z472 42),Z5055,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1404,(R (R Z6524 u94 94) u116 116),Z1404,Z1404⟩,⟨(R Z2778 u22 22),(R Z7136 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3716⟩,⟨⟨Z695,Z5312,Z695,Z695⟩,⟨(R Z1918 u102 102),(R (R Z6728 u68 68) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3049 127),(R Z7287 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3954⟩,⟨⟨(R u90 (R u86 Z901 86) 90),Z5872,(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z2300,(R (R Z6850 u68 68) u99 99),Z2300,Z2300⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7642 u94 94),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4680 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R (R Z6019 u68 68) u116 116),Z972,Z972⟩,⟨(R u42 Z2349 42),(R Z6891 u98 98),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3272 63),Z7684,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4902,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1268 90),Z6220,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2549 49),(R Z7059 u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R Z7815 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5161 u102 102) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1470 u31 31),(R Z6572 u99 99),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7172,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3771⟩,⟨⟨(R u15 Z731 15),Z5695,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2007 104),(R (R Z6755 u68 68) u99 99),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u108 Z3116 108),(R Z7374 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4742 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z988 24),(R Z6064 u98 98),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u42 Z2366 42),(R Z6961 u98 98),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3328,(R Z7711 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z344 79),Z4935,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z6411 u98 98),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2652,Z7101,Z2652,Z2652⟩,Z3618⟩,⟨⟨(R u108 Z601 108),Z5239,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z6627,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2946 113),Z7232,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3829⟩,⟨⟨(R u15 Z759 15),(R Z5810 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2133 u106 106),(R (R Z6808 u68 68) u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3175,(R Z7486 u116 116),Z3175,Z3175⟩,Z4184⟩⟩,⟨⟨⟨Z147,Z4779,Z147,Z147⟩,⟨(R u86 Z1057 86),Z6104,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6993 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,(R Z7744 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z434 65),(R Z5027 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z6479,Z1376,Z1376⟩,⟨(R u113 Z2733 113),(R Z7120 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3663⟩,⟨⟨(R u79 Z658 79),(R Z5288 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,(R Z6703 u116 116),Z1791,Z1791⟩,⟨Z3002,(R Z7257 u99 99),Z3002,Z3002⟩,Z3869⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5854,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2212 u44 44),(R (R Z6833 u68 68) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3217,Z7622,Z3217,Z3217⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4872 u102 102) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z6159 u116 116),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u113 Z2531 113),(R Z7031 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3501,(R Z7775 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u90 Z491 90),(R Z5064 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1414,(R Z6532 u94 94),Z1414,Z1414⟩,⟨(R u86 Z2792 86),(R (R Z7142 u99 99) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3722⟩,⟨⟨Z704,(R (R Z5621 u102 102) u112 112),Z704,Z704⟩,⟨Z1923,(R Z6733 u68 68),Z1923,Z1923⟩,⟨(R u127 Z3057 127),(R Z7291 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3984⟩,⟨⟨(R u90 (R u86 Z907 86) 90),(R Z5960 u68 68),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2319,(R (R Z6860 u68 68) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3251 127),(R Z7648 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4600 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4700,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),(R Z6027 u68 68),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u42 Z2353 42),(R Z6898 u116 116),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3292 127),(R (R (R Z7688 u94 94) u98 98) u99 99),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4909,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1287,Z6231,Z1287,Z1287⟩,⟨(R u113 Z2574 113),(R Z7071 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3579,Z7838,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z556 79),Z5166,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6588 u99 99),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u24 Z2872 24),(R Z7179 u99 99),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3794⟩,⟨⟨(R u79 Z742 79),(R Z5704 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z6761 u68 68) u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3128 63),Z7433,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4749,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z6072,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6974,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3355,(R (R Z7727 u94 94) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u24 Z359 24),Z4988,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R u90 Z1340 90) u94 94),Z6435,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R Z2670 u36 36),Z7106,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3633⟩,⟨⟨(R u108 Z610 108),Z5245,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6663 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2955 113),(R (R Z7239 u94 94) u99 99),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩,⟨⟨(R u15 Z763 15),(R Z5814 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u42 Z2142 42),(R (R Z6818 u68 68) u94 94),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3196,Z7577,Z3196,Z3196⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4783,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1109 86),Z6123,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6999 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3458,(R Z7755 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z446 65),Z5042,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1389 u95 95),Z6488,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2750,(R Z7126 u94 94),Z2750,Z2750⟩,Z3672⟩,⟨⟨Z671,(R Z5303 u112 112),Z671,Z671⟩,⟨Z1887,Z6711,Z1887,Z1887⟩,⟨(R Z3012 u106 106),(R Z7264 u99 99),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5863 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2225 108),(R (R Z6838 u68 68) u94 94),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3227 u94 94),(R Z7631 u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4877,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z6168,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u113 Z2537 113),(R Z7035 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,(R Z7786 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u90 Z502 90),Z5071,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1428,(R Z6540 u98 98),Z1428,Z1428⟩,⟨Z2806,(R Z7149 u116 116),Z2806,Z2806⟩,Z3739⟩,⟨⟨Z712,(R Z5628 u112 112),Z712,Z712⟩,⟨Z1932,(R (R Z6739 u68 68) u99 99),Z1932,Z1932⟩,⟨Z3068,(R Z7334 u99 99),Z3068,Z3068⟩,Z4028⟩,⟨⟨Z941,(R Z5983 u68 68),Z941,Z941⟩,⟨Z2329,(R (R Z6871 u68 68) u116 116),Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R Z7652 u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4612 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z960 87),(R (R Z5996 u68 68) u99 99),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2341,(R (R Z6881 u68 68) u116 116),Z2341,Z2341⟩,⟨(R u63 Z3265 63),Z7663,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4895,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,(R Z6199 u99 99),Z1235,Z1235⟩,⟨(R u49 Z2542 49),(R Z7043 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3547,(R Z7796 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z519 15),(R Z5129 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1436 90),(R (R Z6559 u98 98) u116 116),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 Z2837 127),Z7161,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩,⟨⟨(R Z721 u94 94),(R Z5649 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1943,(R Z6746 u68 68),Z1943,Z1943⟩,⟨(R Z3094 u44 44),(R (R Z7353 u98 98) u99 99),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4044⟩⟩,⟨⟨⟨Z35,(R Z4720 u112 112),Z35,Z35⟩,⟨(R u24 Z981 24),Z6036,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u42 Z2359 42),Z6913,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3319,(R (R Z7695 u94 94) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z328 79),Z4920,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1323 90),Z6292,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2596 49),Z7078,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3598,(R Z7850 u116 116),Z3598,Z3598⟩⟩,⟨⟨(R Z587 u44 44),(R Z5187 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1504 32),(R Z6600 u99 99),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2912,Z7201,Z2912,Z2912⟩,Z3810⟩,⟨⟨(R u79 Z748 79),(R Z5802 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 Z2087 42),(R (R Z6769 u68 68) u98 98),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3153 127),(R Z7449 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z6091 u116 116),Z1023,Z1023⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6982 u94 94) u98 98),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3378,(R Z7732 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5000,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1364 u31 31),(R Z6456 u98 98),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2706 49),Z7112,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨(R u15 Z634 15),Z5256,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u42 Z1729 42),Z6672,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u42 Z2968 42),(R (R Z7248 u98 98) u99 99),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3860⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5825,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u42 Z2153 42),(R Z6825 u68 68),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3201,(R Z7593 u98 98),Z3201,Z3201⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4840 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z6136 u99 99),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u49 Z2518 49),(R Z7008 u99 99),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,(R Z7764 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z455,(R Z5052 u112 112),Z455,Z455⟩,⟨(R u32 Z1399 32),(R Z6504 u94 94),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2775 u22 22),(R Z7133 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3703⟩,⟨⟨Z692,(R Z5309 u112 112),Z692,Z692⟩,⟨Z1897,(R (R Z6721 u68 68) u98 98),Z1897,Z1897⟩,⟨(R u63 Z3036 63),Z7279,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3882⟩,⟨⟨(R Z887 u22 22),(R Z5869 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3238 63),(R Z7639 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R Z6008 u68 68),Z967,Z967⟩,⟨Z2345,Z6888,Z2345,Z2345⟩,⟨(R u63 Z3269 63),Z7677,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4899 u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1264 90),Z6211,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2546 49),(R Z7050 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3559,(R Z7812 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z539 79),(R Z5157 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1454,(R Z6567 u98 98),Z1454,Z1454⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7169,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3765⟩,⟨⟨(R u15 Z727 15),(R Z5678 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1977,(R Z6752 u68 68),Z1977,Z1977⟩,⟨(R u108 Z3107 108),(R Z7362 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,(R Z6059 u94 94),Z985,Z985⟩,⟨Z2363,(R Z6929 u116 116),Z2363,Z2363⟩,⟨Z3325,(R Z7708 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4929,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u90 Z1330 90),Z6336,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2633 113),(R Z7096 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3614⟩,⟨⟨(R Z591 u44 44),Z5192,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6620 u116 116),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2932 49),(R Z7227 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩,⟨⟨(R u79 Z755 79),(R Z5806 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2125,(R (R Z6783 u68 68) u98 98),Z2125,Z2125⟩,⟨(R u127 Z3164 127),(R Z7457 u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4772,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 (R u86 Z1051 86) 87),Z6099,(R u87 (R u86 Z1051 86) 87),(R u87 (R u86 Z1051 86) 87)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6990 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z414 1),(R Z5024 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,Z6464,Z1370,Z1370⟩,⟨(R u113 Z2727 113),Z7117,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3649⟩,⟨⟨(R u79 Z648 79),(R Z5282 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1787 u36 36),Z6696,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2992,(R (R Z7254 u98 98) u116 116),Z2992,Z2992⟩,Z3865⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5833 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R (R u42 Z2157 42) u44 44),(R (R (R Z6829 u68 68) u94 94) u98 98),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨Z3211,(R Z7604 u99 99),Z3211,Z3211⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4848,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1167 87),Z6148,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u113 Z2527 113),Z7015,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,(R Z7768 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R Z480 u26 26),Z5056,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u32 Z1411 32),(R Z6527 u94 94),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2779 u22 22),(R Z7137 u99 99),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3718⟩,⟨⟨Z696,(R Z5589 u102 102),Z696,Z696⟩,⟨(R Z1919 u102 102),(R Z6729 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3050 127),Z7288,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3970⟩,⟨⟨(R u86 Z902 86),(R Z5955 u68 68),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2312,(R (R Z6852 u68 68) u99 99),Z2312,Z2312⟩,⟨(R u127 Z3248 127),(R (R Z7643 u98 98) u99 99),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R (R Z6020 u68 68) u116 116),Z973,Z973⟩,⟨Z2350,Z6893,Z2350,Z2350⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7685 u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4903,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1271 90),(R Z6223 u116 116),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2550 49),Z7062,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3574,(R Z7816 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z550 79),(R Z5162 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1471 u31 31),(R Z6579 u99 99),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2859,Z7175,Z2859,Z2859⟩,Z3773⟩,⟨⟨(R u15 Z732 15),(R Z5698 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2029 u99 99),(R Z6756 u68 68),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z3119 u116 116),Z7387,(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4745,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z989 24),(R Z6067 u99 99),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u42 Z2367 42),Z6970,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3351,(R Z7719 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4936,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z6412 u98 98),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2656,Z7103,Z2656,Z2656⟩,Z3619⟩,⟨⟨Z603,Z5241,Z603,Z603⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6628,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2947 113),Z7234,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩,⟨⟨(R u15 Z760 15),(R (R Z5811 u102 102) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2134 u106 106),(R Z6812 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3177,(R Z7487 u116 116),Z3177,Z3177⟩,Z4188⟩⟩,⟨⟨⟨Z158,(R Z4780 u112 112),Z158,Z158⟩,⟨(R u86 Z1058 86),Z6111,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6995 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3452,(R (R Z7745 u98 98) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z437 65),(R Z5028 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z6483 u116 116),Z1382,Z1382⟩,⟨(R u113 Z2738 113),(R Z7122 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R u79 Z659 79),Z5289,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R Z6704 u116 116),Z1871,Z1871⟩,⟨(R u90 Z3004 90),(R Z7261 u99 99),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5855,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2214 u44 44),(R (R Z6835 u68 68) u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3220,(R Z7627 u116 116),Z3220,Z3220⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4873 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z6160 u116 116),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u113 Z2532 113),Z7032,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,(R Z7783 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z496,Z5067,Z496,Z496⟩,⟨(R u90 Z1422 90),(R (R Z6535 u98 98) u99 99),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u86 Z2794 86),(R Z7143 u99 99),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3733⟩,⟨⟨Z706,(R Z5622 u102 102),Z706,Z706⟩,⟨Z1929,(R Z6736 u68 68),Z1929,Z1929⟩,⟨(R u127 Z3061 127),Z7292,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4000⟩,⟨⟨(R u90 (R u86 Z908 86) 90),(R Z5963 u68 68),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2326,(R Z6861 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R (R Z7649 u98 98) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4604 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4704,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),(R Z6028 u68 68),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u42 Z2354 42),Z6899,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3295 127),(R (R Z7689 u94 94) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4912 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1316 90),Z6232,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u113 Z2576 113),(R Z7072 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3589,Z7839,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z557 79),(R Z5168 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z6591 u99 99) u116 116),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2880 u40 40),Z7180,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3795⟩,⟨⟨(R u79 Z743 79),Z5706,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6762 u68 68),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u63 Z3140 63),(R (R Z7434 u94 94) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4751,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z6079,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6978,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3357,(R Z7728 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u24 Z365 24),Z4989,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1341,Z6436,Z1341,Z1341⟩,⟨(R Z2671 u36 36),(R Z7107 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3635⟩,⟨⟨(R Z612 u68 68),Z5246,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6664 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2956 113),(R Z7244 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5815 u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u42 Z2143 42),(R (R Z6819 u68 68) u98 98),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3197,(R (R Z7578 u94 94) u98 98),Z3197,Z3197⟩,Z4224⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4829 u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u86 Z1112 86),Z6124,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u49 Z2509 49),(R Z7000 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R (R Z7756 u98 98) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z447 65),Z5045,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1390 u95 95),Z6492,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2753,(R Z7127 u94 94),Z2753,Z2753⟩,Z3680⟩,⟨⟨Z688,Z5304,Z688,Z688⟩,⟨Z1892,Z6712,Z1892,Z1892⟩,⟨Z3018,Z7268,Z3018,Z3018⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5864 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2241 u99 99),(R (R (R Z6839 u68 68) u98 98) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3228 u94 94),Z7632,(R Z3228 u94 94),(R Z3228 u94 94)⟩,Z4464⟩⟩,⟨⟨⟨Z244,Z4881,Z244,Z244⟩,⟨(R u32 (R u24 Z1200 24) 32),Z6184,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u113 Z2538 113),Z7036,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,(R (R Z7791 u99 99) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z507 u106 106),Z5072,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1429,(R Z6547 u98 98),Z1429,Z1429⟩,⟨(R u63 Z2814 63),Z7150,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨Z715,Z5640,Z715,Z715⟩,⟨Z1933,(R Z6740 u68 68),Z1933,Z1933⟩,⟨Z3071,(R Z7340 u116 116),Z3071,Z3071⟩,Z4032⟩,⟨⟨(R u87 Z948 87),(R Z5984 u68 68),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2330,(R Z6873 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3258 127),(R Z7656 u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4615 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27687 ok27687)
