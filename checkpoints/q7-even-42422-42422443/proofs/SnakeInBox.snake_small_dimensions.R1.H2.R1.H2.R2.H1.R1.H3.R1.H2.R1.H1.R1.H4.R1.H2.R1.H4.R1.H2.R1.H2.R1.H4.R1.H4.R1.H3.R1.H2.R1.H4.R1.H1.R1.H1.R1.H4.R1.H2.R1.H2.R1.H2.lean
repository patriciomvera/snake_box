import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s19579 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981896879154085912) (lf 90117) (lf 90117)) (node (lf 1351139265865949226) (lf 1099000915765919782) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1794139) (lf 9003056040948131495986) (lf 1794139) (lf 1794139)) (lf 8658067577)) (node (node (lf 24740957921293) (lf 1080963973643681832) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968320663) (lf 122609103372362) (lf 135801968320663) (lf 135801968320663)) (lf 1990885) (lf 3359031)) (node (node (lf 12282159239) (lf 1117004869854494772) (lf 12282159239) (lf 12282159239)) (node (lf 1135011022429913244) (lf 7305757404690416893960) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1957999) (lf 3424633)) (node (node (lf 1826977) (lf 1004393985495842824) (lf 1826977) (lf 1826977)) (node (lf 14765629636) (lf 134148204101644) (lf 14765629636) (lf 14765629636)) (lf 9150697582724241866934) (lf 918833289694183440))) (node (node (node (lf 1409359877) (lf 9298275989428408090648) (lf 1409359877) (lf 1409359877)) (node (lf 16107552912) (lf 1099000916571226162) (lf 16107552912) (lf 16107552912)) (node (lf 1810525) (lf 8560181066288524214332) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 13892706443) (lf 1135020364117164072) (lf 13892706443) (lf 13892706443)) (node (lf 66524279021593) (lf 1099005860212703327) (lf 66524279021593) (lf 66524279021593)) (lf 2007269) (lf 3342661)) (node (node (lf 12416458905) (lf 1135019268766662714) (lf 12416458905) (lf 12416458905)) (node (lf 1630403) (lf 9002902895471056437256) (lf 1630403) (lf 1630403)) (lf 70926084186217) (lf 3441023)) (node (node (lf 1319069) (lf 1044957718224109576) (lf 1319069) (lf 1319069)) (node (lf 925793) (lf 7453367392674450538516) (lf 925793) (lf 925793)) (lf 8255135803) (lf 8265069165716397735952))) (node (node (node (lf 10134560903) (lf 9297996768450533867548) (lf 10134560903) (lf 10134560903)) (node (lf 33538661834773) (lf 1004418178241675324) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103053766813) (lf 1044943972449714246) (lf 139103053766813) (lf 139103053766813)) (lf 3277077)) (node (node (lf 12013707411) (lf 1008906378532012076) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 1098953083653816328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15503777959) (lf 3490139)) (node (node (lf 14698373275) (lf 1080983771027472474) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575395639430) (lf 846767993437601804) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577880243) (lf 6715299469142098378768)) (node (node (lf 1368103) (lf 127550328922124) (lf 1368103) (lf 1368103)) (node (lf 1728709) (lf 1044926380263669798) (lf 1728709) (lf 1728709)) (lf 68727329235005) (lf 9150287705672744402968))) (node (node (node (lf 684626317392527492) (lf 102258474057768) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416622741) (lf 1098986069003329604) (lf 12416622741) (lf 12416622741)) (lf 1843423) (lf 3162407)) (node (node (lf 10182836931263069331460) (lf 1008926169741606956) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570860085) (lf 8560054936911655288840) (lf 68723570860085) (lf 68723570860085)) (lf 7315742795) (lf 3178861)) (node (node (lf 990879889489084564) (lf 9298167932724164952142) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175328519691862294538) (lf 101162317971468) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980549861) (lf 981863889644093456)) (node (node (lf 1333122668064743462) (lf 1004423673115541524) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12618104422856248672278) (lf 8560181056392919564330) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1007735) (lf 918829991696121880)))) (node (node (node (node (lf 286739) (lf 1135019266484961304) (lf 286739) (lf 286739)) (node (lf 11142328850567594819598) (lf 1004410480452206634) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 7305793459875714990136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658034785)) (node (node (lf 9887652997285959254020) (lf 927843783054671912) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107986675685179542) (lf 1044950569250971730) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1990891) (lf 3359035)) (node (node (lf 13745439023113) (lf 8265123228703135580212) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 846751503984590856) (lf 1548473) (lf 1548473)) (lf 7449927727) (lf 3539321)) (node (node (lf 1237135) (lf 846751500964691976) (lf 1237135) (lf 1237135)) (node (lf 131405532717199) (lf 7231889370199221420052) (lf 131405532717199) (lf 131405532717199)) (lf 13872528070710259515448) (lf 9150395787665754980368))) (node (node (node (lf 4630683653) (lf 112160655343644) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 1004411580903374904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 1098981670956924988) (lf 68725987057693) (lf 68725987057693)) (lf 3293443)) (node (node (lf 7600842263877932630150) (lf 1135026961187029032) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622839) (lf 747672307484426248) (lf 16711622839) (lf 16711622839)) (lf 7047274567) (lf 3293515)) (node (node (lf 3959660571) (lf 9150666026733141884986) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 9003056017858387312648) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17248952553) (lf 2953117731)) (node (node (lf 1319057) (lf 81370235961356) (lf 1319057) (lf 1319057)) (node (lf 1513271053890732048) (lf 9002893894868871446548) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 16980598971) (lf 8265123208911926280208))) (node (node (node (lf 13355835527) (lf 1008918477186793500) (lf 13355835527) (lf 13355835527)) (node (lf 64325524332597) (lf 891820484734795844) (lf 64325524332597) (lf 64325524332597)) (lf 139103322218701) (lf 3408153)) (node (node (lf 12013756563) (lf 1080966172666970156) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 7305577260705321746440) (lf 138001394393267) (lf 138001394393267)) (lf 7584161833) (lf 3277149)) (node (node (lf 51129237069845) (lf 1117015866581385312) (lf 51129237069845) (lf 51129237069845)) (node (lf 4765294601) (lf 1044928579017981964) (lf 4765294601) (lf 4765294601)) (lf 2007157) (lf 8855121781696298680336)) (node (node (lf 88859811120682653817520134) (lf 134148203995148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832787605) (lf 801734199408476202) (lf 14832787605) (lf 14832787605)) (lf 114852675792889672121417788) (lf 819738698689347608))) (node (node (node (lf 83572548509828) (lf 131948911886376) (lf 83572548509828) (lf 83572548509828)) (node (lf 16443154581) (lf 1004418178912763974) (lf 16443154581) (lf 16443154581)) (lf 1843297) (lf 3162411)) (node (node (lf 10268876933) (lf 1135039055815114796) (lf 10268876933) (lf 10268876933)) (node (lf 33538661785629) (lf 7305712368694143107080) (lf 33538661785629) (lf 33538661785629)) (lf 16846250187) (lf 3342701)) (node (node (lf 990895282853224596) (lf 9298140915524447191126) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 129207314784459) (lf 1044938474622779404) (lf 129207314784459) (lf 129207314784459)) (lf 8121147479) (lf 1134986279256391696)) (node (node (lf 90068884478223274941366282) (lf 122605479493652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430036119) (lf 828760195219259442) (lf 14430036119) (lf 14430036119)) (lf 115457138689183988937637950) (lf 918833290231054360)))) (node (node (node (node (lf 1204357) (lf 9298122867041077215256) (lf 1204357) (lf 1204357)) (node (lf 11745419407) (lf 1044957720505810986) (lf 11745419407) (lf 11745419407)) (node (lf 138003407855819) (lf 990893080339775544) (lf 138003407855819) (lf 138003407855819)) (lf 17249050849)) (node (node (lf 5301723147) (lf 1135009369000722472) (lf 5301723147) (lf 5301723147)) (node (lf 31339772813337) (lf 1098993765584724050) (lf 31339772813337) (lf 31339772813337)) (lf 7852597349) (lf 3522875)) (node (node (lf 10330428900450345598984) (lf 9150666023434607001652) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2105529) (lf 7748515291257270468616) (lf 2105529) (lf 2105529)) (lf 16175194319) (lf 3391869)) (node (node (lf 2214830105) (lf 1004410478170505224) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998018190) (lf 7748434233061047418900) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130793) (lf 9297978747454954586128))) (node (node (node (lf 1220741) (lf 1116978477548240924) (lf 1220741) (lf 1220741)) (node (lf 133602945179827) (lf 990893079467360312) (lf 133602945179827) (lf 133602945179827)) (node (lf 1567320846489067548) (lf 8560181070686570725444) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3260685)) (node (node (lf 2214731789) (lf 1117024657037197352) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 846751500762972168) (lf 16711622809) (lf 16711622809)) (lf 16040927463) (lf 3227987)) (node (node (lf 10537361555) (lf 1080977173957705806) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 801722100888010764) (lf 1630279) (lf 1630279)) (lf 7852679219) (lf 138552156323875)) (node (node (lf 352291) (lf 122608163454988) (lf 352291) (lf 352291)) (node (lf 12470404365078690807826) (lf 6936741474914936373286) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16846250171) (lf 9150666003643397701648))) (node (node (node (lf 1122313) (lf 8043708243428550230044) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 945863680263340100) (lf 134702591025331) (lf 134702591025331)) (lf 16980353181) (lf 3391773)) (node (node (lf 1220629) (lf 123158993305644) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 9002677715489687502856) (lf 138001260109995) (lf 138001260109995)) (lf 1117024664621465828) (lf 3408225)) (node (node (lf 51131384569877) (lf 1135043459230433400) (lf 51131384569877) (lf 51131384569877)) (node (lf 860229) (lf 882803388063301644) (lf 860229) (lf 860229)) (lf 13724918087124272316468) (lf 6715317483540607893520)) (node (node (lf 126456052433063) (lf 1004400583371014164) (lf 126456052433063) (lf 126456052433063)) (node (lf 1810629) (lf 828755797172748330) (lf 1810629) (lf 1810629)) (lf 1153060609606975676) (lf 1116976278524985368))) (node (node (node (lf 5033271307) (lf 927837185984806952) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 1044957722384859206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1153045214564941984) (lf 3391789)) (node (node (lf 6641530511650192507012) (lf 1117004869451841582) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 95509714816837451367415836) (lf 6936804508817045258248) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 68726792478765) (lf 3457393)) (node (node (lf 221199) (lf 9298167939321234718810) (lf 221199) (lf 221199)) (node (lf 8043708269824413548682) (lf 945863679390810124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130791) (lf 963849490866208784)) (node (node (lf 128654538793098) (lf 1004403883113906214) (lf 128654538793098) (lf 128654538793098)) (node (lf 2040023) (lf 7305793456577180106802) (lf 2040023) (lf 2040023)) (lf 2105567) (lf 9297969744653746339864)))) (node (node (node (node (lf 1204363) (lf 8855446045267516456984) (lf 1204363) (lf 1204363)) (node (lf 1071952929991475342) (lf 1004410480989077554) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191345281055680184474) (lf 7305793462074738245692) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105593)) (node (node (lf 9731956875) (lf 136353133035560) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 1098999263142862940) (lf 66524279136281) (lf 66524279136281)) (lf 7852564549) (lf 3178821)) (node (node (lf 10805780629) (lf 8265069186607118663734) (lf 10805780629) (lf 10805780629)) (node (lf 581699) (lf 9002893888271801679880) (lf 581699) (lf 581699)) (lf 16040911023) (lf 3539325)) (node (node (lf 6509830169) (lf 1004418174752014344) (lf 6509830169) (lf 6509830169)) (node (lf 647185) (lf 7305757411287486660628) (lf 647185) (lf 647185)) (lf 16712016057) (lf 1008918476381487120))) (node (node (node (lf 4764803079) (lf 1080949679992438812) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376486105234) (lf 1099000916973879352) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16980353243) (lf 8560235113882099269700) (lf 16980353243) (lf 16980353243)) (lf 3408145)) (node (node (lf 1204243) (lf 112162266054700) (lf 1204243) (lf 1204243)) (node (lf 67624059232307) (lf 945830694041518088) (lf 67624059232307) (lf 67624059232307)) (lf 16040911047) (lf 3424599)) (node (node (lf 12550627475) (lf 1008923977966157910) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 909808493555515404) (lf 127008023109831) (lf 127008023109831)) (lf 16846332147) (lf 5756068777307456864272)) (node (node (lf 1867956) (lf 122608834625548) (lf 1867956) (lf 1867956)) (node (lf 16309248211) (lf 8560136018197622521894) (lf 16309248211) (lf 16309248211)) (lf 68727732084845) (lf 6862891440528599253016))) (node (node (node (lf 2751602697) (lf 8855446047466539712540) (lf 2751602697) (lf 2751602697)) (node (lf 12148170901) (lf 1044942872669577284) (lf 12148170901) (lf 12148170901)) (lf 794719) (lf 3408159)) (node (node (lf 10182728842672787832836) (lf 1008919572671741996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126002723126591642) (lf 6789167505832317108232) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 136355549880550) (lf 3162467)) (node (node (lf 85837127663781805736280076) (lf 8265123242996786741326) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 882806686598234124) (lf 1663051) (lf 1663051)) (lf 16443662517) (lf 8855139796094808195088)) (node (node (lf 31338833174537) (lf 1004411578487455764) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613973) (lf 9002857878166480322602) (lf 1613973) (lf 1613973)) (lf 1153060609204125884) (lf 1008889885857513496))) (node (node (node (lf 13624270987) (lf 112162266054696) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 1004418179181199434) (lf 101717107859607) (lf 101717107859607)) (lf 942187) (lf 3408175)) (node (node (lf 10268893319) (lf 927853685504589876) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021021) (lf 8560117987306438590472) (lf 139100906021021) (lf 139100906021021)) (lf 13429734148749317144620) (lf 3277173)) (node (node (lf 86441664369572614215221262) (lf 9298276029010826690656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793849541) (lf 1098986069003108364) (lf 121509793849541) (lf 121509793849541)) (lf 16577880247) (lf 1116971880478507024)) (node (node (lf 59927477723179) (lf 1004413778718703654) (lf 59927477723179) (lf 59927477723179)) (node (lf 2040033) (lf 8560181060790966075442) (lf 2040033) (lf 2040033)) (lf 2023663) (lf 9297978751853001097240))))) (node (node (node (node (node (lf 155653) (lf 1008918476918358040) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 828755794152849450) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 7231970454783723536440) (lf 51133398278219) (lf 51133398278219)) (lf 8658067569)) (node (node (lf 9887580933094851559428) (lf 1116992771199516712) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 828762948696850582) (lf 1099000918181838922) (lf 828762948696850582) (lf 828762948696850582)) (lf 1876163) (lf 3424567)) (node (node (lf 14429905047) (lf 1135019268364009524) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 7748479262460251439112) (lf 516155) (lf 516155)) (lf 7584211051) (lf 3449251)) (node (node (lf 1269911) (lf 1004396184519131144) (lf 1269911) (lf 1269911)) (node (lf 5302214727) (lf 6936723450620822208532) (lf 5302214727) (lf 5302214727)) (lf 2039929) (lf 7600869285471334072336))) (node (node (node (lf 4630585349) (lf 85764860084252) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 1004406083345154104) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 9002902924058358759484) (lf 68725987057755) (lf 68725987057755)) (lf 3187075)) (node (node (lf 11745222791) (lf 1008923970718318632) (lf 11745222791) (lf 11745222791)) (node (lf 12416639157) (lf 1099005867393450088) (lf 12416639157) (lf 12416639157)) (lf 1876165) (lf 3162443)) (node (node (lf 12416393353) (lf 8265105217603160948794) (lf 12416393353) (lf 12416393353)) (node (lf 1663171) (lf 8560280116893024223240) (lf 1663171) (lf 1663171)) (lf 7584194665) (lf 3506559)) (node (node (lf 15100813469) (lf 122604674187272) (lf 15100813469) (lf 15100813469)) (node (lf 794641) (lf 8117450179329202356244) (lf 794641) (lf 794641)) (lf 16980599027) (lf 8855364976076177129488))) (node (node (node (lf 11208302727) (lf 927853683893977116) (lf 11208302727) (lf 11208302727)) (node (lf 64325524299827) (lf 1044957721713770556) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101305037) (lf 9003056051943247773766) (lf 15101305037) (lf 15101305037)) (lf 3293461)) (node (node (lf 14161191059) (lf 1080963973643681836) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 6789068426640514777096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1908841) (lf 3539291)) (node (node (lf 8043618171440365453450) (lf 1117012568046501978) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1044926379994693644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315731) (lf 918817896531165200)) (node (node (lf 30239724216359) (lf 127558314950668) (lf 30239724216359) (lf 30239724216359)) (node (lf 2007251) (lf 6789203553321033809962) (lf 2007251) (lf 2007251)) (lf 68726792364093) (lf 9297861658262689251352))) (node (node (node (lf 79174032212100) (lf 13690568744) (lf 79174032212100) (lf 79174032212100)) (node (lf 16443187381) (lf 1099000917779185732) (lf 16443187381) (lf 16443187381)) (lf 1827035) (lf 3211559)) (node (node (lf 10268876947) (lf 1080983764853276716) (lf 10268876947) (lf 10268876947)) (node (lf 33539064438813) (lf 6789203534629336137736) (lf 33539064438813) (lf 33539064438813)) (lf 7315742763) (lf 3244397)) (node (node (lf 8117414157133615939732) (lf 9150666037728258162766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 120410416455883) (lf 1098979471933243404) (lf 120410416455883) (lf 120410416455883)) (lf 16980549813) (lf 1008885487810969616)) (node (node (lf 1333122668064743432) (lf 1044916484390510612) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12618104422856248573974) (lf 1044928579286925354) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1007727) (lf 8043564126041450856472)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265069170114444247064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 1004418177033715754) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439179) (lf 8560172056890246201400) (lf 121510733439179) (lf 121510733439179)) (lf 8657969249)) (node (node (lf 9887652997286160605188) (lf 981886979388424232) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1107986125593821334) (lf 1044957723190165586) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1089999768121016514) (lf 3391803)) (node (node (lf 31337759285257) (lf 9150566944242804670516) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548449) (lf 9002857859474782650376) (lf 1548449) (lf 1548449)) (lf 7449731119) (lf 3187075)) (node (node (lf 1826967) (lf 846751503112175624) (lf 1826967) (lf 1826967)) (node (lf 1071978770998051014) (lf 8560054943508725055508) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 13872496543863466164280) (lf 7896026197850478526480))) (node (node (node (lf 10000343173) (lf 981870486713860124) (lf 10000343173) (lf 10000343173)) (node (lf 92487031319405306755432466) (lf 1004413779926663224) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567320846489067610) (lf 7453376426261984362564) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3318163)) (node (node (lf 1187857) (lf 1080987063388209192) (lf 1187857) (lf 1187857)) (node (lf 136901614297241) (lf 765686706262343688) (lf 136901614297241) (lf 136901614297241)) (lf 7047274535) (lf 3211601)) (node (node (lf 6107144219) (lf 963883583645859918) (lf 6107144219) (lf 6107144219)) (node (lf 15369609413) (lf 1098953083654602760) (lf 15369609413) (lf 15369609413)) (lf 140753663541480) (lf 4496654376)) (node (node (lf 15100813457) (lf 122605478772748) (lf 15100813457) (lf 15100813457)) (node (lf 1728595) (lf 8560181044298291658772) (lf 1728595) (lf 1728595)) (lf 16846315739) (lf 8855446040869469945872))) (node (node (node (lf 11208417415) (lf 1080976071224852508) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 1004411581708681284) (lf 64325255864341) (lf 64325255864341)) (lf 123709890863261) (lf 3424537)) (node (node (lf 14161240211) (lf 113263388508204) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 8117233999950018412552) (lf 103916399583387) (lf 103916399583387)) (lf 8121032745) (lf 3293533)) (node (node (lf 18143888187405) (lf 1135030265090900064) (lf 18143888187405) (lf 18143888187405)) (node (lf 860231) (lf 1098971775351734284) (lf 860231) (lf 860231)) (lf 68727597867061) (lf 9150269686876188377104)) (node (node (lf 100617059360903) (lf 134155384815628) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443400389) (lf 6936804527508742930474) (lf 16443400389) (lf 16443400389)) (lf 139105067245757) (lf 112160386908184))) (node (node (node (lf 1138699) (lf 136347495268392) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759956) (lf 990900776048754758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8657838173) (lf 3244331)) (node (node (lf 12147957909) (lf 1135043453861691436) (lf 12147957909) (lf 12147957909)) (node (lf 68723570810925) (lf 8560090965708674318344) (lf 68723570810925) (lf 68723570810925)) (lf 16846250155) (lf 3285391)) (node (node (lf 270351) (lf 8855446079352376918102) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 1098981670956531724) (lf 129207314800843) (lf 129207314800843)) (lf 8121147447) (lf 819734300642869264)) (node (node (lf 90068884532266470469812234) (lf 1098959680724262932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116066455) (lf 7231970451485188653106) (lf 135804116066455) (lf 135804116066455)) (lf 2105595) (lf 8043591147639215128600)))) (node (node (node (node (lf 1597573) (lf 8265123213309972791320) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 1099000916034355242) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 9003002001051137835064) (lf 120410684874907) (lf 120410684874907)) (lf 2105597)) (node (node (lf 3154239495) (lf 113263388508200) (lf 3154239495) (lf 3154239495)) (node (lf 66524279136309) (lf 1099000918718709842) (lf 66524279136309) (lf 66524279136309)) (lf 7047258181) (lf 3178813)) (node (node (lf 10268893333) (lf 9298276004821570879540) (lf 10268893333) (lf 10268893333)) (node (lf 2105505) (lf 8117450172732132589576) (lf 2105505) (lf 2105505)) (lf 16040943823) (lf 3416479)) (node (node (lf 2214830097) (lf 1004411577682149384) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 7231952420594004721684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17249018101) (lf 918836588229115920))) (node (node (node (lf 1613957) (lf 1134992876326158364) (lf 1613957) (lf 1613957)) (node (lf 837769598330101906) (lf 1004423675531460664) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 15101305051) (lf 891820485607211076) (lf 15101305051) (lf 15101305051)) (lf 3293453)) (node (node (lf 10035172900632860393480) (lf 1135039055815114792) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1116994424628740248) (lf 882780298318807048) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 16577798375) (lf 3277139)) (node (node (lf 10537361547) (lf 1117005970976735310) (lf 10537361547) (lf 10537361547)) (node (lf 5839118407) (lf 846758097832804364) (lf 5839118407) (lf 5839118407)) (lf 8255332403) (lf 1008919579315667022)) (node (node (lf 417827) (lf 107756703440908) (lf 417827) (lf 417827)) (node (lf 12470512451469747699730) (lf 8560054953404329705510) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846119099) (lf 9298239956233342550032))) (node (node (node (lf 1677795335) (lf 8265069172313467502620) (lf 1677795335) (lf 1677795335)) (node (lf 12685058227) (lf 1004418178778546244) (lf 12685058227) (lf 12685058227)) (lf 139103053652125) (lf 3440925)) (node (node (lf 29139004497941) (lf 131955086458924) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109979) (lf 6272640657369000624136) (lf 138001260109979) (lf 138001260109979)) (lf 1117024664621465828) (lf 3440993)) (node (node (lf 51131384569869) (lf 8043744299713359953998) (lf 51131384569869) (lf 51131384569869)) (node (lf 565257) (lf 1044932977064558604) (lf 565257) (lf 565257)) (lf 13724936101522781798452) (lf 918820095554453520)) (node (node (lf 126455515504774) (lf 1004403881905946644) (lf 126455515504774) (lf 126455515504774)) (node (lf 2007261) (lf 9002839863767970807850) (lf 2007261) (lf 2007261)) (lf 9445872513900345000124) (lf 1134990677302902808))) (node (node (node (lf 2885804043) (lf 1008901980485435432) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 122608834936902) (lf 101717107957927) (lf 101717107957927)) (lf 843877) (lf 3506477)) (node (node (lf 3691192343) (lf 8265105211006091182126) (lf 3691192343) (lf 3691192343)) (node (lf 12685107381) (lf 7231952413996934955016) (lf 12685107381) (lf 12685107381)) (lf 68727060930605) (lf 3482023)) (node (node (lf 188431) (lf 9298276025712291807322) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 990899676335603724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712130775) (lf 981863889644126224)) (node (node (lf 128655344099466) (lf 1004406082137194534) (lf 128655344099466) (lf 128655344099466)) (node (lf 1761433) (lf 8560172053591711318066) (lf 1761433) (lf 1761433)) (lf 2056439) (lf 918834389742698520)))) (node (node (node (node (lf 873778601320824964) (lf 9150593950447406153752) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1433745) (lf 1004411580500721714) (lf 1433745) (lf 1433745)) (node (lf 9224371956933029675162) (lf 8560172059089269456956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17248952545)) (node (node (lf 9731956871) (lf 138552156323880) (lf 9731956871) (lf 9731956871)) (node (lf 31339638497305) (lf 1099000919389798492) (lf 31339638497305) (lf 31339638497305)) (lf 16443580645) (lf 3227973)) (node (node (lf 10268876937) (lf 8265123229802647207990) (lf 10268876937) (lf 10268876937)) (node (lf 614467) (lf 8117459179931387346952) (lf 614467) (lf 614467)) (lf 16040714415) (lf 3359103)) (node (node (lf 6509830161) (lf 990866691188293640) (lf 6509830161) (lf 6509830161)) (node (lf 7584096335) (lf 8560136008302017871892) (lf 7584096335) (lf 7584096335)) (lf 9445854497302812360888) (lf 1080976070419546128))) (node (node (node (lf 2617368583) (lf 918833290499489820) (lf 2617368583) (lf 2617368583)) (node (lf 1089973376620322962) (lf 1004410481660166204) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832853149) (lf 1044942872938086468) (lf 14832853149) (lf 14832853149)) (lf 3440913)) (node (node (lf 3422724115) (lf 1080962874132037676) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 990866690986311688) (lf 32439015923739) (lf 32439015923739)) (lf 16040911015) (lf 3490135)) (node (node (lf 14698111123) (lf 1080981572004216918) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575865442498) (lf 1044916484389896204) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16443662547) (lf 684626310882066448)) (node (node (lf 1867908) (lf 122609103093772) (lf 1867908) (lf 1867908)) (node (lf 14698569875) (lf 846767996659007526) (lf 14698569875) (lf 14698569875)) (lf 70926889558125) (lf 918820096091324440))) (node (node (node (lf 2751668233) (lf 9150666010240467468316) (lf 2751668233) (lf 2751668233)) (node (lf 16443154611) (lf 1044957722250641476) (lf 16443154611) (lf 16443154611)) (lf 778331) (lf 3440927)) (node (node (lf 10182836931263069331474) (lf 1080977167783411756) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1548349) (lf 6936741458422261956616) (lf 1548349) (lf 1548349)) (lf 136355549880548) (lf 3195235)) (node (node (lf 103914386186389) (lf 9298140911126400680014) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175328519692063694914) (lf 891813885987192844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980582645) (lf 79167790317584)) (node (node (lf 57728185999399) (lf 1004413777510744084) (lf 57728185999399) (lf 57728185999399)) (node (lf 2007189) (lf 7305793452179133595690) (lf 2007189) (lf 2007189)) (lf 1056891) (lf 1080947480969183256))) (node (node (node (lf 11476885643) (lf 1080962874132037672) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 1044946171204460618) (lf 135802102669479) (lf 135802102669479)) (lf 106994141370981130044981282) (lf 3162419)) (node (node (lf 12282175639) (lf 981896881033134132) (lf 12282175639) (lf 12282175639)) (node (lf 12685058205) (lf 828737105475076104) (lf 12685058205) (lf 12685058205)) (lf 13429788193594314407980) (lf 3309941)) (node (node (lf 1319067) (lf 127558314950719) (lf 1319067) (lf 1319067)) (node (lf 120960038027460) (lf 1044943972181000204) (lf 120960038027460) (lf 120960038027460)) (lf 16577781975) (lf 1134986279256424464)) (node (node (lf 59926403964941) (lf 1004418176765280294) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843353) (lf 891810590002561074) (lf 1843353) (lf 1843353)) (lf 2023647) (lf 918836588765986840))))) (node (node (node (node (node (lf 155659) (lf 1080976070956417048) (lf 155659) (lf 155659)) (node (lf 11142328850567594852390) (lf 1004403883382341674) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033349713947) (lf 8117414170323392626744) (lf 50033349713947) (lf 50033349713947)) (lf 8658067553)) (node (node (lf 9887652990688889487364) (lf 1135007169977434152) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107986675685277862) (lf 990907373118521426) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1925351) (lf 3506487)) (node (node (lf 7896026202252887867526) (lf 8265069185507607035956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 8117414143935113560072) (lf 516151) (lf 516151)) (lf 7584211047) (lf 3473785)) (node (node (lf 1269903) (lf 828737102455177224) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 6789167512429386874900) (lf 131405532717255) (lf 131405532717255)) (lf 66528440295481) (lf 8264952072126085890064))) (node (node (node (lf 1409392645) (lf 819740897712603164) (lf 1409392645) (lf 1409392645)) (node (lf 32439284441139) (lf 882806688410271800) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 1044938474891575356) (lf 53332555816989) (lf 53332555816989)) (lf 3195139)) (node (node (lf 13892706439) (lf 1008926169741606952) (lf 13892706439) (lf 13892706439)) (node (lf 101717107974297) (lf 134155384815724) (lf 101717107974297) (lf 101717107974297)) (lf 1892455) (lf 3244363)) (node (node (lf 6789122479188201341064) (lf 9298140900131284402234) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1728707) (lf 9003001974662858768392) (lf 1728707) (lf 1728707)) (lf 13577380161132323242088) (lf 3539327)) (node (node (lf 10805780625) (lf 1098953083654496264) (lf 10805780625) (lf 10805780625)) (node (lf 925713) (lf 8560172037099036901396) (lf 925713) (lf 925713)) (lf 16980599019) (lf 9150512881256066826256))) (node (node (node (lf 13355786375) (lf 963882480913006620) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 122608163848252) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980386013) (lf 1098987168515063878) (lf 16980386013) (lf 16980386013)) (lf 3326229)) (node (node (lf 12013723795) (lf 1116992771199516716) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 6936642379230459625480) (lf 103916399648939) (lf 103916399648939)) (lf 8121098345) (lf 3195229)) (node (node (lf 1286173) (lf 1135026966556016730) (lf 1286173) (lf 1286173)) (node (lf 581701) (lf 828755793682972684) (lf 581701) (lf 581701)) (lf 16846315699) (lf 7600743184681767469072)) (node (node (lf 56628540137479) (lf 7248535564) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728661) (lf 6936777505910978658346) (lf 1728661) (lf 1728661)) (lf 114852675792889672658419772) (lf 83565836828696))) (node (node (node (lf 83572078723204) (lf 113254932512808) (lf 83572078723204) (lf 83572078723204)) (node (lf 12685058197) (lf 1004413780866187334) (lf 12685058197) (lf 12685058197)) (lf 1827031) (lf 3375401)) (node (node (lf 10537312403) (lf 1080987063388209196) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860077) (lf 6936777487219280986120) (lf 68723570860077) (lf 68723570860077)) (lf 16040943819) (lf 3260781)) (node (node (lf 990895282853224602) (lf 8265123247394833252438) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 129206509478091) (lf 882808885621522444) (lf 129206509478091) (lf 129206509478091)) (lf 16443547829) (lf 1080943082922639376)) (node (node (lf 1400875) (lf 1044957719029415956) (lf 1400875) (lf 1400875)) (node (lf 14430134471) (lf 9003056036550084984874) (lf 14430134471) (lf 14430134471)) (lf 974943) (lf 8264925054926368129048)))) (node (node (node (node (lf 1106053) (lf 8855364980474223640600) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 1004423674591936554) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139083) (lf 882806689282687032) (lf 138003542139083) (lf 138003542139083)) (lf 17249050873)) (node (node (lf 1171471) (lf 1008908577555300392) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 115455969452114) (lf 1515577) (lf 1515577)) (lf 1876069) (lf 3440955)) (node (node (lf 10330320810210796666888) (lf 8855446060660679245876) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2105533) (lf 7305793433487435923464) (lf 2105533) (lf 2105533)) (lf 16175194347) (lf 3219847)) (node (node (lf 1826959) (lf 1004406080123928584) (lf 1826959) (lf 1826959)) (node (lf 999912930287337614) (lf 6936777493816350752788) (lf 999912930287337614) (lf 999912930287337614)) (lf 13872528070710259417144) (lf 8043600150440423374864))) (node (node (node (lf 1122437) (lf 1008892084880736284) (lf 1122437) (lf 1122437)) (node (lf 102816619602099) (lf 945857083193573432) (lf 102816619602099) (lf 102816619602099)) (node (lf 1567305453124927516) (lf 7748524331441874059332) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3326211)) (node (node (lf 9346855575561) (lf 1117015860944044072) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 801715503818178568) (lf 12416622745) (lf 12416622745)) (lf 7449927719) (lf 3162451)) (node (node (lf 6107127819) (lf 981897982155374670) (lf 6107127819) (lf 6107127819)) (node (lf 13758931077) (lf 747678904554258444) (lf 13758931077) (lf 13758931077)) (lf 1990771) (lf 123158994116704)) (node (node (lf 1843361) (lf 122606686879756) (lf 1843361) (lf 1843361)) (node (lf 63228026216531) (lf 1044916484659019796) (lf 63228026216531) (lf 63228026216531)) (lf 16846315707) (lf 9150593946049359642640))) (node (node (node (lf 13355901063) (lf 1117004868243882012) (lf 13355901063) (lf 13355901063)) (node (lf 64325524299797) (lf 909834883244310596) (lf 64325524299797) (lf 64325524299797)) (lf 16980353229) (lf 3490073)) (node (node (lf 14161436819) (lf 117661435084844) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 8559955857719852957704) (lf 138001394393259) (lf 138001394393259)) (lf 136905372803303) (lf 3318163)) (node (node (lf 33537050976269) (lf 1117024662674407536) (lf 33537050976269) (lf 33537050976269)) (node (lf 581641) (lf 828760191729549324) (lf 581641) (lf 581641)) (lf 13724936103172250681444) (lf 9297843639466133225488)) (node (node (lf 127005875364007) (lf 1004393986301149204) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584277) (lf 7231952432688632627242) (lf 14161584277) (lf 14161584277)) (lf 139104664395965) (lf 1008889885857480728))) (node (node (node (lf 1006739467) (lf 138546786959400) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 1004423676470984774) (lf 31339772796967) (lf 31339772796967)) (lf 12987084341976450695200) (lf 3326251)) (node (node (lf 10537312389) (lf 9150395804158429397038) (lf 10537312389) (lf 10537312389)) (node (lf 68723570810909) (lf 801715507710803976) (lf 68723570810909) (lf 68723570810909)) (lf 15772246187) (lf 3375473)) (node (node (lf 778273) (lf 8855446081551400173658) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 891820483057057804) (lf 120410416439435) (lf 120410416439435)) (lf 7986798647) (lf 112159850070032)) (node (node (lf 102266259726474) (lf 1099000914557960212) (lf 102266259726474) (lf 102266259726474)) (node (lf 9076798001593970114710) (lf 8560136024794692288562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591) (lf 8264952076524132401176)))) (node (node (node (node (lf 1138823) (lf 9150566928849641881624) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 1004403883919212594) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407790235) (lf 1044936275868319800) (lf 138003407790235) (lf 138003407790235)) (lf 17249018097)) (node (node (lf 5301723143) (lf 123158993305640) (lf 5301723143) (lf 5301723143)) (node (lf 31339772715033) (lf 1044957723861254236) (lf 31339772715033) (lf 31339772715033)) (lf 7852630117) (lf 3350935)) (node (node (lf 10268893321) (lf 8264979114614571089974) (lf 10268893321) (lf 10268893321)) (node (lf 140750106329248) (lf 8560172030501967134728) (lf 140750106329248) (lf 140750106329248)) (lf 16040943791) (lf 3473789)) (node (node (lf 6509830173) (lf 1004413776705437704) (lf 6509830173) (lf 6509830173)) (node (lf 794703) (lf 8560117993903508357140) (lf 794703) (lf 794703)) (lf 16712114409) (lf 927853683088670736))) (node (node (node (lf 1105927) (lf 112160655376412) (lf 1105927) (lf 1105927)) (node (lf 1089973376620331187) (lf 1044957721445335096) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 123709890977997) (lf 9002902928456405270596) (lf 123709890977997) (lf 123709890977997)) (lf 3326221)) (node (node (lf 9731956873) (lf 1135043453861691432) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 891787497707765768) (lf 1531963) (lf 1531963)) (lf 15638257863) (lf 3293523)) (node (node (lf 12550643867) (lf 1135020369486250062) (lf 12550643867) (lf 12550643867)) (node (lf 47834057990151) (lf 882786895388639244) (lf 47834057990151) (lf 47834057990151)) (lf 7718199347) (lf 1008923977362178134)) (node (node (lf 15369412741) (lf 107758515421196) (lf 15369412741) (lf 15369412741)) (node (lf 12470512453668770955282) (lf 8560118003799113007142) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 9298289549712696230074) (lf 702645107438092312))) (node (node (node (lf 22541666230281) (lf 8855364982673246896156) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915996995733) (lf 990899676537126980) (lf 103915996995733) (lf 103915996995733)) (lf 9298167940976811278492) (lf 3490077)) (node (node (lf 29138736029701) (lf 136353133035564) (lf 29138736029701) (lf 29138736029701)) (node (lf 1126003273486450842) (lf 6936723444023752441864) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 131957033582820) (lf 3490145)) (node (node (lf 85835946946058649289785356) (lf 8265105228598277226574) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7046995977) (lf 97863783038988) (lf 7046995977) (lf 7046995977)) (lf 16712114419) (lf 7600761199080276983824)) (node (node (lf 126456052375686) (lf 1004406080929234964) (lf 126456052375686) (lf 126456052375686)) (node (lf 1810581) (lf 7231970447087142141994) (lf 1810581) (lf 1810581)) (lf 1153060609606779068) (lf 819738698689380376))) (node (node (node (lf 5033287691) (lf 1080959575597105192) (lf 5033287691) (lf 5033287691)) (node (lf 101717107957911) (lf 1098987168514957382) (lf 101717107957911) (lf 101717107957911)) (lf 876645) (lf 3522861)) (node (node (lf 5838675991) (lf 918834391621746740) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 7305739390291907379208) (lf 12685107357) (lf 12685107357)) (lf 13429788193594314408036) (lf 3178869)) (node (node (lf 778263) (lf 9150666047623862812768) (lf 778263) (lf 778263)) (node (lf 8634058123378647646346) (lf 1044942872669356044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16712130743) (lf 1008885487811002384)) (node (node (lf 1053944579064422538) (lf 1004410480183771174) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16711950551) (lf 882803390747803698) (lf 16711950551) (lf 16711950551)) (lf 2056431) (lf 8264961083723387158552)))) (node (node (node (node (lf 1089541) (lf 9298167903037351002136) (lf 1089541) (lf 1089541)) (node (lf 1974447) (lf 1004418177570586674) (lf 1974447) (lf 1974447)) (node (lf 9224371956933029609626) (lf 882808888305942588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105585)) (node (node (lf 13892722831) (lf 1008919572671741992) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119913) (lf 127550597431391) (lf 66524279119913) (lf 66524279119913)) (lf 1908965) (lf 3260741)) (node (node (lf 12416393365) (lf 9298276005921082507318) (lf 12416393365) (lf 12416393365)) (node (lf 680003) (lf 8560181037701221892104) (lf 680003) (lf 680003)) (lf 8855513644349823500462) (lf 3383707)) (node (node (lf 10805813401) (lf 1004423672310235144) (lf 10805813401) (lf 10805813401)) (node (lf 6510206993) (lf 846758101054357524) (lf 6510206993) (lf 6510206993)) (lf 8389615707) (lf 1117004867438575632))) (node (node (node (lf 4765048839) (lf 9150395794262824747036) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 1004411581171810364) (lf 1482805) (lf 1482805)) (node (lf 139103053766861) (lf 9003056050843736145988) (lf 139103053766861) (lf 139103053766861)) (lf 3178773)) (node (node (lf 5570207763) (lf 1116991671687872556) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 1044909887320064008) (lf 67623924949035) (lf 67623924949035)) (lf 16577781959) (lf 3359067)) (node (node (lf 12550627467) (lf 1135024767532761174) (lf 12550627467) (lf 12550627467)) (node (lf 963883583311200390) (lf 765703198936973324) (lf 963883583311200390) (lf 963883583311200390)) (lf 16443662515) (lf 684626311150501904)) (node (node (lf 15302295684) (lf 122609640030220) (lf 15302295684) (lf 15302295684)) (node (lf 8929206034056095482002) (lf 7453367402570055188518) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727329366109) (lf 8043483061248158040088))) (node (node (node (lf 84122371432583) (lf 9298275991627431346204) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685090997) (lf 107759388057668) (lf 12685090997) (lf 12685090997)) (lf 778327) (lf 3490079)) (node (node (lf 10182836929063844724740) (lf 1008923970718318636) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064504365) (lf 7231889363602151653384) (lf 33539064504365) (lf 33539064504365)) (lf 1925227) (lf 3309923)) (node (node (lf 103914654638229) (lf 8855446074954330406990) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175256455500754599946) (lf 990893079265738764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 139104933028021) (lf 112159850037264)) (node (node (lf 57727112241161) (lf 1004418175557320724) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269451923604) (lf 8560172049193664806954) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1056887) (lf 1116976278525018136))) (node (node (node (lf 13624369291) (lf 1116991671687872552) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 1044957722653294666) (lf 100617327796375) (lf 100617327796375)) (lf 1892581) (lf 3227955)) (node (node (lf 14429659287) (lf 1008918478797406260) (lf 14429659287) (lf 14429659287)) (node (lf 16980091061) (lf 9002839845076273135624) (lf 16980091061) (lf 16980091061)) (lf 13429788191944845590572) (lf 3252619)) (node (node (lf 1319063) (lf 122604673400840) (lf 1319063) (lf 1319063)) (node (lf 13758972100) (lf 127550597431308) (lf 13758972100) (lf 13758972100)) (lf 16577781943) (lf 6715398548333900709904)) (node (node (lf 59927477723149) (lf 1004423674323501094) (lf 59927477723149) (lf 59927477723149)) (node (lf 2039961) (lf 8560235103986494619698) (lf 2039961) (lf 2039961)) (lf 1958111) (lf 8043618169236979400728))))) (node (node (node (node (node (lf 548875) (lf 1117004867975446552) (lf 548875) (lf 548875)) (node (lf 11142328850567594852366) (lf 1004406082405629994) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 846777892263657528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034801)) (node (node (lf 9887652997286160605194) (lf 112162668757032) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1107986675685277846) (lf 1004423677276291154) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1990887) (lf 3522871)) (node (node (lf 1253401) (lf 9150512901047276126260) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 8560136001704948105224) (lf 516143) (lf 516143)) (lf 7584210991) (lf 3506553)) (node (node (lf 1826971) (lf 1004403881100640264) (lf 1826971) (lf 1826971)) (node (lf 113813078204559) (lf 6936741465019331723284) (lf 113813078204559) (lf 113813078204559)) (lf 66528306077753) (lf 8855247882485865283600))) (node (node (node (lf 4630618117) (lf 837755296490520604) (lf 4630618117) (lf 4630618117)) (node (lf 63225878454323) (lf 1004410481391730744) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725718605853) (lf 9003056046445689634876) (lf 68725718605853) (lf 68725718605853)) (lf 3285391)) (node (node (lf 13892968591) (lf 1080983764853276712) (lf 13892968591) (lf 13892968591)) (node (lf 12416639129) (lf 666607512983797768) (lf 12416639129) (lf 12416639129)) (lf 7986815079) (lf 3260747)) (node (node (lf 1269787) (lf 9298167921729048674362) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1044909887589253128) (lf 1613893) (lf 1613893)) (lf 16175194345) (lf 1008892084880695324)) (node (node (lf 1319065) (lf 1099000913752653832) (lf 1319065) (lf 1319065)) (node (lf 7584096273) (lf 882786898073387028) (lf 7584096273) (lf 7584096273)) (lf 16980599003) (lf 9298086833846011674640))) (node (node (node (lf 11208351879) (lf 981896879422521372) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286613) (lf 1099000917242314812) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101304989) (lf 1099005860212736104) (lf 15101304989) (lf 15101304989)) (lf 3375385)) (node (node (lf 14161207443) (lf 1135007169977434156) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 7231790284410349322248) (lf 103916399648923) (lf 103916399648923)) (lf 66528037642281) (lf 3244381)) (node (node (lf 15944730714125) (lf 1080987069562355808) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047012421) (lf 882798990016725004) (lf 7047012421) (lf 7047012421)) (lf 16309182643) (lf 8264825971336519286800)) (node (node (lf 88859811084653856798556166) (lf 14966161420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16443482323) (lf 8560090984400371990570) (lf 16443482323) (lf 16443482323)) (lf 114852675792889672658288700) (lf 810731499300388888))) (node (node (node (lf 83572548509830) (lf 123151745122344) (lf 83572548509830) (lf 83572548509830)) (node (lf 16443220149) (lf 945864779774967878) (lf 16443220149) (lf 16443220149)) (lf 1827023) (lf 3522857)) (node (node (lf 10537345173) (lf 1117024657037197356) (lf 10537345173) (lf 10537345173)) (node (lf 68723570860061) (lf 7231925392399170682888) (lf 68723570860061) (lf 68723570860061)) (lf 16040943787) (lf 3309933)) (node (node (lf 990895282651873428) (lf 9150566962934502342742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 113813212455051) (lf 990895278289027084) (lf 113813212455051) (lf 113813212455051)) (lf 9298276040563618513076) (lf 1116971880478474256)) (node (node (lf 32438747504683) (lf 81371108990996) (lf 32438747504683) (lf 32438747504683)) (node (lf 16577650887) (lf 1098971775352274986) (lf 16577650887) (lf 16577650887)) (lf 909407) (lf 6715425574329711493144)))) (node (node (node (node (lf 1138821) (lf 9298086838244058185752) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1044928579018416170) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 8560181064089500958776) (lf 121510733373595) (lf 121510733373595)) (lf 17249050865)) (node (node (lf 3154255887) (lf 1080966172666970152) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813353) (lf 122609640243282) (lf 31339772813353) (lf 31339772813353)) (lf 7315726437) (lf 3506491)) (node (node (lf 10330428900450345598996) (lf 9150593965840568942644) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515681) (lf 7453367386077380771848) (lf 1515681) (lf 1515681)) (lf 16175194343) (lf 3375485)) (node (node (lf 999887088542466190) (lf 882780300131205128) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1071978770998050958) (lf 7231925398996240449556) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13872528070710125199416) (lf 8264961079325340647440))) (node (node (node (lf 13221568645) (lf 1080949679992406044) (lf 13221568645) (lf 13221568645)) (node (lf 100617462112403) (lf 1004418177973239864) (lf 100617462112403) (lf 100617462112403)) (node (lf 1567320846287716380) (lf 8117459212916736180292) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3178765)) (node (node (lf 1140957193) (lf 1135030259721961512) (lf 1140957193) (lf 1140957193)) (node (lf 16711622837) (lf 828737101985054728) (lf 16711622837) (lf 16711622837)) (lf 6912794663) (lf 3195219)) (node (node (lf 6107389979) (lf 1008919579919646798) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878448541828) (lf 765693303332175884) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7852679251) (lf 136353133035587)) (node (node (lf 319523) (lf 122607894986764) (lf 319523) (lf 319523)) (node (lf 12470512453668972421186) (lf 9003056024455457079316) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846250203) (lf 9298167898639304491024))) (node (node (node (lf 13356032135) (lf 1135019266753396764) (lf 13356032135) (lf 13356032135)) (node (lf 12416622771) (lf 1004413780731969604) (lf 12416622771) (lf 12416622771)) (lf 14832738461) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 119860458373164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 666607518889443336) (lf 102816351084699) (lf 102816351084699)) (lf 136905372803301) (lf 3375457)) (node (node (lf 51129237020685) (lf 1135039061183922288) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047012361) (lf 846774590507466764) (lf 7047012361) (lf 7047012361)) (lf 112434676557187077582389300) (lf 702640709660016656)) (node (node (lf 100067236438150) (lf 1004396185324437524) (lf 100067236438150) (lf 100067236438150)) (node (lf 16443400341) (lf 8560118005998136262698) (lf 16443400341) (lf 16443400341)) (lf 1153060609606975708) (lf 1080947480969150488))) (node (node (node (lf 2885787659) (lf 112161863352360) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 1044943972181205062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101304993) (lf 3375405)) (node (node (lf 12147990677) (lf 8264961095818015064110) (lf 12147990677) (lf 12147990677)) (node (lf 68723570745373) (lf 9002812823478508863496) (lf 68723570745373) (lf 68723570745373)) (lf 62129722712109) (lf 3408241)) (node (node (lf 221207) (lf 9150593986731289870426) (lf 221207) (lf 221207)) (node (lf 8634058124478226456770) (lf 909834881834975244) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 7986667575) (lf 927820693310373904)) (node (node (lf 128655344124075) (lf 1004400584578973734) (lf 128655344124075) (lf 128655344124075)) (node (lf 1843415) (lf 846774593728774194) (lf 1843415) (lf 1843415)) (lf 2105583) (lf 9150395792063801491480)))) (node (node (node (node (lf 1204359) (lf 9298140881439586730008) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 1004406082942500914) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 1098979471933669432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249018081)) (node (node (lf 5301985295) (lf 131955086458920) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 120953527591004) (lf 66524279136297) (lf 66524279136297)) (lf 7315693637) (lf 3547567)) (node (node (lf 12416393367) (lf 1117004869988712502) (lf 12416393367) (lf 12416393367)) (node (lf 565315) (lf 882780301003620360) (lf 565315) (lf 565315)) (lf 16040911055) (lf 3506557)) (node (node (lf 2214797329) (lf 945830694914506760) (lf 2214797329) (lf 2214797329)) (node (lf 925775) (lf 7231970434992514236436) (lf 925775) (lf 925775)) (lf 17249018089) (lf 981896878617214992))) (node (node (node (lf 2617319431) (lf 1008892084880769052) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177462849682) (lf 122607895412792) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14832853197) (lf 909834884116725828) (lf 14832853197) (lf 14832853197)) (lf 3375377)) (node (node (lf 87970662170760) (lf 1080959575597105196) (lf 87970662170760) (lf 87970662170760)) (node (lf 33539064487979) (lf 909801896485683208) (lf 33539064487979) (lf 33539064487979)) (lf 15638257831) (lf 3359063)) (node (node (lf 14698127515) (lf 981902380201885782) (lf 14698127515) (lf 14698127515)) (node (lf 56630687883271) (lf 891794094777597964) (lf 56630687883271) (lf 56630687883271)) (lf 16577896691) (lf 1008926176385433690)) (node (node (lf 1474692) (lf 122608700391436) (lf 1474692) (lf 1474692)) (node (lf 14698602707) (lf 828753598149492774) (lf 14698602707) (lf 14698602707)) (lf 2072701) (lf 6641530511643681980440))) (node (node (node (lf 1677860873) (lf 8043744272225569259548) (lf 1677860873) (lf 1677860873)) (node (lf 134702859460787) (lf 1004423676336767044) (lf 134702859460787) (lf 134702859460787)) (lf 1826911) (lf 3359007)) (node (node (lf 29139004465157) (lf 138552156323884) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126003273486385306) (lf 747672312182259720) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 136355080093924) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 8855401038958056620110) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 860169) (lf 846777889042399244) (lf 860169) (lf 860169)) (lf 16980549875) (lf 8264843985735028801552)) (node (node (lf 1035927981531652230) (lf 1004410478975811604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 2007237) (lf 8560136020396645777450) (lf 2007237) (lf 2007237)) (lf 1139548161054572732) (lf 112160386940952))) (node (node (node (lf 11476787339) (lf 819754091852234792) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 1099000917913403462) (lf 135802102669491) (lf 135802102669491)) (lf 942183) (lf 3359023)) (node (node (lf 5838921751) (lf 9150422829054728552500) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 8117396129536604045320) (lf 16980091067) (lf 16980091067)) (lf 110016824881924623630630956) (lf 3228021)) (node (node (lf 516111) (lf 9298240000213807661152) (lf 516111) (lf 516111)) (node (lf 8634058124478159274122) (lf 107759387836428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880279) (lf 1080943082922672144)) (node (node (lf 33538124898317) (lf 1004411579695415334) (lf 33538124898317) (lf 33538124898317)) (node (lf 16711868569) (lf 9002893911361545863218) (lf 16711868569) (lf 16711868569)) (lf 2056415) (lf 9150404799263056248856)))) (node (node (node (node (lf 872488965) (lf 9150666008041444212760) (lf 872488965) (lf 872488965)) (node (lf 1974417) (lf 1044957721042681906) (lf 1974417) (lf 1974417)) (node (lf 9224371956382669815962) (lf 9002893916859104002108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105569)) (node (node (lf 11745222795) (lf 1080977167783411752) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119897) (lf 127558314983528) (lf 66524279119897) (lf 66524279119897)) (lf 16443547845) (lf 3293509)) (node (node (lf 10805780617) (lf 1117004870257147962) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 891787500258377736) (lf 1614019) (lf 1614019)) (lf 1974385) (lf 3408255)) (node (node (lf 10805813393) (lf 1044909887320743944) (lf 10805813393) (lf 10805813393)) (node (lf 7583948817) (lf 7305793440084505690132) (lf 7583948817) (lf 7583948817)) (lf 8389615675) (lf 1135019265948090384))) (node (node (node (lf 9597689991) (lf 8264961085922410414108) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 1004413780195098684) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733389981) (lf 1098986069003436100) (lf 121510733389981) (lf 121510733389981)) (lf 3227925)) (node (node (lf 5570453523) (lf 112162400288812) (lf 5570453523) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 74774038544392) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16577781927) (lf 3440987)) (node (node (lf 14698111115) (lf 1008926176989413466) (lf 14698111115) (lf 14698111115)) (node (lf 1035941177349128326) (lf 828753594659684364) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16577880275) (lf 6641512492847125954576)) (node (node (lf 15302295684) (lf 122610311200780) (lf 15302295684) (lf 15302295684)) (node (lf 1810643) (lf 8560172046994641551398) (lf 1810643) (lf 1810643)) (lf 68727329366077) (lf 8264843990133075312664))) (node (node (node (lf 84122371432581) (lf 100059182366760) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702859493557) (lf 122608700719172) (lf 134702859493557) (lf 134702859493557)) (lf 778319) (lf 3522847)) (node (node (lf 10182836931262867980292) (lf 1080981565829988396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064504349) (lf 7305676339897124077576) (lf 33539064504349) (lf 33539064504349)) (lf 7449976939) (lf 3342691)) (node (node (lf 846764701413228692) (lf 9150593980134220103758) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175328513094792527882) (lf 1044936275599491084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712114405) (lf 927820693310341136)) (node (node (lf 57728185999369) (lf 990873288258060308) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761367) (lf 882798992701292586) (lf 1761367) (lf 1761367)) (lf 1056863) (lf 1134990677302935576))) (node (node (node (lf 13624500363) (lf 112162400288808) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 111057922941002) (lf 135801968418983) (lf 135801968418983)) (lf 1925349) (lf 3326259)) (node (node (lf 12282159251) (lf 1080976072835465268) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 7231970428395444469768) (lf 16980091037) (lf 16980091037)) (lf 13429788193594314358828) (lf 3375481)) (node (node (lf 1319055) (lf 1004384089891045384) (lf 1319055) (lf 1319055)) (node (lf 120960038027460) (lf 1099005860212703244) (lf 120960038027460) (lf 120960038027460)) (lf 16577650871) (lf 918829991159250960)) (node (node (lf 1351112876580225036) (lf 1044957720237375526) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 136354475983000) (lf 1044932977333436466) (lf 136354475983000) (lf 136354475983000)) (lf 1153058960071049438) (lf 927853683625541656))))))
set_option maxRecDepth 524288 in
private def p19579 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6236fc1790dbd31be480843512151c96288852a8e47242c1ac859d0d811c8601681b68e3f181438ec42908d91c4e104846c819b03342a382388e23171c24a85c88cdb06c4336470d88b231f20b9c29702e51c2e0128c788e07125464a46fd892a326a379c29918dd02ce0c980b28daf118c67e46d588c232f2194c31706511b360fd8c988d83116c36a46978052327a0b4c60d02d1081e183820683d706c40f541e9836207a2138c30504e107260d781c8838f06bc0e3435f86360d7a102c307040908ae0d9822a87670c741d943af863a0eba1d8c31d0761102622d84088cb71a5c32d46918d2e1a42343c6970d0d19d634b86748ccf1a5c33341798dae05e232ac6d70ca91a5636b86c08c9b1b5c326400b8d2a002a31ac6950c6919fe34a867e8c531b3431446cb8d9a1b2a319c6cd0c651ad636686b48de31bcc37846b98e061ae237cc7130e211a2e389868a8ce31c4c33846db8e3a1b6a316c71d0c591af638e86bc8d131c7434446818e3a1a02375c6eb0df11b2637586c88d8f1bf436346a58dfa1a92355c70d0d551b6638586d88c431c2c31046ad8e161ab22f4c7250bd11c6e38f85e88dbf1c8c2f446dd8e4217a236dc71b0bd111ee36d847a8db31b6423d465f8dbe11ea32ec6dd08f505e632e81788cb7197c0bc46578cb605e2316c65702f1002e316800a8c5318a400546258c4a002a310c6210015345e1c08374857f0c0c15f42c186060b02161c3030585101e22d840687c311741f043e388ba0f8a1aec31b06b90d8618d836086b70c6c1ad43b5863a0ed2236c45908d931ae2318c6a99c30ab46704ca78a8e329a640c3171901328e1818ca298ab110462a4c5f8062317a1c9c46707250cbe18f832e882f118c20b437786460dda1b8c32306e10dbe191836e871b119c1c6438b88ce0e2a1c8c46707210ef619283bc86830c841a043ed88ca0fb21a1c32106850cfe190833e86770c8419d433d86420cf21b9c32306e50dd619183749a2b1444628441f88c6107a20dc463083510662318418883b118c20e4c4f8646313a238c46108e1028e19080a284d312841344d138da6192e381864a8cb319640bc4567890e159a688c6850d771b5c35d46838e061a0a687c429121d06f60e781d1001a11f40de4d0d8d3e1bea685c911043e1e22684c20d1a0f01dc0f84d058c861bea241c4bf096e166a10bc5ff042e063a051c04f09820d0a04fc0a3013e006a009c013090606ea681c0fb050d34062d384410ba533fe23e81ba99fb04fc04c818e99f706940924cf9896e135a67bc50f0a1a122a679c0fb05051c06381870095972c1c55e814d15992aee6798abb02a2054c5534abb9596053455d4cf5896e134a679cac51562053c5824cc78946331a678c17b03060492336c4e300de11ec0f486df0d2a19b2677c18103160492676c04303a933ae25f84bb0bfd08a60d9822899d316a416a4ce78c260c52672c02b02360192671c4b703a133860d38cdf85fa0c5266ec13502c9336e276807f03e53366300854b0b8d335e250825b037d146628c8515091533560d8806f03d5188e0fd862299a731843174cd1806203c2667c941129e108c4a34ccd804e0ca624b83288c47125c2718317036201bc01386228d3f1b3434f4ccb894600cc0de46438d9a190a294c5290a4e17fa664c6a10c8b1a543224cc7806606ea662c485090e16d2661c47f090216d2629c4c118a533060c48218871f118404e838e997f187c0d68314997b187c2384cbb8c26175265cc7110e261bba134c269195932660378c98996f12542df84fc996b168c30685fe99670c842338465068519ee385867a99632344279894a995f0984656c031037932ae0d28ca9813a02da653c0cd077909be182826e994b0e9c1cd87948cef1c7433b46518da21696389865082e715ac0b945a38b4a168c24546d5825610222ecc467014e1762104c6d70da905ce18281c30a0e08240b982709947168409782c09943118c2d985fe82d3156c2e9416782ce05ec0b44c9788f6325c27e4c9f848a02ec06f4c9d8c1e173a35bc5a70b9d191e35b871d0c8d326e2de84fc9933007c0578084992f1b8438586d8992b16f42a94c93862e0ca2648c4e303f613e2647c10701b9323627e8c8b8d361b8e37e86e29913147c1104c8788fe07c2334c5bf0aa5189e31386f90aa5188e0f586690c461a641944c858afe040c1434c838902094c16282388d471a8c385869899031264014832898ff02f406f4c7d832a05e423686570e3a1b3a63dc31d0a5e02f41da46418dd6190263cc14f011531de07a856918eb0444639c58d18e3193436b870698df0c14079856b04e21634340871d0dfd31ae2d3841a80d312740dc406780d2003403344ff8b22165c2ff44fb864631aa23ac4ff08ea13ea636c4e109f931ae276807f06e5176628d838e8baf175c2f585d898d3119c1c74c678e161a8a632c26918c712840df4c618e1619a207ec0fd031d1ace31386b298bf09840db4c5d893a06ea62dc6a30e161b82331c70d0cc51aa624e84a3187518ae31586a88cc31c2c330466b8dfa19aa62cc49d09462dd262bc10101fe006a62ac5a7026e106a629c04f03a931462318363071d05de0bb81710b3e0b0c2e486890e3a1c3a059c0810165313e099813706e9313624885870a99312e1d08397125d3126023804b031d) (ReplayFast.packedGroup 6 0x1b2c37583b318fe036438584310a9a092c058846b18ed369e2fc852a9b4b09340a68c7e9b4713b41ba4121815e022a08bc121022e063a6d0c5e904e136561268d95029a1bec3218c7e99ab138c0fd8cd49b3f09cc0ea46258cc61892493c64501b924962bf8d58817f02fc29a83b4908300141154693924a249c21288408cff1bac372465f845619fc32f40738cf61a4a01dc1af00e600ec0054d9d88060ed26cdc6210c79366624081be89f3138c27c4d979926322c27c4d958a5e19a26c9c5870aa1364627186fc9b1f100c1b04d8d87060d7a6c5c00d0375352607a8d491b1331c4087408580de02126c3c4ed00fe07d26c2c4e30db1360e05e852f076536061f28d7f808a0d026bec02f065d35ee25081ba9af307bc0f6847f001e06ea6bbc0dd1a0a15426bac06f0111318e0188c629ae70f9425a83409ae314d405f83b2846b1bac2a84233846a08cc2408d6f802206fa6b6c5310aa1344668883e29a7f00b463143038606167c36d45458a8a34fa6b5c59f0b9135a60a085b30835171e30285c68267026404d801a826304cc0988d6780be017400d4d658252167c1604d63835a1b526b0c56f01ee09c26afc2ef03ce34f21f0c0f50ad20f826aec6830d19315e62b801b045e0a1a6adc3c307d9354e1d08d5290ab0e841ca885499630a64079856b04e11bfe658894685871bfc09482e70b3e0b0a6acc10307d9355e21187c29aab06640884d498ad21622063c0cb018e063a4b1c2ad02491e963d28399074a258a3d2c7b1072e1e9269ac0571a91205641084231029242e2278d351216006a6a9c39512c535466a889750f620e744b14d519aa20e9c1cf895e9aa31eb41cd87a49a53146c05383909a1334342a6426f81ee09ba161c689058516862d08d2899d334243ce4135826a33a2684c949074e253226dc1851a120b5a26cc4d908fa136a687c47f001e0ddc1bf4ca381c603a400d4c9b8d660ed2489c4eb03e52446069819102ad243e2ce85c8921704c40728160920f08946514901844a0b02343c0c10465171e2368c9b0b8d17a634385e891db0ef41ee417783ce05da45ec3b70be6106a43ec32506461062137c56f04dd20f600b80f08f130d8c3c446498c9205523f7c13b031d1e262f585ef083b107431dc18518d1112e042838f8c6a1a820d1c1a3043e112a0d1c78908960e3c31d81a30746243a0d1c1a31a71112e4888d510f120e5c483809d071e067c31d83a1121e11c42f78391089632a40b38723808a339231dc901089e0e3a31cc02b0e32006a224c4bd06810e3e22481a9107a18e4487861f08e2111448088bd043e244448984f305de21f430f81a908e2108421a890b02560e5c264838f120d18e6224821f07422442224c83d0f12112431c891288930e8c48781ad1aa2244430e83a3121e11c422489008c73354448881930c7205fc0d6890f073a1814214890712021c8c35e86cf08d918e66a889110c3a112c45e808105de18e42388d0f16cd18e66a889110896187410e88ed011e22f4177808110fa0c5414681930842016455880b3024618ec31c87ef0c961694088816f02b135461d3890f120214060d6861f0a0123de0d5861111ed353e25081b89a9b06dc0dc800f190d352e22683809a7704a41738d3a9a9303cc0884d47831e09f410c4d45826203940b14d438c6a1ba2680cd01079e058a6a0c3fb00cd34fe2a085fe8a17142c1034cdd83423372284c2e70a1134f60948d3b8b3e0b0a69cc61b08e103f623280fc9a6f079c1614d159a2a0d8c05280a108320eec00d4715826e1c5269ac0ed02c131ae0c28c6a9a6706240924d3198ae0a22697c56f01ee0f8a284c59f02520c0c2148605032a116436786d10d12169437c82c30582055c0ac85c90b8e1c4403784e30a6202ec27c86e118c219ec36c81e9045215b428486da9a5b120411b46598b4a1962695c5570b9d34a609784089a4f03ec1444d2586c60dea691c04303a5348625b81d29a3f048c0334d1d81ea044268dc1370839112e186844a9a3313041a04d0b830a02da38bc12b084e1674204471586c610720b8c6ed0cee1a240b8820682ef167c2e481770e1e19dc1034695835614062218470871f167430185c90e2e1c5434a86f1081214941ac8501071d33f60a085b308391c4e3898716997b00b40df4c9f8ac2173a63cc3d7070131be24d84d68897112c4808ccb0701112e225844d120123de22284708ddf00b463c46498b4a1922225c44b18dd19d60ce80e702c1112e22584210dde068c238444b8dde244c16d82f5117a23dc225890f0cea327a0b8c17105852c6e38c806288970fec637887d0fde016c377891305b60bd445e88f70cea019c66581b900d206dc23e800d08962c6a377c6ef18dd327e1d187888ddf0fec41e89130dde1084214890f035a11c2377c6ef18df243c1d083a31a151bbe43e891305b606b464f8067043e086c48888bd11da11c430184c909e6141c29286ef0df217242ce8c6e993f06b443e87ef00b620f466588bd00d2327c3c4808115660d4455e4c9f843e32a44888397120d2c6e5898b23068e2c6c1f7834099371be43684c9981a20582391c5111a2a1c8c6344c958d3e197263ec03118f312740df4719807e01040c746298c521972225c44b120119d610f86750c06244233ac59f0436087c476891103ce13cc10085c90cea)) (q (ReplayFast.packedGroup 6 0x1a6433d8317000a25ec2328463006a2a2c1928ca7143e06cc29883bf152a0f144f282450d2e02ec2a88191029208a404884290aa50246230846508ae118c233896512b203dc1f080910d72195a01acaa30932324c34c86ad0a5e0ed405e89e5006a035e1ea8a94806b0014551849919261a74375852f006a2a7a04ac2a118ed00d624c810708c211942de854d0b060ffa002c0d714fa2a7c27085b714b600d454a80951516100c1af8227154614bc1da800500060d84351832886bf138435886b30d4a1a741b080010651089e6e185b714b600d454a80951516035c53e8a9f09c200a4194869918ce363c4e14095806a2a5454f85b714b611942318325194e287c1e289e5005202ec19486a10c8a03640a789c2806b035c53e803500e2270a01ac35f0d32319c54f80d714fa13841b083d513ca089c04a8a8a8017119423380a3067a27fc01a81af0015089e2db8a5b00520d7c350864508ca118c1928ca7078e287c1138aa287070114659435f953e16dc52d83290052142a04aca9f0b6e296c04a8957075a189c4d0835f0d320ca4014811b13c90d7e54f85b714b6125c06b8a7d09c20c6c232846718ce0d7c1c18a71014601144ff8cb3035e129436c46278b6e0d4c52d45b787ae2a8c1e08a8b0a5e035c53e83d107b216dc54a89e50d4e100c05e8c9a8b6f0f0454583d71546035c53e8a9f0bee17c4230846307a22a542e784030b7a16dc1ca89708b6f1384201835a879f11942338db6879b189c34e43c991fa20ec21288fa844f02ec12280dc81af13ec50880d7151616dc11389e5079a0f241e78a5b152a2a8c24c89c3004e324c34d86e3153e17f60fd8d908b6f1194231846706e20dbc00c84890779089e54f89c3004a13ec508806f08ca118c19180d71516329c50f80bb03f6089c52d8379152a053c04486310c820362113c9c3004a1194231832301ae2a2c6538a1f0176119c18b822706ee00641de853b154633341228337924e1a82113c497062e13ec50884e313860094037846508c60c8c06b8a8b194e287c05d81b112ae121424483bd002e33343118cb30d321a8453886210c8a0cdc06e82270db1035e4e184fb012a035c4f28a9f0b6e2a542fe8a110bee17c42308181030e118c07580e70c7e290c16b85c30d260adc50f8687054e0c5231fc0e701d607ec271826915461bf43708c6119aa0ad418045fd81ae279440a85b781ae142e1ea89e489f7118c233814b80fe13b41bb40d7953e009405e80d101ae052c52d83d701b218fc36383d1154617f42f88181030e119c54a81610b7a10c429588548297009405e831d12d6333206bc14f152a035c1e98aa281af053c54a814501ae053c54a814b09f60f4452d414b829a290c0a78a95012a0de452d8c991902092c12286a1146a287c31a812313421b346d48a1081af118423185b708aa0de452d8d05068a29c204ac95708c2142c21080950b6e0f541e883bf07a61f0c4f28a5b15162a8c05e80290a5e320434c86a10d5a19141da80dd0b3a08f41258245146a035c36086bf0d7a2a7c4e186830d9e16ec0a5826f08da1fd415487ec81af142c1e880d706b20df23e1c3d507a20efc1e989e514b62a2c5518029190202f44b54095812a035e2fe85f108c214ac06b88030736201206bc4670ffd025628583d301ad024604880950c41035e230850b089a207422787c3032a118c40b8dc913ca2a7c4ab8aa3092a372c2c183d1077e371c52d8a8b01ae0ca41d68d089b97118440e850b0842255c41085690c1211b46e386d304961c042c64dc987aa142a6e3c3d1077e296c5458029093202f429787ea99331194231802909323204350869d0c8a1bac06e8553017202f429683bd151531e62de8a9e8a1731e44f28c5f0a1531e60c08a9508c2118c63c8d57030e326263cc5f70be2173c40a89e5152a06040c389c302c2053c63c87ba9b8b11942318db89a0b1194231846706760cf4242801506ed206e2128800902b17dc2f887f184d2173a3f5c0dd0f6f34142a9450b8a1617dc2f885cf0be217ec285859b15462a5423084630f6e1fb440a87f10846152c3f547f1946a1fc414e87d28fdb20743f6854b10351ede54a846108c637146ab450b952a1184231850b0f6e371c2b18d579aae37244098429102d372621284271039371e28587b71b8b06040c38c6385f603bc0b147b7952a11840c0818708c61fb43f584250f6e1f061ed81608a172a543e08dc50a1608f46314dc5847a11842318d570942270c0a78cad13c91f0654a8c8d0f81370e1ed89e48f8328d411e89c318c627940a7855b0f820a743da4c8d8bee17c417f85d48a1706040c3816089f7118c233836f09f60dc44e184dd090a284400a8a9f196607ec5388319092e32346664097812e142a6e0c5f70be236fe2b185ce99af00b466b4dbd8052317c4f2496b999203624abcdbd08ca119c4b583a1072a255a4b5c46108ca119c4aa839712d536f62fe85f10a55030e06183bc9b7703046684db9864a329a4dcc25d037126b64dc80a3135936de022833c9b6b16cc0a082d69b2f125c6cb45338a66167c1154d19809e34626abc7bd1aae1efa685c17b1a1536ce15a81f29b63166426b4d8f80e2363a6d7c4b5067d36b611c8dab891207ca6d4c2c519b51c2e1ce842c81631bf42de814f092a14bc05e86e10dce1b9435686430c66) (ReplayFast.packedGroup 6 0xec29680bd09560f8408380dd0c861bec23b812f0a670f5c1a8838e88ef11cc23b8d928a5b130c1d58029198e0e3a217c4ab095212940c585fb050e101401d842f13ee14b40108ced132514b625584a9085e27dc0c585fb050e12946768405007612a425583e1085e286c05d84070a17042c25484ab08e611dc1aa80dd071e190c1eb86fb1b2604ba217c4a508131194233833a880f1194233899301462602202c4c30107034404143e188ca119c51480a313e10f1e232846713590eb61ed802a81070f5404143ab8106002419ac3d5135502c60d8848f1b09020e2fb85f100561fc40158009010626fc4e385bd04d2272a041c02b001226fc01880b10be217ec0188c6518be166c00284610302061c23189cb135e05942c3897912e6109442e407584ba06da004c00909f60014041848f075600ec4e781b109c601d41df83d307a227744f689d7063a0f8203ac3ab001213ec4e78083000a278401d848f066a27b41eb807513ad0cd627181fb03620cd42de89d70782277418e83ac8757002404183d507b2001424784fb07560f1c5068a09062e0f145058ccd0d3a1bac202852f0795101627d826914250f2e2de854c878f0f6400283c5078e0f2c1ed8a62879700141ec83c5078e101424783cb0a5a0f6c54985350c46288415a80c104b208e2202c005095612a41ed812e87970c5c27181b107950f1e27181b1091e0f1c18b833501222a1c1f0c52f0797325466643c789c607ec0d8848f14a60e3c1e38a5687570f64002848f09f60f141ed83ab1412294c1c78a5714c606c40fd84e3078f0c742de83ad8a5e325a1d5c58308c211941a383551a0a0ffc08d8992866b0c5c2fe8c8b1999020e002800913d23414539834707b2297a03ac075068e2762004c00907aa020a078c031016309940db40838012001404183d1068e275a041c009000a27641e7897f07a20d544eb4009801200aa03ac3cf06aa25fa01dc46508ce12ac25489cd01462762015c005069627641e7835712fd00261ec80b1007600142fb85f1078a002418b8493004e00ac03a8a79150614bc649869901061b642e7837f150216f4398408388ca119c25584a913f2028c5324075804e0014249807101060d5403a4083804e363c3518c9280eb001424983c513320f3c6498a690d32319c6c6402b878a00ac53c84e1151d00ae058803b00120014015807506aa265203ac03b005602c40048005079e0d1c532402b807613845528479007602c40048027000a124c64986990d5a100c1da80b918ce01c41ae80750d3a1b2437586a10c6a0eac015811b066a154411e80f1028a1c2c04143358236161c19a43ab807602c4004800509c20d544d1433588c60cd46688145085e152c1bf88fa866b09641308a1480130f140028a4f14c6294c248852f071e0cd4201831b1b1e1a9c31586b30cba00241da438f88ca119c25584a906c327d40518a4a866b138452f422780860192097c46508ce28040518a768187119423180c2825b030411c40b181620f1454340b18076001454d80b107b2295c2488c930d3a1bac297812d0b0e317c519412d800a12442a8823d017f00c40db40b1804e0f6452b409188ca119c25584a913fa028c536403b87b627844ed803b13d101d620180be807700142328463091e02444ee83cb0a76275c1de80271926004434d86e30076275425080748123138418d8d8f18ce1a6466683d713ad01d613381be8077170c0fe8c6c800b00146e180b100ea296c4e18027000a04bc54a83c3151602f40488c930d321a8463386ad0c6a0ed409684791422363c01d409180ea024452d412f87a60012096c9c300ea296c013814f1aea07ec54f40b180ea296c4e18027000a0f0c1e983db15162a544f28403029e29f427d8a11153e07ec6ba838f065102b638086dc8123125c54f407587ae001201dc4fb14f9002e29787b718fd00160028a5b1546002c1e78a71138611940c0818708c6119c1e883c107b22a5454589e502c2053c01d8a7d08062144199885680770f644f283c115160f4454a8051004a13ec5088a9f03f6138c058400b800a296c4d083d1152a270c0c684610302061c23383d913ca05840a780b7015e1d541ca8756800b002c0028dbd1469001600281070be2118423285fb051a00d62cd83fe80172a8c24c8327000a324c34e86eb006a00ec1d5852f0122034405e82270a9a154412580d3049a0f7400585bb153d002e64986990d5a0ecc35084210b3a18d418b80ad089e04b41b08a7d1386001407a863512f6118422b846700ea01c439388530c420cd40058a70825b10140978a7d09f6284454f8623138502b6210859d000a03d431a897b08ae270c056819908da01d4368812d080a1be40448a7d0b9207ec27d8a10815b1184233892f066629c4682800b00e229f203ac19908da1b4c367864b0d7a18b4088840900ea02b4041436189f6284454f89c303f635d2192c2530629024604882278b0600140a4c10701af118423283fe81232794551803b0a5e1264649869d0dd6153463c80d6807700d4551849919261a7437586990cf61a84002897b08ca115c2318a8b064a329c50f803b078a279201dc5310c8a126418b82450d2e02ec2a98551032204ac299822b0452109c20382e701e61afc36186830d22196c658803b1a7900d6551849919261a7437586a10c8a))) (q (q (ReplayFast.packedGroup 6 0x180438e4a21845a288416a47a7872a1e9a53ec5f50bde34aa389c4290e2517562e883d30ba929e629e823694e702741c64a71873624ca2f0c29f0bc1253e4a784291095299600c823894b712e419d4a4388fa11fc28e4a3d884e24fa23bc56108ed1d7e3b183950ebd28d627381f0946701ec0c74a2183060a1a386c42502561c3250fc4e703dd284e2b185d08bbb12c426a42f187461dba152c2a50bb901ce03982f094230a1c142810103a5055e30280d30852055a2f0c601032a1782506c3b906c6105a4fbc0d313ed282e2278166940317d42f785d08bc30bb42f04157832211b436986d10c9616940ab810e8bc310a42a585e108d927fe25884d08a67145c29949e1832e27824fec4430d7127ee11882868bbb08c4681458f898a132c434458b8b1e17742c5476f872a1dba2f0c6d30da21c0437c85890bc2336232dc0f30cb51c4e3898d6a93f30f041f646278c4e30f41a58c3493c3015c4f049f79b121622465c39911950a2e081828a93e717bc2fc82af0b3527c6154859a93df06640cb87628bd30bdc17e82388adf0c142b785e91ac1278607a89e10c8f191c08849e5872e232a4f0c0f506660f8e2b483e28c930644324810e939b15ac14c858c93970e5c1d088d8938715ac0798c74937f170c2df8c12935b0edc1ff49a1822231c42c4498182060a224bdc3a10ee925e65938c3b0692310240bc0c9102d25ce1cd886692d7166426c415782de055a4b1c3ff077e0fb24aec4210701255e3b2875f124f0e6c3b148fb982a2bec1aa8c0c90bf0ac4033485d84ba1c8242bc43d0b9d0b660a082d890ab013c0e9485389e6226a37ec56b18e61bf2428cb2116520d1c58c481d809a0fa41a04817858e08e240ac00f002a019236fc56b01e61b7a3f8c2cb03e51fbe14c82a110bd1fb65bf8b3b048a2d4a3e1c85f10d60a643e2408b869e0d5461940878ad61632000c08b0002021a3d5c0451b5d02b6056858c8f47366c06f47a1808a0cfa3aaccdb06f908ae29880bb04551cc605d82288e4f00540f8466d83f619b238ac4911b250f2e24a83ca8e1700a46494121892a365200fc01f02411bf60cb8d348a8f06542a346dd804a369236bc49718d91b560d389628d87113464f41e983f607a22cec57f0b391b061738d64887f10fc38a46bf862e333235cc1a90da91ac60168c5c8d4b184c67046a388c63152349c0f713fd07a603784e303d11a4625884b30bfd1a1e21d83b70cbb04dc20d465b80b60a546aa4657809a0cf231fc63f0cae0e641d2895c8caf18fc3d083970f55190e27283768c7f0e8c1d083950f4518c6024818e8c5b18b43cc8399125d18b61d183950f2918ae31583a307421e6a315c799074a251a2e4c19f0136063a2e0c5c90c5617041a58b148c5718ac2e4c3530b9118ae2e08b0c8c4f0d141a88c428c4712ac0e345c986ae0d3461845c186a20d1458e45b78a8a08e22cec3c31ab1151e212846c8a6b1b1c35845338a26122a296c07d081e0dd223bc5ef0bea173a239c1a50dae359c23187ee885f067c654440783420c52202c19502ad08a6298822887c311942318425126d0f1e2328844876702f46ce438f88ca118c29d83bc825f0f5c097809101460d3c4c843618942099c0dc431f8942098c0dc412f868e024207bc34b0121028e250838281230244248812f09260f5c1b040918122101c26183ab00421194233852d094600cc299812f07a20f0420280f702160f841c780a313fa0c7c217825d037d0e3e53685b7063f09342ce40f78a5a332c29683c1080a0c7c299812f078e130c1d584730122101c010823d01ba18f4321867b0d5a1bec1d985510b0e0f84127838f045203dc23b453387ae14b61b0809106aa101a254c2f90ba50d86232846706c111de29a8229076635842b78d1088e702f405d8473080a151c1c7442f88ca119c217447388ca118c05c80bd077a10121e3c46508c614bc2988405194e0e3a048c09108fa0e0e01681ba8123130c1c189f7008602441c78dc5078e10141f083ab005a335c097824b0b0e11cc6638a4a88e714bc05e84930052154437d80650c86323a048c38313ee010c0c585fb0446024414381d4881319ec0d986d9045613746d94091870614b201dc4c3094a12ac2548091080e0e0c01d83aa878f0e0c23b403b895612a40488407007608f42528cbd1a7e1204097824b048a0f841c789f704e608dc00b8d9e871f119423383c6812302441aa838e812312a4255809107c211cc01d84c304960eaa048c4c30a66129420484a909560244239c3d7025d024601d84a9049a16da01dc4a909561294261803b06a20e3c20489f708e6101c048853387b200aa239c123005e089a048c021095212ac1a8838f0782101425584a900760d441c784a5081216dc299812f08e616741e880908b6f28f412e8cca8b3b05442e0800a8a5b27dc091850b805a089a23bc9f70086367a217ca3d014627ca1e3ca1b014627ba01dc4ab09520f842178dc50076101c1e38021080a02f4285440588ca119c4fd80a314d10f1e1e384c307590f1e26183c7080a00aa1e3c5f10bf6130c2cd803b08c211940688cef07fd00ee2f8846108ca17ec2618477006a10bc202803b07ae0e3c6e284a9079e29a429680bd095612a41e980910b3a037c0a783c68b3b11cc2a6c6410d3a324a23bc42f1b8a12a41e78a69080a) (ReplayFast.packedGroup 6 0x115c22c85ef0bea144466983f5127d0da61bc843900c229641d483af08be116c22c836907de25644b683a50f520274353436988720de41d4835b06460fbc0308a59075e117c22d845912b210b428883f7096a13341f9836887ef122c22d845708b2229426b83f70b2e16644098545144a321414a891a8d5f10e41d4835b00c20ebc0c2807d06ea0ddc1bc8a590d4e14441c8833919b11a9e64b85dd072118462f2816d02ea177c63a45778bf20e141f64439877e0f5421c453587d20e1c0c74439876212641d4853508722694359869d1902324c01389a888730d6c1d48439075e0d74191842d08860fcc1f885770a220d4c1b489eb132d0d7622f845b08b20d7229ac45b08b20fbc49f443980c20ec454486af13c50ea61f783a888570d4c4cf43a988560ec41d7835b07521034191845707aa0fcc1f88535134a1acc34e86a70c2210b421c46af934a1acc355c69d190118461d88535134a1acc34e83d500c218441d446a780c20ebc1d885770c2332044f1457789a227fc21685768a6b0fc41f9842b081a102c1ad832300c20ebc544842d0a6a13444ff8577896a0da229ac323085a14d2215c43708550ea621b83a88a6b115c21cc5110c3a17fa1d4c3b108160fbc1e88a51134a1abc355843907e60ea452e442d896615dc24543a988b2200c22f842d0a3e0ea4055805700ce263a216c4590dfd0da6681896286b70d6c1b4836b0857117c22c83ef125d0d761f7895886b7117c22d845907de25641b2893e80c301841a883af06ae0e0c4c7406187a20d6c1ae85230762117c22c806107b20f044ef8a850a5e269435786ad0d561bd41d4871506ae02ac5188d1f133501861ab83b109220d7429185bd0a6a1a9c22f845908561b1436486cb0d561b9437d83a909ea02ac23c8c4d14ea00bc02280610782048c516435b8d4e0ec41ae83510a461244261845d08b2295429a85bd14a20d6c1f28a4d06ae263c63f842d127a24e449d86110a551a9e35383b106ba0d441a58a4914d614d453346a786a20d2c1e88a4886bb0d741a88a5c885b011422d845708ba11641f28d811b6e121c1b1838712ca0ef406383fb00221c8a1aeca990762116c22c89c50d4e0d7453f8379152e0f641e089e7151a053c21689a48d4f0ec435386b314c123760f388dc8d6b1ad437d4a99875e0d445488a5c8e2b092c38a4a9180660cba1adc4e106b6316c27a4a678782299a53ac3c1132d29864d283c115190ebe25183ae938300b464f43af875e0ec21aec45f08b60d721d7c48d08fa116c22e849d14c20d4c1a88345133e29bc6bf83e5151214bc1d786b30d3a324c01389c094c3127452c834b14920d5c4c7847d1afe0fcc4f5c045139300b403249a58a5e116c22e83ae8a6b116c22e852f085614d41d7442b88b61164215472383560182215c5bd08550d6e22f845b09c20d6a1aec07106b90ec639189eb13922984014835306a20d144d28aa114ea12d40228d7f07ca2a441d886b30d3a324c246802d09ae0fdc03249c993921c8c4f5845b08b20f441e08a991522053c1d8842d8a6a10b21d8c45b08ba02f41d847238e4635926b5c61b0e491c8e6b589a5068a1c8c53a4d6b86a635961ec8a6089ef16fc24a84f69ab3287c6c38c689aa715d42ff4095832e015404a4d2b80fe368a027c04f1a5534fe26784cd091534f62b9859a9893186c288847102fe0e420ebcc4903ad2b765ed8bdd069e2b7269ac14f001534ae260833e92270b344894543890a11fc26b453f8a8614fc2ff4d1584ba01a229bc5390a6e17fa688c19305de02040ac4a0d8b562832684c619055e33b2682c5690b190aae1558d269a0706241c843e381ea0f8a676c2fb080d338635880b699b30fc426b4cd789321a5c29887b699ab12f42ff4cd38d221342668c47f06ed0126024833c999b03ec0924cbd898a1632363c6c7086132ce031803f008a0e42653c341009231a264fc04500c51bce26586f29937156c2cd4c998bea17ac29545a388a2158c2eb412f899e13342d140e1825e001206dc0e10006036a64bc4b509a92a8e5518c0b068a303a090c025024127ee12c8dba930315e44fd42a58af20a9242ac57f13010be62608854826b0be409a465f8366197a43ec87d1a29137626e81f2992b004400b8064989732546258395126132566258946991f0d141a88c2098ff12e41c287a08087010c60946c78d8e1a6a209c07d0826050a374c6350dd211d2445c12b0252222a25dc4bb03a131e6144823a896312c4639c49d09a92b4e57081db15a52f0655e81db15512b5e5e08b2703b62b5a5e0c1df03b22f02638c49d13fd25ce434897310c9319e3668cd303d1284e17e8a1298cb069405b4c55955e0d545ac411180b60442621c3970742227255acab5068e2af2620c3550692310a40fc4cb0992207a314c1a905fa339a01ec03d0c51304e25d81d296f712ec10981d2942717d45094b21899613244a64b1d974a0d4c5664a9b95362b741a88ae095370d5c54d4b0d961a2c1c1a88afe961b0d5c552c353183527e64fc83fe95470d441a58c08812f079c04b4a138bde284a202c12b084a1012102c1e704092a7e1a48b7a95370d4c5ee4a9582fa062405b4a8b898a1492543cd5312ea0e5c4af4a7194e22532541c4390b9d1e0e1ca8782819b033449241c9807a0722540c0ef02cd282e0778a0a8e3b)) (q (ReplayFast.packedGroup 6 0x1776458829f10f5171e0f881ed09d60b52225c6bf004e112a2d5c09d01320dca2cec2b7108207aa2c9c39d10190f8e07a864707c5162665c85248af715ec3ad805b0e7915ee02c80570f890a2e2bf828a8873069c666426f982e10e45b14225844a241c6ae826e8acb003c62e4559893a32ba29dc07f09da07c2155c575055514e62b48cbc8a6b04a41738158819b0334642451783da02846ac42298ab6173a0e2c67b035e14c405d86d90c42071411444d1890e120426b449f8a8a08ea15fc129057d11be29780bd1aed117e338867888b707640ee858c88b316a465d445783a2073c2428726887307ec5e9442b985207ec5ec441f83da01dc519441983861bca1fac485091208e450843ed87da068c150887887db0a6c14f88988773111c6b143b796fa161c5c043b598360d2c60c43b1892e124c24c8c468753121423f84d2865f15d414340338066128c19741c78c4a071a044c025029a02221c4c59518dd0e160188c5c86bb0d746638a5686f706c40378620807b06bc01e4379874e22721aec46706a20d141a9800514da1eac4ce435b8a5e0ed219cc7cf105e034c43d4323885206542e34183855e337a09fc55f0aaa122a030c45d08b6117c0c1806106ba254a030c061027e10d46b1417584ae32120b6c4b5067504fe03083ef06f104ee09f813a80c30d6c191845d08b2117c0c1895500c215242f2816d02ea177c027833907ce0fcc1f8880b12be0dec1f6805113420a3414c885512310dee22f845b08b225643998457096a0da429484d086b711640c1845f08ba25541f984590306117c22e895500c215242f2816d02ea177c405835b12be0f5c2ce841907ea24621adc4590306117c22e83f112a90ce61eb80608647018424d849f08fa060c1d887a107d90c8642c83a50ead060e1bd818300c20c841e98788864301840c18593070a0dec1ad85ef0bd617b42f2816d02ea177c22e845912721cb42a483c307e61a1c19081f506460dac19c856509150dee0c1861f08b2116c1bd838908ba25941f98813054222921c4c3850306116c22c83890c2625c21c4c389070a060c22d84590c3a25b427988e087130dec1c487050de20e140c185e708b6177c22c861d151625b21c4c0610a9217942ef8588870b187c0c1437b83060dec22d845d08b2259430b896686f70fbc0c1806108b611642c9896e86b7060c30f835b030601842c9861d07ae116c22c845d12ca018424084870bca05b40ba85df09a20fb402883f312de152440989a10ab20a7c484435b80c214ec0c185ef0bd60c841b1842b0cba187c22e8459127201842aa85590a9217940b681750bbe11641f983239092200c47e8949053e27da190c38b075231a20fac35b0721060e215806108720c8419c81f50a6a116422d81830bbe115c2f283850a6e1cdc2a4816d02ea0f5c1f983f1102625bc49f83650916126c2b283ed1212014414f89a08643116c22c8535030610e403085490bca05b40ba85df0b3a246c19085590aaa0fcc484896f10260a4c1eb841913410c8629a84390306116c22c832103ea1cdc03085330722062449f8365091615ec6ad432180c2127c24d83b083eb14d422c845b0306018449f83d706f5060e21c8183076e07d20c1c4390a6a0d8c0c18185071222f4190418386c60dac21c853500c20ee40c185f50a720c8c03084590916127c24d841f128e15942af83ed11fa25241f98051098a200c14f8610830710e422b83b70836060c2bb85ff07ce0e4221cc4390a6a116422e845b12ca018423783798a6a0de2237c363078607d221cc53508b2117422d85ab12c910ae1e98060828305042d982d4883f126c295441986a60d3452443ed883210ac52c4321813a062422b85ff07da0c8419c806106d2126c295862a87db0fb4208838a88330d441ab898e87eb0a644d043b98a2e0ce41c843b188de0d441a58a48827704ec00d43af8a2217721d4c185070e107a1afc2990df90d6e0c483ec83eb105c20c85f50c75018629a806108b611640fa835b07e60fc421c435b8a6a07d4030845f08b20d6c1f983f110160fd44af435b875e0d6c0fa835f07160c841d4435f875e0d6c0fa80610762116c22b85ef0bea14441f883b719a6105c53d8a8907a2269452c835f153907d622e84590a6a0d6c22f89550bb223cc22d896500c20ebc1dc8c69071602840528341090a12d449c843719fa248c0fa88dd141d0ee622e845908be255422d89650e6a17d429983b9082e16ae21b89388a6b0fbc6b1843308b61174221893687530e2c63483e50672061420f83698b5616bc245435b86b60fbc1ad836908b201841f983f1100625241d4889486b7116422e835b06d224e21adc35b1ac50da61b483630a6a0d6c22e845f08b2358c4aa453587de14d41b4836308be11641f8895e8a6b0da41f7806108b20d8c22f83f310160fd61d4889c86d30d6c1b483ef07e911be537834514b10fd622d845907ea0d6c1b4806107e610e6409845908b625bc45283a980b60ea21fbc09d07210fd61ad83f106d3116c22e84591ac625921adc45b08ba11641ad836907ea110c4b243f588be117422c843506c625521d4c2a10c210de622e845912710da61ad845b08ba116449c8433126d0d6e03083af08b6115c22c835b075210e4357836906de0dd40078079065e29641bc83910a6a11bc49f437988b6) (q (ReplayFast.packedGroup 6 0xf5c09586490bee16f451c810b13d917de4f4810b146d173e1b883d70be217dc21085cf0302062c1ec812b0d620494230818708c6100e0b08d56866706040c5837107b204ac358812507820f5c1e484210bee17c4232846714d2277451789990216100c2e7880f06662042201c37107820f5c54985bd151d0ece1b883d70be217dc21085cf07b20f24095846508c6119c201895b12d20ccc5148a7713b2092c29783b30d6a1c0a11acc810d3219ec05d82348ceb042c4d342358a621cc424c8c8102c61a7414c8234804719d4014802312fd19d64eb8021132119264d385bd134515be25b84d489271564041446b868a0d344c8442782461184232859907fd1046193837087931194233816c86e325740614337848a335a196c4a10a7a35bc11b4229898a1324418416989261c2a0b1cc8100520cda095c46108ca04ac15782ad07fd04ae66580c30842118c23381b91a1e06da061c16302561184061864911f9058e0958461018623f42108181030e318c21340c3847a10840b180c319960f74656849d0105030e2f885f70842058c2e78427047a06040c38161195a120406141638842058c11e846108c604ac49f8467084e21242b08269037e05a4007801106e20e3c4dd8403137905a6210814f12a9058e0c081870f8104ae21085f70be2118c0b48163084e0cb42b78675079204ac42380d30b9e06642a4855b128611ac14f8d488257058c0958411084a08a233ac163084e19262108dc08adf206c3dd41638842061c2b780ef81de058a2b7c4210add174e3cf84230f2d15be0c0818700d2020c0b041698ade05a22d8c01500c515be21081870ce908a610f839d0ea505a61ca84108257118c0b48145082204ac2b78461128e0ff44a4822910260012114c3fd09b104ae23085d302d205144a388d1084e233c06884210bee17c449183c90256181c11489488257118440186ff05d206442328461127203d4231893f025617dc2f88467021e192432680090e0e130c68282290b611bfe230829b1129174e0b48145127905a64a9846102d2233c06885d30dfe03b44e38c5d0011174e2108c8c82d3233c06884210bee17c4232846308ce257c4b2860b073624ac49687ff0846066449a82ff0c8e174c0b4828d0a923524499496588c2118c66788cf084217dc2f882ff07b6174a4afc0e7119d254e2308463082215bc42448cf884206040c3846302c210442b788cf0842061c0c0816108c221240a78947084e17dc2f885cf138e254c291800492a710840c3818102c2254c213c46108c625644a5893f084e21224acc945109e108c42348cf8842061c0c0816108c2118c4ac8ccf13d21bfc467894509e6213a4acc42112ab00ac2fb85f10b9e254e2b18068927b118c49e4945884a10a44a2493d8ade104247cc8f911f90f2623084630791233e467842311ad23e647f839b11f1204e26388948adf0e6c425842512811046230846308ce24b4497842510850f861de8a52812300dc01c8090878f14bc2988a531b8a2862196c3e1078d097e206841082eb097c0ba413f826e15bc196813e85ab0a8c16a8a21050e17ac409432f8c32204c19746b78aba183435b493b8a6212542df84e30aa61bd4630867b0b3924de05080a511c1178e125810b08dd0f3624c85bd079a0ca2103c2070bc634da493c3410b81215e2d3885690b304ac42c4631809a18c2491c6131b7d18e631c81608d47067c0b0419d833a33c40af44418342184c17f81370d461104680491b814a006a226c44d0bad24661cf8926921f1b3c37e45ef8bf217bc2cd44b98972335209fc44f1a49004e009813e86d3004c1b4442d802610b209dc013027504be009812e9217004c6984909802634fa299c0130a6511ce0098472920f004c6b34131802604c2099c013026523ce0098c5691c3004c65148dd8026242a28cc0130a3118e60098638917b004c67b48a5802632d200dc0130035122e009848a8bfb17f433f83ca86c70d8c45246b9886a1ae232fc0bb0a62197a389c1950e25184630c86108a73181c29c44398b4e2a0a153c2a70871060e30c818290fb10dc506409f8026027a36fc3050dbd1c4e30287128adf10dc43e415785da055a22ec45d0add1c760c8871c89eb125c27a48a5813a31a244fc28d0c8d216621389108b13180c2c44841804e35d2409c17d062916262c4890e901b080c64447c5834e339a3d5c60f0a551ea621a83768ce30d8c20e45158a2a08620b8c1e70a0e05c429242d58be617b4179867105a9021e30480868b6329c44a445ad802616b42d88d3e807b12bc01e47a18f422bfc1a78c1a8f430d241a38b068eaf016c5664737869e302239ac3d516451cce57a834715f11cb61a48355181d1c9e1aa8be08e47079c0408aaa8e1b11340b447058aea0a2237ec60508d9196604786591a211bce17a840686bf181c1af45478c12151a378c4450bad1b962228d628d970a6c15081a28d8b1874676435f898a0d7a359c5eb062917a614185e919cd1abe0c385fe8d4f15d414246878c0a1c320e4c4af039119e6133826902cd05de17281768ce305ec18a464783420bfc673463b855e32fa312c607098e025230bc511071518461548575050e0a140c5810116f617fa241c575050a120c508416383420bec0b145e78c1a326a208c41107b9179607982991aa9177e44f839d1155) (ReplayFast.packedGroup 6 0x4661ab8af08227044c08c8008878f1e841e38c18879f31545af43cb88fa07521e4c5f30bd6166a1e3cc2106aa2c021d9c3e906790e3e08a811f00110bc6178838e875b01f400443ab8276106a178c2f1073223621c7c76f0ee90dc63c1878486bb02f411b42ab9a4e0aac25984d6868713a41bb4335866a25841cc87ae866b0e8c3d3413d8b5a008a09cc13d0272006a199c75f07320e8c44e432d87d61122191c07d06e9033e07f80ce85ab05fc699426d81f60022102c5070409085e11682f305a9027e04f821883af082c29d404b8096011c00441c987361d1a0dfc2450e6106c603d8008831f15d44f8418d8b3e0b9c1914005800a18c20c5c0050971061e00286388303001427f4117800a045a0b4c005083d053e002849e829300142db412b800a14fa07bc0050a6d037600281d681b7001458d40d9800a354a06bc0050b91031e00286908187001429440bd800a1512048c005018d02160028d468107001438c4075800a085a01ac00519d500ae00288a4804700142ff4009831e0016011800500561ac4004402b800a00d419a835c800b01d40148023005611942318467068a0d446db8005084e030c5148a770932320411a86a10d3a286c32286eb1b7229a405e852f01ba15442c1814880eb020c01183cf149601d406b818d08c20604233837d19c218b203ac9b714be030c531849509f628240fd846108ce01d4055863f0a3e13e404886e080eb26dc27d8a0914be138c0fd80750186298c048862f0dc2021465b8025147609944eb409189f6282452f84e30186298c24a81b1136e008c1e78a4b01220f1c63086d903d2129425782031a4627d203ac023079e292c03a80d78696001203ac6ef004500ee24084d28047030c01d802300ea261c01a835d0be2118423285fb07fe0f442cd8a2707920d245144023818600ec01a835d0be217ec06b83d1077e0f5401180db01ee166c1e4812b029e03644eb414f8b0600ac0a78a5308de125452f414f8932178c1a48a6881ef00d41ae83d101b601d406b803b005606340c585f1030217ec05b80f7015e1cec3a5873f052e1d04192828681ef0d4c4db40db806a0d741ea83d101ae042c1d589d7079203661a489d881af030c01d85f10bf603642cd807501ad036601a835d07a20f2423589928163094c0344075807600d41ae83d519dd00ee24980db018602c412e8ccb0046297c06c8005091e036c01d83ab0926119423184670162097466589b714c626e403a847d08fe1204006800f00220ddc527807109c20f8423384650686292c18e80bd0a5e00f44fa81d30406082c3368a08816300d41ae83d1077e02c453140db81b2001406d835512f9036e06c83ab000a00d41ae83d3077e0c241aa898d134e266436e8cc902d103662cc80690926118423283ff03161b52058ca3b13ae26dc52f812114a5024618b83191495020e01a83d106b900ae0158309010500ae015823d01ee00146a7823d01b21c844d3402b81ee0eac12689b108c611940418493005636e407b83ab049a2904297831d000a124401d823d0122281c0d880b10db21a646658a3b0d7e2912058c4e31489024607b83ab049a08f40488ccb1475024607b83ab049a13ec51f8071004a0014248823d0e160244390898c812303dc00280910d32118c2328083092600ac6dc80f70756093452080bd063a08f431081af0d2609cc10581bc805700ac50b824d13a1020e06d823d018628e40418a23049a274c63e83aa810703dc06d846308ca00ac50a8db9145e030c51c814f144e28dc0418005007614bc18e823d135e1afc34c80b1140a0b140df800f002236b20a7c23d1995020e06180db147200ac50a8a3708fe001401d846308ca36e4517852f063a0eac2518a2719021a640588a05058a320c00cc01903e500ae06d823d0056090c120814f13da061c041414f80d20eb2015c02b048a053c0618a46829f00ac12280db029e030c51c414f90ba00ac0a784a11371053e12289a71a2a001412280d9847a332c1aa8a628057036c0a780d913a6345401541c1801a20f20c3c5591471053e06d8a2313aa15641d5412b934e298c1a48a7681b7036c07bc23d00d1038600681d281b70eac1258005047a030c6658a630e420d544d340d9806a0f541ae40c3806a0f4c1ae40358186257406c8107066604ac2f8846108ca17ec01a40d9830e0ccc095818b0be2118423281810bf6104404180d91322049401ac3d70069036619980f701c200140958411075609b40a783d7144e076c2fd818b03820a2401280d90c7a19841e780db1496072450c426d81ee0f5c20889b681ef0ccc1d58083082200140958421198e289c1ee8a631b8a092c50c85310e2a1bd433d873104da03da06dc12b0bf6062c144825b0659036606c80db017202ec05e823d071e29e450e41c984da07220c3c333075606040c58051025603440928333084211840c385fb08c60dc42f3840286e306040c580510256049406b43338d620dc41ec812b0b9e0ccc2fb89a286670ccc095837107ae0f6435885cf0cea14bc324846108ca06040c5812507fe160c1d983cb0df618cc2fe86b513b613ec4e786cd135517f6199852f08c20dc4232818103160f6409586b1024a0ffc2c1899509f6260c2fe897c8d6b04ac0858a2b09f6281436689ae8ceb28e433a89ec8c93173c358837107b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f361ff861d0f9a190e244837d0a561c9438c80150c851f36293854309a2127462e842d0916003c25a87608e6f302c39b8af28f7b009c6cb47b980f20dd23bac21f0a3e07ec271857b1b2e2bca3b0c38106ee0efc0fa44899932170439284888e7323441d1876c8e2f20c414c882483b32b4c0ef81d9176503de05e80f704d50fb61f687750fd20a74403471396ca2f540fd8c1c8d7b30145ae81fd182119760fe862e87770eec32e46578b421c4c42d45a190ba1f2a149c7d30f6a19643e6419b8d9e066c35e88a90b4222420cdc6cf0da21af42d287e50e2e222c6888760832b066c0ca8738851f1af414787b90b421ef2147c6bd0d121c5c3f18d5f0ff9068e149828f0345158632b88628aaf155c2b0848a90ef2bec5db81dd18290a4e14981a282db329c0b64847802e211a436c4c911cd218646a8863052e22fa42ec80710470a5c3f947dd9af20bcc6a647d9843a21746a6433b806a1bba027c04f067508de06282368fab2e1c59981fb17391e9e30e87248e53069c30e8314872701341c945898a0e13cc2c444fb896a13ea28ec023018e1472284c72910ce1cac411886d10c2142432c473d8fb20e8c39e465791aa0a843eb451b8722029469044bd8f4e1f7414b87d48677215419d8657097a0a22053c51b014d15ce2b98340850b0a14026828290bb08741798d7890b7226414c887e814f029c10c462f8c5e214e5e081df03b22d0a389c2a108af0a5448b41ef8416115c10b81ef0e2607b222bc20b08ad211e00a8143009520f624e8253106711ac142482b9422338a413cd290441206e40284f3101118be5af8aaf03ba2cfa1f0c3e10c5e2d82409c0c504751f2624e8cf48ce310dc338460d843a0be2149c60d0fa20a4c3e4460d853e1832408c20f1469203e57b85bd15f51fde0628238880f186420347f590a6225a3f8c1a90c320c52147c6cb053a0a3a3f3c53307151f964138833105620b421185a08f8f22b41d387668123115404883dc8f83188404147b799b617621a1c38106fa10341a147a988860e02351c6a316e6054459a46a382a605345d144e989d20df21cac8e5072a236a289c38d07ee144c296459383920e9c2c9456788fa159a0d1c1a30d46068c43b82990f8d1e9e3f7829511891e8614a891c8eeb0fb43e540c9826e0322351c2a10ee9032621d86a2818b032406280088f072c8444b84c511311d7e2328374851f0a3c3fb460d8d960a4444144c7898e201a272c60d0b3511962728464873b0e743af404380860fda1cecca50f360e74498474581b2128a0e4c74903921d123bac2970fcd1dbe3a18805074e200a26ac48508fe1352113c815044e242a3afc799125e0e7c4a3472791a60e84468403d80de138c01e45df8e4e0e0201dc487007508a6114885b099620ba1bcc9570bbe255c48c83788e9714cc1c84741912e1d741d388948e7f212c263884c8e77331401a413d8c2a04f211ac24504691cc6121893a825b00c40964659832a1c7a197c2a9065d071e12982c5090211fc53281f28327064c32c41af835e071a2eec6cb0bb91c9e3d4837c8c4318841be437786fa0ddc38cc437070116c600785b08e2b0a4443f425982522442096c2591b3204b2389c485002a074a385c9ad07b9156609785588e070b9c38946ff806209640db45e383a2178c0e746ef8096074a067c3bf07aa033a2e8c5a90ab1143e64c85d08a1b143458381d9177114360ef81db15a9004e295850d0a1e004a36ec5ef0a551b5654a828884db09b403e89068d6b0f4c1c0447788ee1ad2366c03503a11ad653e88bc8d27062c27d44e98a561c94321412b804604ac12f84e88273019409c838e8647032411d413b82760c8a224ca9519f5035e0cf8a951a1602dc06b84488d231f940e187f48ceb2c340fc8a9a8bab183c29585f50ba91926324835706a6302a336c5ed1b4d19860068015190e06ea324caf30c7b0d4457c463983ba2ec2318c1fb17ad03860dc81b708fa0382317cb4503f22d5a310c377081e0e022ffc07d02760dda274c4e90b6917f627581ee8bf730345ac81fb179917de245846b017a284201ec31900790ece00283b3001117c60fe81f90bce2aac0ee8b3c8bcf07f40fc8b48867b0cec19e85e388fa362a2e7cbbb1612077461243e187c207f40fb8bd087c3301c0fd8bca811712841f081fb011517260dc81b708fe003c1b945b78942022c0fe83c68b5b094c12e82868b1b00346904581896616022acc60f0ba1151603d87f0892703dc249453f8c0e163229bcaed17f60d245fa4449813223721dec44915f5024604883bc8a5313ac29442d98b660b62294c2cd03dd13fe1b38c68870f01341c38008831f18640c744fb800a0d0225cc5f305920a1a250c4a1156a0d5454f43cb836e06e400683ca894700d40ea44a196da2dd41a78ab2893f09ec011449382560f72231c1f3090a118a0a5cd29029512260c5833e88df11bc5d28acd06922eaa237c46f06aa0d1c564446f958e0d3c5cf446b8afa15e4245446783e6122411d446589d2008a231c4890b0111862308b01068a2bfa230c34d06a63062224c3531819109e0a7826a883f2abc5ac834916b50cb6578835318050136026832c88232b641a98bcc876b323c1da44038f6e037a1f5cbcd06a22f3a045c97901162c5c1a38b1e87c32b741f0872715bd0f861a3834915c1) (ReplayFast.packedGroup 6 0x3b648980ec83d7138c0f5420b848a08aa0f7c20b03de3532054c011002e018a01fc03f01510d7e1af88c688e71fd443144678bce11365be8c2503ee2f8a224c63118490f1e2e7845503f612845eb432b87d20ffa191c6090c16239a183c84b059f0e8442442a5874220e2145c0111a5909d61ab8c3a84db0a2c08180e7001106964a884f3129904e601e821f103504560a68b7680fb01f408a86ae826730fc5958349188904c63db819c81bb333467880dc8237165426c4115882a0dd2089c3a110d101ee03d80c5059e119a075c213093d039e03d82cf1b561fda01ec0e7016a00f4098838e81cf00f407381a501d62a5409240eb807a039c0d280b7061209d2071c3b101c630f424a8c3a81c7123c2488c3e8123125427e8c8b1901022e2d4870c80bf156c226405d80ba2bac1a88ae680bb0d5c1a98bf2807b022c01e81890132026c47080b519f500f6632803d022a017423980e3054a022c1f9811b07f60cac0d280a304d609b41be87c5012101760718c6500be00f402e81390116046c1c780a3070609ac240832281c7319402f81b6807b038c01e80b5071d03a610f83c681c700f407580e901c604cc089413b88fa06e2075c08b089100f61fd803c8173140c275403d8a0a03ac1f9821f1a160ff4133823d00be01740dd847d08fe35fc2a2813b07e6017c0dd847d1afe11fc10f84d900ba0cac083838106fa0efc03e8307120e2dec05c848d007a0d2c281448d89b2142401ec48d0c4e143c5d28c5918721aa46188bdd177e0094297803c8a1f0d140b18baa8a1313ac1a5c34b06a22db461981fb17b514163908d0a8a07163c436408b8246047404544ff9a3208640538a5a894318e456d408b855a022a1e3cca9189509de6128bad049a311a045c30907e60cac10f8277037206dc6a7847d001a0d0427f84a1078e11bc045814d049a20ea27fc32b037211fc0db800f19560dda195c4ff016a0cac27f8d7d08fe11f410f805f00ba0fcc1fd838f1afe04ee09d8c4a865713fc195805f037509b6117826c89ff069427f8a9507b2049220bcd6919b607cc2d7841689ff0ab466544eb8b1e21aa273c09d0a2512f660f8beb048a2e5a057c0af0ed9124e0658143081e0f72244c2e305de248222ac45516d111ae5ef806f16ed115655881dd168110f6214879e884f174c3cc407980f21d2a1a3c945068d107e0fc873085eb0bd466e43bb88760eea209c12313d508562738214838b09140e2426d834a09b2208c43d0d6d0fd6122865e879f140c28286d8877b08c423582890a3233021d9c7170f6903b6408802281cb03b4072801a873f00640114215842a341a1acc4870af228421a3ca3d12950cb62238166818705fc061413b830a04ec1c640a58bb20be40524325926e0e42183c185072217fa16acdb506e90b4e169878707462432169c3a507421e12050c01b014213fa168c34715d10aae60f8c2306922c2a149c29306a20d4c59442778562136212fc25f198902961c6838b014a304a13ac18502fe057a0fac27504ee07d4357800885272c641ab8c3c851f0e8c1d0876483930724405839f10310286050891a83eb002416987f683631cec0e940cb8196104a0cecd2918a6029a0cac24b011721446208c35069e30f200cc4eb05a200640a7401381160ff400941938c1e143a082c0e70339030e0c286928117022c0c98105032a004a045c0c300261874392808a832b218467986ff054d022e0d387290fb203c40458cf105aa0eca0c9c0c30c3a190a082c6490187004c1fd80c280ef01dc0d840c38026030c24e82aa8187030c0098527043e0fcc03481a701d633c416a84fb072218b2061cd4b00d2150c009872905e613441f9858101861c642da40ff81820522009c1930025013e25e87c28027004c08281f5032a186c29587250912170400a804f102203fa0fac61b06fa1c94336848908ca00542ef40ff8b42218407f885a83371cdc3968732832b0414324419387f2004a09ec34515910416034801307f2004c65f861b035a11c417982fd07de10cc2a184d10b6a030c41e858081ff2b5c31781fb03b100762b88572802707d400e86150dba07d400e8615002503de47d81fd079d023641480810eb900ae30a813d029100760fa84cf099a149c30a8591027a165410e80ff00d200740fa85270b2204f430a8023043a17f426784cd06d200ac2ca823d1a120c941858c5d070a003400780110286023422a80f6811b087c28f838106fa10841ac83f1020a002404681950a12066c14989ef051e01841d18873114620b4457830701ea222c0c9428f8ec61bf43b44195832a1cf414a876b074623020cac19500b20e8c1478295122a20fc39188ee851f1a443df8081155106560ca8747052a1e3a0cac195052a1df43c887510f161e3418380f50d0d06563a68195051e243a192cc5d070a004421340ff89061c142fb817d01fe0c941fa401d803a01a207bc3f1092623b200ec21d03ea149c30a85910046342407b8529099a0fc462e800d003a0d041de84110eea107a07bc1f5099e133429386150b22008c1b4802b0b2a03dc22a83bd065a26fc4a588d712b21af207bc6150b220e041be846507aa03dc48441f58f9a07d43f1c61d085b087c392862c83eb0ffc293854309a2127462e842d0916003c25a87e306ea0dcc4d681f48fc7149c10f838b0c59)) (q (ReplayFast.packedGroup 6 0x5042818536869716fc1a58091155911d61278045198e0172209cbc518ce2d3a1efc3df1b0501ce039820a811307f42708071196e350c04443b1829a139a005c04504c60ec40058413198e2c62209c35708260ec40058263198e30f2005ccc70016104c27e400b88f216fc00184750042002c24883b1095e093c11e84f108062d42278c5bf03fa148c374801e88eb11e400583b108260114001825d049e331c57f8ae70b7e148c23a86e10cf6082c15a82b70eaa2a6a23ac47503fa2aca23cccc700160ec40228357162d002e1d884130016331c61d400b8762104c022800b198e2c52005c003004212541d884af08260974127823d0016100c2df8cc71835002e010849517e62fb42df800b07822ff21d8c4af08260114001824f09e2320435086450d2e0ec41a98aea8763093c00184f1095e320435086450d2e01141d8835515d90ec6297800309e2320434d86e30d3a1bac2098263076208f42df855308f2148c27a452f88260c9c27ec04504ba2c32278c41304c60c9c277c0450525139e0fe801e895f104c022825d04c2331c257835106a62b2a26bc5bf0a62154c37a84d70ded12be257841316ea12bc1ab80451565135e33d86e304160b8c23a44d184ba2d92257c413008a000c12e814d1619119e233823d0b7a100c5f58b5103fa0a92233c02508cd104e2818cc70825119e01080291565104e4b587a9093a166426b84b309a222f42a182ad07fe15943b0434b955a07f45764123892a126460e4091829611e40484045805a098c1308cc7037611fc022841302460abc1878d1f0696020c40a8a7309ce0dd46b1870a876b13bc39786d8870714c43344045805a331c0318041008a347c1be838107060ed41fb83bf0aed0ed615782ad09fd0d161878ca9069504f658e83570a89000e6638261000604f45d68351174d050624e8a90827b09843588503027a05041a6852e8283331c5cf413d8a061ac413083530279000e13182610a4a08f41a285bf09fa000c0a0814b892a154c68686be8283000c130835116760d4c2334003998e13f413182610a4a0d142df8003047a05045d2849507690506130850309e2098c292834500060974127823d095e336c29d8141029514be6638ac68a2734ac0a08cda89fb098c1308525068a16fc0018495049e11e4298852f16622e4427e86e70d3e1afc1e08b8e89e3098c1308525068a16fc0018495049e331c27884790a6213f45988b8f0dce009c34f832889e3098466382630a4a0d142df8003092a08f42a986fb0dee1a7c37184fd09c22ce435f8ba0895f2e3c49d8b88889b318433d85310b390ed62a986f70dc6144a1a2c26104ba0ed40168cc7172e018c0228345173110260228062876b09741308ac5198e0d4c5cb400384c209740018cc7172e0ed45cd86b106a62b121dac261000609746638b9716661afc130800304ba08f41318525076a093c5c681b30a6207bc5c184ab198e2e5c18b84950d321a7436c86eb09e209f2001c26103fa331c59a81fd04c60984292824f000614c4598400384c207f41278b3108120d5413081fd16763174007826103fa0ed40f78b2d04c614942df823d000612bc2818b36881307f41308409089a119e3588aa6889b098459d4409876a07bc13182610a4a16fc0fe823d154e2cb401684ab000600540314003862e12542a986f50df6102434f800306510ed6130825d0faa07e40fe8b2e86970d2c10f839506220ed434a88d2876b0d2c10f839506221a544f2434b8612086c01e821f198e25ac22689c913d619841da834b08cd113610f896b0612086c0d4856f089915ce1578068889b331c54d8675161a07dc2268357157d020e04189c88adf353405b8d0b049e02642e341738cee1a040b9455d91720bb446b43938a7605a42fe8a1f0726008a272c06906c2139222cc0bb0a621faa00cc5eb00310e4e2fc8392887f0bdc22c416d896a05b200cc5f500310dbe06b80b50a9a31442fa843e811b0234431407986ea01e41b7455987a2358a0bbc60302ed0e564e58394846f0bec11b454d843e312c1c1c1a9007a0e0c4e48815198e11fc3e04545959a0d44563452b972e0d445cd4525998e14945d44529893a15ba292c35306a22b443588bae8a0f10cc1ff44ff88860ffa1b8c37107320e8c48240499a32029c02484fe8363187410e81b088bf0e0c009410182020a0a14bc2970fa6221414c88b4852f0a5c3d08820852f0a8414b87f8875b0f54238438d82a2037e014854d01bd08561c5821507190c0e30981f484fb12642a941f583520c5208ac115174d02f605e81f4840b094c390401b818a09f41d6801a84030754243881283b7180c27982e50b3e079c0ed417180c213cc303850705ca167c181858502e105de28384f302ed076e0b881db0402117c10243038b3e181c18186ed0e1e14942c385c486b308c41ac451d85fe168a28cc55d0ab109ce12782730795144e29184748a1f0534152450989b233e400940658aea1392031c063007a0192282c5050a120d4c57745098a121ac46004509998e0d445fb4505998e2fda281c49d096a36c2066c85505f2033202bc0570eb913ae1f38692893f350c420439383120e4a11bc2f3028507d60fa8236854b127c1528836880714c405d8402893f140441a411181ea0442152c2a50746087c3a7448d835232a2115c4650a39) (q (ReplayFast.packedGroup 6 0x93c12e4241830209043a9821f007a212c12c87bb098a095c38486671052078e02d81e284830fbc120426388d20e8c1678753043e212a0c0c26308d20c1c10f87530746098a097c12f0301098e42683f910910986222884e84af095c167425984b2094612887ba84bb1eec12cc2a11051093e12783fb1091095e29c83ef1089094601e8753074a212a127c03d07461d4a120c3a3109101262ec804900fe03b466d82cb070d08e62cd83c90aea1b32115c02306d21d7a10ac753087a1e62105c2571a9d00d601a81d280c30bfc03041f987ae004a030c4510a7a06843098315087e09446a282388053018401441eb8b5212a2038c07107460e94472407580ea0cea0eec04b03a907161e48744837f12d41c441b383660a8441141b388ae201a0d7cbdd03f630ea06ec0dd002505e623180ec82db10846b1416385be09620acc129058105461e980ac828710dc0a1414b8c1e169c0634147817e05061328003062904ce434839710c9048e1478763074a22aa090cd610d0a1aec3268d2f069e347208ac5970455042602e80f38482090c29240df9896087c316402b8a4e00aa05dc3a5072e1e52057c02f0811024612685bf012102b6001826a812734a429d821481131444694851a80db331c0368b9680e325ec3bb406d86a614ac3588ac480d702bc5f381f71701014e288816d0c2d011624b81fb093e13e2021c4b7105500e617c8042806f095440b401f80061c82005c00300d1001e02c805b0e85000e00580370282014c001801f000e098408a4003803e001c01b8003198e140c6194003998e01b401c8319003e001c0018021069602ec0d9800b04ba093c11e87a316ee11ac0388513186d007e1a9806c800f011400180df0df61a7c6638c810696014c001804501be1bd433d820b057206fc37b86e30df618cc11e8037093a022428f800700da12542df802100d614c40d9800b04ba093c14680930b32134c25280ad076a31b400f851316dd02b61d88b468127147c26185830c0e134c03084b5015a0f3c18e809281bf08f41a58053008a12541c140ad860a15ac056409386320c6c0498bda800f16fc24a853103f20adc271820b089a19f437a866b0a9e07ac2c1800709a612941fa4093985e30ac2058c2c8113014c02285bf092a0d2c001806d004208f426b840280e7087c01e87ce80d716fc24a8151080500de01b823d00060d2c0368053198e098c071827500d6053405d80de80d72df41aa8b76806f014c02285bf04c6331c071806d0696000c11e803708ea0d4c5ba403780a601141318cc701c60d2c0368003047a00dc0358355083e2d1a035c5bf08e900de1318cc701c6024c11e8003008a014c0fe85bf0696053403982b5066e14c40368021017606cc005825d049e144c0f78d790406022401b84ab03ba188c3958663035e11ec03584dc811302245de409380a601141318cc701c60d2c001806d0016098411e828d0b7e14c401080bb0366100c22c855306aa1a8c08486f50dee26d44d9867b0dc606fc10582b905c6024c5b8840b16de0c6c27084f70db214841e784a709563682049c6ad0a6206cc18e835b1ae210046958b6f09c213dc36c8521079e12ac22e404580da002c1318093008a00cc6238355187d01160498263001605040228503026502be0fc81fd1695024e663809300a601b4005826306a62de40fe80ae8127331c13184ef043e25aa00fc14d003d014e131825d00a6331c60f806d01260d54613409384c609740298cc7008a140c1554053808a09746638461047a0974001834b00da03cc66381230242014c198809280a714c401080bb0d7e052c0b180df0d321a742dd867b0dd606fc1058d6d062e0d5402989cd06f60b0a090ccc700da09741a98c1c81e7002c03680f306a6050426840f3998e13f2049c06d001609741ab80331832140c60d406d80060d2c005804504ba098c11e828d006612bc0908b0b131626240918aff01260794558802980520c5c29880bb02961afc0b180df0b7616e434c869d0322051c33d86eb037e082c6b680f31a7615ac346868f0d161a0c0bc871b04e201b426f81c481270114005803304ba048457f84af04c62c2c0018029047a0d2c29883cd062e048c4c4898b017606cc1468adb09c632040b180df0d321a7434d819118c219ec36c86eb0dc606fc10585531ada03cc15e82bb0b7609f40ac837b192207a404983cf0dbd09f62b686530c9e1a0c36d84ad04e1048602282630006002c1a584af024209f411e8033163202ec23c834d04fb08f424a85bf083e11d45554121895e002c0198003069602ec022825d049e098c130823d024209f424a85bf15760cdc589816708cd09f658c8b25092e0e32090c4af001600cc001834b01760114131823d02422c6424b8ac1029a037a090c4af069608f429884950b7e048437a8552824312bc005803306960114001823d0cf61ab4105827d156604842488b1084fb16fc298827d02960cdc37b82e30dc61b5c55b8d2b0816100463d8ab8895f002c019834b008a000c12e826316562c2458b84af0d2e190435544af829a2afa248c40b01122c3a23cc49701bd11d6012814d08050d360a68ac08697002c022800304ba093c131823d08ea11e41a68ae5028214141a58ae6869b11d4005824f00660d4c1a6850317e1102e2058d2a88f311d4127800b008a) (ReplayFast.packedGroup 6 0x5c62c68c5c82d706b430f850708e105a642381b082cb332c39080e1002504e614f8096815709c4181409d87aa0a9a01cc21f0f0500ce019821f007a027426c8c15007a087c02283ed043600e404b88f112a225340d981db042e247a01cc2a10532226c44b886f10fe05c410b88868067087c01e809d09b211cc01c81a502720a8401989eb154500e610f80b9007a0274055828f0e4e279401c83b9054900e601e856111aa02ac1478607008a01440c88c771386233445f8855043600e20aac0f3048a01b20a4c1fd0a1d04fe2de8d34826f12740058cc70a1104a616f826a81df0bb442c40e58be6039203ec46500f901ee0c2807a8193061406440e784e2217a072c5ed09d501ee0bd807a819305ec07340b386ba09fc12b409d84e2019a002c5a7084200142b18c9d08d202cc50983630a9a02742c1803d0b4e26b412c40b38b4e18fc3c4887d0ce21b0c299409d94260d8c2088a86800b04a4059800504e2184c0fa83610871001600280b3043e0e844a7400588d2037c059800507ee108409481370bea0eec04e813f06da03ba002c46901be108409480b3013a04fc0cf8137000a0db407280c8827f31a42fa8d1a81df067c0c3842e816704a423480df084218ac05985a70a22107464e836b0aae052c15a40b3874604a42348215026e18ac06f8421034203bc0c08781016604fc1848164827f147c147861d03421bcc663821d0f260e4c3bf81e7027d02ce14d829d01660ff43ce413f80d20faa094c469027e04a41d1821f084d04fe1d0813f043e2504212813b012904fe1d184210f2e109404a82ff0a3a018209dc2710c8d04a623483a1199d0376665813b034e0874078872101b9025e44c80970a0222b204bc46902521f1c04b88b08253087c1d088b0812f226410f87670a020e8c456408f8f9e13143e8405380b61d22022c045100a014c1d0880280a7011440283a50e860fe440384c500a6202402288050c3e09c46b181f5084210cc16d821b0fae20042c487e080a71f2c02288050992025c187808f100e060c029408f80a601144028097051a0a8c3f9808f04361f840b981c30cca0782047c0970ac6023a04bc097025232fa04bc09702530bf40294097808a0c0c3b7408f808a0c242eb84450edd01866a785d680a7014c0478d4f0de20184401408f808a201465f830310060e9c3a14061808a20141d382710e85014e3eb87cb008a184c17b82ff06120c2c3fd809500a602043a1821b0fc2079c030406583da05a4007801500c62a52030c36100d21c846658d7901c202fc0db81b9195207640088a43170a09bc2fd8bd10292044a029c2ff012a0bdc18486130fd21f2c022880500a60d840348721017e06dc317801104260f2c0a48065098e1fb2029c7fb02520b6c3f487d70fc2079c0ff86730cde195433b8689027e025c15f816b0ffe055428b823f1689011610f87430166011416d82f705fe1fec04a87d7010208743f0808f03ce04fc33781fe808b014c10f87430a3e08743e587d7056e0184665872101c235343898455037a173c022827480c31f5c059805300c21fa215bc05300d1018616e82e90ff6018404a41bd810201a40708454826b0bac0de40b38166200c1fc880900a61fa4403854b026a087c3e58067000e0fb42658afd00162ca209acd4f00a7014c40180b3843e0e8c3a140618ba2018409a4053843e1d0c10e87e1011e001c0298d090c76025416d82f30fae1fec059813f0c6d014e10f81ad0e860fbc1cc87ff0a2234e415b85070a86014c29687b909f60e4215bc21f0e860e8c40183991ad61ffa15ac4770f550aae38a8878850f11f424281cd106503fe2f984b9050e095407f427d8ef61f7c474835f11d5065e30f81ad075905761fb854c827f19dc34481968243127406384d2817702ec49883990f35044e0fd8bc3093209140fd8a0300522f0a088c6050226055c152812104fa0e8c0cc8469047a1d6c08882a90ef2152c1d084cb0b161ddc38382f1041204fa088c3a308d20444038861d043a1bcc06641118eb618140cc84690ee2044432583a100e20bc4369813f851e04fc0ae846c84fb11a411e821f072a1c842174121822609f4138821f02ae0a94302819908d20e841ca88c3043602742178869116e099435884190386239c5da812107e2237a13ec11302ae0a941d1819908d21dac1d0828f04fa1dcc3ad84230cb6344c37e411385360e8c23481130eb509f61b7827d0eed0a3e469821f0ed909f609f82f0837b35340de800b078d09d6250844884e3000c390834484d704a44804113843e044c433426585f212ec1c842638a9a18fa124c4b51039059e0b38abb0129091e12482470a49072626588d482bb108c3b9415b8b26072202bc15b02ba0022003c00700ae1f2a130c5970b2208aa12ec4cb0ead0966685841a84af008c1648148804b2284444817710e1008601280211561094616b8c78849f0ebc1c5424186fa02520f4cc91101a07a2103c207198e2e4a103c20706a62b0a103c3510d622e520f1c023081a330a0cbc12903ce081a0c0c21f0eb902560c0825703c6087c3a9824f0f76065c1208845105201541f1833104c62784265884910860254624860104c1078e0c088291096090442281e30ea6189412841e39096095c0c08241108a15a42c188290e7e14fc01e87bb0e12199c0f142578302)))) (q (q (ReplayFast.packedGroup 6 0xbc2af85550e961532020c5ef02b900ce1fc802f807a00bc35889eb006500be2ac803d005e018c02080af02ba17e44fc41158b22087c1be8343022904066638b0d0202331c01e8aa5160e27ac01c410f97162cec0fd8bac820f1ac4083402d821e087c06f8511005a32ca088c6b1021e1854216410f87f6043610f8066820f331c10f8101938200e2023cd29008d03d60fe8082812f161c04b40f38bae036e1ea80ac818f1314264809681270dfc06d8d1680530914014403b80d21ac400580190f9212741c28c5d015a0ea401d8c7109a600442598093018e08840fa8d0b152a17ac12840c7877a086411d817f0d66136a049c49d0032002c62e800f192e331c1d48cbf03e2024c10d83770739006630c8079070a166418a817d02fe03cc10e80690a5231cc25880ad0e0a086400c80c681e718642cc831502fa03cc0b8870481e7166435887f1198e338c009822081df12f40798505049a2e3a029c05300a1036e27685148147028c1bc40d9802a003c03140ab808a0aac14d829511e9028e0ad82a11aa101e61eb86b500f2087c08d40798712165403c85670236000c0554079871216542a1848707a606fc24d83c3014603643f3874b18d601e206ccd630739028e2ca83890a86121c1e981bf0936052c03c80a281570e2425b80aa81af15d467140b9998e0e02055c6b103f1028e1278d6301bd021e67c8ce30c2a0d6445e80d880e70ab403981b6808f073c023826480e700f468f807280d70724431406580ca01ac5b54083979207dc5aa407387f60ab40dc847f056204dc663800f0c3a1c941bb80de80cb01ac215405580aa0b44575405586920d545fc405180aa22ac02883a30ec90156280889680a301944178055116601cc00282ef0106021c455860501461fc404b821b0bc21c7443a887b0da61b3c32587010d12357c4478217110217944e6829900a20462051c08300aa22cc032882f000a0bbc01e8c5f00da000c19c4087810609c465f4083800a019441780551166225c04184210852358c455408380ca020c02a88b3105e0bbc04385a50da2028c4fe88aa814701cc032882f0322015437e88b2810f00f403282f3067221ec10d8073105e064402a88b303522444077816f024e229c35c85b311560c2418685e10676025c32c81570da60a443258881021a15d414480511529020e10d887500aa22cc032882f00e606444478d5f0d1e08244fe871f1155019644b806505f61c8406b406580aa22cc0d4807304e21fc4002821b10ea225c043888f00ca0b940f38bcb1416177202ac055027620ba02ac05510f6001403982e901a6020c1818c5f00d9020e039805510f6034c041830900aa21ec03982070bba0a44440857509c9020e30981a9028d015617e80aa8073015401c8aa280ab00cc68f85c0807300e430e828d02d200cc2e0802d00ce047c2d880db03761c9423f862101bd00e601985c11a8200cc413863e8067170410f82710072098c1fc8271006500e61fb85c10066028c2f74033807a1704285802d0066272411381010bda08140fa403380aa2a8c2e081ab007a325440a81a30106358c65f8629046e013c21a80390065015601e8aa30b820ffc28589c910aa010402a8629009e02e44b185f902b902e610f83810f0600ca044c2f90111027e04f83a3074a206204fc74907421d1a045c6191a7901860f9809e80b722bc43981771119015e02b81c080ab00f40d1400591a6140402a858300b600141ff405591ce0154474806111920bdc045406180aa23a44738061017222ea030c8e700c20a9400288df00b61f6c28088e5033203d406981070c96060c087410791ce018415282df00b61f6c06981070bb60154474850111ca194c34684050252056447188c30446169c308410780aa23a44738061054a186402d87db0a02239408388bb0ab60444212885711c504460cc846d0ca2058a083c8e700aa23a405cc2fd00bd01564738061054a016c3ed850111ca0664302865908521b3c36886890b4a1be402a816305ce167c360818d0e0614d469d87110a62154433f8c9080ab001446f805b0fb61964369864b0c3203d446480b911760abc179821703ea230c3bb8869052a01546aa40b980b61f6c0c1815680c3342445d850111ca0184474805b02221f6a030c0611a1222ec30c800511be227c229855b0c8e11040f582a911c6232411288c280c3342445d82db017223a4229806081730b844648087889e0bd202dc3fb007a01c2002c00507e61f6a002c00507de01c2002c3ef11ca0014138864711d2044445d82fb14161c9a002c3ef000a23a415288e50c0a016c1f888e70e3a1b4c32586830e02021c15180b8810f001447488e5054a016c1f888e70e3a1b3c34486d30e021a0c3258605010e02e64618cb10ad6179422d8868810f05cc642405b91ca0a9400288e9117617841f888e6800b0fc400283ef11c90016473805b11760a941918469000a230c151862900e100160c880870da611b42a3800511c5021e14c864b0e0217941ab808680b70a94069823d020e060c0c083f104e2081c43480b909b2070402d8ce515f106061f7818083070a6c43441818eee0e8c4724173844608b436088c882d732fc0d6861f009301246944169843e0fec03381ad197e08740b282fb05fa0bcc12983fb198e0d8430f80130bc605a42418c8502d5) (ReplayFast.packedGroup 6 0x1c9401f8143071d0096019802f0046009404e83fe806700bc01983bf124900ce016860d10a900be05c8006805b000c013402b800e07440e78047090a00ca013c023026e332c00381b9036e11fc007861d0e4a0dda011c027061200ac10e86150e4a039c15482af004600940ab812902ba04d4090402b8ae6009e0838059004e08742c880431a42005c0158027043a348400c8ce3099e13346848217010e0da41858846804f08740838615198e004c0378238804b1404003c06300e601d40128d6b000e00bc016802700ea08740318309003e000c62f80e11a9a00842f88ace805b018c184802d012a0094068832c805f03a403a80251ad60e644494025800e008c017802500c60c24035402f92960e8c017402580c6009400180b5074623f2012c2eb004901ae00f8020805b01ac031802306120abc040802d025d02062ae82ef05d2240a035c0630612008c03a802d000e00840408abd00d60ba41778003120502060318309005a001c0108145008a01d4046808102a60534265873504b901d6005806280df178c0b2825b06c20cba031c06300ea02940374075805a0162037c16901bd018e03185c900ea003c00a81bb08fa03640018cc700de004a03ac0630b92000c6638373090a11fc0dd845f001a01be10e81d280c7018c00587a680c700b46638013006e011a024c4b718ba1274007826080532f940fd8c46804f232c04c40018002331c579400195f6018c0148aaf000207f40244001955e009c0378af706521a7436486a10c6a00a440780f10042054c00083a3086101be1ea8028809303c40104029864e081c0148afd155e0d840108d4f02920f4c33c4029840e2bcc4c2806f00422abc02481e500522b8c12981c7037101be1038af301222aba031cafd00f218f2024cad915e62abc03784e303f61ef41d2844a806f012409d803700921f8a01bc04900ea037c2888089006e018c0c48249072100de03a8037034e03ec0838124811301d4024808880eb04ec024c13f197e0fbc0b481ad0c3e012405d4037806e15fc0818c8510aa0304072861f035a32fc07f825500ea05dc16380cc81cb04ec01b808910a900de072816901be144408883ff006e0c92088c0e502d204441ec8089002503960cb813a806f34640d38d2719e617b40728541006e0c52044c61d043a037c044842c830302d41d288fe80b3331c009405380b2014a097c0070041017e02f812f030204ea097c55b140204ba0c0c55b0de104be09787aa82cb0594086408f903e023a09bc05b026d03fe2f580fe808f314c02341558a920552014c495005103fe2fa80fe827f05a4086409183fa0242084c293027a093458640ef821203bc0808355004102be09f83a1015d05fe1e2841a82ef0c340b84173849604f20b8c213016505be1f3803882c72dd45a98b5f046a2dfa05bc19d0235020604a88d5010202da057c3a3015d00960128738813f009404f415d804a0cd2029c02500a5028e01280a282b7009413e4159804a07a20abc02506e10236012808c80e3009403840bb804a02ea054c025015100fe012803e82970094169413f804a0c8209dc0250c55048e0128122825300941994007804a001a093c0250e81048601282f0823f00942bd411b804a18fa08cc02519d1045601287a4821b009411040e9804a1d7206ec0250ef1035e01287ac816f00943ce40b5804a1e02057c0250eb102ae01287b0813700943d94099804a1db201ec0250f5d00be3cf802584e200bc03c821f004a00ea017c03d013200bc246809a807b00f410d82f9198e00e2036c10103be008201ec0af0156009401e81a9062a17b405a806d009d02d6055802f004a143456b81fd10a502be01287f0815700bc66386488137087c62180508133009465f406d805e1b5202dc05b00cf00bc033406390aa1c141ff405b820e0fec131802f1382209a010c05b004201e403483850159016e6638b0c8087035c02140218dfe016c5868ccb00da008402d8b09047a096c5858101161a123c03683d107822c14581813f1561016e03c8cc700da2bfc5858c810d321ab424e81bb001a118425a8d7306820f7c58140238046016c03c85d48047016c03c866d0c1e016c2e585cd0045016e04c806300b60bf428c810d026d0266034805a80c701cc39486a501b9016e02d82fd0325016e10e81930612059202ac05517e62fc41a78ae6804711dc0114041888e0a9201acabd03fa2c9a012c1a9005e02dc6548035004a00f410f82fd05fe0c2466581b901e2010423f85ab048202ac022820701a623dc47c4035804a00bc0d4821b05fa06e40db830901c22a5424080110bd1009610d830d06121f7405782f3004a00d40178cc704361f741868309015e094c179802503522a5468580b500b60a0c074802f035202dc04c809b1952177c242806281d300f41fc865680b700bc184805a816b178c377857d0b59016e3248035843e0fe426c4025805e331c0d480b70132026c654821b016a0e041a18421006a03a401281150c91009610f897300a200941cd805a822b00bc10f862f03b22b5c0fd839481d30d0c10f8115024102d601781a901d102be0178cc7035202dc04d8ca900d206e423e8063867e00e2020c02f03520c0c314861306c206dc0dc800f19520df442b8cd0806700541bb402f84e200f44f586b1006600bc02080b50066)) (q (ReplayFast.packedGroup 6 0x1c02d820d0012045c156811d019200946638d4f01dd002602d8cc701ee00aa003c00b0b0600641ff8011041a005442a8cc700b6083c32481a3005616dc00483e703420c4c1cf801b052e0bbc04383b3006a004c27980068037158c0794009998e002c2c1801907fe0044106801510aa016c324802b19ce0a5c177800b0b0600641ff8011041a005442a805b198e19240d185b706560f9403b800900f6006c1e980da8037002c2c181a3041a004454084170766024c0d9401580060c3c00a401980b6083c1068cbf06220c3c0018cc7063e317c01280bd01dd0056008826d0565002e005801b0c320c2418580150032050413483850b360f240458039003a013406183fd00ad00661ec8015998e0054005820b002a002c133802500b601e4184813d00ba08fc324401580160c2400d83f90022005400c82f318ba02c401f806b001e1a9c0f9809e803301a400a401782e60a4a00ac05b0036002c18486190b3615c404585ef007e00341798927002a005c6c5801108fe06d4030400d80b600940db800d0682028c0cd400b8036016c00c800b0006331c18f8c5f004a06dc0dc818f051603ba00cccc700b6006c00c840707f2017c0138b0c8057016c586402988de066c11f8054803f094c16282328037006c00f801b0612002c6638c5f00060c7c08480248037006c01f8cbf0c3e00440218d290bb205ac05383e70079006e029802b074600ba009c01115ae21da008c01b035a187c0a381ef002232fc18f8273000601940128155002603d45f781fb1789004e0aa8b4f049a2cc2008c01b07f2026466381ef00220d84009802d0051004e663801b06120fe404c836101c6187c01f81ad0026051c0f78031021e011c0b1803b0226305201dcc810d361b8c34c8c61046a2ffc0ac8bc68063006c1fc8cc7002200b61be806e80370044016801a805300a45bf402d998e0df200dc011014a037a009c21104a603140b84011805a00fc663801b03ae0e0400980110bda0c3430c80990096027c0e683d507c2016c153809d06ce0d94018802511e606d4245823102a100c602d823d1a9e00c2009c03f0406016c0eb8309063e09cc62f800300ca00940aa8013049a020c0fe8b30802700842098bee8023331c01f821300b6075c01d80251a9e0f2c0db80bf00d2063c1538011006202cc02482070bf609bc122801316990126057802280630f840328247006100ee00d8cc7070200b401f821303ae012418a83e102f605f40d3806300f200ea031c04b013e07344c08063036a122c1b2805880c735ec0e2809d014208bc067404b8396027a024cced0036331c1c0830b05e60124025840f108d012617e82f304a603c41b0805b198e02a41538c85009202240c740498036331c27f8380808f06bc0b1402d8a02006e00d831f005a006c03c81d7197e016c1348d7b07c200341e98167008e075415380450216043c0ef8062808f006c01f8211042635ec007848509820e441b9402d86c2006e01f82130036012404c401b807e08441098cc700fa00b40db81bb08fa11fc00d830b01e20c3417e82f3008e0f74296800903ba0a040f14047819604ac004828103b9006e02d802d036e000c0dd847f00fa00fc10981d707c232fc00d831502f6069c02383c9038a0b5c00a801700fe0dd405683d502fd011e02280650062011c2c382a10bce02341db4031820201b404b401b805a06dc0018cbf03ae0f8402d807d007e08442f583130c2600c40e5801b042e02b41ea83c5012a0eac1a3848916ce01b40464031998e016c62985b6805b01f401f82110426331c02d81d7001a003c0088031015600b418883130c3202141e581d5015a121416a8200810b0f8401f82a7008a02bc056821709260212057c0b7004900b605580310022003c006803f0422084c0eb802d008a02bc0e680b5037211fc05c827901d60dd41878415001102e6012803f04260f840e280b78d9604e205ac031001e02b40da827f045502be1e581d5015a121425f814f19420dd2016c05b054e069c0168314815701f4186830906160044007803f0422084c66381d7015606e40bb847f06ea0b6421c8300815700c4008800f001a0bf41798253036a02a4143822b0502124c00440a983aa097c251407d834201f407882fb037206dc23f800f189e0dd421d816080fb016c03e810503ae32fc20383e10046018c150804680fb068401f821306120c44016827b18be01f40af407f8c3227cc03f40a3832a11ba040c44705e9008e0228501004500960408d630886009203fc18f029d01d62658050807b01fc076402780ea0bbc013402d80060f2a013c02d07460e94013402d805a0e8401e4053874a0e8406b4051818e0142003c00700a5027e00380b68077001c01d409d800e028a028c00700a100160038004811f001c047409b800e056a04cc0070f910246003813280e3001c0384089800e14a2043c00704510206003814a80eb001c0574073800e048a037c0070f0501ae00384d480c7001c0934059800e046a023c0070231010e0038114807f001c0864033800e24a2017c007015500b6003809a8057001c4ba4027800e25da012c0070301008e003809e8027044c5f44007800e008c09b4007998e001c38c8025005a187410e84e9005603640094025805a009c3628027000e00bc012806701b202a430e8217043a) (q (ReplayFast.packedGroup 4 0x600a813700ce00340008b2700062ca400580090dca001c18482a3004216fc04d400d80120a34003804f0a0200da001c0090016000c011828d000e0a8409f8cbf0fde05d40b580908007002c03380030001002e033800908d204dc0128049001600041848021001a003c00a8b2700262ca41e980110b862c8a009c309004209341218acd15d60f544fd82f502590046593802507b60f5c1e98acd162a2c8c06980d50d8e0ca2007c00b00ce0124000830900121b9400388eb00ce008401282ed05c2003c0638087010200ca007c02505da019c09b8007164e170c0208b22801b04dc00480670016023c0b6804508862c8a005c007023d00260388007807e002c2c18137002a002418480070202000c18f8c5f004a179c13b40098012004c0788361198e016c0058583026e00443248039002e00941798253050a04c41f7833c80130044004801306160c340058583001a0ffc0058583026e331c007807702de03b2007c3e900710036106801306160c340058583026e016c663836101e233c409282a701fa03e400f800f05e60b34012800d031600a2007ccc70016160c09b8179124e003c67f40138016160c09b8cbf000e0044004c0a700b1001e003828d00b6002c2c18cbf001201cc008865d002500562c18074801304040368050800f) (ReplayFast.packedGroup 0 0x120fe400083fb00110006003811f000e000400283a501b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19579 : (runProg 6 (evenMask 217) (s19579,get4 s19579 0) p19579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19579 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5024 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z6292,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2295,Z7631,Z2295,Z2295⟩,(R u63 Z3265 63)⟩,⟨⟨Z261,(R Z5244 u84 84),Z261,Z261⟩,⟨Z1387,(R Z6624 u118 118),Z1387,Z1387⟩,(R u113 Z2527 113),Z3572⟩,⟨⟨(R u79 Z555 79),(R Z5557 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1551 u86 86),Z6830,(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2806,Z3860⟩,⟨⟨(R u79 Z746 79),Z5968,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z7036 u70 70) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,Z3068,(R Z4817 u38 38)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5056,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6448,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2348,Z7702,Z2348,Z2348⟩,Z3317⟩,⟨⟨(R u79 Z341 79),(R Z5291 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1414,Z6707,Z1414,Z1414⟩,(R u113 (R u82 Z2576 82) 113),Z3641⟩,⟨⟨(R u108 Z610 108),(R Z5679 u38 38),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2870,Z3883⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6020,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z7129,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R u63 Z3140 63),Z4879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5137,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1294,Z6512,Z1294,Z1294⟩,⟨Z2384,(R Z7794 u118 118),Z2384,Z2384⟩,Z3417⟩,⟨⟨(R u65 Z440 65),(R Z5348 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R Z6730 u70 70),Z1470,Z1470⟩,(R u113 Z2636 113),Z3739⟩,⟨⟨(R u79 Z660 79),(R Z5808 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1815 u100 100),(R Z6921 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2953 113),Z4738⟩,⟨⟨Z917,(R Z6091 u70 70),Z917,Z917⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7395 u118 118),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3196,Z4919⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5196 u84 84) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u82 Z1328 82),Z6567,(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R u127 (R u79 Z2437 79) 127),Z3498⟩,⟨⟨(R Z485 u42 42),(R Z5408 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1507,Z6790,Z1507,Z1507⟩,(R u49 Z2706 49),Z3810⟩,⟨⟨(R Z719 u70 70),Z5834,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1896 u38 38),(R (R Z6980 u70 70) u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u106 Z3008 106),(R Z4779 u84 84)⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z6156,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2212 u44 44),Z7458,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3237 63),(R Z4957 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5028 u38 38),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1154 u24 24),Z6312,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,Z7643,Z2319,Z2319⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z272 u38 38),(R Z5250 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1392 u95 95),Z6663,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2534 113),Z3589⟩,⟨⟨Z567,Z5577,Z567,Z567⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6837 u118 118),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R u63 Z2824 63),Z3864⟩,⟨⟨(R u79 Z751 79),Z5985,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2019,Z7072,Z2019,Z2019⟩,(R Z3094 u44 44),Z4824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5064 u38 38) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,Z6460,Z1259,Z1259⟩,⟨Z2364,(R Z7732 u118 118),Z2364,Z2364⟩,Z3325⟩,⟨⟨Z349,(R Z5306 u84 84),Z349,Z349⟩,⟨(R u96 Z1427 96),(R Z6715 u70 70),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u49 Z2597 49),Z3668⟩,⟨⟨(R u15 Z621 15),Z5705,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6882,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u88 Z2903 88),(R (R Z4189 u84 84) u86 86)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z6031 u70 70),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z7136,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,(R u127 Z3154 127),Z4894⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5161 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1301,Z6535,Z1301,Z1301⟩,Z2388,Z3433⟩,⟨⟨(R u65 Z449 65),(R Z5360 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,Z6739,Z1480,Z1480⟩,(R u36 Z2666 36),Z3746⟩,⟨⟨Z678,(R Z5812 u38 38),Z678,Z678⟩,⟨(R u36 Z1822 36),(R Z6943 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2965,Z4748⟩,⟨⟨Z941,(R Z6099 u70 70),Z941,Z941⟩,⟨(R u106 Z2169 106),(R Z7421 u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3201,(R Z4924 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5205 u84 84) u86 86),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u82 Z1334 82),Z6580,(R u82 Z1334 82),(R u82 Z1334 82)⟩,Z2454,Z3517⟩,⟨⟨(R u106 Z500 106),(R Z5416 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1517,Z6809,Z1517,Z1517⟩,(R u113 Z2743 113),Z3817⟩,⟨⟨(R Z723 u70 70),Z5856,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1905,(R Z6989 u70 70),Z1905,Z1905⟩,(R u63 Z3024 63),(R Z4783 u84 84)⟩,⟨⟨Z1046,(R Z6164 u118 118),Z1046,Z1046⟩,⟨(R u108 Z2224 108),(R Z7576 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3247 63),(R Z4970 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1161 88),Z6340,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2338,(R Z7683 u118 118),Z2338,Z2338⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z315 15),(R Z5257 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1397,Z6671,Z1397,Z1397⟩,(R u49 Z2543 49),Z3596⟩,⟨⟨(R Z590 u44 44),Z5584,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6842,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u127 Z2840 127),Z3874⟩,⟨⟨(R u15 Z759 15),Z5992,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2028 u104 104),Z7101,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u108 Z3105 108),Z4837⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5071 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1265,Z6479,Z1265,Z1265⟩,⟨(R (R Z2374 u38 38) u42 42),Z7738,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3376⟩,⟨⟨(R u40 Z368 40),(R Z5310 u84 84),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u96 Z1439 96),(R Z6720 u70 70),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u113 Z2621 113),Z3701⟩,⟨⟨(R u79 Z645 79),(R Z5793 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R Z6888 u70 70),Z1765,Z1765⟩,(R u49 Z2921 49),(R Z4617 u38 38)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6060 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2105 u42 42),Z7296,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3165 127),Z4901⟩⟩,⟨⟨⟨Z141,Z5167,Z141,Z141⟩,⟨Z1318,Z6547,Z1318,Z1318⟩,(R u106 Z2393 106),Z3452⟩,⟨⟨Z459,(R (R Z5386 u38 38) u86 86),Z459,Z459⟩,⟨Z1491,Z6747,Z1491,Z1491⟩,(R Z2694 u100 100),Z3759⟩,⟨⟨Z690,(R Z5816 u38 38),Z690,Z690⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6961 u70 70),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R Z2989 u42 42),Z4755⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6120,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z7432 u118 118),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R Z3225 u118 118),(R Z4935 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5214 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1366,Z6592,Z1366,Z1366⟩,(R Z2504 u104 104),Z3528⟩,⟨⟨Z506,(R Z5479 u38 38),Z506,Z506⟩,⟨Z1525,Z6818,Z1525,Z1525⟩,Z2762,Z3829⟩,⟨⟨(R u15 Z732 15),Z5865,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1919,(R Z6995 u70 70),Z1919,Z1919⟩,(R u127 Z3049 127),(R Z4793 u86 86)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6248,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7588,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u127 Z3251 127),Z4978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5051,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1181 u95 95),Z6412,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2343,Z7688,Z2343,Z2343⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5283 u38 38) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,Z6699,Z1404,Z1404⟩,(R u49 Z2549 49),Z3632⟩,⟨⟨(R u108 Z604 108),Z5628,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6847,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2850 127),Z3879⟩,⟨⟨(R u15 Z765 15),Z6008,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z7119,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u108 Z3117 108),(R Z4872 u38 38)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5085 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1286 u81 81),Z6492,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u106 Z2380 106),Z7756,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3393⟩,⟨⟨Z406,(R (R Z5331 u38 38) u86 86),Z406,Z406⟩,⟨Z1454,(R Z6725 u70 70),Z1454,Z1454⟩,(R u113 Z2632 113),Z3719⟩,⟨⟨(R u79 Z656 79),(R Z5803 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R Z6893 u70 70),Z1808,Z1808⟩,(R u113 Z2943 113),Z4733⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z6068 u70 70),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R u106 Z2115 106),Z7350,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3182,Z4909⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5187,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 Z1322 82),Z6559,(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R u63 (R u15 Z2411 15) 63),Z3462⟩,⟨⟨(R Z481 u42 42),(R Z5393 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1499 u95 95),Z6781,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R (R Z2698 u84 84) u100 100),Z3765⟩,⟨⟨Z695,Z5828,Z695,Z695⟩,⟨Z1871,(R Z6972 u70 70),Z1871,Z1871⟩,(R u106 Z3001 106),Z4765⟩,⟨⟨Z978,Z6136,Z978,Z978⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7443,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R Z3229 u118 118),(R Z4948 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5226 u38 38) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,Z6608,Z1375,Z1375⟩,(R u49 Z2518 49),Z3538⟩,⟨⟨(R u79 Z543 79),(R Z5551 u38 38),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1536,Z6826,Z1536,Z1536⟩,(R Z2776 u38 38),Z3847⟩,⟨⟨(R u15 Z741 15),Z5871,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1955,(R Z7000 u70 70),Z1955,Z1955⟩,(R u127 Z3057 127),(R Z4797 u86 86)⟩,⟨⟨Z1085,Z6264,Z1085,Z1085⟩,⟨(R u108 (R u106 Z2280 106) 108),Z7602,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3257 127),Z4990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5025 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,Z6301,Z1129,Z1129⟩,⟨Z2300,Z7633,Z2300,Z2300⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z269 u38 38),(R Z5245 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1388 u95 95),Z6628,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2528 113),Z3575⟩,⟨⟨(R u79 Z557 79),(R Z5558 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6833,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2808 63),Z3861⟩,⟨⟨(R u79 Z747 79),Z5972,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1978 40),Z7057,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3071,Z4818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5057 u84 84) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z6452,Z1235,Z1235⟩,⟨Z2351,Z7704,Z2351,Z2351⟩,Z3318⟩,⟨⟨(R u79 Z343 79),(R Z5299 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 Z1421 96),Z6708,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u113 (R u82 Z2577 82) 113),Z3661⟩,⟨⟨(R u108 Z611 108),Z5694,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6878,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u40 Z2871 40),Z3885⟩,⟨⟨(R u79 Z788 79),(R Z6024 u118 118),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z7133,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,(R u127 Z3151 127),Z4880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5157 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1295,Z6524,Z1295,Z1295⟩,⟨(R u106 Z2385 106),Z7795,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3418⟩,⟨⟨(R u65 Z441 65),(R Z5349 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,Z6736,Z1471,Z1471⟩,Z2647,Z3741⟩,⟨⟨Z669,(R Z5809 u38 38),Z669,Z669⟩,⟨Z1817,(R Z6929 u70 70),Z1817,Z1817⟩,(R u113 Z2955 113),(R Z4742 u38 38)⟩,⟨⟨Z922,(R Z6092 u70 70),Z922,Z922⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7411,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3197,Z4920⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5199 u38 38) u84 84) u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u82 Z1329 82),Z6568,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u127 (R u79 Z2443 79) 127),Z3500⟩,⟨⟨(R u106 Z489 106),(R Z5409 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1508,Z6806,Z1508,Z1508⟩,(R u49 Z2707 49),Z3813⟩,⟨⟨Z720,Z5835,Z720,Z720⟩,⟨Z1899,(R Z6981 u70 70),Z1899,Z1899⟩,(R u106 Z3010 106),(R Z4780 u84 84)⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z6159,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2214 u44 44),(R Z7486 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3238 63),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1156 88),Z6328,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2326,Z7649,Z2326,Z2326⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z273 u38 38),(R Z5253 u84 84),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1393 u95 95),Z6664,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 (R Z2540 u81 81) 113),Z3591⟩,⟨⟨Z579,Z5579,Z579,Z579⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6838,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u63 Z2826 63),Z3866⟩,⟨⟨(R u79 Z753 79),Z5987,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2024 u104 104),Z7079,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3095 u44 44),Z4832⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5068 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1260,Z6464,Z1260,Z1260⟩,⟨(R (R Z2369 u38 38) u42 42),Z7733,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3326⟩,⟨⟨Z353,(R Z5307 u84 84),Z353,Z353⟩,⟨Z1430,(R Z6716 u70 70),Z1430,Z1430⟩,(R u49 Z2598 49),Z3690⟩,⟨⟨(R u15 Z622 15),(R Z5790 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1755 106),(R Z6883 u118 118),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R Z2906 u104 104) u118 118),(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R u79 Z793 79),(R Z6032 u70 70),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2083,Z7142,Z2083,Z2083⟩,(R u127 Z3162 127),Z4898⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5162 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z6536,Z1304,Z1304⟩,Z2389,Z3434⟩,⟨⟨(R u65 Z450 65),(R (R Z5382 u38 38) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,Z6744,Z1481,Z1481⟩,(R u36 Z2667 36),Z3747⟩,⟨⟨Z682,(R Z5813 u38 38),Z682,Z682⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z6945 u70 70),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,Z2978,Z4749⟩,⟨⟨Z960,(R Z6100 u70 70),Z960,Z960⟩,⟨(R u106 Z2170 106),Z7423,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3210,(R (R Z4928 u38 38) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5206 u84 84) u86 86),Z194,Z194⟩,⟨Z1337,Z6587,Z1337,Z1337⟩,(R u40 Z2468 40),Z3521⟩,⟨⟨(R u106 Z501 106),(R Z5417 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1518,Z6815,Z1518,Z1518⟩,(R u113 Z2744 113),Z3823⟩,⟨⟨(R u15 Z728 15),Z5857,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R Z6991 u70 70),Z1911,Z1911⟩,(R u63 Z3025 63),(R Z4786 u86 86)⟩,⟨⟨Z1048,Z6167,Z1048,Z1048⟩,⟨Z2235,Z7578,Z2235,Z2235⟩,(R u127 Z3248 127),Z4974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5047,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1162 88),Z6348,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2339,Z7684,Z2339,Z2339⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u15 Z317 15),(R (R Z5277 u38 38) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1398,Z6672,Z1398,Z1398⟩,(R u49 Z2544 49),Z3598⟩,⟨⟨(R u108 Z595 108),Z5586,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z6844,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,(R u127 Z2846 127),Z3875⟩,⟨⟨(R u15 Z760 15),Z5996,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,Z7108,Z2029,Z2029⟩,(R u108 Z3109 108),(R Z4840 u38 38)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5072 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1282 u81 81),Z6480,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u106 Z2375 106),(R Z7739 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3378⟩,⟨⟨(R Z374 u24 24),(R Z5311 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1444 u84 84),(R Z6721 u70 70),(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R u113 Z2622 113),Z3703⟩,⟨⟨(R u79 Z646 79),(R Z5794 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1770 36),(R Z6890 u70 70),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u49 Z2930 49),Z4636⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6061 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2107 u42 42),Z7304,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3166 127),Z4902⟩⟩,⟨⟨⟨(R u36 Z150 36),Z5168,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u82 Z1319 82),Z6548,(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z2394,Z3454⟩,⟨⟨Z471,(R (R Z5387 u38 38) u86 86),Z471,Z471⟩,⟨Z1492,Z6764,Z1492,Z1492⟩,(R Z2695 u84 84),Z3760⟩,⟨⟨Z691,Z5823,Z691,Z691⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6968 u70 70),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R Z2990 u42 42),(R Z4759 u38 38)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6124,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7433,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3226,(R Z4936 u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5218 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1369,(R Z6596 u118 118),Z1369,Z1369⟩,(R u49 Z2509 49),Z3533⟩,⟨⟨(R u15 Z518 15),Z5495,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1527 96),Z6819,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2768,Z3830⟩,⟨⟨(R u15 Z735 15),Z5868,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,(R Z6997 u70 70),Z1920,Z1920⟩,(R u127 Z3050 127),(R Z4794 u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6252,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z7594,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u127 Z3253 127),(R Z4982 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5052,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6416,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2344,Z7694,Z2344,Z2344⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5284 u38 38) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1408,Z6700,Z1408,Z1408⟩,(R u113 Z2569 113),Z3635⟩,⟨⟨(R u108 Z606 108),Z5643,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6852,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2852 127),Z3880⟩,⟨⟨(R u15 Z767 15),Z6015,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z2038 40),Z7125,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3119,(R Z4873 u38 38)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5106 u38 38),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1287 u81 81),Z6496,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2381 106),(R Z7766 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3394⟩,⟨⟨(R u1 Z414 1),(R Z5337 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,(R Z6727 u70 70),Z1464,Z1464⟩,(R u113 Z2633 113),Z3722⟩,⟨⟨(R u79 Z657 79),(R Z5804 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1812 u100 100),(R Z6898 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2946 113),(R Z4734 u84 84)⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z6072 u70 70),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R u106 Z2116 106),(R Z7351 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3188,(R Z4912 u38 38)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5190,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u82 Z1323 82),Z6560,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u63 (R u15 Z2417 15) 63),Z3463⟩,⟨⟨(R Z482 u42 42),(R Z5394 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1500,Z6782,Z1500,Z1500⟩,(R (R Z2699 u84 84) u100 100),Z3767⟩,⟨⟨Z703,Z5831,Z703,Z703⟩,⟨(R Z1892 u38 38),(R Z6973 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u106 Z3003 106),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨Z979,Z6140,Z979,Z979⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7444,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u63 Z3232 63),(R Z4949 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5232 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,Z6619,Z1376,Z1376⟩,(R u49 Z2524 49),Z3553⟩,⟨⟨(R u79 Z544 79),(R Z5554 u38 38),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1538 96),(R Z6827 u118 118),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R Z2777 u38 38),Z3848⟩,⟨⟨(R u79 Z742 79),Z5942,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7006 u70 70),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u127 Z3061 127),(R Z4798 u86 86)⟩,⟨⟨Z1086,Z6272,Z1086,Z1086⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z7603 u118 118),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3258 127),(R Z4993 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5026 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1151 u24 24),Z6304,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2313,Z7639,Z2313,Z2313⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z270 u38 38),(R Z5246 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1389 u95 95),Z6659,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2530 113),Z3578⟩,⟨⟨Z562,Z5562,Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6835,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2811 63),Z3862⟩,⟨⟨(R u79 Z748 79),Z5981,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,Z7070,Z2015,Z2015⟩,Z3080,Z4822⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5060 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1236,Z6455,Z1236,Z1236⟩,⟨Z2352,(R Z7730 u118 118),Z2352,Z2352⟩,Z3319⟩,⟨⟨(R u79 Z344 79),(R Z5303 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1423,(R Z6712 u118 118),Z1423,Z1423⟩,Z2594,Z3665⟩,⟨⟨Z612,Z5701,Z612,Z612⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6880,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2881 u24 24),Z3886⟩,⟨⟨(R u79 Z789 79),Z6027,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z7134,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u127 Z3152 127),Z4881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5159 u38 38),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1298,(R Z6528 u118 118),Z1298,Z1298⟩,⟨(R u106 Z2386 106),(R Z7796 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3420⟩,⟨⟨(R u65 Z446 65),(R Z5350 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,Z6737,Z1478,Z1478⟩,(R u36 Z2664 36),Z3743⟩,⟨⟨Z671,(R Z5810 u38 38),Z671,Z671⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6934 u70 70),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u113 Z2956 113),Z4743⟩,⟨⟨Z937,(R (R Z6095 u70 70) u118 118),Z937,Z937⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7412,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3199,(R (R Z4921 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5200 u84 84) u86 86),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u82 Z1331 82),Z6572,(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R u127 (R u79 Z2446 79) 127),Z3508⟩,⟨⟨(R u106 Z492 106),(R Z5412 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1509,Z6807,Z1509,Z1509⟩,(R u113 Z2738 113),Z3814⟩,⟨⟨(R Z721 u70 70),Z5853,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1900,(R Z6982 u70 70),Z1900,Z1900⟩,(R u106 Z3011 106),(R Z4781 u84 84)⟩,⟨⟨Z1023,Z6160,Z1023,Z1023⟩,⟨(R u108 Z2217 108),Z7487,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3242 63),Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5033,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1158 88),Z6336,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2329,(R Z7650 u118 118),Z2329,Z2329⟩,(R u127 Z3291 127)⟩,⟨⟨Z300,(R Z5254 u84 84),Z300,Z300⟩,⟨Z1394,(R Z6667 u118 118),Z1394,Z1394⟩,Z2541,Z3593⟩,⟨⟨(R Z587 u44 44),Z5581,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6839,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u127 Z2834 127),Z3868⟩,⟨⟨(R u79 Z755 79),Z5988,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2025 u104 104),Z7096,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R Z3096 u44 44),Z4833⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5069 u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1262,Z6471,Z1262,Z1262⟩,⟨(R (R Z2370 u38 38) u42 42),Z7735,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3327⟩,⟨⟨Z354,(R Z5308 u84 84),Z354,Z354⟩,⟨(R u96 Z1432 96),(R Z6718 u70 70),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u49 Z2607 49),Z3697⟩,⟨⟨(R u15 Z633 15),(R Z5791 u38 38),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u106 Z1756 106),(R Z6885 u70 70),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2912,(R Z4608 u38 38)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z6040 u70 70),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2095,(R Z7170 u118 118),Z2095,Z2095⟩,(R u127 Z3163 127),Z4899⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5163 u38 38),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z6539,Z1307,Z1307⟩,(R u106 Z2391 106),Z3437⟩,⟨⟨(R u65 Z452 65),(R (R Z5384 u38 38) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z6745,Z1482,Z1482⟩,Z2678,Z3756⟩,⟨⟨Z688,(R Z5814 u38 38),Z688,Z688⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6959 u70 70),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R Z2986 u42 42),Z4750⟩,⟨⟨Z961,Z6108,Z961,Z961⟩,⟨(R u106 Z2171 106),Z7424,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3222,(R Z4933 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5207 u84 84) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z6588,Z1343,Z1343⟩,(R Z2477 u44 44),Z3525⟩,⟨⟨(R u106 Z503 106),Z5429,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1519,(R Z6816 u118 118),Z1519,Z1519⟩,(R u113 Z2745 113),Z3826⟩,⟨⟨(R u15 Z730 15),Z5863,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R Z6992 u70 70),Z1912,Z1912⟩,(R u63 Z3036 63),(R (R Z4790 u38 38) u86 86)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6168,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2241,Z7585,Z2241,Z2241⟩,(R u127 Z3249 127),Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5049,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1171,Z6404,Z1171,Z1171⟩,⟨Z2341,(R Z7685 u118 118),Z2341,Z2341⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z5281 u38 38) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1402,Z6692,Z1402,Z1402⟩,(R u49 Z2546 49),Z3613⟩,⟨⟨(R u108 Z600 108),Z5594,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6845,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u127 Z2847 127),Z3877⟩,⟨⟨(R u15 Z762 15),Z6000,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z7115,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u108 Z3111 108),(R Z4868 u38 38)⟩⟩,⟨⟨⟨Z88,(R (R Z5079 u38 38) u86 86),Z88,Z88⟩,⟨(R Z1283 u81 81),Z6484,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2376,Z7740,Z2376,Z2376⟩,Z3380⟩,⟨⟨(R u88 Z385 88),(R Z5312 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,(R Z6722 u70 70),Z1447,Z1447⟩,(R u113 Z2623 113),Z3704⟩,⟨⟨(R u79 Z647 79),(R Z5795 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1783,(R Z6891 u70 70),Z1783,Z1783⟩,(R u49 Z2932 49),Z4680⟩,⟨⟨(R u82 Z910 82),(R Z6063 u70 70),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z2108 u42 42),Z7340,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3175,(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z158,Z5169,Z158,Z158⟩,⟨Z1320,Z6555,Z1320,Z1320⟩,Z2398,Z3456⟩,⟨⟨Z473,(R (R Z5388 u38 38) u86 86),Z473,Z473⟩,⟨(R Z1496 u95 95),Z6768,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R (R Z2696 u84 84) u100 100),Z3762⟩,⟨⟨Z692,Z5824,Z692,Z692⟩,⟨(R u36 Z1834 36),(R (R Z6969 u70 70) u118 118),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u106 Z2994 106),Z4760⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6128,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7434,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R Z3227 u118 118),(R Z4939 u86 86)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5219 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1370,Z6599,Z1370,Z1370⟩,(R u49 Z2510 49),Z3534⟩,⟨⟨(R u15 Z519 15),(R Z5512 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1529 96),Z6820,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R Z2774 u38 38),Z3842⟩,⟨⟨(R u15 Z737 15),Z5869,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1922,(R Z6998 u70 70),Z1922,Z1922⟩,(R u127 Z3051 127),(R Z4795 u86 86)⟩,⟨⟨(R Z1075 u81 81),Z6256,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2274 108),(R Z7595 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3254 127),Z4987⟩⟩⟩,⟨⟨⟨⟨Z35,Z5053,Z35,Z35⟩,⟨(R u96 (R u88 Z1217 88) 96),Z6428,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2345,(R Z7695 u118 118),Z2345,Z2345⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z335 79),(R Z5288 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1409,(R Z6703 u118 118),Z1409,Z1409⟩,(R u113 (R u82 Z2571 82) 113),Z3637⟩,⟨⟨(R u108 Z607 108),Z5652,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6853,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2855,Z3881⟩,⟨⟨(R u79 Z785 79),Z6016,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z2039 40),(R Z7126 u118 118),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u63 Z3127 63),(R Z4874 u38 38)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5113,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1288,Z6500,Z1288,Z1288⟩,⟨Z2382,Z7767,Z2382,Z2382⟩,Z3412⟩,⟨⟨(R u1 Z415 1),(R Z5338 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,(R Z6728 u70 70),Z1465,Z1465⟩,(R u113 Z2634 113),Z3733⟩,⟨⟨(R u79 Z658 79),(R Z5806 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1813 u100 100),(R Z6917 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2947 113),(R Z4735 u86 86)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z6080 u70 70),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2135,Z7354,Z2135,Z2135⟩,Z3194,Z4916⟩⟩,⟨⟨⟨Z172,Z5192,Z172,Z172⟩,⟨(R u82 Z1325 82),(R Z6563 u118 118),(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u63 (R u15 Z2420 15) 63),Z3465⟩,⟨⟨(R Z483 u42 42),(R Z5404 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1505,Z6783,Z1505,Z1505⟩,Z2700,Z3773⟩,⟨⟨Z709,Z5832,Z709,Z709⟩,⟨(R Z1893 u38 38),(R Z6978 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3004,(R (R Z4775 u38 38) u84 84)⟩,⟨⟨Z980,Z6148,Z980,Z980⟩,⟨(R u106 Z2187 106),Z7450,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u63 Z3233 63),(R Z4950 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5233 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,Z6620,Z1381,Z1381⟩,(R u113 Z2525 113),Z3557⟩,⟨⟨(R u79 Z545 79),(R Z5555 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1539 96),Z6828,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R Z2778 u38 38),Z3854⟩,⟨⟨(R u79 Z743 79),(R Z5956 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z7034 u70 70) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R u127 Z3062 127),Z4800⟩,⟨⟨Z1096,Z6280,Z1096,Z1096⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7620,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u127 Z3260 127),Z4997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5027 u38 38),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1153 u24 24),Z6308,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z7641 u118 118),Z2318,Z2318⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z271 u38 38),(R (R Z5249 u38 38) u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1390 u95 95),Z6660,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2531 113),Z3579⟩,⟨⟨Z565,Z5564,Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6836,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2815 63),Z3863⟩,⟨⟨(R u79 Z750 79),Z5984,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2016,Z7071,Z2016,Z2016⟩,Z3086,Z4823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5061 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1242,Z6456,Z1242,Z1242⟩,⟨Z2358,Z7731,Z2358,Z2358⟩,Z3324⟩,⟨⟨(R u79 Z346 79),(R Z5304 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1426 96),(R Z6713 u70 70),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u49 Z2596 49),Z3666⟩,⟨⟨Z618,Z5704,Z618,Z618⟩,⟨Z1712,(R Z6881 u118 118),Z1712,Z1712⟩,(R u88 Z2892 88),Z4173⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6028,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u40 Z2050 40),(R Z7135 u118 118),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3153 127),Z4882⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5160 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1300,Z6532,Z1300,Z1300⟩,⟨(R u106 Z2387 106),(R Z7852 u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3432⟩,⟨⟨(R u65 Z447 65),(R Z5351 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,Z6738,Z1479,Z1479⟩,Z2665,Z3745⟩,⟨⟨Z676,(R Z5811 u38 38),Z676,Z676⟩,⟨(R u36 Z1821 36),(R Z6936 u70 70),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2958 113),Z4747⟩,⟨⟨Z940,(R (R Z6096 u70 70) u118 118),Z940,Z940⟩,⟨(R u106 Z2168 106),Z7420,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3200,(R Z4923 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5204 u84 84) u86 86),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u82 Z1332 82),Z6579,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u127 (R u79 Z2447 79) 127),Z3515⟩,⟨⟨(R u106 Z498 106),(R Z5415 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1510,Z6808,Z1510,Z1510⟩,(R u113 Z2739 113),Z3816⟩,⟨⟨(R Z722 u70 70),Z5855,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1901,(R Z6988 u70 70),Z1901,Z1901⟩,Z3013,(R Z4782 u84 84)⟩,⟨⟨Z1025,(R Z6163 u118 118),Z1025,Z1025⟩,⟨(R u108 Z2223 108),(R Z7488 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3244 63),Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5035,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1159 88),Z6339,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2330,Z7657,Z2330,Z2330⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z308 15),(R Z5255 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1396,(R Z6668 u118 118),Z1396,Z1396⟩,(R u49 Z2542 49),Z3595⟩,⟨⟨(R Z588 u44 44),Z5582,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6840,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u127 Z2837 127),Z3873⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5991,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2027 u104 104),Z7097,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z3097 u44 44),Z4834⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5070 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1264,Z6472,Z1264,Z1264⟩,⟨(R (R Z2373 u38 38) u42 42),Z7737,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3372⟩,⟨⟨(R u40 Z366 40),(R Z5309 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u96 Z1433 96),(R Z6719 u70 70),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u49 Z2610 49),Z3699⟩,⟨⟨(R u15 Z634 15),(R Z5792 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1761 u100 100),(R Z6886 u70 70),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u49 Z2920 49),(R Z4615 u38 38)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6056 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2104 u42 42),Z7171,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3164 127),Z4900⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5164 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1316 82),Z6540,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u106 Z2392 106),Z3451⟩,⟨⟨Z455,(R (R Z5385 u38 38) u86 86),Z455,Z455⟩,⟨Z1490,(R Z6746 u118 118),Z1490,Z1490⟩,Z2684,Z3758⟩,⟨⟨Z689,(R Z5815 u38 38),Z689,Z689⟩,⟨(R u36 Z1828 36),(R Z6960 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2987,(R Z4752 u86 86)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6112,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u106 Z2172 106),Z7431,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R Z3224 u118 118),(R Z4934 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5213 u38 38) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1364,Z6591,Z1364,Z1364⟩,(R u108 Z2493 108),Z3527⟩,⟨⟨(R u106 Z504 106),Z5439,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1520,Z6817,Z1520,Z1520⟩,Z2757,Z3827⟩,⟨⟨(R u15 Z731 15),Z5864,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1918,(R Z6993 u70 70),Z1918,Z1918⟩,(R u63 Z3037 63),(R Z4791 u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6244,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7586 u118 118),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u127 Z3250 127),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5050,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1174,Z6408,Z1174,Z1174⟩,⟨Z2342,(R Z7687 u118 118),Z2342,Z2342⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5282 u38 38) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,(R Z6695 u118 118),Z1403,Z1403⟩,(R u49 Z2547 49),Z3620⟩,⟨⟨(R u108 Z601 108),(R Z5623 u38 38),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6846 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2849 127),Z3878⟩,⟨⟨(R u15 Z763 15),Z6007,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z7118,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u108 Z3114 108),(R Z4871 u38 38)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5084 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1285 u81 81),(R Z6488 u118 118),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2379 106),(R Z7746 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3392⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5324 u86 86),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1452,(R Z6723 u70 70),Z1452,Z1452⟩,(R u113 Z2624 113),Z3716⟩,⟨⟨(R u79 Z648 79),(R Z5802 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1785,(R Z6892 u70 70),Z1785,Z1785⟩,(R u113 Z2940 113),Z4696⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z6064 u70 70),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u106 Z2110 106),(R Z7341 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3177,Z4907⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5178,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1321,Z6556,Z1321,Z1321⟩,Z2401,Z3460⟩,⟨⟨Z476,(R (R Z5389 u38 38) u86 86),Z476,Z476⟩,⟨(R Z1497 u95 95),(R Z6777 u118 118),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R (R Z2697 u84 84) u100 100),Z3763⟩,⟨⟨Z694,Z5825,Z694,Z694⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6971 u70 70),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u106 Z2997 106),Z4764⟩,⟨⟨(R Z969 u81 81),Z6132,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7441,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R Z3228 u118 118),(R (R Z4943 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5222 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,Z6600,Z1371,Z1371⟩,(R u49 Z2515 49),Z3536⟩,⟨⟨(R u15 Z531 15),Z5530,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1530 96),Z6825,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2775,Z3845⟩,⟨⟨(R u15 Z738 15),Z5870,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1923,(R (R Z6999 u70 70) u118 118),Z1923,Z1923⟩,(R u127 Z3056 127),(R Z4796 u86 86)⟩,⟨⟨Z1084,Z6260,Z1084,Z1084⟩,⟨(R u108 Z2278 108),Z7596,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3255 127),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5054,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6440,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2347,Z7696,Z2347,Z2347⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z340 79),(R Z5289 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1410,(R Z6704 u118 118),Z1410,Z1410⟩,(R u113 Z2575 113),Z3639⟩,⟨⟨(R u108 Z609 108),(R Z5678 u38 38),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6854 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2859,Z3882⟩,⟨⟨(R u79 Z786 79),Z6019,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z2040 40),Z7128,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3128 63),(R Z4875 u38 38)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5123,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1291,Z6504,Z1291,Z1291⟩,⟨Z2383,(R Z7768 u118 118),Z2383,Z2383⟩,Z3415⟩,⟨⟨(R u1 Z426 1),(R (R Z5343 u38 38) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1468,(R (R Z6729 u70 70) u118 118),Z1468,Z1468⟩,(R u113 Z2635 113),Z3737⟩,⟨⟨(R u79 Z659 79),(R Z5807 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1814 u100 100),(R Z6920 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2952 113),Z4737⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z6088 u70 70),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7359,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,Z3195,Z4917⟩⟩,⟨⟨⟨Z178,(R (R Z5195 u84 84) u86 86),Z178,Z178⟩,⟨Z1327,(R Z6564 u118 118),Z1327,Z1327⟩,(R u63 (R u15 Z2421 15) 63),Z3467⟩,⟨⟨(R Z484 u42 42),(R Z5405 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1506,Z6784,Z1506,Z1506⟩,(R u49 Z2701 49),Z3774⟩,⟨⟨(R Z718 u70 70),Z5833,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1894 u38 38),(R Z6979 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u106 Z3005 106),(R Z4776 u84 84)⟩,⟨⟨Z990,Z6155,Z990,Z990⟩,⟨Z2189,(R Z7451 u118 118),Z2189,Z2189⟩,(R u63 Z3235 63),(R Z4951 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5238 u38 38) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R Z6623 u118 118),Z1382,Z1382⟩,(R u113 Z2526 113),Z3561⟩,⟨⟨(R u79 Z550 79),(R Z5556 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1542 96),Z6829,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R Z2779 u38 38),Z3858⟩,⟨⟨(R u79 Z744 79),Z5960,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z7035 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R u127 Z3063 127),(R Z4804 u38 38)⟩,⟨⟨(R (R Z1097 u18 18) u24 24),Z6284,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z7630 u118 118),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u127 (R Z3263 u95 95) 127),(R Z5021 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19579 ok19579)
