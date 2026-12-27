import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s36272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067569) (lf 134148204101712) (lf 57349)) (node (lf 121506572230797) (lf 85771570872336) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021045) (lf 138552156323916) (lf 139100906021045) (lf 139100906021045)) (node (lf 942187) (lf 8560117987306438590472) (lf 942187) (lf 942187))) (node (node (lf 110511187435657) (lf 3227941) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628003282983) (lf 102264782405656) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829040082955) (lf 9150566955237920948296) (lf 58829040082955) (lf 58829040082955)) (node (lf 1117024664621449416) (lf 91269397528596) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1187857) (lf 3195219) (lf 1187857) (lf 1187857)) (node (lf 63225878454323) (lf 9298059818845317169180) (lf 63225878454323) (lf 63225878454323)) (node (lf 53331750395977) (lf 1004396185324437524) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 91266713518118) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 3359103) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418967) (lf 1008918473160097832) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855771) (lf 990902975072010314) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410315284664) (lf 12348686392) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 270363) (lf 102264245534736) (lf 270363) (lf 270363)) (node (lf 2105529) (lf 138554572243056) (lf 2105529) (lf 2105529)) (node (lf 860261) (lf 115457848393736) (lf 860261) (lf 860261))) (node (node (lf 11476770955) (lf 3506479) (lf 11476770955) (lf 11476770955)) (node (lf 57727112241161) (lf 8043699234030272217112) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398221003) (lf 8855419052257054507084) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930637) (lf 828743702544842772) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8855419025868775440412) (lf 1482805) (lf 1482805)) (node (lf 63228026216531) (lf 122605479493652) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662517) (lf 909820588586516522) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330428900450345598996) (lf 10940022812) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279119897) (lf 1117024657037197352) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057693) (lf 1099000918718709842) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 9002902924058358759484) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 1006706695) (lf 1006706695)) (node (lf 1826971) (lf 8264961079325340647440) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 8855364995867386429492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 6936723446222775697420) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797112474035109892) (lf 3244349) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 837765199679471754) (lf 963856087935942684) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249052440094493458444) (lf 9150593980134220103758) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175194319) (lf 9932996628) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944596496403) (lf 3211625) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325524299797) (lf 14362001448) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728661) (lf 122607492530226) (lf 1728661) (lf 1728661)) (node (lf 7986896951) (lf 8560118010396182773810) (lf 7986896951) (lf 7986896951))) (node (node (lf 828750302635262088) (lf 12483584058) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67624059232299) (lf 117659824472116) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218653) (lf 6936606350433440595976) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 9002920943954426413126) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 22541129293829) (lf 3408153) (lf 22541129293829) (lf 22541129293829)) (node (lf 1319065) (lf 8265105194513416765456) (lf 1319065) (lf 1319065)) (node (lf 1035945575865442438) (lf 9150666024534118629430) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108807456308923179341512744) (lf 111060070252556) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973575) (lf 3293515) (lf 1140973575) (lf 1140973575)) (node (lf 16040452267) (lf 131951865233436) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717199) (lf 9298276029010826690656) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132188991568) (lf 8117396146029278461990) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 99516339658901) (lf 3178869) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675520925844) (lf 900819985864507432) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1108007568553951430) (lf 14966816828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 120958225186866) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 927853684363739212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126003273486450842) (lf 131953878499386) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313297) (lf 747672310303211528) (lf 70925010313297) (lf 70925010313297)) (node (lf 974959) (lf 1098989367538090058) (lf 974959) (lf 974959))))) (node (node (node (node (lf 548871) (lf 8657969249) (lf 134154512400466) (lf 548871)) (node (lf 103914654638221) (lf 8855139796094808195088) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091037) (lf 138552290541646) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 8560136001704948105224) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 3162407) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 9298167929425630068808) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 6936777493816350752788) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389073414974177288) (lf 3342675) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 100617462112403) (lf 8265060165114212745244) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395921) (lf 1004406080929234964) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528306159669) (lf 11140956198) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429659287) (lf 3539327) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675685277846) (lf 981897974504865832) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675162) (lf 778320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 1098979471933440056) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 778273) (lf 117657408552976) (lf 778273) (lf 778273)) (node (lf 680003) (lf 7896026217641687826484) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 9127690248) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3277107) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999369) (lf 8265069170114444247064) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173398212746) (lf 9150593979034708475980) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314408012) (lf 8560136008302017871892) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5570453523) (lf 3408225) (lf 5570453523) (lf 5570453523)) (node (lf 33538661834773) (lf 9150593952646429409308) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698602707) (lf 122606687223846) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 990885382684540970) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122774184073) (lf 548904) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297269) (lf 109962840309806) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305051) (lf 15571083368) (lf 15101305051) (lf 15101305051)) (node (lf 68727732019261) (lf 1044938474622943292) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 9597689991) (lf 9597689991)) (node (lf 999887088542466190) (lf 8265042144118633463824) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217821735768159698950) (lf 9298140896832749518900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 765688907835981836) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3162439) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 1116978477548240924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 8265123247394833252438) (lf 13758980237) (lf 13758980237)) (node (lf 16040911055) (lf 6936741474914936373286) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182728842672787832836) (lf 3244397) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702591025331) (lf 16643981352) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443482261) (lf 122607492759602) (lf 16443482261) (lf 16443482261)) (node (lf 16712130791) (lf 8117414167024857743410) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 14362632278) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 136351522422836) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053652125) (lf 6124985639985762959368) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606975676) (lf 108858899562566) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 40134926082057) (lf 3391773) (lf 40134926082057) (lf 40134926082057)) (node (lf 1843361) (lf 9298239956233342550032) (lf 1843361) (lf 1843361)) (node (lf 57729259986953) (lf 8265060189303468556360) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 120955675049996) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301723143) (lf 3408207) (lf 5301723143) (lf 5301723143)) (node (lf 131403384971431) (lf 7527082315773431414812) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998018190) (lf 122604673957896) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 846767994779959334) (lf 1990771) (lf 1990771))) (node (node (lf 12147957909) (lf 3252619) (lf 12147957909) (lf 12147957909)) (node (lf 93694038668630720082395158) (lf 900822184887795752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 103361341546556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 990889781804892210) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129237020685) (lf 1135019264605519939) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 117661166649416) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095471648) (lf 747672312182259720) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105591) (lf 14093533264) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138821) (lf 2105597) (lf 15570141288) (lf 1138821)) (node (lf 121508719730837) (lf 918813493921382416) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 138552827412566) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 909801896888844296) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3162411) (lf 2885787659) (lf 2885787659)) (node (lf 1035923583015338118) (lf 136349643374616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 8265069198701746569292) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 801722104780570644) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 3473751) (lf 9731956877) (lf 9731956877)) (node (lf 133602810945683) (lf 8265069172313467502620) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843385361) (lf 122605479264276) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676557187077582389300) (lf 1044926380263669798) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642887) (lf 89619861667856) (lf 14429642887) (lf 14429642887)) (node (lf 31339772813353) (lf 981902372551442472) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 127550328922192) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255135803) (lf 12348915768) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 778263) (lf 136349106503696) (lf 778263) (lf 778263)) (node (lf 1876173) (lf 8855337974269622157364) (lf 1876173) (lf 1876173)) (node (lf 7047274567) (lf 1044909887589253128) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 8855446045267516456984) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 9298276018015710412876) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211051) (lf 909808493958610964) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 9298275991627431346204) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698569875) (lf 1004406082405629994) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 120957688315946) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349909) (lf 113260637044776) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 131953073193006) (lf 12416622745) (lf 12416622745)) (node (lf 14832853149) (lf 16376389748) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 120958896275516) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 11208351879) (lf 11208351879)) (node (lf 2214797329) (lf 8043699229632225706000) (lf 2214797329) (lf 2214797329)) (node (lf 127008023060679) (lf 8265060179407863906358) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 101164465455116) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 702640716170477700) (lf 3293511) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026049810447) (lf 100066027552796) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 6936777503711955402790) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916265447573) (lf 837768490630152232) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003847) (lf 12348547128) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 909824986633027634) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 16107044931) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 117659958689846) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 81372987424776) (lf 778331) (lf 778331)) (node (lf 1153060609204125884) (lf 13288439878) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 79791760605869320014209030) (lf 3522845) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3557105669) (lf 10200875032) (lf 3557105669) (lf 3557105669)) (node (lf 15638012103) (lf 8855365006862502707272) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 8560280119092047478796) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745239183) (lf 3539279) (lf 11745239183) (lf 11745239183)) (node (lf 1433745) (lf 9297969746852769595420) (lf 1433745) (lf 1433745)) (node (lf 62127843434573) (lf 1099000913752653832) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 846767996659007526) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925125) (lf 3473785) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 963880277192015912) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 13288333382) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554745) (lf 103366441533496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280084) (lf 1008926174237950042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1423171021246464028) (lf 136352864600136) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1153045214564941984) (lf 93467615510536) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 15570108496) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204359) (lf 17248952545) (lf 1099005860212736104) (lf 1204359)) (node (lf 8117414157133615939732) (lf 1134986279256391696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17248526521) (lf 131956428636256) (lf 17248526521) (lf 17248526521)) (node (lf 1089999768121016482) (lf 990866690986868744) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 2885902347) (lf 3326251) (lf 2885902347) (lf 2885902347)) (node (lf 2751782921) (lf 8265042148516679974936) (lf 2751782921) (lf 2751782921)) (node (lf 120410282221707) (lf 8043744298613848326220) (lf 120410282221707) (lf 120410282221707)) (node (lf 1126030764498567338) (lf 828743700665794580) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10805715085) (lf 3539291) (lf 10805715085) (lf 10805715085)) (node (lf 8929061901273753084066) (lf 8265105201110486532124) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 101553901283135817486237712) (lf 990873288258060308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104933028083) (lf 101166478721066) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143619751945) (lf 900809545336029200) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136297) (lf 1135026961187029032) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398229021) (lf 14966997074) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 9003056044246666379320) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 1319055) (lf 7600869285471334072336) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 81373255860236) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3359035) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816082649227) (lf 819740897712603164) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625501773) (lf 8265123242996786741326) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927727) (lf 81371108868116) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3260771) (lf 14161240211) (lf 14161240211)) (node (lf 7852204085) (lf 12482723880) (lf 7852204085) (lf 7852204085)) (node (lf 1810643) (lf 14966669354) (lf 1810643) (lf 1810643)) (node (lf 8121147507) (lf 6936804531906789441586) (lf 8121147507) (lf 8121147507))) (node (node (lf 720660063086346376) (lf 12080930868) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1116994424628740248) (lf 102266661453876) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101305037) (lf 127550597431391) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658288700) (lf 990895279363031100) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 13356032135) (lf 13356032135)) (node (lf 10805813393) (lf 8043708236831480463376) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865450695) (lf 8855364996966898057270) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129453998121) (lf 103363488743436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918820095354028164) (lf 3162443) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11142328850567594852366) (lf 113260167282716) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929465358) (lf 9298239996915272777818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242088) (lf 6936804525309719674918) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163571348) (lf 981883680853491752) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104422856248573974) (lf 1099000916973879352) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 1044932977064804402) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 981883685752750132) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 138550679928886) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 6272640657369000624136) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 13556645962) (lf 1056863) (lf 1056863)))) (node (node (node (lf 110511187370119) (lf 3490079) (lf 110511187370119) (lf 110511187370119)) (node (lf 1315106070263562244) (lf 1134990677302902808) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 127556839325832) (lf 8265105225299742343240) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117024664621465828) (lf 6567788569145960087572) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745222791) (lf 3260753) (lf 11745222791) (lf 11745222791)) (node (lf 16107552912) (lf 8043681221830785957916) (lf 16107552912) (lf 16107552912)) (node (lf 44535523123217) (lf 1044912086343999500) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880275) (lf 9002920926362240368678) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 3375485) (lf 1677910023) (lf 1677910023)) (node (lf 135802102669479) (lf 1117002666804314152) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 1099000917913403462) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 108863999754296) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86322065875085) (lf 7526956208386795044880) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107381) (lf 119860458373196) (lf 12685107381) (lf 12685107381)) (node (lf 876645) (lf 9002812823478508863496) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 120953527566416) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 90117) (lf 8658067553) (lf 120960372670546) (lf 90117)) (node (lf 88521223348365) (lf 7379400270195359711248) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 123159127523406) (lf 139100906021021) (lf 139100906021021)) (node (lf 13060808272824844976194) (lf 846751502105542664) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 684626317392527492) (lf 3260709) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794660253702) (lf 109961363914776) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 58829979639883) (lf 9298140907827865796680) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 8560036929110215540756) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 3227987) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158069854226) (lf 7600977378459460927516) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 62127843418185) (lf 1004400583371014164) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056519836713138) (lf 1098969576328790054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (node (lf 135801968320663) (lf 1080976068271767592) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 1044946171204460618) (lf 138003407790235) (lf 138003407790235)) (node (lf 1121531563521933496) (lf 990893079265935416) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 729663413244969092) (lf 3195139) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 270359) (lf 109960827043856) (lf 270359) (lf 270359)) (node (lf 140750106329248) (lf 138555109113976) (lf 140750106329248) (lf 140750106329248)) (node (lf 7852630117) (lf 9002956938666584981512) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3522863) (lf 13624254603) (lf 13624254603)) (node (lf 3825541129) (lf 8265060162915189489688) (lf 3825541129) (lf 3825541129)) (node (lf 981897982156300426) (lf 9150566957436944203852) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 110016824881924623630630988) (lf 9002839851673342902292) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (node (lf 3825639475) (lf 9150566931048665137180) (lf 3825639475) (lf 3825639475)) (node (lf 50033618214931) (lf 1099000914557960212) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028069) (lf 111062083518506) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428896601853558792) (lf 10469531676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 1135039055815114792) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718491165) (lf 14764728412) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 111063291478076) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617319431) (lf 3178765) (lf 2617319431) (lf 2617319431)) (node (lf 1237135) (lf 7527172381168909221904) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 9298086853637220974644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 747674509326467084) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3277117) (lf 86321394720907) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 981870486713860124) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100344827939109294114947084) (lf 9298167932724164952142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 134150351650836) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496389) (lf 3309929) (lf 15944596496389) (lf 15944596496389)) (node (lf 7852171285) (lf 14630469672) (lf 7852171285) (lf 7852171285)) (node (lf 16443400341) (lf 1004418177570586674) (lf 16443400341) (lf 16443400341)) (node (lf 7986798647) (lf 828760195219259442) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 119858847760436) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353229) (lf 630578719991365640) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719037) (lf 13288210502) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 22541666230281) (lf 3424537) (lf 22541666230281) (lf 22541666230281)) (node (lf 15100813465) (lf 8265123208911926280208) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 8265105217603160948794) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 9395896332) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3154255887) (lf 3342667) (lf 3154255887) (lf 3154255887)) (node (lf 11745419407) (lf 136349911810076) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 1004393985495842824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194345) (lf 8560118003799113007142) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537345173) (lf 3277173) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 918834384642424872) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 990895278490615868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259515496) (lf 127555295051826) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1286173) (lf 1008918477656555596) (lf 1286173) (lf 1286173)) (node (lf 1126003273486385306) (lf 136351925076026) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450695248) (lf 91268592222216) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 974943) (lf 127556905664586) (lf 974943) (lf 974943))))) (node (node (node (node (lf 155659) (lf 17249050873) (lf 127558113624156) (lf 155659)) (node (lf 121506840682637) (lf 9664004112) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905971869) (lf 123159664394326) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876131) (lf 9002857859474782650376) (lf 1876131) (lf 1876131))) (node (node (lf 900803498022609030) (lf 3211559) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 127005875298439) (lf 119856968712216) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 9150666034429723279432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 801722102901522452) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389081661512728588) (lf 3359063) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 133602945179827) (lf 8855355975473992138780) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843418129) (lf 1004411578487455764) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727597867109) (lf 134151559610406) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159251) (lf 1335363) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685179542) (lf 1008919572671741992) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029609626) (lf 1826896) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 115461069619256) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 221207) (lf 119856431841296) (lf 221207) (lf 221207)) (node (lf 1679561) (lf 7600959377255090946100) (lf 1679561) (lf 1679561)) (node (lf 1908965) (lf 134149546344456) (lf 1908965) (lf 1908965))) (node (node (lf 13624369291) (lf 3309875) (lf 13624369291) (lf 13624369291)) (node (lf 10920940896786378440712) (lf 8855364980474223640600) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679437) (lf 9298167931624653324364) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 846758101054357524) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299827) (lf 9298167905236374257692) (lf 64325524299827) (lf 64325524299827)) (node (lf 16309215443) (lf 14966636582) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 1044928579018293290) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 101715094462613) (lf 100066497314856) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 112161863598126) (lf 12416639129) (lf 12416639129)) (node (lf 123709890977949) (lf 884831) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558077) (lf 103361341423676) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 10134560903) (lf 10134560903)) (node (lf 2214830105) (lf 8855337954478412857360) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 8855446060660679245876) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 6789203536828359393292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 3211591) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 1134992876326158364) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 8855446079352376918102) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 765703201487142950) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931263069331474) (lf 3260781) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103915996995733) (lf 16912449576) (lf 103915996995733) (lf 103915996995733)) (node (lf 2007189) (lf 1099000916571226162) (lf 2007189) (lf 2007189)) (node (lf 16712130775) (lf 8560136024794692288562) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959644179) (lf 14631067738) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648923) (lf 138550545711156) (lf 103916399648923) (lf 103916399648923)) (node (lf 9298167940976811278492) (lf 6567707497755597504520) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345000124) (lf 115462009143366) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 79790579942186610048679940) (lf 3440925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 8855355999663247949896) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 127552744914956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5301985295) (lf 3440975) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971407) (lf 8043591149838238384156) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 9127583752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 103365233573926) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626117) (lf 3375481) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 918836583665713192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 122608163848252) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 9003001997752602951730) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51131384569877) (lf 1008919577168183374) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 119860189937736) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450596896) (lf 9002758780282980319240) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105583) (lf 990907372917112912) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204357) (lf 17249018097) (lf 134155988795496) (lf 1204357)) (node (lf 121508719730829) (lf 927820693310341136) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 123159932829786) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 9002920909869565952008) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3244331) (lf 5033271307) (lf 5033271307)) (node (lf 1035927981061849222) (lf 138548666662936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 8855365009061525962828) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 9002812830075578630164) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956873) (lf 3490135) (lf 9731956873) (lf 9731956873)) (node (lf 102816619585683) (lf 8855364982673246896156) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192721) (lf 1004418175557320724) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918087124272316468) (lf 9003056034351061729318) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429905047) (lf 10939924496) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 1117010363385823272) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 14966161488) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 134152767569976) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 9463472261) (lf 9463472261)) (node (lf 86441664369572614215221262) (lf 138548129792016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1679493) (lf 9298059832039456702516) (lf 1679493) (lf 1679493)) (node (lf 7047274535) (lf 9003056017858387312648) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3473719) (lf 15944059559947) (lf 15944059559947)) (node (lf 1342130966965370923) (lf 9150593950447406153752) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 59929625469003) (lf 8265105228598277226574) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 9932767252) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 3539297) (lf 12013723795) (lf 12013723795)) (node (lf 4094107701) (lf 11677319208) (lf 4094107701) (lf 4094107701)) (node (lf 16309182611) (lf 1004411579963850794) (lf 16309182611) (lf 16309182611)) (node (lf 16443547829) (lf 127554758180906) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 117658683621416) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 136351119769646) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766861) (lf 1044956066809110620) (lf 139103053766861) (lf 139103053766861)) (node (lf 68726792364093) (lf 127555966140476) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 13355835527) (lf 13355835527)) (node (lf 6509830169) (lf 8265060158517142978576) (lf 6509830169) (lf 6509830169)) (node (lf 118210990497927) (lf 8855355989767643299894) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642341) (lf 8560117989505461846028) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7526974222789667537028) (lf 3342663) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 102265050841116) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 9150593986731289870426) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186217) (lf 801731998506172454) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321931657363) (lf 3375473) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859493557) (lf 900818886352863272) (lf 134702859493557) (lf 134702859493557)) (node (lf 47834326425623) (lf 12348809272) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 945853783786258482) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 16644333688) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393243) (lf 123157516910646) (lf 138001394393243) (lf 138001394393243)) (node (lf 778327) (lf 8117233999950018412552) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 134153707094086) (lf 1056891) (lf 1056891)))) (node (node (node (lf 79791760605869320014209028) (lf 3359007) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6778429481) (lf 810731499300388888) (lf 6778429481) (lf 6778429481)) (node (lf 13490512009) (lf 9150512912042392404040) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 990868891083964428) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892722831) (lf 3178833) (lf 13892722831) (lf 13892722831)) (node (lf 1974447) (lf 8855256896282189807644) (lf 1974447) (lf 1974447)) (node (lf 44535523155985) (lf 122604942393356) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 9002857875967457067046) (lf 16846332147) (lf 16846332147))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 981894675969933352) (lf 101717107957911) (lf 101717107957911)) (node (lf 104575551798932480008470554) (lf 14966898758) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456441) (lf 8560136028093227171896) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 1080987066810892384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1423205656064114740) (lf 138551887888456) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1153045214564941984) (lf 8560054936911655288840) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 884816) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1335431) (lf 2105585) (lf 1335431) (lf 1335431)) (node (lf 8117414157133615939724) (lf 95667175669776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 136354475212896) (lf 1548449) (lf 1548449)) (node (lf 1876069) (lf 1044909887320621064) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3359023) (lf 5033517067) (lf 5033517067)) (node (lf 7046766631) (lf 8855337958876459368472) (lf 7046766631) (lf 7046766631)) (node (lf 129207314800843) (lf 8265105227498765598796) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 101165002326036) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10805715081) (lf 3178845) (lf 10805715081) (lf 10805715081)) (node (lf 8929043885775664726162) (lf 8855401011470265925660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901350691461298487312) (lf 1004423673115541524) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712114419) (lf 8560118005998136262698) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759285257) (lf 927831143100301328) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 1080987063388209192) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 1044950569250971730) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 108864268189756) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1155205) (lf 3178761) (lf 1155205) (lf 1155205)) (node (lf 1826977) (lf 8264952072126085890064) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 8855355988668131672116) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 666609717912698892) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887580933094851559428) (lf 3440955) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129205167055019) (lf 900805692213231644) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132727140365) (lf 9150566958536455831630) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 1098959680724140052) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3309923) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 13422362664) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443482323) (lf 1004423674591936554) (lf 16443482323) (lf 16443482323)) (node (lf 8121147479) (lf 828760193340211250) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278484) (lf 12080144436) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 109963242962996) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 134155384815724) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 9003002003250161090620) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1319069) (lf 8265069165716397735952) (lf 1319069) (lf 1319069)) (node (lf 963883583378350214) (lf 8265105215404137693238) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66527500509225) (lf 846753703007846412) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918820095555379332) (lf 3195211) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11142328850567594819598) (lf 117658213859356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929432590) (lf 9298276025712291807322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992464) (lf 7305739406784581795878) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537312403) (lf 3482023) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520925874) (lf 1008905279020367912) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804116164807) (lf 122608163618876) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 97863783284786) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 1008905283517022260) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 109963645616186) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 6567788562548890320904) (lf 1827031) (lf 1827031)) (node (lf 1056831) (lf 990902974870585418) (lf 1056831) (lf 1056831)))) (node (node (node (lf 84122371432581) (lf 3522847) (lf 84122371432581) (lf 84122371432581)) (node (lf 160535408967684) (lf 95667712540696) (lf 160535408967684) (lf 160535408967684)) (node (lf 1663051) (lf 9298122893429356281928) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 6789149498030877360148) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892706439) (lf 3293521) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 8265042150715703230492) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 122604942622732) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 11140726822) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 3391869) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669463) (lf 927853678659469352) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139083) (lf 122609103142986) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 8560181064089500958776) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186389) (lf 7600743184681767469072) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 123158993305676) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 828737103596027912) (lf 942181) (lf 942181)) (node (lf 1153058960071049438) (lf 1098999263142838352) (lf 1153058960071049438) (lf 1153058960071049438)))))) (node (node (node (node (node (lf 155653) (lf 8658034801) (lf 127557442535506) (lf 155653)) (node (lf 103914654638229) (lf 7600761199080276983824) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058205) (lf 131955220676686) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 103363220307976) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3309861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144912192706764806) (lf 112160387203096) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 50033081278475) (lf 8855446071655795523656) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 765693305882492948) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035172900632860393480) (lf 3277139) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920815357093109778) (lf 7896125283639350624284) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 44535388905489) (lf 1004403881905946644) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 120957419880486) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 3441023) (lf 10268893319) (lf 10268893319)) (node (lf 828762948696850582) (lf 1117004865827602472) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675210) (lf 122609103372362) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186360) (lf 1044936275599687736) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 270351) (lf 112159850332176) (lf 270351) (lf 270351)) (node (lf 581699) (lf 8265042160611307880494) (lf 581699) (lf 581699)) (node (lf 893029) (lf 120955406614536) (lf 893029) (lf 893029))) (node (node (lf 11476787339) (lf 3162419) (lf 11476787339) (lf 11476787339)) (node (lf 7046897705) (lf 8855355973274968883224) (lf 7046897705) (lf 7046897705)) (node (lf 1053955576194228362) (lf 9298140910026889052236) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13429788193594314408036) (lf 846758099175309332) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 9298140883638609985564) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512453668972421186) (lf 1004396186532397094) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980582645) (lf 9002920928561263624234) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598984) (lf 810737553593761820) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416639157) (lf 1135043453861691432) (lf 12416639157) (lf 12416639157)) (node (lf 12839492374438441861196) (lf 14967079004) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9298289549712696230074) (lf 12617121852) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4764803079) (lf 3195149) (lf 4764803079) (lf 4764803079)) (node (lf 1826967) (lf 7600959357463881646096) (lf 1826967) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 91268860657676) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 3350935) (lf 112709673787531) (lf 112709673787531)) (node (lf 1053937981793255562) (lf 1008892084880736284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285802504204) (lf 9150666037728258162766) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16040943823) (lf 8560280123490093989908) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004497941) (lf 3178861) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447603) (lf 15033172008) (lf 103916265447603) (lf 103916265447603)) (node (lf 2007261) (lf 14966734898) (lf 2007261) (lf 2007261)) (node (lf 7986667575) (lf 846774591849726002) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378251) (lf 13691543628) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 123157382692916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832738461) (lf 8117197971152999383048) (lf 14832738461) (lf 14832738461)) (node (lf 139104664395965) (lf 990900775847329862) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 40133852274697) (lf 3490073) (lf 40133852274697) (lf 40133852274697)) (node (lf 1319057) (lf 8855446040869469945872) (lf 1319057) (lf 1319057)) (node (lf 57729796874311) (lf 7600977402648716738632) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487591464) (lf 990868890010124300) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5301739535) (lf 3391821) (lf 5301739535) (lf 5301739535)) (node (lf 16040452263) (lf 138548935098396) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 1004396184519131144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952553) (lf 9002839861568947552294) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516071190661) (lf 3309941) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 1008906378532012072) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 1004423675799896124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 11946262578) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129505521677) (lf 1080976071694614604) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126002723126591642) (lf 112163608428616) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600452128) (lf 8117315064743311228936) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 115457138689183988937637950) (lf 13556875338) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 9518817189505810874372) (lf 17249050865) (lf 14764834908) (lf 9518817189505810874372)) (node (lf 103914386137229) (lf 810727101253877776) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135011022429913244) (lf 131955757547606) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925351) (lf 108860778528776) (lf 1925351) (lf 1925351))) (node (node (lf 900803498022609028) (lf 3309863) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 819750800901554310) (lf 123155503644696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233316286277107722) (lf 7896134317226884448332) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 97866467393556) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389081661512728584) (lf 3408215) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 102816485367955) (lf 9150503880653881835548) (lf 102816485367955) (lf 102816485367955)) (node (lf 62128917192777) (lf 909808494965243924) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867061) (lf 8560280133385698639910) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 734170311808974864) (lf 14429642899) (lf 14429642899)) (node (lf 1107986125593821334) (lf 1080977167783411752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956382669815962) (lf 122610311200848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 120958627840056) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 221199) (lf 123154966773776) (lf 221199) (lf 221199)) (node (lf 1876169) (lf 8043681235024925491252) (lf 1876169) (lf 1876169)) (node (lf 2007269) (lf 8560280116893024223240) (lf 2007269) (lf 2007269))) (node (node (lf 13624500363) (lf 3326259) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 8265123213309972791320) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 9150666036628746534988) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429788193594314358860) (lf 9002857866071852417044) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10403094675) (lf 3473761) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 9150666010240467468316) (lf 3557187605) (lf 3557187605)) (node (lf 14430134419) (lf 1044926379995160614) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 93465736773674) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715094462601) (lf 109962102112296) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 113261375242286) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1826924) (lf 14832853197) (lf 14832853197)) (node (lf 68727329366109) (lf 1098981670956695612) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 11208302727) (lf 11208302727)) (node (lf 2214830097) (lf 9298059812248247402512) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 9298167918430513791028) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 6936777489418304241676) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 3227975) (lf 112710479126669) (lf 112710479126669)) (node (lf 25841409253391) (lf 95667980976156) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738445) (lf 9298167937122211463254) (lf 14832738445) (lf 14832738445)) (node (lf 16040714415) (lf 8560054953404329705510) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836929063844724740) (lf 3309933) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702859460787) (lf 810743593928343592) (lf 134702859460787) (lf 134702859460787)) (node (lf 134155184259220) (lf 1004411580903374904) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130743) (lf 846774593728774194) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 15033720928) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 102266795671606) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 6936642379230459625480) (lf 1826911) (lf 1826911)) (node (lf 1153060609606779068) (lf 120959567364166) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 79791760605864921497911300) (lf 3473693) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400995) (lf 7526974227183351070744) (lf 1400995) (lf 1400995)) (node (lf 12101532530700077023240) (lf 8043708267617806041160) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835915977) (lf 9396125708) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956875) (lf 3457359) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 8264952078723155656732) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 14966390792) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 8117414160427787976742) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 3424633) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 918844280247222312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1099000917242314812) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 9003056040948131495986) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51131384569869) (lf 1080977171206242382) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 123158724870216) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589668572) (lf 6936741458422261956616) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105567) (lf 1044950569250865232) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 16375513196) (lf 1335429)) (node (lf 6936696433977169445004) (lf 1008885487810969616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548473) (lf 131956025983066) (lf 1548473) (lf 1548473)) (node (lf 1925283) (lf 945830694042075144) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3260715) (lf 2885804043) (lf 2885804043)) (node (lf 8486322024707295297670) (lf 7527091320773662916632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 9150512914241415659596) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 6936804515414115024916) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417976457) (lf 3359067) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 9298086840443081441308) (lf 133603213598867) (lf 133603213598867)) (node (lf 101553901350691461298487368) (lf 9932890132) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13724936101522781798452) (lf 6936804527508742930474) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7896026202252887867526) (lf 810737552788455440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 1008926169741606952) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 134155384815696) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 8560280143281303289912) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 1319067) (lf 8264925050528321617936) (lf 1319067) (lf 1319067)) (node (lf 1876101) (lf 7600977391653600460852) (lf 1876101) (lf 1876101)) (node (lf 7449927751) (lf 1098953083654602760) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932939) (lf 3506487) (lf 42333143932939) (lf 42333143932939)) (node (lf 1342130966160039946) (lf 10469310492) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 51132458688525) (lf 8855401038958056620110) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 990873288056635412) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3162467) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 12080021544) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605361377491) (lf 122606955659306) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513076) (lf 11409391658) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 101715631349897) (lf 123156241842216) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614280857) (lf 138550143057966) (lf 136901614280857) (lf 136901614280857)) (node (lf 121510733389981) (lf 120953527591004) (lf 121510733389981) (lf 121510733389981)) (node (lf 114852675792889672658419804) (lf 12617351228) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 11208417415) (lf 11208417415)) (node (lf 6509830161) (lf 8855355968876922372112) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 9150503894947532996662) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 9002839847275296391180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918813498284261508) (lf 3424585) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142112669538808283150) (lf 109961632350236) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028197556295) (lf 9298167939321234718810) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695761) (lf 801732000385220646) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 918833285130780712) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617996332616565440534) (lf 14966784056) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781943) (lf 11946033202) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 16912769148) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 131953610063926) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 8559955857719852957704) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 1044943972449714246) (lf 1056887) (lf 1056887)))) (node (node (node (lf 84122371432583) (lf 3440927) (lf 84122371432583) (lf 84122371432583)) (node (lf 160535408967720) (lf 900803493189976088) (lf 160535408967720) (lf 160535408967720)) (node (lf 128106595147913) (lf 9298086864632337252424) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 9003001976861882023948) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222795) (lf 3211601) (lf 11745222795) (lf 11745222795)) (node (lf 16174669969) (lf 7527172387765978988572) (lf 16174669969) (lf 16174669969)) (node (lf 53331750412361) (lf 9396019212) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 891803991053746214) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 1008916274136809512) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 1044943972181205062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 9002857885863061717048) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663780156267462668) (lf 83572547584016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11658900734477227950108) (lf 113263388508236) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140752589668512) (lf 801715505831755784) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023663) (lf 16375513168) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204363) (lf 2105569) (lf 1204363) (lf 1204363)) (node (lf 8117414155484147122316) (lf 98965710602256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2105533) (lf 138553498501216) (lf 2105533) (lf 2105533)) (node (lf 7315726437) (lf 74774039101448) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3440943) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174537) (lf 9150485864056349065240) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 8855401037858544992332) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792478797) (lf 8117396136133673811988) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 720655664502898824) (lf 3195229) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061900174174208146) (lf 9298122869240100470812) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 101553901350691461298454544) (lf 1044916484390510612) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905641320629) (lf 103365502009386) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84626873552489231146975240) (lf 1008895936393117712) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638497305) (lf 1117015860944044072) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725987057741) (lf 115455969452114) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315707) (lf 8117459208518689669180) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1220741) (lf 3211529) (lf 1220741) (lf 1220741)) (node (lf 1269911) (lf 8855247882485865283600) (lf 1269911) (lf 1269911)) (node (lf 56630687948871) (lf 9298077846437966217268) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 6567788564747913576460) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000833945388945089052676) (lf 3506491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361715851) (lf 918820090991149084) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928820162573) (lf 9298140911126400680014) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 120956211920916) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074901) (lf 13690830888) (lf 4094074901) (lf 4094074901)) (node (lf 14832787605) (lf 1044928579018416170) (lf 14832787605) (lf 14832787605)) (node (lf 8121147447) (lf 101167015591986) (lf 8121147447) (lf 8121147447))) (node (node (lf 828746454143238280) (lf 12215148598) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064487979) (lf 112162266251316) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304989) (lf 5460866824533992112136) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245789) (lf 9003056046445689634876) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1122313) (lf 3293461) (lf 1122313) (lf 1122313)) (node (lf 15100813469) (lf 8855364976076177129488) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177416278150) (lf 8855401025763917086774) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108807751488355205487820872) (lf 9002857861673805905932) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1171471) (lf 3244363) (lf 1171471) (lf 1171471)) (node (lf 11745452199) (lf 119857237147676) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 9150666047623862812768) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 828753596270444582) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12147925139) (lf 3506545) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 1080962874132037672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 1004418178241675324) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393785) (lf 1098976173398556722) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111115) (lf 981894680869027912) (lf 14698111115) (lf 14698111115)) (node (lf 846779546229620890) (lf 112162668904506) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827023) (lf 6789149491433807593480) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 1044946171204337738) (lf 1007735) (lf 1007735)))) (node (node (node (lf 110510650499205) (lf 3178789) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 8265123239698251857992) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129425608) (lf 6936723450620822208532) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13892968591) (lf 3342673) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 8855337961075482624028) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412305) (lf 1099000914021089292) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 990883183661285414) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 963882476215304232) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 13556768842) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 111063023042616) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230805) (lf 8264825971336519286800) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091067) (lf 131955086458956) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 101164197019656) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 127550597431376) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155655) (lf 8658034785) (lf 14093746258) (lf 155655)) (node (lf 121506840682645) (lf 8264843985735028801552) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980091061) (lf 136353267253326) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 8117414143935113560072) (lf 1925349) (lf 1925349))) (node (node (lf 900799099506311300) (lf 3326245) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617059360903) (lf 113259898847256) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979607051) (lf 9150593976835685220424) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255283307) (lf 6789203541226405904404) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907356971112272592904) (lf 3293523) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102816619602099) (lf 8043699236229295472668) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192781) (lf 846758100181942292) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727597867123) (lf 127554489745446) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282175639) (lf 3506559) (lf 12282175639) (lf 12282175639)) (node (lf 1107986675685277862) (lf 1135019264605519912) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8191345281055680184474) (lf 122609640030288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968632) (lf 101162318168120) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 872488965) (lf 3227907) (lf 872488965) (lf 872488965)) (node (lf 516129) (lf 113259361976336) (lf 516129) (lf 516129)) (node (lf 614467) (lf 8265069182209072152622) (lf 614467) (lf 614467)) (node (lf 958565) (lf 127552476479496) (lf 958565) (lf 958565))) (node (node (lf 13624270987) (lf 3227955) (lf 13624270987) (lf 13624270987)) (node (lf 7046766601) (lf 9150503878454858579992) (lf 7046766601) (lf 7046766601)) (node (lf 1053962173263995018) (lf 8855446073854818779212) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13429734148749317144652) (lf 103364025614356) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5570207763) (lf 3375457) (lf 5570207763) (lf 5570207763)) (node (lf 4094074931) (lf 8855446047466539712540) (lf 4094074931) (lf 4094074931)) (node (lf 12470512453668770955282) (lf 1004403883113906214) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028021) (lf 11409162282) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330428900450345582600) (lf 1335336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107974297) (lf 98967723868206) (lf 101717107974297) (lf 101717107974297)) (node (lf 105181121531399715726917660) (lf 15570108511) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2072701) (lf 990895278289190972) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 4765048839) (lf 4765048839)) (node (lf 1826959) (lf 8043681215233716191248) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 8265123228703135580212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 8560036924712169029644) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 3547567) (lf 112710479093899) (lf 112710479093899)) (node (lf 1053944578863022218) (lf 1080949679992406044) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832738507) (lf 9298239990318203011150) (lf 14832738507) (lf 14832738507)) (node (lf 16040943791) (lf 990873289130475540) (lf 16040943791) (lf 16040943791))) (node (node (lf 83417800140907063963435012) (lf 3195245) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 16107044904) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810581) (lf 990889780932476978) (lf 1810581) (lf 1810581)) (node (lf 16712130803) (lf 103366038880306) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 13825761358) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 131953475846196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 8559919828922833928200) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975708) (lf 1044943972181082182) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 40134926016521) (lf 3375389) (lf 40134926016521) (lf 40134926016521)) (node (lf 15100813457) (lf 9298167898639304491024) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453641) (lf 8043699260418551283784) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205353373736) (lf 1044912086343876620) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5301723147) (lf 3359055) (lf 5301723147) (lf 5301723147)) (node (lf 96218744414351) (lf 7379508363183486566428) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998050958) (lf 1004403881100640264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 7453331373773036159014) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10268876933) (lf 3342709) (lf 10268876933) (lf 10268876933)) (node (lf 30239992635415) (lf 1135007169977434152) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 1044938474623066172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 134152364916786) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537050976269) (lf 1080976068271767619) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 113263120072776) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 8560036922513145774088) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 134153975529546) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 134155183489116) (lf 1106053)) (node (lf 121506572181645) (lf 900799095143464976) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 136353804124246) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 891787500258377736) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3424553) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652258) (lf 131951596797976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 8043708269816829296716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 8560090972305744085012) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512712200) (lf 3424599) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 133603213615283) (lf 9298077833243826683932) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750363153) (lf 1004413777510744084) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936103172250681444) (lf 9003001991155533185062) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 734172510832263184) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 1117005965339246632) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 127550328799295) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 127555697705016) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 106501) (lf 3293443) (lf 106501) (lf 106501)) (node (lf 188431) (lf 131951059927056) (lf 188431) (lf 188431)) (node (lf 1646725) (lf 8265042163909842763828) (lf 1646725) (lf 1646725)) (node (lf 1892455) (lf 9003001974662858768392) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32438747488267) (lf 9150566928849641881624) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928820162635) (lf 9298239989218691383372) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (node (lf 7852171315) (lf 9298239962830412316700) (lf 7852171315) (lf 7852171315)) (node (lf 16309248211) (lf 1004403883382341674) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 1098971775352045610) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954912905) (lf 112161125400616) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 123156980039726) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353243) (lf 16375513183) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 115461338054716) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355786375) (lf 3440913) (lf 13355786375) (lf 13355786375)) (node (lf 6509830173) (lf 7600977371862391160848) (lf 6509830173) (lf 6509830173)) (node (lf 113812943986823) (lf 8265042165009354391606) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642343) (lf 801717704855011340) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 3260743) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049810471) (lf 98966515908636) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960038027404) (lf 9150666042126304673878) (lf 120960038027404) (lf 120960038027404)) (node (lf 8855513644349823500462) (lf 6789203551122010554406) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836931262867980292) (lf 3342701) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322573461) (lf 1135002771930857512) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 122607895183416) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 9002857882564526833714) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 16107462768) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 109963377180726) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 666607517010395144) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 127556637229126) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 79791760605869319544422404) (lf 3490077) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466531) (lf 8855139800492854706200) (lf 1466531) (lf 1466531)) (node (lf 1477237857751474184) (lf 8265069196502723313736) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 136905372803301) (lf 134149814779916) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956871) (lf 3490127) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 8855247889082935050268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 74774039224328) (lf 53331750412365) (lf 53331750412365)) (node (lf 7718199347) (lf 8560136018197622521894) (lf 7718199347) (lf 7718199347))) (node (node (lf 12147990677) (lf 3449251) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 927851479636181032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978131) (lf 1004418178912763974) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554793) (lf 846777890384609336) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127537679366701088780) (lf 1008923975214694486) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570810909) (lf 131954818023496) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709958095008) (lf 765686708812726280) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056439) (lf 14764703824) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138823) (lf 2105593) (lf 9003056064037875679324) (lf 1138823)) (node (lf 8117288054694580748428) (lf 1080943082922639376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685090977) (lf 138553095848026) (lf 12685090977) (lf 12685090977)) (node (lf 1990819) (lf 9127460872) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3309867) (lf 5033287691) (lf 5033287691)) (node (lf 3825541159) (lf 7600959361861928157208) (lf 3825541159) (lf 3825541159)) (node (lf 129207314784459) (lf 9298086866831360507980) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 7305739396888977145876) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940489) (lf 3391835) (lf 9731940489) (lf 9731940489)) (node (lf 6863008549520194945170) (lf 8043744272225569259548) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553310987325458780586000) (lf 14966489108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13724936103172250566708) (lf 828755795293700138) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1253401) (lf 837759150552727568) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 1080983764853276712) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605901) (lf 14093639762) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 9003002001051137835064) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 1319063) (lf 7527082309176361648144) (lf 1319063) (lf 1319063)) (node (lf 125358017413252) (lf 8043699249423435006004) (lf 125358017413252) (lf 125358017413252)) (node (lf 6912794663) (lf 666609716033650700) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559941) (lf 3522871) (lf 15944059559941) (lf 15944059559941)) (node (lf 1342130966965346314) (lf 810733698323644444) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 59928551710733) (lf 9298122896727891165262) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 1044916484390387732) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3228003) (lf 12013756563) (lf 12013756563)) (node (lf 3825639445) (lf 12214255656) (lf 3825639445) (lf 3825639445)) (node (lf 1089990970954113170) (lf 1004418177033715754) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2023543) (lf 134151828045866) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 11678277678) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 100067638165556) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 1099000919389798492) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 134153036005436) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 13355901063) (lf 13355901063)) (node (lf 10805813401) (lf 9298077826646756917264) (lf 10805813401) (lf 10805813401)) (node (lf 127007486173319) (lf 8265069186607118663734) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642281) (lf 846753701128798220) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918820095555379338) (lf 3457353) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11142328850567594852390) (lf 112160655638556) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 43435743043599) (lf 9150666044325327929434) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991999184976) (lf 9002812839971183280166) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10268876947) (lf 3441009) (lf 10268876947) (lf 10268876947)) (node (lf 134702859460757) (lf 927840484519739432) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672278) (lf 101162318291000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 990889780731052082) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 918833285130903604) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 136351656640566) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 9002677715489687502856) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 945866977925791818) (lf 1056879) (lf 1056879)))) (node (node (node (lf 110510650499207) (lf 3473695) (lf 110510650499207) (lf 110510650499207)) (node (lf 160535408869380) (lf 981868287690604568) (lf 160535408869380) (lf 160535408869380)) (node (lf 15638012041) (lf 8043744296414825070664) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063176) (lf 1044912086612508684) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13892706443) (lf 3244369) (lf 13892706443) (lf 13892706443)) (node (lf 1974417) (lf 7600959364060951412764) (lf 1974417) (lf 1974417)) (node (lf 62127843434569) (lf 14966423564) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 9002902911963730853926) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 3219847) (lf 1677910035) (lf 1677910035)) (node (lf 101717107859607) (lf 1080973869248479272) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 108858899685446) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 891813886658396216) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736230924) (lf 6641512492847125954576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1423205656064065564) (lf 117661435084876) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 843877) (lf 97865662087176) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 1044956066809086032) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1335435) (lf 3162371) (lf 1335435) (lf 1335435)) (node (lf 8117414157133615890572) (lf 100065222246416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 136355548954736) (lf 1515681) (lf 1515681)) (node (lf 7852597349) (lf 1098953083654373384) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3457327) (lf 10403029131) (lf 10403029131)) (node (lf 57728185999399) (lf 7600977376260437671960) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314768011) (lf 8265123241897275113548) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930661) (lf 8560117993903508357140) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3244381) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 8265123215508996046876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728595) (lf 81371108990996) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 8560136020396645777450) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330320810210796666888) (lf 10939990040) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279119913) (lf 1135030259721961512) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555702301) (lf 122609640243282) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250203) (lf 891816087560699964) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1105927) (lf 3293449) (lf 1105927) (lf 1105927)) (node (lf 1269903) (lf 7527091316375616405520) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 8265069185507607035956) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 6789149493632830849036) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797105876965343236) (lf 3522875) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167022219) (lf 927827290380107804) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468941) (lf 8855446074954330406990) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 127553281785876) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3178857) (lf 1220629) (lf 1220629)) (node (lf 7852236853) (lf 13825065000) (lf 7852236853) (lf 7852236853)) (node (lf 2007251) (lf 122606955888682) (lf 2007251) (lf 2007251)) (node (lf 7986896983) (lf 8117396152626348228658) (lf 7986896983) (lf 7986896983))) (node (node (lf 828750302635278472) (lf 12214362166) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064422427) (lf 113261777895476) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890863261) (lf 6124949611188743929864) (lf 123709890863261) (lf 123709890863261)) (node (lf 139105067245757) (lf 111063962566726) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13745036271621) (lf 3375385) (lf 13745036271621) (lf 13745036271621)) (node (lf 10805780625) (lf 9298086833846011674640) (lf 10805780625) (lf 10805780625)) (node (lf 1035945575462789254) (lf 8265123229802647207990) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807751488355205487820840) (lf 108861046964236) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140973579) (lf 3260747) (lf 1140973579) (lf 1140973579)) (node (lf 11745452175) (lf 123155772080156) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 9298240000213807661152) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209296) (lf 101166210285606) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321931657349) (lf 3539313) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319574676) (lf 1135006070465789992) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 12617244732) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926621122665) (lf 115460666966066) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698373275) (lf 1008916278633300040) (lf 14698373275) (lf 14698373275)) (node (lf 1126003273486450858) (lf 123157785346106) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843297) (lf 6936723444023752441864) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 111057922818122) (lf 1007727) (lf 1007727)))) (node (node (node (lf 110511187370117) (lf 3195173) (lf 110511187370117) (lf 110511187370117)) (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 8855419050058031251528) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465800) (lf 747678907372978196) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7600842263877932630150) (lf 3162451) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439150206995) (lf 9150485866255372320796) (lf 32439150206995) (lf 32439150206995)) (node (lf 62127843434513) (lf 1004393986301149204) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 1044926379995037734) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 3539325) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418983) (lf 981896874993221672) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 14966931530) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 945857082321141816) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 8855121781696298680336) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665309) (lf 136353133035596) (lf 103916399665309) (lf 103916399665309)) (node (lf 942183) (lf 8117396129536604045320) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 1099005860212703312) (lf 8658067577) (lf 8658067577)))))))
set_option maxRecDepth 524288 in
private def p36272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209447a8f8108d612f448250b78956131c7c68f810f5a1b5413b85f9214f42b4440509b8a4e3e2a4ebc90b1306217a482c1030daa1462448c2a704ed156e0048dfd01463944013808f0c363e441538277110220a4423855b1f0115763d684bf0d55156e01384bd020602fa004c62d1f26182c3048605120a005c00e808f001217fc30086eb0dda3e2c79e8f91214e3df405680a31e323944017909b10fa20844448891056e275c1dd8edf063e0a6c1b18285008e3de4239845f0aba156c1c550a7920a3e44430c42d10c100267c889050c360024213868910c211cc7c08f79095e1b5431886a7212b180c844c94512ea24d2430c68910c2412e2578f80801318b44828f930c363df40518e51005e002476f89d71122208443e909b217e0cbc79e49d7920a3df40568f190d16023c00b860b0c0a0ad41658290801324140518e51005e02b478c868b0c5a023c00e80171f26186c30586090c0a18cc14d827710fa20844448891126a0adc30183bb0012109421482851ef23e2c1b1847308ba0c7c24a8f3d1f020cbc2a084bd06ba275a482c62d1f26186c3058607209642dc01b8f910046425474d80312176422476f8633214e21f44418821105a24d44b190bd1f1a2414849c4270d12180a844c62d1f26412c30590b7006e008c85d90951d3600c47c8861b0c0e1814849908905223c64165868b04f621f44418821105a22444b182b5217a026c7c689059efa131c48250bb8dd61bb47c5813b1e79424e84a8e9b006218b47c9904b216e186c13c8883105a258c440882912923e4484984ab217a42ec7c650bd8f5a1c52849d0951d3600c43168f93209642dc30d827910fa208449a8891110620b4305803700463e443028d5521263c6434590bd1efa109c04d8603056a18c41658f79052a11cc22f852d211942f630d8607120b24142535093a096182c3029092a12b18b47c9904b216e182c01b8023025e3cf4376861b1f22425485e8274a12b412c30586051aaa0a6c76f829105c6425285fc02f04f542f6441882d12c61c543d685471f1942ee2638f811efa1b5485cc6890d4d42de3058343065e3a6c79e8035216b04bc01150b38066045c06a50b1867e09ea854c68b0d4d42963d785f8a147095c0dd504ba14a00bc7288f91209642a47b8504ba1463c64852804f1ef218c40268edf007e006434580030c5a3e4c30d860b0c120a6c19f827510fa20844448891114a0a1415b904b06c60eec18f8f3ca147013476f862d1f26186c14d833f214609d2857c0d103f2080c12450ad92d22522852d0a5009a429c76f50a9809601240078d55215142ae104811501a142a608b80d1041207fc12450a78c360a6c13b50a5803200fc0278f791f2221f44108935112222240268edf0c621094007862d1f26186c305860905360a141b190a31e321a2c30186ed1e7a0c7c1dd82b70122026c7288f7d022e132406a50a38c0e182c0278f790c62013476f887d1042222401f829b05060b2c16250a18f5e1c5284fc2610375425630580350046418c0d7811b01054226305860505364252482c90512c6422438a87ad1f19427641689630e29426e3158f8f0c36182c30486051aaa423c13b827b1d360a9c14d8321067e00f40978dfd1dbe0c7418d8f71009a0df414883cb004603d41248205035e05ca84cc75703260e2284bc6d51f01425676f909385ba0a42430cf910c563e3c30d8605011e109c7c086d510c21a9c470848a90c3005c26884d308ba3de241cc1af0352092241bc14f029a0034125817903e6219c4348839106e21cc430823300820692848c127029d423e313834304f542363ab81930ac9422e12782330bce21cc4c18926a11315ac2bc8f8b08521bac0938526a10f151429c8f931f160d0c093908584f6420e0a79081910641fe4a8885a91b318940178427096e41fc7c9834304f621f44408821105223644238949091602fc35384ff1f0141fe213853f0a8a3e2c7c6856d03d212d424680c111b225d4421507d8ede1dd43fd507b807610da83cc17d0e76069483bc76b20eb21944988972a0e710440bd873d06de1dac838c8af130625aa837c7970b11023605080d081170234007808a8d5b175c2fa46a98c7e0ddc02a82928bf31ab42fc86a8a0db41b40d88172a0db418c12481ab02e541ae34484b30d5541a63d083dea0cf17f4330506582e60074831811901a1418e096812b0491139e36684e68fa3177436684ea8f9f1f3c3f387d0a05f09bc1a7902ea0c31774273505f911a234649288d0a0bb1f9436f898120b7260c4a9505992ea2362464c8211191415e3198282a0970014195904aa0ab25d444850538d160ad2828c82d1209413e3188444a09b20944a0504b877a1bb418248a9905a22a2465c8251195412646e89691205411e35588e191b225d44a2488b92ee222a418c83111c141164ba8888914f229c449c9691125410e0879041925a21464ad8850a07f06340c88022a07b063c0c58022a07706140c18022a0731e5c0ea8588a06f038c086503580b20a4a819c5d90922139a818c347025e0c6a817c12f0dee0c6a816c237047a086a815c1d103aa129a814c239047e086a72ece4d065e3972813cc690a26290a812c50d09ee3242811cc850a12292a810c5010a0a13b452d501f8a06141c2788c6ea03b014402a8248a03700ac018802f1b79) (ReplayFast.packedGroup 6 0x24a44be8869038e07c44bd878f0f72249c4c188b906620f128c0c62321610f1620783c4878f103c1e345758ba215d22abc5d30aad15562e985548ab3174c2ac44db8baa136a812c50320491236213848c8913109c24445278852149a2f3c5cf0bcd178e2e785e28bcb173c2f2516984da45a2837c5d920dd17d62eb85f4a27f175c89f51378fe244da89ac26b226944362ed910ca28f09b48a351258762449286cc64921b143de12a90f6a2131a3488450db8e02436a8bfc625217d45f612e8860920b103c4824829884a20a24f4c5d913d140e62db903889d7177427542c184da0b02162c26d05890b0e13682c28b0b17642c2503184de40c2272c5dd09c9138e2ee84e289d31774274429384d60a4a147c26b051d0a561358294858f09b4163431784de0c5a18dc26f06350a36135828c8ad3176c2b445678bb6159a2b2c5db0ac90c7e137831e863309bc18c431d84de0c72164c26d059115862ed85608ac7176c2b1517b8d8240ca2c6c5d90b1916262ec85888b0f17642c3458b8bb2162a2f7c5d70bdd17b62eb85ec8be7175c2f9515f875e457a88ec26d223942362ed908c843f09bc10f46a984d61aa28bcc035227205ca8bbc1a122eb24ac431c96f10c545ce0b181b8a2e318a433c916f8c1e1cd2447c96f111d45b645a89139262244a458c96f116145ae0288248a2d30b7c05282c4a2cf21744b2516580a203e414851638c8e18fc3bf42ed8ff60bb4124516180b2192423040f981f203d4011515f8e9a45760c383888be316ec2f850d18a0e43428adc7970b6e1f2a8acc1c703e1455e0ee80ed04914556127893303e221c64638870a2a71e641ef45eb8b9e17aa8a8c63f0cf9381e7408eeb03ce39126e9c6bf0d7a18626e2c18707093706495896d92de25b26decdc11b8a07ac0f68dbc9b8b374c0f38dc49b9b18fc33c4dc19b9a37040f48e06a29f013401a8082a29b1fa43f787c6a297176c3a984510acd452613181baa28f1a5c30c5145807202328a1c235047a06da8a0c04d010544fe13185f0a27b1a2c0488603056a24f444cc8c5113144ee8999134a273006404151378fd61f3289ac04d052544ce32386430ff544c612b81b6a25f1e641f04889901a2222896c811084520fe492883ea257097c0df51298716061c0c78088a24f09ac31f828ea24b098482dc4070845226e07184110d6e20242898d530dbe416c44d512381c60b6a890c79907c5447e0e9821aa23b1a5c05682c6a2371ffc38687b8a22b445488b51198d961b1c30c511781220ada2fac8190be9445682a8842a2271fbc3f38784a22332846578593194d443e40087b8a21b06242b2510b846a08f40dc510981360ada883c235047a06fa882c12700620d0c8479103a102053242ec92510b9440637286e30ff543fe306860f0f4940d63249034a1fb20741348422a1f720443e650f98d6e104c07182d892ab25ec4be8954a1ef173c40485130bd143d6311802b216143ce31187af0d5543c6312868b012242fc15a90efa0aa21f2876c8a510ad43ae3c9880b0ff543a62ee85db08c1439e40e90dea1cb1dcc3bd87faa1c7026c15a48a592ea2292870cbfb0d42307286fc5d704d217d286ec25f038303cc08e41bd837a08dc0e050db827614da1b6c41106d943661b89034a1af028c25150d583aa074425150d38bb640fc01181cf0491434628984fb149d433e4c1889aa19b173c2f481ef219724a4864c97d10d1431e13090c5831206fa4f3c73d13cd430e82d88e68f271e543c98618a17716545fc40db8d1e1b3a06bc0d70022036a148c26b052142de05184a4a06b09ac81a509b8d261294250801f0f36186284bc6290e4a19e2849c6290ef219e2844c7970b6e1f32843c1c90aed412e35b86de9aa71adc13f82da89cf177407e84e69aa3028c25349e98f3614bc2c4492f926224ba4f3c41104fe1adc16d822f06dd252601c9063004525060c38261075606fa482c791039a0f1246cc7a111131af43fd48618bae16f42f8485b8bb21e8c3fd483d807a10da41bc7250f95087e380813b0635087610e8235043d20d630190890d5520b63108278905318dc0238446904b075c011482180da146643f840192ee20f2004c0090c563e3a004c0091bfa0a9c01585191efa18b47c9861b1f221a2413b840111023dc441487af1292412c3554787904222241414401801237f43c38edf008618cc32682a70c5a156c01585191efa3e4c30d860b0c1209dc43e8821111224d4142909306c61bb485d8f3d06360c7c2008b490e0e2d2a3c3c0091bfa00ac28c8f7d0f0e3c6404d82a70c363e4413b8883105a216c4408829129221f441088ff103e1a243168f93104a425c35248258d12109c6a88d530f5a1ebc7c685390a8e3e2c74d86eb024e421c46c8343106e07242934787801237f40158f910a323df4305860705ba2184162478382020be22adc7870fd21e0a28cc55b001237f43168f930c36181c28c84291f163e4415390b7094e15e42bf8f8d1f021eb425c86d513d2279c2ffc80d0f8d14662ad80091bfa18b47c9861b0c0e3e4415390b7094a2414728803b04ee221c41a89091f021b540048dfd08d6181c2ad84a509a2129c2b5861b0c1621fc41288f5128219842ff86310c663de476f80590046047c28c84b91f1a15e484d45198a32430608080d4920b1344153827710fe)) (q (ReplayFast.packedGroup 6 0x22dc3f251df9006477a94ac5290fde1622858c5c5047a06140c191c1240a42c2949c22f02194a463a2836ca51f12640ee858aa51b00640b9528189224a1a908d281034923ae90888eaa51707641245289830e06dc02e810ca50f1f9c3f5858b250b08fc830528392fe07ca437c86f11794a064318872a0cb24b43ef9064a4ff00e406848698b4221a293ec189215549ee11f858aa4f314a48465277911e0aaa417c82f112d49d60669216a4e70874814821b023a00d403b924ca4e300d48ab8022a4df06cc01a926da2ae020a935d18d0bcd49a634b9060a4cf203c2f65265903217b2931c81d23794986893903508f1497e0b1925d830e06ea8f5c2c505821a5c8f5525b84ce17ba92cc90f1255495e22784e8a4ab20343e652539c360a6c6f046e184d21b8290bc21d0a961f3a430c9171251097612e881910c116fe12e85bf242d4946072810aa49f242c49385eaa1a7096403d8023039e054c10a41798192434a0bbc17902ee0c0c454882aa433071c90c524d839e0744011521987da4862925c17b034949260ea821aa48f214443b48e9922e23a28cbc65900ce465a922c25702c6442c10a5243839e056c10c52418fd21fbc3e6523f8d5648f6425894ea2b7456c2a18218a4771d3c3fd523988fa48de35d84d8a46b1e741f092338df61fea918c6bb05b148be12d911ea45b198c915d04d10fd48a649785ea9063122c4188878a44f207c912c87d04f5488e40785f08d73093490f83ed0d7148863fa82eea43f168490ec8030bd1486e496895910a2249c86780e30d6e412c4b782a1021948663c783c6a42f20642f9521591ae24b2909c15f02a6008a8bdd17b092203ec07b85870a62008a908c90f0ab1170640785c0a41f01940864845a09a2112906c1630379471e0ea91c6a41746ac36e520984aa0194903c5eb22ea0692902c0cf02da085a8c7c809231e43da901c065021e480682085eaa3ff433c42651fd8f2211f42bb51fba07a0e2a8fcc0eb09b547de3d1858ca3eb24b41168851021547ce21d91f18e8a06042ac46b98f1e071c20785a11006093c2e78927125222e48648963078e0f140f881f30f761ee44f380910d161bb409280b90d4e251482a88a5126a0ad418187430d7224e28dcc6b5237147be01c80d2862b1e740eb831507c947b648a8866a3d7077c2c5497f90e225fa8c9c1f32326042a8f4c71f0f8d479e0e68576a3cb08e412181b8a3c7061c1c551e1809a0a428efd18f0bd1477631f8290a3b705f40d250df9032437a8ecc1d50b15475e324845ea3ab09742f751d3847e04728e8c1c90b36473e3c68576a39b0a9c70e51cb8b1e17ba8e4c25d0b7a17ba8e3c4910b15437604090dca38b18948e1d17f214e1aaa8e0c25702c6085a8dfc2670dc316e42f946db8dc21f5c36d51bd84ce1ab22e0c5c1235146ee39787c6a373039426c51b790a204328dac8090d6a46ac36f51b38c5219f28d8c0a301b146be0f990cb0bd146b613385f2a35746842f551a984ba17ca8d3d157010d469635a86dea34717a48d0c92f12b9467e42a810ca33b239c426519b8d760b6a8ccc63f2269465e086919590aa1b7a8c9c85110d9464612181bea31f1eec8c6c9631251462e87b9189a08204328c3c2630d5946160be81a0a30724e449351739066249a8b2c0ad20c1455e024804b049144ee4178878a087144c82190f692bf08cc49e485590aa257a891c6c109d1438e01980d1219b005c04150bd84ae45ca858c0c7004542be36086e6a157112c2b3508f8f1a256a845c0e50219421e40190738b42179a832c9590db922fe45f8932a09f04ec380831c93cf1ee431187ba931300e48324987807242ba4c2c5cf2115260e135913a9303093c866497d8732279a4bdc26b22c925de1cd907292eb188c85e455d8c4615722f8c5d70be122262ec91568f2b1e54444496f8826448a4b4c68d21c5256e2e890869263109482749258062423a477c6272161231e01990aa906f202c41b42d988260b62247c427091d17a62e785e8888310942204447884a111a1b7c41106dd0b6e20982da85ab104c16a448b884e122a1b5c41106d50da6208836885af104c16b4443884a110a222c4250889112621284488a4b10a429245738ba215ca2bbc5d10aed13662ea84d890eb231c43a48bf918e22fa45bc8c7116d228e46388a290ab231c42a4233926208ca437c93110dd231649888ee90a724c4429486592622192006c8c50019221e4628886909723144254841918a2102456c8c5115920be492882e91f7249447d4849924a2122483c925120d25664ad895891db256c47648d792b6235a44fc95b113d243e4b7890e91ab25bc46a496392fa25ea48bc97d122d23964be88e49273260c49c4833930620ca48ac9831229242e4c1890a91cf260c47348b9930622e2457c983115d25464a889629243254449048c392a2230a48fc969123d23de4b488f691bb25a446e48c192d22302423c969108d23d64bb88f4926b25d449a481f92ea207a47fc97511fd1f964c487e4927b261c3f2493b930a1f9249cc9810fc9180e49c8602926f24dc3014935926a180a43dc93d0c0521e649d8602846721e4119487790ee08ca43ac87b046521ce43a8232906721cc119400d90660032417c82f001920ae415800c904f209c00648239046003240fc81f001921a612785cf0bd2) (q (ReplayFast.packedGroup 6 0x2b434b84a88aa31bdc18e44d78dce4bd226ac5530aa2135c26a895e81d3005c06840e781ce03a440f53ef8bb6176486d53ed8bb617642ee845908b6183400b84a8a7d71fcc3f687c6a7d3165455053e78e621f2a9f2c1250dda189c018814d22cf459c38a53e3880a0862918c0eb24614f863f987ed27bf1cc43e353dd849e4f542f453db8bb617642c985a1162d4f6610780d6a7af202428990f727ab468436f53d3908e209a9e8cda919da11ac6c553cf868609e29e6c04f08b54f2e3d181df07c54f262ce87671b82179a8ebc05923ad4bde6e08766a5eb4bdc97a8af6a78f204c3c250ed824a1bb4198814d21da0c128e9c23523a546b640a91aca613099c98453c5808e0a0a9e1c2dd05214e4e04984b527254f0619783431b954d7e049868926bd4efe31e845ca77b184c163490787924472455c90711554eee3fa86e6a77342549d8535d8c4e0cfc9ae827aa76f0b143068290a76b1a5c253538b8c3a4e2c9d9d22b04ed4ec625e86d50d4d4e96049868927494ebe3188469008a11129d6c37105254eae3cc87c8a75318cc95e53a78c6211a4331488b88d61b5433048239116208a9d2c4b709154b8e1b8831aa207440c8bf5047815602b41f148c18eae4b8a454c0930d1212dc823848a87eb09ec1fa88c1110122560948327060a4e9413d45fb80620ef409282b7112a4154454887d060a17ec13d53a5914a21f29d1c1290dde149a4a5c00b060922b64a8894a8af3132c2bc487b860a22b443d53a1813620bc4b4539f8e26459c0a7539d8026007406a539b802e03529b1c03326c54e66009801d01a54e5e009801d01b1428637590a0a72b1d84389455d8d1615729c9c56d09194e464438274a71f09d49c6d0a70d4d4e2e31886d508ca1982001c3bd00054e263188660912f4d1c44b884926914e1e3d99364a70b0ce413c487991a221e284ed09d119d4e0e4588872a70305f496f937fa0ea06829bec6130e694dee18c83170c1e006414a5379812202fa9bbd04d0cc14dd634b80ad05914dce99a8974a6e348ac330536f8d1624d29b6c00f086d48a691488b4a6d74144467522d8c4248b441645198a3209da119c5d501d608ca99fc125065a4cfa9b4c87d119224c2947d28f204231bc2798a48a6cf19d43be53658c4a09ec853906aa6c702149b0c01701a54d7e43e88851102416442490ad091602fc27f86a6a6bb221442480c0a6b718c422045798af235429acc04f08bd4d5e881827a8e23220c4a88710a6ab04ec380831ea6a711dc9a8c037086d4d3e85686a4a69b4d1405f40038006001415b88a706094d2e37b8318a69302440605347877a445e3459116a68b211c440516da2da4c129a1c0a105814d06018933f829a4204416444788d218c40228446a67b00c40a6908104f14cee2a58780a67318f422f533784f61c4c99ac95111054cce3768712a6630ed40b481baa65f0134146532d881e1e3c49c4a4b94964cb463784ff14914cb628984fb1489292e5258c7109fa3212919c6ff24650dae39e82fd072a0daa3ddc78f0f754cae74c83431f114ca6316907aa64f1c7c39791188be7098c0c485f30fd2159a992c73b0ec54c8e11e858ca46f03ac91b5321831206e2956c22d02194a662c9878d1006093c90f83ef2531244612a80e5255a17aa476c0e51222242c476892709b61f5c983531f80560a8c3138339263b01bc28c8278a637077c3d18588a633202c3928780a537200c94d531781da03bc01151a98b7a20548d4531580f601d40115313838e4c463c783c4a61f09a42f7530d8eaa0e32985c8030b2617a27edc59108fa13bc7ed5309902a1ab2928c25509fa4942983c2550a1e17aa982c74503020dba981c3ed17c14c060be873b0aad4bfe45888baa5fb221c43d52fb85f61c141af52f989f62a1a45bc8b71265438681e802306120e224a4c0a104da2522645d0e1183131ce645850d09f631ca97bc50d09ea2c4a97ac4fb15f94bce641850d19b104e61cd8138a5e30e6c0bd873d06dd4bbe32a8b9aa5db07ac0f68e38a5d71cec96f8973125e244c2f582230aad4ba69738c170b2a2b92973c5930b422b72972c6551749469632b91a4a5c7064c2b452e184a6069296fc73b0ecd2f460bd817d17a104e60bd92d2826b04e409a8248a5bb1a8461152db8cb211b2592c59d0b3e164459252d98a52158296bc16f04294b568ae8187069606ea969c807240f094c90352d1876206da967c1d30491495e07d86c124ad4b360e983e2a497019492552a78b8a481495380229917322c27a8cc4a4d30b143629268a5971b34964c0fd09d14a460c09290a3cf1e448f3528f89de14242808a44a3d74a3c0ef91eb07c5419611f916907c51a062d186a11002093c283921f20ca477a33fc67f0c0a1a02963c0b9049a142490f904102154b160c08745046622d41b652c382ae059c0115247a48e042a900c25524020432960c03301a14afe2948564a2e7173c0be91730bd54ac695881d9062d4af60218284a563087c9588318a577051412581f0a5731e343dd52b790ca22d295ac86f03e14ace9598b290b4632a2959c5a10b3a2c32958c6ff0b114abe01a8084a55b1364955c8ed12594aa61c2875106394a9e0e7815b042d4a9617e8904a5470bf41e2510fa31a443a950c12f062d4a7e0c98566a53b06242b3529b8bce4a668c687b8a52f) (ReplayFast.packedGroup 6 0x135a58bc5db0bb2167c2ca8c98960b175c2ed85d9160a2c5c2c88b18913315146d293f11afe14fc6cc856d280610e444c94171b1522669f88d7f08562262a0bc5d90bba134c2568c8e99c71a0c3448ce31afd50561a4831aa82713ec5f35411824e04946a1540d875606ea9f9c5db0bb21bd429b53b98dee1cd2841c031210609e29b7d2df26bb242c4b5531d866e09e2674c033009a33a226bc7f90fda175c2ee842b09ae2bea57bcb0308562bda8b6c01d00260342877c92521de25a2874c2f10519410e21580d49b6f10546b04d8d89e22e2a699c3411a65359620187ca8aab45b42aa4d3f841a49fa69dc65b0e2534de0198117010d34d601b8d0e9a6707ac3d891669a630a9c13c4859a66a09e2200c40110b134be018814c9a5342b43514d2788560362692d0451075346e05082c49133362c44c8d729a03176c2ee93cc99d3045c04148419082234a673c043263933962a58d1699c717642ee80a30951336612a9042997718749b74c179b7636dc3d98d6c965f36142b68d9e95ff3364597487b82521bbc43d494d8c6618c4a01470f8f5a1c3a44bc633106907960f28dac8abb00740b941e599ca36a4310868b0aba2bfc0f28d131a2236a43fc87ed0dce225a0f2c55d03ca36a405887f90fda08ec12093f3098e344468d82170daa1b9ca068ae0912f10a42ed85d90daa4ee460685211829157667281e5112e17642ee84a10c1a128c00e8017002236a42ae84bf097a151c6c6455d8d1600bc31085d70bb225344428881109242b49a493b10d56078c68087a70b9615746ad494d8d1600bc310827722fe2244152829b0642305c0488945129a415442482b526920b2c0f1829102e6338c0d98d26982f4ec46748d4f1a5206cc14882f1229d225e672868b005e36a431084ab112e078c9a4884b1092253c44293b104ee2244152829b19d2353ca0c8d28912f12ac672868b03ca00bc6d48621112e305c9a4884b1092253c44293b104ee0a9465d8d5a982f079460b8ce499b333642ca8cde8abb00bc3108d8d0aba253c4438ce704ed15762ae854b1b29339e1528cbb882a353a60bc8971b52305c26384ab0d16188465d93b10d5634946c64cbb8d16024401786210fe609143f687f7128a253c82a8887222e0ad413b917f11220eec16582a505360c8420684150f8e349c673834f009a32ea60bc7f30fda175c2ec84c70f9a35946928c1d0b2a305a692c5d70bb2166c9738c12912f12ac4af87f304820f9c1f18091005e36a43fc87ed0dce3404570935d112e1b546ca834f1a813406345862103da34049d890f31b1a15246ca4d01928a253c82a8887222e0fa48bf4ce583ca257c6d487f90fe61fb41208d011a7e504ca0a8ce507c634c43738d350daa2b845f083ed07d217e4853917e99cb257c69f8da9282a18842ec85dd19ca4fcc25184a11a6e005c341860d21d234cc31884291a7e36a43fc87ed0bb617643738d350daa4ee464e8521194133964af802f1a7e36a4a0a85471a76504431087f90fda1b9c69a86d5282e17e44a7888704ee2244152829b19ca34bc692941988564e4aa0bc5d70bb2166c2d08cd0a82b12fc2a38d3aa82300bc310895f0bb21774a0a88851102212485680c1011e12a43419410a82b00bc3108277054a1054697541192be5042a09c02f0c42257c2ec85dd03c6505410884151a7634bc25f82a5282609daa0ac0b1047609042a3821aa82722144408849215a030404784a90d0650469d88d34a81b175c2ec8c190b2a3052a02c33f11c54f460978172a30b134c9d241e583ca151c68b48918c422242685c62104ed33fe0d9808299770e2414641e583ca345a57fc5db0bba18cc3188cff22c2342a550cb0d0b2a32a2528caff0b2a321a44cc5d90bba11942698c6c83cb22646d28d7f03ca15043f687f70efa12d42eb85d90bba36642b68cd3194632ec2158c810ebf13d46c541e59b4a22646bf84b50a8236a42ed85d9281636c43af8d990ada50349e881e514a2326455085ea94a317642ee8c8f09a629446b94aa18bb207941c7892b10c650148c28aa0a80b17643f987ed02c62c1c2d087c7194907960f28253160e058c5504a518162091c11d85d908b633b46c5811d020629429e8c56d0162091c11d85d90bba10ac9e88c6d280a35cc22d8ced1b1604740818a46a7a336a49e8845b1ae6503e2328d8aa81b175c2ed85d90bba332464f8cb9085631f421d8d7308b64f42a05cdb10ec2355221fc523087e207aa04c4fd01ca4802a03c29b0cc550162698d8aa807176c2ee8d2b22c235ca9c9c0350366343e02680889a1304bc18e4899816208ec120854b1a36343c10b88991a41238e31090be91bf15b49d14899913214fc68948998d1236a42b6939311c6237c82c889920a225149d18d030c5a500c680861d20d61e9c3d98d0907920d3420654038dee36a430e87ed0fee445c83583bb0f4e1ecc684834d06321cd41d68784869f1bdc097834f063944e60099138a80325b449d53a5808e18dc22251678dd6459c84852f3a5e63352415d0511055209e41388dd27494ffe12988070bce4ff66e0876aa7f705f4129880322ee179a9fcc3a320f14fde34484b30ada122222dc5db0bba116a9facc3915d2165461b445b809e11cc22d53f38bb617642ee84a3094200743098536a7e317642ee84c921ad257e2ec85dd0aa7)))) (q (q (ReplayFast.packedGroup 6 0x54a6a94952d180613b45fd552d8a0213d45fa552b824e420aa94cbed17ce13bc5f253d3a7a60302a93d37f0ecd54961e482c2aa47201c2f55521803a006407f5177a2ee1792a7dc1450742201ca7d9492aa3f064c1c6551d828a0fbc8e385a1125624a443190c9033e08aca0d551b87de52faa8cc1c710e5545e2ef850928ad54562778a24aa2706042ab55118fd61fd43be5155a2aa17a2a87c5132a1554361d6877eaa1713ec513550984a6094450a4ba1900e2e82420c045088e21040365507863e0d72a82c04f09c9540e2088745252e4c12475c8eb09b5540612c943293af275c0d246d789f6094c36b54dd82f60e6ca6e947a9f7b1c347de54ff89ee140c5fa54fd82f6481aa7ac17d29e953ee1158980a9f308f41c654f782f65122662ccc519ba13bc65654e7900e539aa7ac43b29e71cec2ac54e784a6539aa78c8090bd553be0bd81a0a9db531c42f54eb91620dbaa74c22f09b5539e91492f0a9cb418c0ca54e38e7a0e6c3b546d790121b5c2f554e188961b3aa6fc4f70a1a300aa6ed0750349536e404850d240d235e46b846ea9b300ac4488469008a2082a6bc80729ab069483a8766a9a7064c1c554d18a1a28b23c3c78710f9533e00c8084a99b38747fe84691f91532e17e8a20a69f4d3c44054c9a082041a9e2c6372789531e457836ea98b3afc1968f62a94b04dca5253c189f62d126ebc02f26f24d1413b422189de2e0a0fbd3c11bae0cb46fc41f587920d720d3c1f5044207da0d1c1a70446068aa61c22b03e153064589448a97f16848e390cb03ed21a64018868a97b310451e84fd189552ee50b8a13297313ec50a54b780aa0a4aa5ac67f076e022aa41c09f290552ce827838ca963012c2b454af900e4ff22d9c5b30f8d52b60ef83e4a9330164148507780aa5262532c73d20ee492a52eca5d14ca13bc52a52f78e1a4bdc2f554ab8e1a4b7aa54c25509fa136c95585eaa94f077c0ea840ca94b0f2c18e433184a61cf40bd88070bd624ac43188b112da51240d083310ecd528e3ff870d0ecd528600880170111527e403949d84a617aa074c00f01d1526e1d08b34a90707fc06848d18072520a446c88d11a220a2a4cc377052551c60089470a42b2cfca4c8b3a92e348542f548d791ae25c2a4cc43b1681525e1cd83a3166d52565e586a11779524e8bb85eaa92310ec2ac548f825e0c6aa46cb3716920e6c538548b8426035aa44d06302e5521e2e185c701ad52163b09014a90708340b9801d01a1520626b8bc0a8ff04d429b547d82d20d829fed3fd0bd551ee39e876aa8f311d402793bea8ef13f460254759b8217aa36bc92d12b21b5a174c2e90d9d51ce05080d4a8e3005c042546f82660c6aa36c3e3259a076c06c4d259a4a01b2a35c259042951a60be9206a8cf013c22e546585960a0aa31c00b018151864b58766a8bf005c162538f81520b12981d303184101ae015806a90f710a443d51038c4a4e3a44ac6ef112917ee017910286530ca42fd535f895e4d7a962c5d3258945ce1299172a407094490152758b9249d29cac61f27295176017938a8aab06042aa470f8c461c3a445c61d111542861a090a0a76318749d848ed89f223b299fc031267d244627e8910a5ab0e9c96a524b84a2492a8f5c7a323d542c611b90b0a413143c904486987d621a2a1bc137286d247e127891ea8331654a0c4d318c4234c2a2dc11725814ea60178276a63b00c498e4233882608ca968c26125a148e60759238a3fb07348fe52058b8a48128ddc5c32375354e2098d52912300ac448531385424ea290fc3ed2625471e127921e8b6b16d48e3545981e6448a892c811224940e62ec9038a36300ec26491b0a8af2dec27e8b80a0a70244829527384b249caa2ac49501ee139294fc757253d514e31c863b0ff54f0e31f93c2a6a718ac9a954518c5641ea8c7c5a1231d512639e836c94b317a495584da948f296463e8a4709fa31b2525d44914953f367f1900b0ada40127e5c1d50b113efe7e68fcb0ada3efa52cca590a1e13e465c4a5994c613d452c544f80d20e5c970544d847a08dc10b5449a892513427c8511197d5136a248a5b09ee2992a25c68f09515126287850d09ea2972a23c64108b951160298248a0434084a228a5309f23242a22c50f09ea293aa21d4430a1e14342808a54a887510c532850314a5510e2888505194d315e62b84f9189d510619e83271d1950fe12c80ef049150f61d4828ea87737bc6e190f11c3950e6a1c832d06863d72a1ccebb065e3a2a035c2990a3201aa8b5d133052606148b55437848250d6919831ca86717740798248923f16542f34903923e240aa18c6c50c3150be07284ff0d6a136aa16c7eb0fe21f1aa15c80b0ef950a612f888925164c52a13c1c707d2201c12785950bce24ac493892912da22e4864876d120a0cc40f8528b8bb24a2aa12c259019a0702a11c25b08455086396855aa83f1ad49eb541d876a06eaa0cc1c92831506e12781f0a833093c0f95417900e4b7a927c4af09a6324a8b3c5391b493266018834322cd22662eb85d918fa2be42d08c8289af201c129924f260110fea018425047609042ec85dd0c9a14fc44c8cf71b320794016813f0a8a085c6d281e909ae2c1464c8d7f0946023c6d684bf01822c1c581843f108532662b684b5160d135e32681e51b4a07a43268d8b08ca) (ReplayFast.packedGroup 6 0x2fec27d8bfcac931a3c25050258536399a65fd649204a32fc27a8c92aca3005400d8088a88f013ca23564f9df60a6c7f8564d9df6398c7938ff10c420a6c6eb564b88964a7a775cfb305363baab24d025197e329ab23d3350e2d32fe812850109da32fab22c04d2c554f063f887f50ad2405e11e85889e234f045a340bd83d2053c00580bc9b1b405c14d8f0e8443088478885071b19590e12f81b8a347099c0e04de59bca0a9c14c8f0c8c87190c14746dd9012468c36e42e98c860ba2a09cbef28262fb2b20ce270536378ab1fcf0105323872110cb8d04422e6a9e0d3c1167d3c465c084fb16f5398625e84af1cc137a66f48f11053238c26f4c2a7053637a2b1ecf811bfa11ac7c7517784a645dab1dc069034958e60f48ad4ac6f2a6454d55f7abee31aa6f2cde5053638b2b1ac4fb15b1391e14c8e46ac670994203912c9a4b010c6924dc7808e44ea6dfcdbf0536371ab18c127105d58be3e485450f9940663109018ac4f58b4b1382a5052e379ab13d6271c0158b615182a705323b8ab15c643052158a632182e50521589e14d8ddca45b0a6c916561185325842b12c6ed0e2937ce6f9829b1bb1588e37587149c13588c704829b1bbd588e14c82a71ddd583e14c960eac4337f414c8edeac3f13dc5c5501fa03e31a2b0ec2a71c2d586eb0d85010a1a2792b0dc9e30a0627cab0cce1705323beab0bc7f10fd6563ab0ad6152c2d563e203958eac2b0a8cb0a56179dba0a646fd56138d8a3544ae25253ac26494ab0ac2971bc131c62778c709d9b0a9c14c8eccac270a9c14c8efeac23010c410560f8086583631288218056208413c560ba07606fab04c62504f148fe3458091247e02fab03c03126c93bd602280431de955ee398957aac0b026c194560390124f52b00cf9b1f4a3ecc7da945d1cb156161cd9584abff005400f80d8abfb53c432a93d4abf7195436f55b78fea1904aa995b6a03f407c64255f983921654a0d49dd8b2a2772afbc4fb18c922ce8d086da85af0dbc45982d6a417202490555f58e4e1dfaaf9c49109c9330611b82430239321e3c681c90b3615d245fd1c7117e4862639cc7319ba330427b8c868d5b098c3f586aca9c31904a7052f7900e4bdaa3ac59d0bd1505e4039475282d57c611e8243015e40eaa24d44904560f12af7c5af0f8d46be12a80b90b3e46baaf6c58f0b11230682788c0abd7011c14255e982de0872af3c16f2ad141ce3ff9072abcb0e84abe55e38d421eea459c89f1165578601980d283e30fbc0f855df89e632faaeec33d1d75576e7c095d99fea1d847f84f399d2a0cb479c55d792c61ed2aead4c90bd1574e403873b27f9290e9479021148544c60b09130ab430c1cad083e0aba300cc04255cf90062962ae6c255100e143c9fe45198a3201baadcc4f514bd556e3fa955b28614d860079360ab27385cadc8f80a4d7150438151e98fe21fac8f44a99a4d6564c54c526b8a1a13dc55449718b4249aa236c97108d93d761938f5cab973d141978fac86d305ec1b454c3828a530aae4c64108c1571e37b831aab8b03cc27255c381de016aae0c52d0ac93836ae095c308d6119470655c39c4e119c7e755c19c2e3f0c2348ff0ab7f167c2c88b2098bb1cec39e8c5cab7b30cc6178593185956ee86d854cab73066c7594cd78b2a335aadbc64108b152fe12794beab6b168c2cd8c9eab671cbca164c298e7630a2ad8c68f094956b604f809d0491545ea8b95ad142556be01d80d0ab5b13bc50855ab942a13d450954e98e7610eca748558ab531a4416255a785fa4a42ad2c0a90491546e127951aab470604acb55a1847a0e22acfc00f002e0362acec5ad0b09566e3ff859d0bcd56660a2824b0ffe1c34ac241f18f1a166c0e481f0986f16742c98c368fbb1c3440387dcab2f16540e48984ab2b1a44161537f8e7605f49bf876aab2713ec54b55918b3e2602aabc5b12aad563e39887c8ab1b270c30c558b84fe4c12ac4c7eb0fea4d9a955c4f508764aac2f555878c7219ea955d2ab23f1446e287953691d703ac27a88ea86170e9c1854bad81c62eb24bfc60f0c261b3a0f8c1f112fe446aac2c17b0e7a549aac1cbbf09de2ef291cc4ef247156061c48387031e0a429c7c3df271e0f82abfc7f10fd655eaabec803028a1684a6154c1a98221caabdc5c30f8d55e62958564aaef1cec9965575847a41baab9d1750bcd55c629784910b0955be2c9929aaadb00e40b9556b819a55a62e2821caacf09ac1378386aacb37043b455638fe21fac3e454c38496179c495892910c64324a6181a08fbb1f742f35561a65a1e3c1f689790f71557e31c8678aabb18e433b555b88965502a18c6c9286155668ba819eaaaf14bc7e555558b72496aaa9c5650ac2064422e5551933e1862aa7c9d30c31553610080d8aa97061c1d7912a86170c2c8ae554989f2039447555478caa196c5a35545a07e159a3b6c52b22191da63b687d50ed1550e1fc8b38aa8314ac2b0553f84c617d22f1c8030bc554f639e947b05fa4ff44b58223115e51222f1c59d0bc554ee0c492beaa732eec32d8b34aa6f289c27a8a228fbb24ac494896d12c61d9c3ee911aaa6b029416252b7a56e0db2a99d1fd11d323a491c544f82f6513aa98c25302f645daa97c0eb11d706044754867a65a219a935d26b0f7523ae21d874511d554b60bd8803240d)) (q (ReplayFast.packedGroup 6 0x11ac2328463091e10d46758d711b2e013c29c8da30972169449096de891f186c3758525091e242447f8547110e25842d38d14891f123c6d145a7806234ea247c4b91205072e6d7848f0396186c2d38dab11161b54454884b11b634c487a834311e646c410782131a0d23ce2a38d0c91b736ac36a88a90b4e00ec2ea85cf110a23ec28e81012dde35f2445c6d51152222c425803b0baa173c6c080a311b6221447d90c10a39236e69890f50686358c68c820d236122a62ea85cf095e5b9428a88f511b5222e36a85d50b9e12e43d6851511ea23ec4a389430d4617f4153888a90971b542ea85cf09561334264851511e623e482c89212dca16946c041cb891e072c6d7457990261b9a0e5c6070c56169c6d586d5007633ac08b884b039612e42578da31afa522c05185791abe034c6cb87af03c6083c64c8d14839717542e78515039623cc23988c926b635c2425c5d50b9e12ac26485151afa23cc82c96e48cbb028c85945a9809e11cc04441cb8baa173c0e545a799ea186c2d385a9097636d432e90bf0686151c68f465d8c36169c2d484bb1b6a21f447f85390a4a36722d4c61b0b4e17542e785a910fa221446488fb26b6145c6bb8101020633bc2d5c03708e65a122d4c61b0b4e00bca0293851aad169e2ea85cf0daa12f428a88fd11ea23ec4438947128645fc35385f90bfa1c3432e448f8c56181c30d8daf1b72123c67c84bd0862169c2d48db31206366c2a0842d1a3a07a457a45a98c5636e425e85d10b9e10b463485a918cd169e0178db9097a078c2d38db30b5622149af88491b06030404785b1094d16ae0178925230234741088d668b4f078c01785d50ba2173c3d688a90b4e360c491884b110e4d248c08d3d1ace44742018c00891f18ac6dc861b1b5e123c25584cd099236cc6c187ad2dca41644a2906a891f00ec3158db90c0e36bc2e885cf091e078cb7885ab1b661eb4b7985a7011e028c48d8d8320b212322d5c5d10b9e084c6b48d670f5e32942d58caaade717542e885cf0f5a169c48e88f52182145ab78c1e3097212bc6d98d830af2083c1098d9b1a3a359c3d78c98891f00ec3158db90baa17442e780d9011e028c6c18689095e123c46d88f52de2145a9c2c2a527095bc608080d6addf028c06a56ed8a2a23e449085a49ad317442e785b70b82327a6abcd69082a355ab75c2cb05f134ee1a18d3b1059149637585d10ba61492481c5d10ba61bac2d289030a4916962e885cf0b495ba60518022822b027cad68839022a57422d2c7ad0b495b9e04e80a320c15b962ea85d10d1212229adc5d50ba64d6ab71c03708ee021ab70c2a526395b7e2ea85cf11f2146e28d8101010d5b76098802298cb1d2c88641cb98d631946348819215d026682a8099056e072c40f56db8dde0c0ab6cc07522551236344848ca4b353c492c8558adaf205489f56d5901217a2a60c7af0c461a920a8c0eb02a14a3e28984ff187d04860918121024a5302521ca43251e31a427e8c64ada756549ba9060ada31d343fd53f984a2018c9fc53b5815a4ed2b66c0592d99407613185ee90db19bc3348618852b1fac274419da03a0a52083c251028a02e40d3886b10da218c428819d045e041ab67ca0d00ca29cab66c64908b927de034806713ed5b2e3a98566ad931834303867ca66f48cc18c52b58c4e4cda65ec1c7256a486258acc83087632f237ec43b16291be637e86f90ff55b1e31f8292ad8b1bcc37887faaae31e6cab856c38cea1b9ab60c15b02da03e28cdc0eb233535566aa8248ad7f1aec13f896ead7b1d243a38618ad7710e496556b9902e0eccb5456b78e761daab5ac3b50cfd5ace1d791e2ad631d2c3be56af8e965ab622590ab048613a2a79c17d29e55aae2258478ad531014a11504ba356412ab53c66d2d4d5a7e404969ead4f19cc3c956a590161f1ab51c44b25951d8e40285132d3e24ac496896d12b21d8cb50c7e10dbd5a7e12a85130bd55a7600f84a6ad373cf41978f9280e71d2c2b3407180e600040385699902a17b2b4bc16b019e0872b4ac6450ff55a4e885821696bb19545ae569184d60bbaafdd11d05dd0b6e40295fa82a31aec91b815105b553a635a88050caa1b7c4ab895d121e53a2840c187036d051e8408146a9d32314a74568f8caa1daab46c16304315a2e37b831ead13021c024804f09d1552635a9548ad0f117c0299060ad0b013c04356838cb625dab40c4050762508ab3fc7252cfb171c3e7567b8fe21f9c37356798cd619c43c955fd900a1434afe54b383264a7c8469499296559de2dd930eaceb171c39887ceace71c94a1556718cde19a43c9566fa46248dc0a8c8c51141052e21f8da8800b0544002814aa7bb20249ee4c998c4e3262850c62321410ba634882e8aaf31d3cabc54f7873653daaa0c74f2a8117c613185f0a3f31aec8fc4d31805634c2b36c62527510c2e3a8830aaaaf1e6caab476d8e9e1db2a69c75729a55266324949889ab175426a53c98ffe4f228cbc511232d434e03a90d282ef05ec0bb54b1809e52c2b01d60329e159ae7c7829b1dbd59a614b9214accf195c32d8c7f990a31fc2ca8afcaccb0a9414b8f06acc7190430c56619f0a0a6c76e565f900e179aaacc2532ab1597614b8efe95432a84651565b9dc20a6c7ca56598026006404456578c7218ac33d56558a0e13c44f5565397ea) (q (ReplayFast.packedGroup 6 0x1ee2029c443045208c42208419091e014c3f585cf0396138426f851d0c32126c83080f3288614d2270c22909c2123a118c44300a608a420c85d30b9e08c44f7848f250e126c30c8c7909be332a270c5ad2501137e40d822889bb16e480e448f9242106640e822880a708a440e841900a61bd430b82290fd61fa42e885d30b9e33242478565211a443411e82370486317c5569061092a40fc390871f0e3648146238cd519a62c7c1d09598891f173c20c85d104521fa43f580530dea174c664848f089631f43048613193e141453180f320c2129c00884368833014c37a82290fd61f9c26e849104624c6c2c48fcb046a08f42f780530e3e1c8437b87e90ba6173cabc8ccd19362c646228c630b460fbc6a38d6305fa316c20c838889bb138c26f9060891f246c2744229845208c62a28052845331bc87380530ba217342e7848f13e208a4118844b08aa137463e96c5088618643498493193e140c66890af20fa5b22118cc6f00a614fc6334229a1ce173c2e8848f13e231bc02984430452247427186f5286108a6873848f088613842e885cf18de014c38287e30b9a08a411887d9089631f429787210e361bc43b68c4719a62ab41d094d508d62bd43fd452fa1ce123c22185cf0ba227c4a1885cf091e439c2e88c6f089631f422a84e113e2014c2e6906101e61fec531874b0a2233442b486192d9242ba270cc6f00a61fbc3f89061048614fc2b2448f98de123c29488fa891f31bc8738491091e08fc27092950a5d123e248849b18de014c24785a50fe21bcc274844b19d633d402945a598de169422584e90a524f022d2c5cd00a631bc2d2848f093633bc67ac62d0c3133be2488ceb802a182c21b45a58dea162411e85a52d8931e62e885cf0ba633243648ceb0922326c281850b18f2298422688a899d717442e785d31992014c29f88fa99730eb4a114c998f36186424d858a98df439c2e785d31815248e0ef87a307c1240e1db8261084523f631e935891c31d2c85545698c521b9a29acc691492142c642452f81e6090c2e687fb0a6a115422585cf0a5e110c3cd45358ad215fc271452f93c6277c282899c8a4b28542858b9a891f1b2422a84e8888718b402944418fd61fa4b5641cb8c1e184422a88e080a7439c29a80531246072c2e985cf0882110c225844f13de14c4297842f004650c424e80f720c1110e2e985cf0a5227bc298852f085e14e4a1888fd09d2127444544418a6a014c231848f1b5e17542e984411b4e11c46758d97088635c2220c4630baa174c2398477259635d46cd85251202232c22088290c5e478469645358baa173c4f585d31966014c491848f039610bc29a84711b4d157e0ec80228a6b14a4aa092d90ac61fbc3a9823d207e186424f858c80a7248c0e585d50ba6173c0298cb313d631bc2af890319324d442d685290ea61e6c29a8619092e161264ccd7108ce33aa481c5cf0baa014c2af85d319664b6449145358a6a32e22afc5cf0baa014c2e98cb31932157c4818cb98e9e554a64cc48f1971240e2e785d500a627ac2e98cb31246072c22e879b0c32003c2af843711e7125cace455f8a52248a029c9230abe14a402948e1a862138c274849b04865b2c30c45a78d82561a029c5d30b9e31e449185a70922238424781cb1b4e18f402948e18ba6173c481405388be014c47945a7891e169a2afc923091e157c47084910b4f169c64c8cb98c7a369a64cc1cb26da117a470c5d30b9e157c63c8923039623842c6823f11e723cc83048e1924623ec2e985cf0abe31e43f8906101e6298428288e08abf248c633855f0fea1fc426e93230ac9157e63384551246072c65c824320c212442af8c990f35157e2478da718ce32e42af84550b9a1fec40b81cb103619da65ccc6708aa248c0e585650fde1d3c26f90610936124430c8c99802a10da26fc23f09be1632633c5630ac2090c3fa84e895eb17442e785d519721b04aae8da694cb09640e04947873629924a1d69d0c31248e87389218ba2173c609491d89c613943fa891b848615a2481c4e32b8a1b045308511199523f627184e50fe249ea47dc5850b0e1fc494248f9a6be45fa47ac1df23ed23ce2e985cf13de175465985d119921fc43609431199614bc281858511c316b464d479b8f361e7c30c48db8d824182454c0f309d1110e022852526d6110a2d3c5d50ba6173c64d8cb318f2140c2828ccb28b229822d2c7f509ba15a228ed61b13bd146e31d874f0c31145e16e9498891f36bc6d5848f0a36236c28b86d50baa173c25c96ec8a37123c28b8daf1b56147428d8da28a2f11946b8448f9b5e36ac28b848f1b46147625c89031b2d123e28b8dab039636bc28d846308d6123c6cb84ab098e35f429290492dc9146e6d586d51b5e17542e788a91b2e35f426385471a2a149448088ff11ea258428a851d214212f40808d5f19ea084c01d80a301a5145e6d585170972236a28bc51719ea236c6d78dab00761b5430f81cb0baa173c3d685a50b4e24746be88f50992145423184368a2f36bc6d586d50baa173c28b8ceb006e013c23985391b46169448e88f50a35145e6d78dab0a2e23e449085a511b714e46d145178baa173c2358516911703ec01145178206145a425c47326a1186e19d9394891f4d4467541cb9b5e072c6d5862b091e369a2d3c6892dca2384351448f8daa) (ReplayFast.packedGroup 6 0x331620490fa995332a464a84fb198950ae39287ef2d4e50aab8cc3e107ba1a5468d535dad6e4d74a79571799122bec2cd8c7ca90b475ca4291e2ae2b1b0c67754078c661884a0357138a26141c51249df8e92192a4eec037010d276e3ce87a110d927664ee89de934b26944ed859513b1395e72b8fa703d23a92b88c26f04da1e8c1f255d5849e167c28480b92ba95c3e22090aeae1b2024a4948eb8d7623aa9b3c81326cd5c2e06e84eaabeb202cafa57098fe21f2ab83c5c3106d5c163a6838aae07200c2f3570187f6508ab7ec26107565bf2b7fc2612dfb20441fe8422ab471fbc3e5513b89de568a21ec43d0a4644eab7dc65b07325732a49c25329255be63ef84d8adef201c48f509da2ea597a498c61f213a24c2b7ac3fb2d215bce1ce83a31791566e129959aade3105470452ab8d764aaab76c81b2d5145661f69158add31f9c21155d7abae24a2b72c38f2ab9562e1c8958aadbf095c10a96dd847a06ea82ec65720b94a0640484fb0d6a24f44979280a5af101496b56db82d20ec41ac508f88fa423ab69c74d0f014126017904885eb0bd404356b384821feab56cfaf1f4615b47d8569d822e4b044c390a2870f1d341c348a7a08a5702182c3bd060a229c884569183a60f72913c02f0126489a97ec6250d124bf413d54c98a120954a6485e4ad1f0cfc19e8ec2ad07200cacb561b805618949c68276abd718dc2ea55e585323c1aaf1c7ef0fce1e02ae0c6372bd556963f787c8ab471644a99559d84aa042a6dcce611b711b7612a86dc9c8f0a9c7235599846a108aabccde91bca1ecc704555d84b6102489651f3817207ca407c1890ac51eee1f687ba8be3203c2f848ed887623b48f95553847a08dc10c52318d82138a8ffd25123fe48c23e8c0fd0fa1550612b8161043154f62a8904f026e41baa97c3ad0e9a0e241c38245031e58a43fd51638e9a0e1c8b19580a7c7096c9f15523875e4972a8fc5070d421b72a72c25320e622dca7b41f583ea0d82a6cc1cd239d5356005814ca98f3e241998faca83b0624a0e54a7867e36e2a51d4a707a643faa42c6450eae4d62a3bc3ab1b89088e39e822288db202432a846ca8bf13ec5b75459849e16548aa544989ea312aa1bc17b07364b82a02c3ef2bc9284e28584f114254ff6761832f1d194f0619c83331f6d4eae3a69318a70b083c8ea5383945e51dc60c537d8c0e4df29bbcb8d09fa2e6a9b6c18d25054dae3a595c0a6bf1fd43f587848e471c643918618947b312c2848a3ca6b721fc2fe9376a68f52148084d1d902e3472991c74b0eae0ee297fc81127554b7616282c125b71a541f052b5841a55b24a5c4f317150ade1de894b056d4a6e8738a2ca52b13f455549d782fa275ca7952878d825722942c74b0f094a0e3a58564a503093c2ca85e8a4f718fc8d7523b8546380a915c0090cf23e3a8fbc50d29e224ac46a91f6a40b126cb58504b8cb22024286904aa3ef143496d495584aa548a3dac7b512aa1b628d7c187296d46068c091af141601a44fa51af80ce019453851819676288c0318a82a25f1d5ca8f508184c242026b8c6551ae143061f590bf85fa4a9497f929098c7318c8b0506b8d2615ec253505b8cde5af2056c0ad0d2e0b12824c6eb25693d3e29c8f529d270d0c2fd4e89897a3d52730c32f067e0d0c7444db99b720cb419e8f4e9b733ab41938e929b6b1d34b594db38e765a3a6d7c17b270653da6d5c50727b907ce0e383ed03e5240e40b89029183230484c4da7858203dcb694da3854e53626cec545042d366e2a282189b2f4d1c193905510fa45fa6c1c60f0c1219f26c0c5db247535f6919831e83b3076429885869aef0b8c1484d7587960c7a112c2590431043e01a96dc82130424112810e9ae32024286953c9ad310440bd887490c3164423e85778bd221842bb4d67900e568a14ec29d05421daa6b1c79921f5357e28491ae9aaf2004af14d0785820b0c00e8d069a8f112cae24d3d851e0a34306945e9167144c45990f68ad30fac2b44cb9902e32e269dc2c1014a569268fc3a529a534761d6874d0f09346635b8d1590125a7c28993d49a1b1ffc68648f98c4a23e2686c27f2d05341e3068613063a560267cc657055533d609496da99df1fd4b22838a99d7539412440bb805e09ec9a280ba91f300bc47c44b1896239847ec84b71cc512c67f98e6d09623f92668d2dd183d332630686070cf1326e7cd8fa509a63e8a63cc6110c1619e2637c26d2d21318e846903498bf4a7ca4c94d298b70c241c24c458c5618f4238867c9047493410a428390460a0a57ac29b267d2ab6312938d2cd9298e319866093e3061c3fd91e3071a0e9c1ec943693df1aeca974223900e196c1cc827f28f64ff44b58223298d1aae34586aa8e271c4c45686a69243141c601491d822e292a48dc5db0bba11c422c491789fe300a486c5131715216631388592c4523ee28396d48fc71bac29347d9899200ec0694787a0aa0ad2378c621054e224491593a68bab1e1c13b4569872a0bf439e878f0ad225aca5145a590361b9a2b4c8af117251222afc5a1049e4a6a29ac0e3248d14be1fe912e8a3b1d2c2b044e1922e243226fc3b320b5126e394871b0c31123e36587fa88b318f422c4053a1ce014a221c261037110660ee855e846300ccb74422984ae06e2029c0530baa173c60141cba506))))) (q (q (q (ReplayFast.packedGroup 6 0x38c209801b002a020c1e0899e9323266c071838f082609bc13589cb137a17440e6912f133227244c8899e9b5f04144f9801b002a240c6378cb9010626f44cd826f04d609fc4dc899f05fa018c6ed49f384de09b44c6915313810f061288daf077a0f024c8c17d04a2018c908498fa93e250e1cd971b1255041687381048783266c135826d04fe018c6ec42d18b864902082c105139a250c2e789a1049e09bc136898d22a627040e3899b082627cc1de83c1224a31bc4cf89d3100e263c1c783a5137a1cf4b8d8daf05a224ea4c7c98d04de390a4a1c9cd1342093c4c686170c16185413586111322263c73e8eed1e2a170caff89c51286390477884b71dcd3c562d7898c9cfb26342c785951e2a272a4c7c99b131e09bc135912f13920bdc4e78809133251dc4d3899f13a60a5c14c829b20f126464e689a1049e09bc136898d22a62704082899b056226446f6c99b1bda263e4c789bc9bdb09bc135912f13922664a3b89a7133e274c14b82990536201c83c4991802a007c0688993134209bc136898d22a627043d3802104d63b4472080b91de218948e1832105fa0cb44de8e7d133205ca16bd6eb133504164c6899b04de09ac16b82f7139a269c4c980e3020a228416c82d50fae1abc13f89bd225e2664a3b89e11392267c4e9864d27f104164c689a705ee264c4c8899b01c6268412788110c2e182c30a8611125e214c086810509fa143c4e3958d0d825b0c4e98ded100e268412781ed0bcd2646137826d131a454c30b860b0c2a18444c8806313e64494aa842d785ae269a78ac79721f50b5e137826d131a454c4cd82cb04d60be44e782650d6e44b416b89f31d923c5413f89bc85af0e3c4c6899b224a31bc1d2899f13a60b5c4de4ded84da09ac764801b13220a6c6f696e31e3d0b5e13f817b0e7a0b5a721c73106b5377e1358ee905360a647d493531c0527b612b968c9033206437048958dde000c44a498f84fe269a4c6c99b04de0084135826d002a263417b92491bbe269c4ea827f100227b4b7a83df13421e243f38d2d131e26e40cb83ef028a05cc73e49eda49226344ea88011336377c4d3827f05ee09bc13589c10f1e34b44f689b905fa3b42696c99b134e09fc35b841304d631bc7218c7913a6267c32b873d25e234b494b4ddfa9ae377c4de54d7937a266c92486b7082609bc135912f1332269c4ea899f13822724400878f0ba651dc4e9873b127625b432b83a32d6d51de137826b28ed3c56305826b0c2209b4764829b052e3c7cb2a8f14a493263476bc2f7139d377e137826b04da0f7c1ee87ef29f1265e11b8422932b096c924498d93360b2c17c8995139a266c209826f003609ac1368015103626344cb89a713aa264c4c7880301c609540cb80831bbe3b5c4de827f02f6376c6ec83bd1382472cb7a89cb2b2e268276bc61704de182c30a826b0c2244bc4e48ed72a9e51de1d683869daf05f440183a30e76535c97087b12ae5377e4cd826f04d6377c723827f053619d44de89d3225e4fe44e4499984de09aca3b49979326269c40d8063131d2646135826d05323b224c7c99b0c2e09bc305861504d618444ea955104c2240c721842313a61cd44dc83ab0e1a26f413f8ed7064e3bca4c6c6170c16185430889d5132e26344d380672b19263600a801b010e182c3088991133226344818e430cfa263c7234997932a27344ea88031336185c30586150c22264cac680e304aa143c0868851125a4c1a4cac99b0596437c17c498f84de09b44ca83eb07de265cb7a898eacab0eb433c519584c244b2812d6652cd5391e13596f12c4d390e13796da98df09bc1d98e4693e726e44e083e9134127b64dc89d507d627024f5c18900e52796392855a936f202435a919524a1266e4d389b705e6266a4f1d0251c85278640686e6933b204cb61499b933627844ce826b082a58549a989ea93c3439c4db972b13da278c4f084fb13c927b687389b72e5631bc4f684ef13e531be87389b72e5659524cec9b705e2006c1358015133a585404189eb120631e24f5c9eb04d631bcb304e478e5a0d6a637c26b2cb927ae135864d054a59824cec99d13d60eb463c49eb803609ac4ce801524a60eac041499d939e2674b9783b718f126764db8c6f04d6006c00a808324a631e41d99730933726dc72389cf1336267463789eb2e5e31e41d98903075a5cc600d8015010609bc4c989c1137226f44cf82fd00c637d2b97c26f003609ac00a9253010606cc1d883b72e5e195c7ac8eb7065a26e2b97c6170c161854308954e93d7185c137801b0c1618541358611002a585404189031b8a19e4b30954f073226f24cece47139e266c20a972e9337439c4db972b13d6266c4ce49eba1ce26dcb95851309fe27aab97c01b04d60054b0a972d8856021a4cdc4fb1335391e17889b6931b019c034898c98df09bc13683dd07be08fc3f88c6e9b7f391c6df572b81fa1b346374fbb8cea42ba7a4cfbb065e3d22b94c26f02c210141ac572784de5c960b4835cae230bdc33c51cb83be5c42133c26723955c8e36382ee82bf097c0af92132e434c5c061811cab330e94b5448bd8496487c2d088bd125e5c0aa48c7ef0fd20fe4acc83e0921710ec473890b09b61f84a48431386260f92b8fd1d301924932b8ec80728f55c6e39e817b10c622c44b681a129ee1d9c97dc13f25f5) (ReplayFast.packedGroup 6 0x4003814c90f321e42224527824e149a446c6110c1619f243bc6110c7e18f402d80228fcb1e5c3e446678f1a164c49c89272e05057e3fa87eb0efd054e0a9815e8ccb031408e46158b3a547a2fbc25100ca467c16d44df911a57021e1c6670bee1992158c6412d290a0682f93c484e31eb42fc410580624d5a00ac10500d6006c1358015050209c44c984150786274c158899f01060e5c76643c384e2264c4dc806b080a268400f801501a210541408105003609ac1cc8e3f0172271476e81032e5a3772158c271132626e4035899b059610144d0824d07f227040e3840713aa038c20d8415083a0be414081050826272c4e485d3030220cc43b8927113e25bc35785f5139a471c287899d138509c64dc8281020a01ac1f3899b0826185c30586150c2209c44e082b1071e0e5c1cc955113a6097c6ef84df083a0bdc4d089d5139e1e3c35b88010786272c4e485d30e8a1f94451919b138e46f473d89cd0fea1a044e284911b5d39ee035860b0c221e143c0867b06ae02040de49cb8e9650741ab8780878727544e7880113361adc4d0825f13820b2c30b8021003e18544e587a503c20f0c4e485db0e9606244f587fb225650cca7094468787166c2e887452ac21c14b9342b1820a26e413889c10502266c035841d080e105417b89d5139e0ac43c786b710020f0c4e4874b1c8f1cb43c049b9850226e41c8810500d609bc135826d082a3b3c19682fd065e39ec4e08ee523965bd41fe89cb134227542a489bd8b363b82140c10504de006c1358015137a0a044dc8ee71b8a0e1c4cf839d05620bdc4c980831d990a0613589bd020a01ac00d80151c8e3bb414089d307460ac417b899301061054766c0631bb90ac64e9810500d609ac4e78c790cae1054771427187f201aa082c10504e201ac20389d484e30ac4082899b04fe0bdc76682711c8d3bc64098fba9c8f185c30586150c2226f4776955084e30ac4138806b07ce006c00a81970746020c723867513a53b3615882f7020a266c13f806b07ce09bc00d826b002a10144de8993134244bc7768281049a27244cf808313a6018c72387ff0c9a41e24c5c5d30e76460c16b42b1820a266c13f806b04de09ac4de8ee7139e44bc7768281080a27244cf89d318f2268412583a3100a195cb16907884e304144cd827f0c1618441588105133609fc138826b2ca23b9cb1342b18cfa26f4140c26f04d60ea41c342719dda26f20fbc29b1ff90416082899b04fe09bc00d826b002a26f44dc8ee71b8a0e1c4cf96f303ee0bdc041962083ef266c13f89bd1d9a2704135826f070e274c6e2899f225e27244c5828104da273c63c8657100a3c6c7a08e5326ba0ac40488270820b266c13f806b137a3c5420a806b137209ac13786170036182c00f80151b8a0e1c4cf8ef10106264c06888d100c6041439a81f69e2b01ac135826f133609fc4de801f002a3b9c1c38ef1080a0342778c60b04d6184408b97112c4d3bb6137826b074e371276bc2f70cf53b364cd82cb04de09ac308826d1dad37ce7668df29dcf10540354ed7870a560411e87ef07c93b46040935092e3093c4b84ec98b2e423a73ec73d2df539e61f394a69c87205ca974db3900a36ca720c253209537b63cb95ee948740845214815902a1b826efc3b12e510c4e0eb83129aeb04dc6ba4ddb805e23ba6ecc3ab2101371e31096e09b230614b6c44df902e137a3ecc0a30fb1316e0c58c5a9b1316b4ab8405380a63642696c0531b1103e6165899b01f102f601680bc98df093c8aa4971900625c24f9c24f2a39266612994fa9323094c9e4498d8b5a45ea482ccbf203d2106b0988a88daf118c88d46bb87de55f21e1c5d32a050f062348840877f1ad436b436788224b12198c80725d50c06287920285af092c83942cd8736492a157c3a1066109ce03586170c160d4c3bc8734820b1024035c9a7131a09cc08282f7132617044e682af138a14240358dde855f09cc4f9806b020a26344cd841304de09ac2e48991078249042e881cd05ae264c0718255055e02c416689c70d7613f49289247109a05d486788b9071a25bc482836713790b36157810504e60b5c4c9898d0b9220343e687f10782185c30586150c2242bc166850f2b1a0bfe264847109c50b3613982d713260f0412a806b04d637b477442af931a0b34082427384e6273c4f9806b133609bc135826d134e09fc7648ed107860bf44dc8c6f1a5a20144e94273939e2634082955d071e20444f9806b133609bc13589bd225e32e44cc959918f20efc15882af134e262c4e489d3133e26e440286571dde3d2c9ae828104e309cc138830105fe371a1dfc06b04da3c7216bc10524ea2632035c06b077e2712035c105131a01ac2e089cd05ae141c76b43bf820a263493a82d680d70b5c082898d24ea01aa166c5c9242d01ae4e28ddb04de09b44c6915313820b5c08081051336104c00f826b0b8227342e788091bb20efc1de8ed31eb60b343128e891c9e42cc6fa804300d6094c8b985eb139224cc8978d6913793766082898d1bb209b41358ecb003e42cc6f78299134d376e76b82d69bb3171c90b4daf81e641824c8c98d101a041484489ca878304142df89cc85af264c4d38105131a0b5c40690892aba27cc6d78991133609fc137826b13a6272c2e881cd07825a044dc82fd067a058c73c43c19336)) (q (ReplayFast.packedGroup 6 0x6cc0454abf978a164c5e547e38bb2176c68190db1a96344a1b3c36709a635fa1b3c5d90bba325c636400786ce001c48d8d72891b123400587e292eb189c197962486cf0d9c3afcdad0c4a1fb43f9858f0f8e36c4113842b084a17642ee87ad1a56345c31b85411b321bac3af8b15044e12ac64b895f1a721a2c41a475f844e10ac2eb85db0bba333465b875f18f50d9e1b386250c4e36ea1b3cdb1044e10ac1a18031000e089c2558dad0f5a0d9c4ba87170c021d6c33f86d10d460a16142894e86cf0d0c0188967050b221c13d4007844e12ac2c787f30fda36a469586210536001c01887c71b620d9c1428d330f62048c2e64285844e10ac018829b09560d0c13c8883110225448568367050a180437585cd0f5a1c5c35186550daa30cc6ad83451a8117362ed85d91a92436c6cf436780620a6c1a1827911062544376828592ea36b2003cda90c4234ac003829b1b6e345c1f3858f19461fcc3f6858f07ce1f2c11384ab0ff2175c2ec842b099215043738db102462cbc9798d9282470cfc13a88831102254485681218e2a180487940079b5218846d4858f0bb608ec12085dd0536001c67e81e503d204fc10b8123024233c422d8d79157e10ec5604123844e10ac55d412188d63652003c38f000e33da05ec58f0a99001e6d4829b129a089c255858f0bae176c11d82410b9a07940f4802f027e0d0c10b908304f2001c092812310fa2214441904510ba21244a89057050a001405e841301c609441b3812116324f6c38b4ca99496362a564c6550cb22b22651c7b1182d327e6808d72991f3554676819b1a2d2c1e018922c960b36c46a2862700620494376939e957b1eb43d88d6a94db1cec402905c89771fcc3f693e6844f12ec1138d208bc32af46d842278976163c3f987ed0bb2089c6478c9f160a29b4654918b198a2c1c0a287c704a61c143928cf3194617841d0938099e71c143928d111945331625d8c8f0b2a2b5a654cc8f193e163c9f04a6da7d229b264ecd61067e36c264bcd7f0ada366264ac16f27c5323e2ec84bb198a3682198c71f0c31089e1988163044e1fe412287ed047606e49a986e6991b2e1c2c98b7e97f3005c0434331866212ec56b4b0d8c9a1b9a198c5d9097642ea113c4bb0bb2089c85d8d20844f089c1984b038b1e4faa55ec32f1a89089e2eb84bb17f6089c09f84bb0b1e1fcc3f685db0bb2177455e8b0d10122c0c6468c8f153e164c1298c97081255743e58837071e1c149c08c94961b2af4113813f0976163c3f987ed0bae176c2ec85dd2222327455284092aba094c3e588371b160e3c3828ca90bc24e02581c4fb1b152af60b18226866312ec2eb85d916062c246c28d8a844f12ec2c787f30fda08ec12085d917f2085c5818c9f230636146798b0b0d6a20243e385d909762c1c5828c9f0b9a1c14398872523162c3439d8abd0662505c96f856f044e500255ec39f1579344612983a1282d33ce2c7824104762fe410b91830bb212ec5818d851a2207a46794c9f8976175c2ec8b0f1956327c2cd8b08961f32945878593160d34462c7824104762fe410b8b03097617646889183897634862eb8bfa97f312ec2eb8bfb1a4233145fc84bb0bb22c0c688cd851a2133163f9858f198934865fc91831a412fe62ec84bb0b1e175c1208bf927de467c8e58c8b1956327c2cd8b0923e64f8c61c51f3865a35228e5c5d90976163c5fc919f1b4132962ca85a11949470e61b8c3ca33f1fcc3f687c727e633149cb4d43865a35125fccbf90bb2177486b8d7e97f3350c25d85d90ada2fe26a1cd9f23061fcc3f6858f0f9a1f1c6628ee5272e462c1fe8551065a350a8c5c4bb0bae17649fa51838976175c2ec8c8b1b432fe42c98c009a970d0c6d04d039a96348c1978d029a970d0c1968d4a9b0b13ec585859519412c0e25d85d70bb217746478c910b2a2c0a6aec1eb1ab935ee0218045280533ee8398c4c962f003c9cd44bb89762c5c25c84b31af52c5e6c284ad1b2512ee2ec85dd21ae2c5c67d84bb1b252c5e25c84bf19e52c1658b8b0491f7164447d517b8fea1fac36486c522b71c743c05155900648228a9c7452a25178e8fe84ef122a249c2f1498d83aa10cc4c64997874a5244ad083890fce265a897c3b32c651cae019926c8e3b1cac38e8618a237206c37c4c8988563222847c6ed0c461ebc345871512c2415445282b6a11303dc07d92c2a1030c7c18d8345279526764ce818d0ac5077e0ef87a327960f84056821f11e930de61b8c390b2e311a839caed0b36311a72ac6b70c29392e72a832f1c953a1e1a18e868b671e5c2d9505f8e961e026b8c3951ae1412e12b91c102c65b7281cc8090dbd3a6679d832d1d31408612685a323e526be00a89aea03f05ec0be84de9f7700544d34f1f802a26d2474c8e91d913c6e81d81b89e2b015ca224eed8ce619b430c4ee590224f7a771d271042d3b3692682169cf7129c34987cc9c7f09f4899863f0295377e1bc87589bbb096c408840903aa40e42db915a93db0e9c92e49d58b861f3a4e9c0c928d5273e12b823d042a273606180c9207527262d881d513d9271e29492bf0b5e55d24e2d49909ce5b324e0c1c9049e15da4dcc51304aa462a4cfc4ff297126762b0929f0e9e0c6a44fc1d5113d264e26490b721ae1e7c051803b2362035486a889f8b6208942a08fca8003) (q (ReplayFast.packedGroup 6 0x2f40db8007027a36a4a058bc902de06dc09e8da9044e175c2ec842b0332294205ec14d032e04f46d48007044e345c416814b017a4fbc6d882f508563514219833b024a1bb430d8961114a0c0c1b28d0f1a55052e003814d027a345c41682f5029636a414f803108b60cc20a6c007048e091411d82411aaa053467280070fee091409e814d029609f41c58da90536188498e8337267a221408f885d27e650441b386f70975053600382270b1e08ec120842b029a116c0f285cd1a9a1bbc0038227085604f43fc87ed0bae17746a786e71239173609e81e51a2e053422d8da90c420a9419b8dc7267e4cf44428883024e21744a8800503c61f8c3b087170f5a17320f2c2270856053422d813d0fee001c3f6877f1b52502c0f28bc902d2066454e41e5827a04fc0f2882d06720ccc3f18cfd041a35b2416c0070fe7091c122823b048235520a6c14d19d91f8e113842b027a36a42c787f30fda35e46ca87c708ca2262377c2171a9e04f46d484650ddd053609e814d1b52345c2a58621036e01740038247048a175c11d82410bb206fca058aaf156635546d885930672591c69841b7827a001c3f687f70f0905360db8d9927de08ec1228007005204f46d48247048235146aa8125064a053442e89650a7e36c43769394836f017409f813d1b52147c05e814b05421f8c64b8b150476091402e8007036e04f46d487f90fda4fb46b984691b5a1b9c6c586d515351f8e0038245047604fc0db85d914ed1d7e83985a10b262baa200c4011a5d12ee697811f28220d3418d43679a5e00140938d5c827b089c2158007048e091411d82411aaa04f44ec8d731a560d9c6d68d17066e00c414b8047084a001c2ed85d90c4a582443e8885208a2174ae083651a8a436c6cc81272106053440f81e303d20bd4047945b19ed10fe453887c86cf04fc09e89d91ae6152c3af42f5848e091411d8241191d04f631f862b0cf609f409e82f50bc2500a17ac04d23c200dc17a413d8c5645443fb80070fda1e043969319048e09142eb823b04821764ade813d1aaa0cdc68b413d8c56454400387ed0fee4cea003c13d000e09f4a01413d844e10ac09e4171806a05ca09ec171000e10fc09f939309760d9c6d481e516321f8c09f81e5000e12ec2c787f30fda327467b820d02791f8e2c787f30fda175c2ec95bd185e30b43e5859519ee08345734367800e12ec21f939302e2175c2ec8b0306ce56f42f0c7e319d90d9e003843f272633b42f083670fc7119c6c543678bba17640038371087e40c4309863f275a005c254854106ce362a2f0c0070976178237ec62b22a112ee13e86fd029510fe21f8da9000e089c21891510eb61de42c7854d0a3e1f8c9f78d17105a2c1221fc4bb000e09f42c7843f0a9a2af428f93ef1b6233b46a289750fc64cd469844bb82e2001c13e82270b1e1fcc3f685d70476176425d814b0a9a2bd428f87e30f8e56f257ac23b044e001c25d940f1b511bf6314877922a112ee8cc84330862343ca91915082e3001c0b884bb162a1bf455ecdb10f5a36b237ec27d0fe61fb471f814b0e6619f225dc72d02e212ec1a88abc89771cb40b887a709762c1a0b8c58f0fe61fb40b883530f8e1bf24b3c63f0cf51bf6113817106a20d4c218843308560d1419080071a2e1bf48a88da91b6235144ba812512ca259c42e88871a5e34c40cb8d0f19d91bf60b883510977345c3ad822706a610c4219842b068a0c840038b0503c62bd20b8c2270b1e08ec12084bb1ac205c409f81eb04321bf42158b0082e3345c0b781710b1e12ec0038227085610c457ac89915ea362a58cc46919d92c1e2c785db0bb256ec1af46fd8bb6177437e8b1c95eb119c2328ced1b52343c31f83b50cf92af62c78abd182d22561de88948ddf163c3f987ed027b1f1c44c40078dde2c5409e8da9000e152c29f8d1713b235cc2c7823b0482362c1b393f119ee085cb1c49d98bb6177422c482d83d636da377c007027a36a458a82270956152c29f891b1a56345c6cc8d73008e00c421481270dde35fc4af93f11a7233dc04881e927a51bbe48d8d7308f615b437785db0bb217745c4843b17211bbe113858f0bae17642ee829919da133c6c58117148d04f658a813d0333362c2358465163104f60038b2f027e2c541c782270b1e175c11d82410bb2177409e834903321bbc616814515f2085c0668a471b151bbe29f8031087e0a6c19893ed192d06660038b15165e04fc21f829b048a08ec377819908b606e453a46ef8bb22dca0ccc007071e2c54597813d05f614fc018843f053606646b785cd2716361a198cd731b5a4e2c6c541998852001c1c78b15165e04f437b8227086209bc3fc864d0fee192c30c86830062188421f829b129a0664290893510fa09da0ccc5db16e104f621f813d15ea351209ec53f044e10c4219843f0e0a04f422d93ed0c4225342eb85db0bb217746a18ced192e2c1c0cc961118fa31b463b84fd282d04f6a0880310c4210fc14d894d0c9a1fe43fb864b1a8636646a2813d105a420c21486ef003621f40f1893511321a0c198413da8220914120813f027a00c4310829b0bae17646a18d991ae620b48418429008e21f44ec881f011e008a597cce5000d2c6664f8cec94a329446404ac38b262b0a58ac42b044d22662eb85d92e2e22642ca859316012afe55f8bc29583) (ReplayFast.packedGroup 6 0x309c61f8b1104fe0e444de4a4d949a31d466184f914cd31d628795b8949b293463a84fd191130466088d3125ce3f1477e96691f0534c65e98b451806001c5d74c1198222fcc6048bb5183a23ac5ec4d2b88ee240c0454d2388ee022c671804b0c5619fc33d863b296a0984680854b037534861ed82c89a2f1a2421386230dd6425485c4d138f2e07824edc8e30cf924de4ed85da8adb024c17a448d8c461a24213856d0dd624dc30188dd20a21232682c1271d25338e23b89dd05ee338a681d317004614dc0628ce5883212640574ce3806e11dc0448ce30cfe339431d8d01876e339a67fc81b11c533f69fe834319d70cb47b34ce599ca338c31d863f0c72184423b89dd006e022412f947926a6152c2a2929d05ee19fc6da87790376060c675903a99ef3a6419b83231d1533ce24c858699d7183c18d91ad018a023c08084ab19d633b464b8cf31d020a5c74d4cf3865a0cdc79e4ced9d660cb47aa4c2b986230ac27d8c2e99cb11dc4ee8ce50e5a33c2675cceb19da0bd472f96691c8933c617b867e99db3f44b348f0890f71a2c43d4ceb9ca20bd47c84ce588ee00dc67180890c76339433f96b519cf205c3c04ce588ee00dc04483b119c923e63d78fe71cde23e47fa4af98b42164c57c482583b62092672c47713ba00dc671808902d218ec31f860f04be44a40dd818311b20d741b083cd063d338e23b89dd0c563b5a666c7810e8e0c6a64dcc9b1f6e39845df4c9d8c5611dc2d38037193931eeb65807318f52e2ead584f90a1e2e2a665c5c326a531de01c81a9035e259463b80d303f21fca662c0ab094d32ee5e28bb71cfa2eea65bd317023932ce0c38248995350dc23494e29947094c03491f682cb05540b280f8993f097c0788248993b22a4b444c97992e32745078b751152517a64ec50d09ee28544548b8a992f2ddc5cd8a1709ea22a45c64c8f8d2e09b431d96bd1b06451a640c51b2a890e9e1d39130932f0c1c1fc899691e714a44794c7d8a5216b498d4c7b8c5611dc33e4c779f76259401c921301a531b60c481ba985b03e41774c1785ba02b25c8c05500a209225c4c23f21aa40ac36284e893fb13ec4fe4b2f809601dc3f6c0490fd92c9608d8248963b0f54124492189e2248258cc03514a12c5640283990cae4a448388764961f1e641fe87ca960f201ca719075286d2c16054824896071d34a864af58cae0e8c3b44ae78f1e0fb42af4abd81ca1ad48cb4ab384b6074c1fd8214955f2fbc5f286a117e5129625284a30d261622322c249249a294222ec7f50c8a36bc22e40018002446a54fc0011e292a76000926c8e57000439542b180020ac254dc0011dc529de000933694a30004a444a4f80025a724f8c00119d527660008d3a931300046be448f8002123a4c3c00113e10456000811493070004a1a4965800256b237cc0010df1257e00096c4833b00040ce494d8002469a4a4c0012da120e60008838923b00048b5491b800250fa471c00128a523660009100914f0004919489980024b3a416c001129104d600081348ff7000493847f9800249ba3fbc00124691fce000915685db000417647ed8002261a3cac0010f291f8e00091328eff00044c1473f8002439238bc00121d51c4e000907c8ddf000446c461b800241b22f0c00120c5177600089888bb700043fd4249800209222ecc1c70f1e072a2ebc257289a06ea2abc0010df251fa205c40b2ce9148601a8cfe89775af43c0445b800207e4a444247964a2c3a0a8c5210e7e155a003c27f02a100060038da5000213342638246827b332c27b8cb2800300049a98da9129a1fe43f686e708b604f400385d90bba459c6d88d731b3236b46c584250dd61b549278d7f12be4fc42508d3919ee1a0c25d45cda69a238a05dc1e7017512ee65d894527610bd68bf802f269908ee30786090cf506661d98780817b1a2c389400199da04f411d82a300560e3c05e80071b4a36c40cc862704f222142a3885d05ea345c000931e848f02f46d68d7f19ee23e46c5424585e2449a11dc7f3017a001c6d282470bb608ec2ee8ced033212ec6c582450202047426693f10a8a35fc2168db10c4e5844695940322c2134c23c85e1017a177461a83b305ee3732122cd8b19da00ac05e80071b4a17642ee85cd048a33dc08185d71afe131c2518dad011e02fc9a2917e8baf02f447c8dac848b33b401580bd000e36949f8854522ce35fc6d88d99084e189c3758dad19c60914a018d730532246c13c8da910fa253449a4245848a08ec0038da50a8e06e49f88d7f099a33b46c585cd0bae17742698a9f149e018ca2b45cd8b9a33dc9f88d7f0bc312bc6d645cd897a36b225dcd8b19da066425d8da9000e3694123823b0b9a0c0c08e45cd817a001c6d285d70bba290c6d68303098e33dc47c8d7e897702f42eb85dd129a35ec1538d310c42208443f8101209a19843688ca88333118c25d81991b5112ee23189d90bc235ca1b3c80706cb0724a2c433b8c1219e2198c2f3224d0c0e26694508483133483d422780560a6467341e58dd632ea0dbca8f055e2f5205ec1b7082a02f20dbc13d193901be0158043053201ba05ec0bd027a35641a180071b4a151c682414d803a0b1a0a5c00f251904f600385451b4902f60038da5017a151419b83391a4502f600385471b49001e05e854b000e20b419c8db0800f)))) (q (q (ReplayFast.packedGroup 6 0xc7a5acc3e303ae0f4c1ef438da07a008c124813707192d5e20c8cc496a337fc1538f949643033412c8cc123a6047448d8b20958b168c5624b4d96aa2d445ab8b5b169a44ec5ac45a9806e16a274ac18d1d2941c6406906d8dce1fc4b17446180ae062423050638fd24eea7eac4c9216d38c61a693b89c1f53347188fd508d6383a718c46508ce38c2736ce6d2c15417626494509a4f00ec693505785460ce4b065043a076008c2f081ba9b6f36dc7e85007907a151c2674fd79982590a7e2c02d188a32727dfc2a31c3936b61ea8dac9eeb0b046a089d89ea306243ac4f438c761d6278ac80d0f913b8e4af88a706bd3aee19b83391d750f3e1e783889dc30f3c8ae4ed7848608e40dd4ea18d32186274ac52d0ac51e863d0879d1dd93a4e47190929cdf45449864e6d807206f272fc8050ed5391640387ff19bd38fe0518698964303b49534aff95fe16842c98b209b771fd43f587809ad7176c3778d6a8a371a6428d4db788ce38a26d8d6bd0ef905e606181789b271a546c94dad849236a609983d28f471e8ca564da59afa25226d0c8172509367e4b280d89b331af424d95889a83005c6a04d95828a07c26c9c3d10585362e24a90609b0f205c5814d85953e117a6c0cb91051935fe3f783cd0719067611c95350c1a06726bec7ef079a0e226bdc81d230d350e6a18ea09af31d341d495f49ae7202c4a44d6f8b424fea6b6c7e30525267610f899c9ad71e7430c4d619b021d4c30c4ae98b422ba26aec22d2ba9356e1ca92f68bc716742f1415f8e46057a3a8c31507ca1e8430c43cf8eaa1d4430c42b98596266c15c83cf207609222c5c4190b15356601d90429aab184c18f4d4ba1a2352a365c2cb13361b2c3638d4f893654426a6c6930bb5352e2848a5c9a9315142ad4d45aab252726a1c32d1e851dde3b887770bb5350600e81949a77176c1f288a70eb134e645390309a673dc47d98d318ec23eda671cce30fde57d2695c0a12e320b02691c06b101a59e43e44d05813e5532671c7271997202c3e44cbb8526493481e8248993749341124c8f847e08e410c4c89841608041244c7b9eea0d0c74a4987930e3eb263ad6bd0e2d31660da81ad12c9315e0da8c4f835a0922621c96501a930ce08c81110491072e0e4878d039530be0249504946b10ac51a4c2ba22a4de257bc5510632062c57b4c278f261f1a164c79b0591298681d90a28daf1b5c5304c2588321622560c50d158130463cd858496df04cc0ca4af7ae0a0e2c31d8676958313d462c4a4f8f661ec480046d78dae293c5f346d78dae13e46014a61aa6e28b2527c4fd17d929363138031279d291e5a28b3716762cfc5a088eb166509c6853827094830ce43d68858946b20545254945a07e158a25dc49b097523e605580a7107116e67fa832f1ea900b69a9802d0b5a338c00c80170b8a25140f09479098e16e426685470a72332c2a2862b08ee006c01f88f8930f0d0c75248f9930e189451a88f91d663fa47318fd9024e10a49134a35ad1e33f41e58a039d4e0d0c7db48f991f226f41fc832906c20d7c18783d90d321cfc30c8cff0cfd26f65dd8bc509ea2efa47cc3d5079e0d7c47c8c43186613d462649879d8240547368fe5200e049c21386270686489a4a2cce308ee1fcc08d8261011523e647c8c9a90f73fd47598fe91cc634147f943d3914e0c6a016cce3005a046c1e987f2905713dc27a8cde8b0313dc58844a9985612a427b9448895330ac620850d187d0f4e315847707a619ec306867f005a338c08b801726a6133c25485830aaf205c47144978b060b221e9c2f700590ca6371958685931a4c254402d99c6012c024947908ee022c69186e50dc60f4c56081b518f600b42a683290ee6125c1648556892f11dc04583d3036a00dc4a643298c5611dc671808b1a461b9437183d3036a2b04016854d28f2012c63d8019006e19f46c1863b0a6e2534164c5812d6500b6a3c8ce3009611dc04583d318f606d45608d230dc61b9402680490032005c01f93530c5600dc3bc867d2d9218ec24b82c9005a261c659402d8c561de433e862f2d92360c29f882b082a00b2164d6c913b60b241ed894c805b505436889bd09563e9419484c9095215ac0164329928a0ca47968f211e5221ec74249459ea23a2c7ab8f5b10f700c49c34329877a0ca47ef8fd70c4a21ea194c3bd0d1a026c884832920aa3ae475a89450f6617e24dec321063633b2415c62b0ef25b246c1853f0dca40744158731063610543e68797148e12a47df9215137a5104b5649bd9792246665d8a1c90570ec439a4497809a012400b82ef091e25341ed82c687a711dc67180370c56125c33e96c91b06348c372804b0092005c9a988e30116293c26784a90f2e022c1308423129a520c1e984cf0b061e92016cfe91cc63acc7aa8f270852049c9d18091005a20aa24bc4770116338c0258497213d21c650784fd16dd125e23b808b19c601346da947913d6348c37186e5203a012400c801b002e4d4c255862b027e152c0b48163035e1e048a696bd0ff6070c69583e728b6133c23d8c8f092e0bbc6088a47149a26f44388b75185e313c6129717072209fc77048718b26473c48c88712bf22bdc27e8a02937b1e345c589bd0a1e13d42c98a0512b647b4a0d49bd937a296c5208a3b14c228d421d827f07223b6a4dec4f918ae) (q (ReplayFast.packedGroup 6 0x551c33f8f8e941b28345ad8a730a1e019470b53eb8a1a4fa635b920aa7cf4f4c64953e18a1e385a9efc3391c55324e64996f315220e7c53e53d3a7a637f42ad95e327be0bdc8c053df8012155e2ab867aa7b718f433d53d3abc636ec9e4c81712924f249e7d3cf073a0e4453f53cf94e20e4c59b53c994fa2cd49ddc397176d4ed640d9422a7673dc419f8f92a76330c418e539f81ae4e6e40b9422a72b4c6c10f8922a703099440b84229477142c2838a3aa6ef50c427143df8f420f7a7afc125024e3d7a9bacf61065a3af29b5ca99028a16027b2cfb526d63eca7a2cec1065a3d92752cf45065a3a929b5c6d51f4907de0fb8f00a6af0cfcaee52eb8a16577a52fd2eb14be299c27f8cc294bf13ec2898a5ea68b00d410381fd15390c4e3d1831309421fc44544d999fee0a6c77e431387ca0c4c6cc53379cd60bd617a90109e073c0c14d8ffe987f141c2788c3ea65705bc173531f8c1a44d4b914e7f9cfe0a6c75b531d8a0e2d6a97ed3b509cd15ce0e48572965f08f459752f7983213d4602529593f6144c94a475183ae1d4297ac0d92dce0882104c0d91a82367a0ffc20903fe09228b7c60522dd4bce18e897f13054bae5348cdf09fa331a973d497072e2f5a947c4ef1809462e6188022a1a32cec5f8865717dd3d0674f832d1e81426e61d84a09dab571c618c137026609225aecbc916ba2d4c32b8c3096bb196c5ae4d4d9876129a649cb49293629c2347c68f0d261cfc6644c4b9022462a61dc68f1a99295634786c91a9d294e52a8a52955756c484d4a99ac6e2a6455584f515612e0e0a281a294ab434452a84fd1925149629285090a0e285a5bdcb7b170613fc5084ac9997e2b2261acc35187613ec61c4a39a97a4a3c51c84fb14753106a03862127652a9662584ef18812a8e2d48c9c93ff446467749fd929235b24fdc9ff13fa27ea4fcc9f9154a144c5514a37987628dc2898c389c7b38f47448ed4a59f3e9c73281e71d69426e84d85daa58b39a40f38ebc994f1d548f04c918c1a181c33d4a5394a6324427f8ca6a54f1fbc3f3877ca52f2ff4b898bfa8aa7154c9ba528da76a248c9ba4c699d66398c0f38fa4964f13a457dc7f50fe21c0ca1845539246154a564d5f718d10cee307833a8b034bd457d8581164d28265048ab4958f2b24596865b158d28265a28b4b12e22ce24cfcb13141213f4593490da9764ddca5d899f12194a1ea1884e8a5032e0c508851317013d2e87f87e29d532ff459e865717fd3a3e754833d064e3a3a754cf4b065a3aa2434cc0117f62ef456b886917b9423e5678bcb07da2ee2597c23704292bfe2ef8afe962b005c59749cb8e8a2c5205dc33d017527062ca89c086570cac84749b789f626da411c3b51395045604e811485cf01ac411419d85ce0672652c59f1949273e03589ce8ccb03b4332527589ee53a2908c6ff242139164028e44a10f093c84348f38f3e23ca64ecc9d005933ce37b941483bb077467943a7830e0e9a587c811161d46e627f91b8998b1bfc66248fd88ea23f20c6c18d26d51ed640087b4a4e71744940486189de218208ac0170229469640291a488db14342364d678822359a6d5c59f1b5549c63ab94b2997b0fb465e526f84ae5a4a936c06b24e54386ab390e0a1a701ac869525daa2e2e02751c33d067e3a8a866c01121992fde5ff8bfb144a2fdc5fa825509fa574a8fdd3cb21b53a867dd8ea0a2b7029405488389d773aec9954bf980222fe26cac24b1b2933d60e392ba91574e8c4558cf4879f0f3c13583849cdf39bc33e48ad915a1a9282dc60d002e0a424dad56723f523ae73690c511d6266a4d9c0691bf926c6334881320b6456a4d6c06b262d26ae5aa8b8716c62dac2b48b8482ab05540dd48eb936a26b44d589b111d626ca186c30d07b9493ea20924b9d4e0cb47a352498ffe1c343b252358e5e374a919c6130d2a3d0c2ed4565a07e1592916c2590b62086a750cdd31d4115b625b856c9e2b59c478a52279006575c2f4521793d60624a3c81bea32f465c60d4d619ac2176a90ad6710e7d25c61f68970993f46bc12f8b91193e0a42774cee90532380a909c6c30c8548461e68318894702ac25152099ad60c7a901cb91052147f63388618a3e71ebc70f51ed8186032401151e9978a2f24a408a7c9a1b560c5e24baf98362a345e98c1d17da34345d751cb84fe2eda8d6cbd304fe2eba8d3c1f923a5467e382967ca32f301c2778bfea3171e5c2ed4e01822e38025e8cbd1034105660ac816b0045460eb20916b854e57928b3d67b0f91458694386e69ddf38147d9846b1f493b6676c82a5052e3bba28dc7ef0a35455e01d84cd1a0944ee0eb9314a2673e9470284671f3544c665994a51b89446e7288f91222b12f47c0511190264d7c37351099f1e0a9c6fe5101a93211e22e6c02f0b9943ce15182971bc54396ad990e4a1d71f8c14750e5a3d2374a86ac0ed01de4b0a85bceb31fe63fbcb038fd88ddf183430987590ddd3dce21392fc926f204c3718773126d118623c84610371366605580229907204c33a86e716031afc6cc4af9ae2e2be4580859519050b26148801705913b6676c829b1ee5429e035821b043a00d492650a38832161a84ac23d015e40f2849d24d13e1420e035971f043141f606180c907192b162ce8ac4a0eb5b9c7365073998206e2662c3d9026e) (ReplayFast.packedGroup 6 0x29c45a284631f76193401f832108e22fdc0808103167e3c441df843f1c2d2fde17c8a0b27be0b2c70b8ff31f863bec77a805f0c4a57aa21fd60f1df50abe21f82af1bed25de5ff83a315090abe01f843f0dca0bdc157864d05e64eecb54912723ba265c92b897716922d145388b4114162ccc55a8b39167e201c20980e3038e13f48b9497788562fdc4bb83a31462465c0318e1697ef3e447c08bf7097a3942583cc1b1bf628c24bbca8d152227d45438807191510fe157803f21e62d145a0897721e62d1c5388b4908c600fc190862b08e2557c68c8e171fe63f0c77d843f2c1d25de8798a7102fa2d2440382530b9e193419082f70dca1b8c5058977087210fc27e8509167e2cf496584e909c6124459980dd16865aa42099597156910fe8798f811c2e3fcc77d839b00be189421f827a92ef0bdc5058a7102fa2d249ae94f3292e243c17996a9132e2ccc55a8b390826038ca8c42af855e25dc9f782f31bed25de231864d007e0c8487994d316922d145388b37100e525ca3d8977160e3e444b9960f125e5a7c6ff8b46a7cf13a407d91dc855f0abc01f52e7a5ce2a441cc8a7ea7bf0be49e9d2cb12194f264718618a1e743ccb10534b84ca0472884c6cd26952d865b08a7494e744241528a72a7771b9417b82f32d5203a48ee53a1a3ba11e29a5c0fd05dd2d865b0839b16f145ee21580d698ab0e5c62a505b85ba34f44cb82c320b60b02887c36106ba0fe49aa4d3d85ba34f27c9c01703c22e42673d2cb05f12246618831e870f028406c42ff8e62170c20387ce855f1d2c3968ce6820745ec454403f870e00fc15782f7192637f444891090dc63e047678f9300c6040c27e85091ca22a1c17f8a849f27324c8848f812c420bdc7c98a27085654527c9c66b24ae0a4423892ca9d9f2a340318a2c912300fc6498dfd055e0bdc368838708c62d145058dff1f1e2244310887f209a4e243308f790c663b7ca4c8dfd1f02040c27e85091ca22cfc59e84c909cd37fe17b8a0b1f02040c27e85091ca22cfc59e86e305fd37ee27e8c0699170a8ca044af79f0a0a9c6fd4447867e3dba157c03f19260abc5388a91151e195c0048af71f1d0abe01f8c93055e111c8848b46888f0abc01f8c93070e37f47c7910911222d2459a8b4510fa23246458b41088e3de42258f111f01322e402817d08562cf4283949306863442157c03f19260abc6458b46855f00fc649838708c6322c1574df78c563732157c64d16922cd45a28253001248acaaf8dcd0c7a3b7c7bc8d19055e574c26f4d19968a3c4428988a91415322e0048af79b9a58822eec1110bb91bc61fe934a807f0e1c231875b007e4d7c88993c91f1e37f444886f110fe3de482694071dbe347481a49a786460ce47b347a181421dd617095a88edf163c5874719865e3e2201fc387007e2cd45a28a7104a61dbc9e788170e9a1e0439288170e9a1e043828675168e2cd44d386730c9a2d2c3ba87131c861bdc88c8b330e3234645054775934e19b433987890f421e6c59c8b4307d655ba3b7c03f070e1dbc3928675168e2d2c7c886a10e2d1dbe59a95e31b763e4cb4d83431d3604bc40b894907a51c6633a8b4705e22ccc35b86150e2f10ac59e403f807e4d7c88993c9221113ae1518e16807f13ac6ff84eb070e19b43398dfd2c4209ac81a96c7224e155c01582e505ba3de401f801905963c6421287170ede1dd438995c712be1e6c24d8f3d0a6e30ec7c58f7d02524e8238bc81705e20f4cb4d866994fa018c50e44eb870e19b433a86730e9a559c27588170f02322c879866915ee1c646fb871695ef19cc33a87050c9a3b3c53e8a9313ea2a3c12a8d190a2629ec57b87131c861bdc88c4ecf873a2f1c50e80630a26385a645cbc5073a2a32275c74d2ace19b433a86732c424f4c3ba866905f20b94171871709363e4461d8471085613ac7c08c8b2e264e0a334c74d04ca4e0417886689bff4f3c9dd8a7c9bef446417c4af78cea2a3c33686730f121e843cd8a8115160fac2c9910f2615283653b827f05fa3b3a4d9cb9123b919a68ee958117221bdca524557a06a52dc0394387941a19a44d98b350aae4f3c40b8d1d0e9a1e041c393ec8aaf37f4004918105ee1514af185570ab526ce57b8a7d177626cc6fb83972bc636ec40b8949176d2bde57b82f7230237f49ef839d1bee2a0a57bcaf71bfe37dc9e793d3902e5b4a6ffc00927e2442257bca83073a37f4004918127e22bda539c2a31c4d19a63348a0d992629ca4e1d08d206a15842b18647296d19a650693e7167644249e993e717da270c506862927e60bdc33491811bfe1c6c3928dd317e61c4c2c9879b17d54fce9e9862927ce2cec50693f18cf618fcb1053e7941a58f450693e705ee46046fe53e7a7a618a4506867b0c7e58845a28b470a1a3e02506d3d3141a37dc541839d177537de9f39181054a389c6fb8bc527c228729f3c2f721e60a8c1528e270c52259a57bd6272226205c68e82f121d5283659d8af7141a4f9c57b93d327db46046fbc7750c520ca4199833706461c4c4af8e051ba237dc1e68d0895ef2cd49e993e7070f0bdc31487750ede561c2ed862905ee19ec31f823b279e4e041c383cd15ed4f9e9af911327914f4e9e993e714e74fb453953ef98be0a34a4c828f03225b2a9f6c00922124544b104a739bfa46045a48b3b05ee))) (q (ReplayFast.packedGroup 6 0x194e32983e7055e26c401f81bd027e09844a090c71f762d145a48b47156a2cdc5a0880710ce282c3328b3d0a0e167c3408c6f1696071c1fe8b388ccb06f4332887090cf5a7c289892b125222c48648867169644941fe8b3516720e54ad348678e7a093c2d0915916720fe46ad8b348f5305a40b382b90819194e32982af000226c401f910704c2108c89687e707c61ea45a48ab516762d2c59c954707da3eca3d4c653007e441c13084230fce0f8c3f5912d0f5201ac15789b1037a04fc83a90dd14162d145a38ab516962ce412a85130b42456486591c68f53194c15789b1007e06f409f910704c22504211912d0ffa1f9c1f18b4516922d1c59f8ab5166e2d2c59c85cf0d6a093c39e85a110ce4562329c03f04c206fc0c284230fd6194c08187a9037921c601e960a8f5301ac8b292c28ca70ab415789b1007e06f409f910704c225048638423225a1ff43f38b4516922d1c59f8f11156a2cdc5a08b4b0b9e1ad412784110e7a168465e91c724164f7459c892b124e0f84458893905f640bc3d48d3125211636392840c891f098440d8422855f0abc00083d1903642ba157c03f04c206fc0c2881b218e250417b80011362458423c88ec82a721c45ba40d983124a7cb6582928003054c2c6803f02060abc1e8825f023a00fc2c68153055e0f44895818904be000408181bd220e123c06c8bd71b0a13a21e8c10305f2098436681bf24f60bba157c2af007e040c12f811d007e0abc89581bd07a2123e106806b13990f46157803f04be0004aa589b101b223ac062945081b30abc01f81bd0072364489580012a965b1c12f858d0ce610acaff80d90a96205c49d42af82a61634000803f02063eec17c8261128206fc0c296c72e460bbc6dd86390935054e1578153007d0abe2c68001007e06f488382f90ca618ac11d8c91102e240c136867b2d7a123c68083d10f7e150c1ab911d055d194e01f858d04c206fc00082f905ba205c13686530379163601f8941007e26c408180010cea441c863858c91db2d1459b8b4114162cec4768b3e8b1b1b8c13082f30b1934ee3f787471d4120b63458aac82a7097c6c881bd020620b408e4001800200fc0de864d136225040a98639245605a463ccb49166e0e5459a4153800200fc4a08261037e0614b638d3b02060bbc17c8101037a19fc2318c79136204740a980391cda199497a854b1df63e0470b8ff31fea010c82b4dff883a364c2ed4d3b807e09840de81bf030a040c41689412d8e000433f84630c9a26c40cb811d168a2d245058b37168e144c3b18efb1f02385c7f98623072a089a000c6e3007e040c4d8910704c2250486382f3000216366c284e9148d040e11c91908003040c4d8803f037a441c1308941218e06fc0ba8b450002058c55a400196922d0417b8a0b05e62ccc0718413100e2cdc338866b1f761b8c3728d6716861e6c69d88d916723d0c0e380012bda2612229cf431875040e01f81031b061b941308941218e0bcc2118f431b2623621b3c45300b5040e338866b05ee3eec37186e5007e06f44d8813f220e09844a090c705e6108c91981031b2602b4a9a83e70c320fec83080010b1a10ac5a28b49156a2d0ca8b83669b0b18f46c24bf790120d925ebcdbb0c52561a4d8c03f04c225040df818514e65b1c879493b8486578c6dd87812d7a0af417c8cc1105a38fa329c66d0ce6061412184bb25861b1c15ec2bd05dd10fe1cf839117ad0abe3d2840d0422161a081d233058500fe01f810328420abc081803f087e2d145388b471692173c4048653167626c432a949d1f1e389c49394972302265cb1982f116722d2c5998c5f0d6e55dc5a04653968a29c41578b471012173c081803f0ca6525c4cb8b39081e2fdcb1982f116962ccc62f878f0d6e2d0439d893b121e53cc6d1c43908f12fde53882af02062d145a38a0b2d3e24ac487892711ce2fdc23c46938d9a1f4407e95fa8ca7118c1578b47020600fc1908dfd1f1e194c349810105e258446d18edf29323de25fbc43929e650bc5a0844b167d1a4e5a282af168e282c2898f80887f040c53942af807e040ca1082f702060bcc1578a7323022cec5a28a71141654245a48b330a1e527c0719188855f206c17982f7020629cc5a28a0b16922ccc40380e305ee282c3738479215e1abc21c94a9167d040e1578fbb007e10fc349867f0c5619ec31f863d21e6040c5fb8a7093632cec5a2850d168d1a4e7dd82af087e00fc19086d105ee1b9437191811bfa38a470b8dff0c563b3c4d886830c26465c8798693250e4b2c02891dca32f2cec5a2850122051a4e02c89fd0d262712767c62b1b06311433e9151250e18ec879824316920e2ca4b4dff951a2a0c28789f4887f19346ff810105ee3b3c31596570cf618fc31e90f3192e2d145a3843f167d3b3e6ff82f714e22a64275c4eb1f0137fe8c08dfb8dae385a21fc25323690efe5fa949f23424692157c03f055e19b41df843f102e0bc49c091270e9a56041a687809a3310ac5fe4c8b951a4be4547443f88e200fc1df905b055e19d4326832105f20b2c965843f168a2d1c50593df167e3fcc79390f1136d10fe23882af0cea0be4965843f191613ac157867508e20be49659383124210acb294c8b9bfa3e0476780632a164e0a21fca8d151e27d454388090a2650241518f80877f0abc33a90f3168e) (q (ReplayFast.packedGroup 6 0x2b16562922d1595091e652824716122cac2cb8b1e99c306c401c81ab02c223b2598d2b31662167c67052f98b3a168c576522fabb6111c5e4522d8b3e2e7a8add15b25853a2e7db8faf220a3a9a0b2c239048605940dd4af795ee0a8c1528e1a9c5b0a8c1528e2c89775af43c2866d097532fe2269286814f029c943448d89661232091c7af0245241665f890499ab4d847454ca5994a33523a8c1d5245900860108750931b3eec4c644518ea6114215ec3fb245d03d607a82bca3270ff497f419d847e0672175c69105d5125e0558496a16b09bc85a443d885210f265dc26b1975420e1cd971aa0fb096483e4a6d8ba629b2333c24d232517462e8866690f3109443c451b8fea146a654c25921050b2613582c88b37201c65441cb8b36072a22dc23508b5048e31181228bef14442fb4e7b814639ea44ac32711292ca635886b312692c8e60e8c130b362b7a503d37709ca0c4444549b193622ca45988593164528162278f12922f4e0ca8789171459267e4cf8a070a26267c5028a06a5eb370c1538e66a5d70fbc5a552e787d22ce2972d24d04354b3e5e58acf0b422f122aec0110ab94a5e0b6815b0045336e8b6956c936326c42d0859519b5395e72b92cea50308640e781d50a6d4486097948f23220c5a2ccc59915bd442605c8b3c829b05342ed4eada5fa4422285d2970a1614242838a2e9d47494c59a413786360c6409b912085d70baca9a450b945a142c60c4c7b9d5a3a8c63d527b80fe412603c8022888f111c19c94c69fd73fec73290491fd5334e594859919a5111e22394c6a4bb167c2c88b229d5b0cdc19983391d5948ce10f854ca45730c418b4a03ad1e280a66ad5b519a911462288560a407113436484e2a3f73ec419f900e95d74fd42c8859f15d5117e83084e50d92117a380c701027646824eec04d13b946d611f8b5709c94686445943120c1465ea528216a1271cec0be936f0ab1408e018802f1c6d2926a218a489caf31ac72b4f93a11241825c3d08909d12df60988944840b08140fd87f296d706cc0a58035036602125b1c013299d29a65c38b7f16fa2d8c5b590c116a9299e53385070a1229a2789c88b09d13a96b73906a9b17008c4458d8a8c8319049ac4231911608c42724e8b9f764e641184c298e7a30a24e6c2031399352e1db867e99ab32ac2cc8cd498e30c5c37f83e298d707ac0f68e3695933a9419e83271d1526c64d88ce0931f094c4c74a4998d6408c2858507149105ae0b590928ecf201c3b34905920a2b242838c7094b70dc49bd4a5394a6352c52d4e33847e08e410a4deb86e60dd41ec96b3049137266e4833f1bbf38cc14c8f129b930cfc5bbc2a7053637aa55bc9c31bbd2ac614d8dc895532d6c2d08ab6941f283c5bb851316e9285e287850d142d29760358491250e3e4c87f49fb93f62aa427f8ab094b74bac52d84f114b9337e35b893c8a4b14949404a6794ce142c66f50278f622162367c6cf0bb5222e07b888a98d7510c8138c6aa1ab330412f811d21aa06e2816c7eb2e113db68fd904e999f30c44c4428b80d60874816902902da4c34145864498c31fa4ad14a0589f6281262ecc5d18c21d146674f5d9eda3822103cf5d2b9507f610381fd04911b3e3f186ce8e23189c388827a8bab18cc2ea51918dfe4b321ecc24907b24ec27a5cf4b05213db6193833f1bf20a9c7b65189854e380a8b3d2e5174535863f48d60a2cb0a64153900b1b9a3c128a1c6570db544ae61b8c4c9ed740c418d8183037136a6a478da903713d267b58f48a20f0a3c6c08cc50fc514d62098534a1e702e408450dd91860fda7aec33f1eb93dae19f83271ed52c465888f47867e0c9c7b34b119f6e0cbc7a34a07933e281c27f8b109ac31fbc3fa8d609477442481a87d0946f28ec51b4987a6ae261a51ed51107a636e251dca3b147942561018c429a270a3c3f187991a253b86302860d0c1e34247704d13851e0a346c087e3002e0064689507583f6450a1ebc3f91205053634a83d7029a262282bc80d22cd2e2e5c5850f17013e4e11f83dc9a531e4c3e44b05814a2c12282c5010a0a28b263ccd29110110fe63c843f17920e645db40cf819e031c81d4ecf92ca49fa750c12f130538fe973948c9c4f006407f8c3082bf3eec35e86bf02bd356e0bd91548ca70f5c3294bada1162eb40864d3b8e9234ea698cadf140213f456c4cbd8d1609da5b2cb6516890a0614093a499232cec5a2850f14152fd636096e6971714142808a1482a72e2c0a94bd7848642525b2c4fd167d2c765fd8bf509fa2892561cb6f16392a563f7864a939b056c0fc8a9f004521c6438925c9363166c669497792ee2cf24a5c5a1158524ee9cc956c923b1c7c397861891db259406942778c4a4e3413d42718c4a09c413b4459ad0e1162475cff31cc612fc7f74871aa2e252c50a4867a69e09da3d4c0191f251e9632c8c1e8e332d1c5a586a116791a062a2930e8ccb0e6454a46538d2a1e922c6c7e324050006873800086af30c418d42bf8e323cea01fcb65173a0e545ad4001807e483400042afa7824eca000c2af007e06f400086530ab6552c8178d912226441c481881706ae1e143a482bf07ca163215fc9030e4a0d5c206826d09360afc96142af855e0be400086530ab61c9401f80010ca64d7c08191071282444c40b8261123a0bbc0de87a91205) (ReplayFast.packedGroup 6 0x17eeb298921251e3062094c3b1082a0bdc0408401025206b406d819707560edc2fd93510c1218443d38b2b0a5d184603581132852439c2e545fb8756105403581290a7206b406d825f032e170c089824903b648ac6dc908f1d151006315840082530ec409445d79d7a402c99f8f608253036c2a68081035a065c17b83b71f8a105403583ab261e04a410f8db90a632bb43af852f99fa2d748098ebf27ca3d8a094c25f0a62222498a40db8c5a152c2a280db037a3b4409480cd0bad04a617b862d0a96036c0de808108023b442a28617025214bc39083590c5a06f4768807b04be06ec035903b018a061c0c1831f08461f9c82384ce8a5f46542fd412985ee18b42a580db037a02042008ed12aaa097c0dd81871b22151429f81970a5e0c841a6873105e20a343088117025259947ae8ab48c232e5c4d882a5052e3c32297c61705ee18b42a580db037a02042008ed12aaa097c0dd8187030608f403d85450a7e571c2fd871f20de2bb42978b5d134a2dcc308452f887e14ba2fdc25f0376060c0c395c7037a555411e808100ba1c1417b916f0e6a327c4f48aed15f2235cb32803f12962d7c8b394c4825339447c58f3d1d3604a42fd8f908a5f0bdc7a08d4319ee1b544e5852e93633cfc7ca8e9d2cb64cfa30bc2f70c5a152c06d81bd01021004768825f0376061c0c185450e5a1c9438d95c72702444c11e8817022e1e14206874907ca451c2674401a7b6327206dc5450a96100430b8c0b0c2e036c20085450a9618b412f935100ea01ec06695691d9a0d4c5774617876e185a340d2e9164519de7d3833d1d69076e0ed913a8c2f0ec406d84010a8a14fc2a5868105ee18b48b786770e6a1bcc30b93b9071e1c14585805d00ea01ec61288d795da2be44d888d719f65314b3392ee91af235c57f4b0b8c5a1cd430b825f23ca2c2a06dc5450a962f7c06d4c0ba4de03349944bdfa77610240e8910b022e434a5cbcebd2006402c9ba812726812c2e08e825f265200ec0628f1a81b7036c17b872508021c7c39885450a962f7c576c67f26ea2c2a297c2f70cfe53142978c851736196c66e452f9e8a531436a8cec81b7152c29f84010e4a1cc412f922301b614bc17b85450e3e2f7c92586118cfe2d745768c471d7e07a47e691b11cd5036e12f92230e4a10042a2853f0a9618b417b81010f2e41bc2c2823d047e442ca1493511f8a09b4308826b133612ac24884c90596519c06d8015192e5932297c71f0e621c9420085450a960bdc6a5852f172e4dd45efc3ab04be2cac7b54b9785ee2c2e5ae900a8a5f100417b854b0a7e1c94398871f04be488c29784331a960eac5858b5d134a2dce0cb8ebf200a049c697885711fe2dcc5958f63274616545674b738956097c0808f1b011e031499b4b0b8e62152c38f83ab1616492c595c25f02260d5a585c3ab04be3dac9254aeb96e6165455d48d78a1a195446b8768939731fc4e594c52cce2b1c2ca8b969397335c596452f8c5a097c83d935120e510062a2854b04be020488581b903060614200901d0a5e470478f91ec8a5f1514297854b0102442c4e589e9076218b457549cb876214bc2158545203a091c200854b0102479412f910b196606e40c18cf305ee0edc8b8916f193e37945ad938d161514be200854b04be1c9439892230102479412f910b196606e40c18cf326421c1417b852f178a306460d8b4517a6302c5ef82fd13952c2e763832d1ed12bbe30b8aeb876e1cd23b3c5df15dd10063b385df0a9602048f2825f221632cc0dc818319e610bc21584630a8a14fc316819716162bac190872d06a6550459582f7020238948b2840095d702048f2825f221632cc0dc818319e60edc39a8bc90c2e27a49ba8f1b15d626c2585c7670bbe152c04091e504be442c65981b9030633cc21585450a7e1c94398906f17924eec9ba8aefa4ba2a823b3c62d0a9614fc2a28463010210ac21787670eb6177c8f2825f221632cc0dc818319e6065c17b810107621cd48b791710c2e27a464f8f1b23062bac123937508011d9e2a5842b0a8a14fc398876688033af47128f5f080201c2575c0c323811d9e040910b20de201c3ad91e504be32cc0dc818319e64c841c7862d0e0a0bdc9dd8aeb18ba1d9c4b9892f161656fc9ba85e7049e2bba585cb0b2dee3282575c08122164eec837875b0bbe118c0cb82f70202492c5758ebd1c4a40347af960f0c4a3c1499e8dcd0cae402a925d441082a492a9ddc40904494e66495892d12da2564b508764a71b2e6c5c086a1173d3d765a585a1168935ae6b58ea09abb3d746ae5179a68a45e2975d2eb156944aeb3c967a9a1b343489542b985be0ae29c1c85b06ea248a9bdc6e5187546b68d68b44a6df200c2f5535796862d142c98b4a9933555c64c453584a214d254ac7c9152a34a297fcadf183a0fb45ef4c119822091a86bc5b121ad4bf67d38ffb1ff23d5c1958f28a3df05bc8f7499da53e2672105c0d70416310a0a7c11f029d4ace5889031140548b689591c395d62f12895cbbf177a2e9c5e195331771425606b80392129161e252858683f707ec0b94ee181c603ac51340ff813a03fa6aecb3916962cdc2b48b48994b003c00c8a04989312741c64acb959644aa61bcd5d1abd2cc68f08ee1265d2cae9598b3119612c7e03c8f1a96130d4c3bc91709597470c61b85911891)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac59d844b0a82319a3fbc3510a8e05bc1aa813f071e4c3c3e78075168a29c45a08ab51ade2d2a2bec2f70ac601d47888aec8ac7158c4048ba08ac72e6c4028b9c8a7b094c84e81a080af01d401e853d04ca42341dc881726da1d2c941851d02e64c5c02b854923da0474551877c87b727641ed80a90d224e3a095c463007a04fc1c7807505ee151c2a0930f025602242d4804b0ac62d045388b47168a05f43fb412b8a96151c231803d05ee04ac0ad857d041a0334061806b0f9e514438c89cd1c1d15f61328ee7196d04ae2a3930f007a04fc1c78075025605cc1d28c388257099400c85e1025604b4097815d01e60bc42318265082a15f41ee860b22664efc7774c3980ea0bdc5388b47166e2d140bd87f78a1a5c32160c23d058256a496e87f7068e0dcc1ab4c358d2a176a5efc07505ee2f7a542cba723962cd21dfc07505ee2ffc5fe8a85167a2fec2fd83be954701d45514c25ad4e332a5fbcb4716862ad47888bf71689304e4e192210ac1302e20a955c97bf29f459a8bbb174e2f1c7208bc4972f430c91b4b73807201d4066817288831104b5786c92ab61b14339920496bb0fec9ca4b5181ba13a2595d04102112c8e04580009617176c1ba8a768a3300ac28c4aff97de288c2898bec95e3004c00c808695df0ec4045437986f20a3a4c7c807131d175e12680b903dd125e1bb83790492125c2eb4aed966e2d24538898f16890ba61bc82e88bbb01d42ee44cb899636ba554c80715512bae01e8a9493d301ac94b46958d2a0b124d6c9ad13d22f92574cae925da4b12574cea71cb207a47d84aa99012307a552c7e1295d2a56315843693df27bc56a4a0980ea0bdc9b549ef8a1a2b82367d22b06ae074c3ce86cf07c527b6050926893d32fbc2838bec939709644f449ad939626b24f4d1d304291bee37d8e66939f13d465a46fb8df63ff24e5c5010a0630624d6cbfb0a1a2ff24d2c057032924861b883568adb40442b68e6a87ab0dcc1ea82488ecf1d9c66948958b3e16623d2c07505ee322a329c8a70ca6176a0fed5631529060e10889ad03f905560c18154870b0e14653915c8afb54d496d89d88adb15b47f140ab815615f4b5940a981525acc34a8d208df715b47ee46cf9a3634ac30983568c2f2f641cc8c228c172cd49738ab48baf30ec36745839c5a2d422bec583094d14de72b8987159d0f5605483d5277a4ec2298cbbf178a13ec5e341378dee04da12fcc3104bd14be08e84151c650ba617485da894746247d4449d875637148f187e90df644c42114499a142385222ec327067e37e2200c7992e0d0ffe39289d487930f2497c8894879330f45748c38877b1054000430f9d6e024405d425f86ae25fc1e94007979e2ea40038be681030bdc040422384462cf20edc1db0c2d088e5048b4b0d422d1a0edd0d12a8e1e92094cacd156a2b5456f8ae304462b4206dc57d094502060e0890480f72eec5df8bc1176e27bc5d3407583b6058c0948075022e06f203ac2f704be04a40ed920d010210040b1807b00ea0b9c06d904b037617142de8183030e4d44304860b14c20c3c1ff9506861f097c0dd8243010201d417b830e83eb40ec96181ba83b7269408b89a5010207d40ed812901b605a41b0835d26a2182412f89ed0376060c1fc831e83b7269408990e70252097c4d2807500f602040fa93510c16410c304860705ee100406d830f0a8220e40ed8b571a120ef4886845d101d0ef622f8498861f00742ad8197037606240c3831b0932117c24e853719fa0ef20fac2f7134a0204200807b00ea04a406d825f09ba07d42a384c70376090c0c18189030e117c18783612e4e0d74af882f112410c3e0c381830ab6126413783172be20f2463d84a9245d07d64d281f503520204218807504be044c18782488933156c24c8b5d09523fc224cc9a72d350c3e80380ab1f764b0a0fac4dd05ee2694040840100f601d409480db04be06ec2a681830312061c24c972706ba4d5418781f51a0512660c3855b032e087c2978015207614c424c84ce8a63061c10f855b032e33f4298452f8bae33f4554852e93632bac5ba43bd96ba0ef45e38bc50a1a2eea4d2c129000124861e48d552a4904a64908117124201ec094807504be058c4a5c41505cd2486094816304be06e420a89ce91af0cfc809489595e2167c6264611986a30fc5524129825206cc20a806b02ce184421590d50356097c6cf4599982616645fd48899e623ec47b0900d20061e7e34588948c23036c0948547082a06cc03590d502ce05a40d5825f11121e7c6cf87cf24b6097c17b91fb0756352c17884210c22441c8c19356911304a420a80db0a8e496c0b488888f3f105406d8b10858f4c6c88e82c70f3e1612444c7cf17964b3c806900f0f5e3ec2308d1eb25610ef67ff8fed220a3ada094c41500d6097c09481b9030647948858cb301b6184401d91b11e36031405083bd0d5251441d8875f1b7211c4ae2864d04be0bdc59a8bc7159e2ef45df84f10d6a58fc6d5949524462f121dec41501b6097c094910b23ca32cc0dc81830c2201ac01d8f1b01420ec43af8db9077a2cd423c903523051d7e6388f6a877b097c035803b1e36028406281b923ca442c65982f7086e181430491af06ae36e41ee8b3517762f1c5de8bb91c1237cc32c8503077a3d6230bcb492a8e2cea308c1291fad) (ReplayFast.packedGroup 6 0x280412a86af2daa4f5c90d864d0d962b32013cadf01962b8c2e98ae1004e05fc3314027804e28022e9cadf01962b8c4d082f70d822c04422889a81972b7c0658ae10d822d3456c40cb84a61abcafe8ad50196280428989ef157d032e12986af0fea268417b817f15c22b8c55a86570746174c3c18ad90896580c3a88ad728aa032c81f90aa8f07202427d91ab2349174e56d856f2c6a574a2b7cadb0ba61abc26886c10d9a2b84566841321ce2b7c40487830ea2144c56b8a0100ea03cc535817f15c62ad439d865707465adc9ff935d12e625ac21c8913127257cc980856f15b91e0e57087830e762afc500807514d6527c4958ab512da195c1d18e5e8f072b8c3c18a0100ea05fc53546ad94d61ab456f8abf95b21b3456686c115c2201412a895524362ad24f7c25513de422c5ce8abf14d52e76215812915ad27be428892d12a9226e0cb8a0115b2039412a86af15aa0194a04908b100e200c426885115c62b94473892d0e4a55fc26c85e515ae035c25a808b1b85211617b86c11a61198e55a82f715c220243578ad513de527432c93d482ff226c17b8ae11012094c35787f529e224b44ac86df0c9a59cc57286150b11017e1788acc804f094c40486af1346144cb4f920b124e24b449990cf11ce21444ac86df0c3a2e740138acd0d9a2b64a048911285e494402f84b701264e9c42280c0804f187428982530b9e104c071896f21f2567408680430c661a2c013809100ca198c49f9045103e026495e817f10e92e76496885100c6486c8458b59959a1b3456c4b4d85ee28044039409157f018c55a40cb8d9a2b3403a8a6b05ee2b840658ad51c822ad2065c0cb01e601f49a5464595aa27bc287864494b72b7c44dc7510b1310ac56b436b88562b52156c81b22c104a655a88070eb61d442ef807504c2280412a836b15c2206c1568ae50b3a2d342f484231256249c49682f3071e0eac1d888b112da433c4288acd02522b44567958b2d7e038c39e8adb15b20434924844b00ba0b563268478855b0dac570881b04c24494156858f0b222b7416a82f30b110b561b58ae100ea280412a88070ea20eac8ca82d50bd516265668acf00ea280412a8ab5100e1d445688d1304fe162456d92292b1516265688acf095601d406b876d0a524c6c569831905fa38f21b5c0751402095455a87510cae12945729125055a2b3c2c78591073e2b74ae9879715b614a493c89c7263616242c289c315a21fd411f911d11360bbc56642ad855a2ad216ac92d10a201d450082550ea2296a156d125159e0e7c403875100ea280412a85e9124e433c49588b11022268455f919507562b4473e8ad5173a2b841798acd01c6562cb5f827f15b62b6416a836b2e1e1b041568ad32cf22d625cec92d12b201d45008255100e195c8d293992ba62b643828adb2b4a49f255fd125159e0e7c403875100ea280412a85e9125a256449388b910220f9c1fe8abf15a62b8432b91a527321b7cae98ad90e0a1f8456d95cd1bda2b5456e964b254a2b4255fc807157d2d36403859d14022afe12a87510bd224b44288a5b882a235e1798acd01c61fde08686dd80ba0002252c4a514021674401875104aa17a449689590d42185436d87df0c9a489c3828ab522862b8c4818d8714d62b44031839729f91296350859d0ea21294500825507ce477c3ef86dc894b01d4535825305ee2b8417884a48ea3141c284870395c2191617b8a008abb1e344018075120628041f382550f72463498544a59caa2b32160c51f211904c6403880318450206040842b24b6056c03a803d27a2099452880f124b62f7c2a58b10810300f4132807501022944987815a8103044c01e80ef01da42d40359317026240a407884a5214603cc11f82c104ca4c3c04092dd07ba48b42a58206894b01ac01e855d047e03b407984a48abb00f403582c12696099403a81132cb252840448a510ff6013c5c442c1807a0b042ae44a5a62e04c4252455d80ea00f4936817305e24f442ae812d25ba0f741328a5101e6076498782f70a9617ec103922c8583099403a926d02e629442ae812d026203cc252415b807a1054035815b262e015c09f8265071e01d4160801703a24b9432289f10b1e15242e3837316221fda160c41508420bc4160815b0a8e152c15e8983162249b45ef42c1882a1fc417895a9259a1fd4035803d02b6008c98b875100ae04fc132838f00ea0b049d885470a9640b45888bc117962afc38147f797822f2c381cbc527f629f2160c5410a960bc420a812b05ee1c0c9508a5b075a0cec8c18eeb00ee2f7c0ed88d680af05bc3fb8117082a01ac13282c100ae429a160c7f705e209943f9804b009e074c03982c08fef00f420a806b02b60994b90803d082a01ac0ad931704ca40fc8d38248858301d493883b8825710540958b3b00d62e842ef87f70a8e00f4132807517ee1784528926d05e210848f680c316e6116c08b8c33139a063c1608479077244841ee86730cda2d3464c8840969b01d413285e114a249b4061854108b62dcc1788b9d0b0e2d325fbc03d00d64c5c09880ed01de42d407980f1047e2e842ef87f70a8e04fc17b842b0b0e044481492dd07ba182c5fb4ba18a8e4c3c5a24b9d80ea09942f08a5100d60bc417b926d23da2dcc22d82211236152c103818f0d9d1fde1a88547261e0ecc1d2857d0fee)) (q (ReplayFast.packedGroup 6 0x21440658ae10756235a013c0cb15c2017c53580751402095401389a1101a04a413083ab08460bcc56680e306d62b8c4aa892d10a21fda1b5c80d12921efc2c4412980be29ac8928ad1156a032c570880d00be29ac03a8a01004e2b3c1c8812915c62554495896d161a5c72094c05f14d6098455a8ad1159e0e444068027076e240c17983fd159a344c5068ad281970dac3d380cb15c6017c535807514020954a78892d12b2268c55a91430cae580c3b18129224a1ac43598623106a1c24567436b81962b8c02f8a6b00ea2804572836b159e1c3455a86570ec50dae1908ae501962b8c02f8a6b00ea280412a94f1125a25644d18ab52286195c3b196030d3e1c1c594885702d2001475940cb80be29ac03a8a0104aa53c449388b9125a21440658ad1125622c4013890307ce0dac89283fd159e2b4c9528add18961d2c56d95a707222ad21b5c05f14d601d4500825529e2249c45c892d10a2032c56884111256243c572846f0e6e1d2c56d915323e2147c21c84a515a61e3c1b544a580be29ac03a84a515ae239c50084ff0f1a2b7447a847b092246e456c44ff9012173c01389390d6e1ad456692c915b111be572805f14d6205c1db807514020954a788927117224b442880cb15a224ac48780270bb61e241b5885b15ba4ba42ae87052bc50dae02f8a6b00ea2b942528ad7102e240c1308411122a20242e78ad3081a208c56d874523e224e421c86b70d6a2b3456c87d108f6124456e92e929b1032e02f8a6b00ea280412a8027030e0ebc8af82fb01960984481881707ce25243c48d7d15a610341e2834b045a4a22065c74d00be29ac1d7931880bf2ad40658ae121ce2b7c27f8ae51006094c013805f06d62804252851300c62b5c2378ad901fa4184819847b15ba4ba43c68577045a26e2237d0e715be13fc572880328110dae178805f959a032c57084ff15ca439c56f82530d6e185456b836b01962b848738adf08de2ad4720805e88df280403290e715be13fc572880301962b84286949d1256235455a865908dd0b3640182cd22a9032e87384b505ee280456f84ff15ca200c12985eb125a214455a806305e6032a27fd0e715be094c55a84ff15aa1914034850305ee28042b78ae3100e0e8ca4f92070ba724b411791b68adf140c406802713421c942b78adb0e965ac4b3885da8adf2684013850321ce2b7c27f8645156a1c942c48ad10ade2b54129817f10be218c457892b0bca163c5878ad32b4e2b3c1d984071dca59c467145899ae659c46c3456f8a062ad401389a1073a0e5c5678ad11af259c46b94503956a13fc56a90e715be19141298ae129e224ac431944f15a2140c57183ad2755140e8738adf04a62ad427f864529e22b544958863289e2b4465184390ade4a7c56d44ff89fe140c5718ab50746439c56f880704a617ac495896d0b122b8432b8e5f0fc2580a2c4d0e715be140c571880704a617ac4968851156a0e8c17b8a0100c64a4c903456f956a0e8c8738adf100e094c27f95d328d2195c03187028a072ad48738adf004e2684405942b12922b442ed817b072e1cdc3a58adb0a0622d41b7827d0ade19d439f8ae10002202402e84ff240d15be013880b156a2524568839702f61c948738adf2d4a163c2b7892b10c645ac970456fa1ce2b7c12984ff0bc9140e0bd891310ca47c4970843900ba00043b9847889ff439c25acadf14b6191216dd2d3059b08bc900417f82fa58ea065d0371599009e0658ad5004e2b8c0bf82db15c20bdc36086c314022b6456684b514d60194128908b109e2134431890f11ce0b34a7a91f915a22b6c27bc439253d12d625a8adf05b654fc57044b585b62b843608ad905ee28040138ae301962b54403940900ce2ad216dc17f004e2b8c0658ad50d5e1fd416d895d118a13dc50084ff14d61ab493a84b5285d13fe27b8a0102fe009c57186af01962b5416d895d10a6019412885f72116038c5ac44f789ee05fc0138ae30d5e032c56a82db12ae25b432a880500ea29aca718ad1111e218c55a8069074633e46d981a304fa2b6c1a18d1f159d13de0bf802715c61abc0658ad505b6255c4b6807514d62bd455a417f81962b543f5864502fe2b7c56c86c115c214442818a01237e2b5a013c0cb15aa009c3228adf02fe2b643608ae10a224c24500417f89f213dc381415f81ca422c485884c804f009c8738ade804f032c56a89a10bbe009c5358075140209540af858f02fe2b8436086bd0d861afc56c8acd09fe2b9440192ab1a9e2b6c3b6886c89ff1afc35e87f10e465a920bfc17f0bbe009c1db8a6a82ff177c0138a6b0d5e01d4500825526be1934b01415f8bbe009c53580751402032c56a86af02be2b849eb86591569057e2ef802714d605fc57283b70dc6057a25acadb08724a720bfc5df004e29ac03a8a010d822b6407286c3159a09540658ad50d5e200cae792ab087227ac56d40cb9342032c570817f16022b8a0bfc17f096a01d40658ae12a7e34c456f8ad913de2802065c17f0fd6032c8c38ade81971b44065817f096a2b6403a8a0109fe27ba065cae302fe2b843f58075140212d456c84ff230e032a25ac7f524fa15ba0bfca6b21ce009a065c02714d601d450080e515be2b8440486af019605fc32686df136e257446284d9096a16220bfc0750d960be2065c02714d62ad456f880900ea) (q (ReplayFast.packedGroup 6 0xbdc551856300d618246d8857a8aff0bdc2bdc42b1d51158e08b8053082a0f662a583838a8a12920c5c02f26f1014e0298f9100ea16a40c58053022e2a8c2318e51222a04041c183d91ef63b6c36a861d0c660a6c9b8966c87b33b7c7c783cf853651721c1cedd1f0a3ddc30e80472cc20e0c0178dd70baa59b4049966f26d10e0eb30802f269a59b21becc7b17910c4e17b8b46857f0bdc178841d25e509ae2a88c7a8317046c03b818b04d60b7482d93b7160a34f421191e106fa0e0c3f3860d271e341a135c18b022e014c551810104d612ac7b88f191ca23e3c7c88091005e189434585cd18560fac91f406d97922f140368bc084d701d4029826b00ee58a408982f70b5213a415f426ba1fa062e03b90e904d6014c08b811300ee01f417b82f1083a498c8f087e30c0a183c3238cbf1b26062cb1983f921c23d2c67282bf8bf63e020c5c07500fa0bc48f08605083a1f8c6c982f7022609ac3078cbf0c8e183493183630316045c03b811b2c52014c1e7837d17ae0f648b782bf14a20c4a15fc3fb08563d2c2fd856b0afe3dfc15f88ab1e750c4e17891e1022e01dc08d9629083a191c302811304d6183c65f87e31b2601f430683cf17ae0f641be8563062610321ecc42b1896426a189d1e104d61834a4c807700fa10ac18943cf87b20f3a2b1c26b2aba0fec766857b1e951256149860f1121062e03b8aa3102e224a029caa3071e014c40b807711265994551838f00a601d4a108b351a3a4f3a029c075071e014cb198c9280a7158c03a8a9100ea158c54980750f6e00542b1811705e20e3c08d811300ee01f417b805321fa324c71f8a7b151e2a344cb818b08261adc54086d90f1e2a2453687a50a0e12544bb405380ea014c1fc8c9280a70f9c03a87b7002a158c08b82f1071e046c089807700fa2a8c17b8805080a38fc0138a8114f62a3c0c5840f0f1e1adc32b80530b4625dc24a86d9151229b493187a48db30bc41c78c5e8b471e3c35085a30db21d743da47b78ac601d453845638f6e0e8c2b18805167201d44cb8e3e8ac7158c03a8c93004e045c08d807700fa1014995456385ee1edc1d1838f100a58cc931856305e222f462f88d380ea38fa45ec3a31696103c1d1878f168e2ccc5a08b450d6e262a402c07519251ede03a8c9316920e3cb198c2305ee01f403b80750226046c1c782f10f6e2014b198015183e0eec1258e3f1766062c35b88bd12ee185446948bd80ea0bc408b8bb31c7e20141dd87b7071e01dc03e8495180e03ac45e88d3a4c6306a45ec801038e103c1c788bd09f60bec8b99099181d201603a8c9300ea201224acda70929062e00e8c5b03164a2c87087e91e9512560118d8b092a2f5c67748059c7e265c5f147b79692045c08d807700fa0054b798027249a4b5a36cc78f100a4cb44a989790db21d843db48d18c32446407a48cf9a822c121bcc7ef0fd21f8c1bc48c18fd20dd41e9489b902e0eb4b694893a2264d7c4fe487784864254621803323c920f641e854c90db0cf47d2486785f2439c9e9485b85ee121242bc1e7004d09161b8824490a70e3c000484f80520d0c1538858908f013c23980848cf718f4238867a908b10546dc483b813a20e241ac04d1a6d208e20f82488a3318841538469008a14622eec5dd19b51fe610685dd11a11fde3718f12810f021c03a80888fc3316486647cb8b5632723e0c075064236e452891bd02b51e260898b248d57132483d40c18122224c42390ad222e03041f686aa8f071a2c3448f248ed700cca418bf9118e25323b3c1b103563b3a3a8cb912d8d1cde5db8bbb17962f1450e8d5b14f91cae5248f848e13534ca4c88c08e07096403e807705cd1b7eab2949e8d971adcb0146b18fd25692356c06b1849198e3e087bd12be4f22021c043053214622e7c23f039e21da2dbc2f7164513f6312886689b33eec0098019273a3b32243c487273a0c72243d1970439121631589668907086c0e889e8887b4d2491e86aa838b16dc3cb881108121f2a036ca7d04a6201c2ef875b1376153c39d817d09fa2f1c33186ad293e47a492c941728d2574ca4989270c62187c3758469008a195c014812711ce245426c883b10ae258403690912c46168421e93af10f2234c467800d20a207142938487239d10f628f85cf0d6a2444996847b177223d45e18485090610f226cc127005218c446488ff165224d49d785270906039c26c46ad8a26141c27d8a1d177a2efc356865716691ab6079873b04a6201c83c935d0ed6017421c8973284a57cc4978027123e2f0a331c75b192513f63ad8c9309fa0bdc50e8a7d100e51a40318b3489fb0bdc50e85df09fa2efc5e28a7d100e0f4417b8a1d0c9a4fe459a4645943a2eec0338b348bef0eac13083568adf0fe40f0455d80ea00f452845038ece2a8227fc5a30b3e307225acdeb06ad129610e8ae9004d11be10f931b2561079621481e486d708f412d841506d60854221c1170e550dae0258243047a096c4f880570ff1017e4c49724804f017c53580271af62b7a013c0270bbe12d2094c18900ba110a065c47d2371009e02f8a6b00ea280412a80cb15c2009c572936f124e24b4867885102520dac02f8a6b00ea280456680e315a22ad413f96bf021a2b640338ad524ae0a3477d436b81960bcc570412980be29ac03a8a0104aa009c572936f125a) (ReplayFast.packedGroup 6 0x22481987f10b6913862ba84e12601100e3cc85c7080620da254c22d1abd12860b18c6c858b2c1416242bf80c64a4c969413d82c62982096c0272212282a053c4a7014e1282066d4df25ed022602980cd006e01d404480cd025a01d42d48566825b03343ab8753025a014ca33874b0fea0bdc482803700ea0404a5096512646325c1788117082a04f4af382bf095215044a244a98b0231cc54c835f05f6504c5d7870329ca2b0215fc0370a7e2512096c053019a1d4ca3382f70e9631cc3fa80751532040409683a3192d04b602980cd05ee1d2c3a787570fd224142188037154601d413284232cb25284b2880871ac21fcc4798d75057e12a409681db1e810afe202856e81130644044413d8fde1fa4abd40cd819a0e3c02993cd05ee01d454c8aa3020204f4254839d0742325c9af8c72827b0bc402982f700ea2a6415f80cd071e4f345518101027a31cc46983a3192e00dc3fa9645225104f603a82f715321d1c09e850d09ea2b041cb8b8c827b04f41cb8bd28e8f1cb46c342bf80a6068e17b9412827b587c5cd40cd822e0afc09f82f700a6033425493cd00ea2a64551805d0e8e0ecc63981a32826076c432813d1f9e25cc21d8db318091d1e17b8053279a2a8c3a342bf85ee014c9e68aa3057e1d1e7c787b51ef10afe17b8053019a12a4178807515322a8c1d983a5082a4cbc639941303b6129409e8f070b1e1cec9ff91ac819b0bdc02989050e8e03343ae813f057e1054ab442bf8e8e0bdc0298905019a1d7409f8ab300ea59641909569065a0afc79e475d80a60bdc9e68aa30eba1e943bf47b588ca504a3d2c07500a65944a5096590642099401a87fb025a152c9d9475d8642125c3a382f700a6241420a956a8e8f0c841328053279a01d417b8aa31412044c58c874702260bc402982f715461d7420a877f9d2e504c2328e9e8ebb205c190826505ee4e041d6825f249d1d1e0ed8ebe827b04f428689ce8e0720ac663850d19851b66086885520711b2639486730ab5182e01580311b9d115e4368eb288ab0094068901a855b139c36484e308aa115c6d7863d055a0be22f9c5c5191d175650b8a0e8b9b203c29c85f28a9f028c7dd803319aa153c81d8c888b474dec3474599809a021a2cbc037010d15fe39f80008afb0bcc1d5932e8af703046dc456d95461f2a2b1c0332ddd153eae893630092012c6444055a6c2014402a8c8880b7016c412453197f628942878be489e7009c2cc8895217512d656592fc8937152c93540cf84ae06ec0de80cf2dbd0f865dd8bbf143a2edc5e3954917810efe1db83be839f095c7dd8219043a442c04f81cf006641221dfc3bf04ae548c03a8fbb037606f49af855b222601fc81d82f9102e1e143bf874901ea126a1dfc0751f76095c1df8779037606f403f903b0cda548ca5b867305f21c6c46843bf877e0f84336867304ae548c8cc84b500ea3eec12b807900fe410c680874711a20be225acfbb00fe01e49268257189d0f861db8ed6877f0edc0de40cf80ea3eec01980cf28e50e3658e838d145a13bc513438d89e61424601422384462e7c2cb8b808447164464640a5814a0bac34a873e83fb40bc66641fb89c60bac272412d825a07ea0c5c81100f9023e029800080fb099421140779daa493a029c05300ea108408b82f1082a046c089807700fa2a8c2d4808f09560e340fe84b1015a088c1dc818b2a220efa111c38d095601d4873841500d6046c0898aa305ee0ecc1f084e90d8a46d43f8961704920f8c1b5822305ee009c775964f25fe141c98143e185ee17ecb27857c83fb014c03a90e7074a125c03b85a9011e0e342558117082a01ac21082f10236044c03e8aa3096207f41df80ad27961fd462483e0892f045c08d811302b615720fec075022e014c04780770b520e3425590e7082a01ac2108aa30e0612942a285cb085a07f21f0c7f105ee17ecb248fa52c9e227c30543bfa1ce0bdc27480c10bf6593c0958ac916690e36210811705e2046c08982f72c524cbc27484970961062e03a811300a6105408b85a9011e12ac1dc90e700d60bdc316854b0a8a1c0c38d92870bf602fe72b8026811f01d402985a9022e0bc420a811b022601dc03e8aa308c60f840478321074a0a347e78f071cd602fc8bf9010817f01d4080887d110a232442488290316153c2d18f32811f045c02984150842044c08d80bf00fa023c06087c10a61030645384b4817f01d42d48113011e13a41f0805321ce045c21082f1082a046c55182f70a96257c38184b51d1e2e9c5e38bc5177e009c35b84fb27ba31ac7d4408f87c201d402990e70b52105403581170236044c03b807d1546040423187f52c5203041d6838d011e3f3c7838e6b005e02fc42188c9274a13441df40c1818201d408d83e100a610540898aa30772544476a854b1d1e14c62158bbc81830f84029811705e21054551810106423ecc808856d0c4a39ac8bf80ad005e22040608f3287c301d403e80770226046c02982f10ac615fc2988aa30af60f8487383bf88560efa2d1c06b1eea233c4128ac325b90f8620a806b08420ecc1d69511254e1df425a93231eea20941f0457f80ea16a40898aa309d254442bf45318ac615ec02990e7022e108417884150236044c03b807d15460bdc080857f07660eb4a8884b5051a1f04298964c8af7014c30984150842)))) (q (q (ReplayFast.packedGroup 6 0x27360078017163d234675b8ffd0c4a051e018814704f508a612b8075045201e403f8c4311a126ee0198201129926e612681ca936f163c98741a580ca0944495892d10c621440d2822f0ca5268e0198e6c850f0a1c1b3415984b205644e9918b06bd26865c88d6c93171c347cc498980d20e745c1497f87d233d24bec3bd270122363bc862b0a965b2433e867f111a1afc31d880d0cc6176c3df84a492f31de433f464ba482192c402497792ee33ac7614977865e3a1a1e2c1c7078925ae0a28ea692bb598414b82a51dfd255e172964492a700d46878053229d247e406879711c5244695f8529202d242e5a08b47167e49d45a446f992fe1be2456c3391d851a46979801d1c4d194e128920e8bab283c2ea8a150a222e6a1eac07505f10bae48182eb075e1d3432983d50d224c6420643d584c2205c0c3915f075e1fc41ea95228d23098440b8db5075e25243f182e523c241d42c6465384c2205c0c38db522be0ebc1e58d7d04921f8c3ae43d59b4a3a82175c18704c24cc2170d4992c5622a20adc7e12bc1053612594ee814b04bc1a387a502b61dec05288ad029a1cfc75082eb06e635fa052c15b0d220b8468d952501490bae3bd83470e7e3a843cc8347025e1e9469c8ea12706194a0adc347025e1e9420f815b0842242a0adc37307aa2c148b482df05d61b9466440a58ef60d1c13680a5075a107c0ad922b126e0be2485d0311a721b8c19d49059d261efc58448f5abfa19542868aa491e32c14821486590ca2f4205dc0370175235e9268d9a91a3095c17343f5867a00c41fa461b825e00e41a3861a83f74b2c05681fa918b1b0496593e691831324b7748ada7860b7400b8379186919ee315867a91572bfca688a2e914b00f49e84827874252aa2c3c41319bd12d62c384b485d70bac61a44278ec23b0a049c4270126209a44ec625044d2256274802c810b2a8c23b80848a4301349c980530a4121564ce8f6c8ee3222c27241ed8ee23aac71d81ed1d8d207e20f8a9c8293518c0a44095896e42e2020c041012a207a3b8c77103d6079c73947719cb607a47dc46cb83ce1b2a37dc3b30cf10cae7fa8f271eaa3fcc1958fa48d9739cc3d78e7482431ebc31181208ae342cc278c1170fc113b60298082861f3414619820a85d3107c0e08006856f415445286ed056d08ce31188ad0e2902ee0278473010d001e174800705aa105417882f7020213b4119832107660e940ed88951f523ff403486251c36045c99786fb1cce02b479580911b2e02ec7ac83471cfd08ce27682e9000e0b5420a842105e2099417b8233075a439c5ef830f0226125c12f8ac8861f494ca4c8e0c846713b4174800705aa1054035842105e2099403a82f703b60ee47d48ffd0c4a08cc795830f24a6386c1b880691eb20c9c53e430f882a3ea421081010226045c0ad830f1ccd08ce119964e89db001c17b80cd084213c460284ed237e2ff2278c00705ee033421091bf29fd0ba6003842105ee46f406688d684670bdc4688d3d0d2a0ba2003c4f105aa0bc403a82f715062fbc5f38ba901d623045f6941304a6202436583b3075a2eec0038bcf1156354c0bd8771113a2284458892f118a08ccac585e923f215c45f4843925b22faa278cbe705ee2fbc5f284f105aa0bc446b88551ffa0a6c0ed82a71e020eb49978e1c90ab2f9c17b8bef17ca13c446b82f111e2076c42a48f185ee2abc5f38bef17ca13c417883b321ce2f7c39288aa91af0bc417b867f07664c243bc88ab17bd23561bb8d8091a7439c48248d180ea004400e94a1014232da460c421237d0f061d983a515d90b561e082d49147170c18643c188422cfc46090e70256045c30582f7168e0bc45998101168a228c1e08b3a914704042b78b4504a6182c17b8b470d6a2cccb01864d08c6368c8fc88f111ce228c493919b293e310216ac12b082a108417882f702022ccc59f8b470ade03ac35a88c12046439c5a2880904a60f0459d80531396009c72b858f14b24f7421c82d4878315bc12988090d6a0e3c95595fd293a580c5a48927075a239c59b91f9078253f2460c2f7168e2cfc78884f1237e2cf244ac075112a2a4245ed4eb113922ae20a8207130e1054035842105e2099403a82f7025e00f498b817302b6211c12f489f8e4a332a09cd49f125625b440394e70e7a0a7409c489580ea0bdc080856f151e2a1c53d8a7f234a254c86788af12f921b6aca8dfe82b709942ae815b010201f242ac34108f62fc45f38b3b17522e5c8d246cb80ea0bdc5f68a8317de2ea40ed82530d9516f61ab8db882b716f40ad4847818607e4421d03d186520ae6dc89cb02221b3a155c39704fe0aaa185c60f06160a4a414c0370b3120163c987cc8f971334a4547c19ce212e4733479f8c4a1e7a3dbc5fb05ee0e323dac34d0aa10d067f184af1fe10c161a081250dda0c12380d36d211a0c6a00fc01f11a117de1d885f6893b098424e401b80361c0222dc23f08b51e963fa88c08eff00dc423475d80a235da186c3fd1ac5075e0eb830c8d8f2a8c04540f58d8e03d23a9c60514b90a2e1908a3c82d757a4145416182c205aa3a7c26f140d08c601982308e8f00e44e647038c8e2ada0bcc25902f1174640185d08e03003c50245b584de1c022d4c1011715116631e84588b0301ac69443df80d60f7a2b7ca7100ea282a27acb210226) (q (ReplayFast.packedGroup 6 0x354439f860d0eb2168a22ccfbb1e261fdc1d9955e86b700ec1b0835b0e9e132405191ee83bb00ec46040cd805211c445486390c560bdc33c87eb0fea0662014c029010b417401d862b0b4e0d148308459188a3eec2444029810a10540144085805a0002014c085019a18ac83d80290db20bdc873815280533e9401680cd007600a4242867f0afe1f9c0ee82d500f9077617c96b908cd00a618180cd0052417401d82f70dca439c0ee88150f5202340e98c948f53265c3e787a90f5520561d8947c8f572d2c3d58aec83bb0bcc17b83030f9e18ac83d905d26861ea433e8d8311c643fc0ec81dd06c20d7c1d2908083bb15040b781dd24fd1ea631583b31a764cec1b046d98cf619fc40a8a350202325a2dac7ad1f4d12260c6888a819b15b400084150199119e8b6808d1859033606684670ada00a482e830306421f3c244816f0c160d7c2da862b0c7e12148a8943d06e24eb43bd87730d86006477187ec8b6b58fc77487af17e628cc0338e1926ca3842244c4670ada18ac32680e9091258fc77487af07620ecc1d290e7128d12268a883a92d8d119e2b682f7090a19fc1d99614819b03341d98a80819b18ac82e8c45068a33c483d86d71032205433f40858c560ca2014c56d00023fd4315907b20ba00a41d98cf10cfe3114918881902a500a60668ff520ba00a42338fd3053227147854029a02a021476180cd1fea18ac83d905d060600a41d98c4480530a6401484ab0c560c841a284891f823bdc34484850da209da244c2990c4a12ac3158045091216d42698fe68913454477c84d322a219fc33e8f0f0da218bc24488cd088916d61da8a9700c63c2c42d8a44868b169c27140cd810a15b471a905d1c260c0c7178ec31fea18ac83d803b064200c49b287b31c16105419086251d8600c413d887d20b212ac709868904ee1b441ae834521ce03321a2ce1309a216d49fb8e2283d30d140004085a0ba05a40428e2b20ba1504181802b201e0c8480490151fce18949b2827b0f6621f47db88ff11be0d2c7b34085807600b461780848293212442e81e9097e0522149c7a905251a8e12a86d88a2b038c086919d246d122634488f711ba42b428a84890b261a8a4e7c25b139d274e65889d319591cce28694f08c930a3c6c094a321d5033606681a280b3192402c8cba8e433eec39087331ba529067fc87af1ff5289e1c78a80941f3eec78a484384020324061884289070964921806b23da120c10e415f82fa0944032815e9223168460044f987461cf4a1b817b04fe53b2228c58f048e244429484510f35057e27c815e91c309840c483b711c2485c6d0483b8362000211ac2352db91fe601a87f9022e34fca41883a93ff09840c3940c878f249c49688b910a24ab41e349ef974a2d9c1ca8b5e8f9b01d47dd8189218a44340dd804f17f2043a3c9c7eb0fea391a397c7cd0e5e1e4a49dc9c91a9923a65958954918f16745ca48ad81161dac24740ff8f361ea2028c05101fd1fb67dd8dd324111f8ea38858d0fda4aba3e1cff31fde385c7f48ff5005629023c4c625149a1eb463c4755970e27ba378cfbb1b151a4e5198a1b145623a4513440b9462287c2058a2c81a700e4069893a8d231eb427e44379c3e1eb470e4417a8e200ccae89483118e1fca1c0c33711590dd66db8ff2869f52c4ae8434d81424b0218cc513100e018c1d182da85231a4c17c4133869a1bc40998a0f07020dd437b834d294a0c643c4800082671f0c37b834d0f7e0d3c1fe87f5063a00640998291082a0e2a1a7c26f264d0c663e186f7069a0ff43df831916160c74099834f213e1bdc1a683fd063a0c643e187bf1616004ca52841b153a000218cc7c50fc618b437b834d07fa0c74009875504de50c4a9e801d289610dc88c87c30d220c64827908d0032572454c813308f2105c4ff4437899e10da54cc7550f7e1f0c47190968eab1bdc1a683fd063a004c31687c30f7e09bc6e98a0f16161d5421b9063129311dc000475586321d541378dd3129210ac33e906295131054540c56d000129ae9a980008fc70ff437b834d14d645b418e42918fc60a42535c4090b8e1bdc12d881108460c341a4924306392976040842294b701d40b1821d2aa6073c58b8d37217929667dd8dd294a306ac0d480008b0f34b42c345359a5a14d251ecd2d1ad1285e696932c942b34b492348739a5a21ca419cd2d106521d66968874927b34b449e49399a5a24e2507c7c30f7e176a479c7991ac922ae4558aff0a1e144460c458d80964aba176c2ed0b190cbe7cb832f1e7d22be05c802690bf23cc6b0440b900e27d43ad825306c605ec1cd873d141e24acb2f858f142a28cc20580270b2a28ac3cb8ee5143a05140d0952710be1c144578b0f299653da205d55d08160ee250ad65f0b1e0d8c8438593004e28ac0ea8c95143a2d742b48a20941f1cf41cd817b100e218c458896d25c20dbc14e8a0a8347068c36b495f8c52257c30c494797b22fcc60e8a3318462a4c0988946941b098499040d381a606ac0d889649413472406b48bd81e605e4532486d917a25ba161c2c310da27643068613030e3d42332ca0907461992504cc55154d281e9a99664940b10ac3db4a018b623f2a4fed495178d27c621c91f085c30b843218ca4920b2c243e1890493df479427449e986823ff24e9d67b0bfd273e0e983fb0431) (ReplayFast.packedGroup 6 0x2954274434f84620d3c22f8ea68a57319caad852d1e25117e239805308ee00dc7d28fb31f6a3e6c018938b22823baa1a7c231085a11cc2158053006e01ac2a58541069e117c295888b1e264a1c362853302e6555c86684a68a6708c4239806b006e14ac2a58477085a15044458b2708be10ac029816f068e335439c452b80d600dc1188473069e014c89c445f89c61dc40978afa869f01e40ab85a70ee10ab619b952a846300dc03585a30aca0ab43fa87eb0fe208c4218834f010e005c0248c2f1a9a045c2a78458869f01ac2d18565055a08c4218862b0fd61fd401b854106fa021c08b87e102b630bc49d808a846300dc3558241286230bc118854d0a6614ac445845e84631aac617907b0fea00dc2a08afb069e04bc3208230855b168c2b2803700d60ab49a88607017601ac27188a91e26354466a89c916c50ab601b84cd099230bc3a784e31b16153429682ad26b115962d1862d0d5630bc69b434fa21a1594062834e852b08e414a45a3806e15b405d8087009a168a3a7cc2f1b5e418484492ae8e7300247d982a52c010df61b0837c8bab1334476449580f206d414682e318ae04f424a45a39dd658021becd330ab60df21f0d35f13bd058675383371e71040e081806b04c21ce42ea81610e9e005c3f981f914c105860818d370e71040e13084230fd201ac39c874f0b461fac24790fd00ea06f408181bf218e582c0c296e7149600242ea8fa5066605841f0474f8022268a39cc73904c206ec59785d48e73058c2ea46fb80ea06f411a894c8dbb00f401b81bc8bab240c247800100121b7413084230fd243f403a856717f24b0433f87392d0a475c01a96650baa1bea39cc2f90cfe4b2c4ee966512151bee6348ac71fe11b7636e848f120619fc0ed8fb28dbb240c24790fd232a01d45f9802717e2288c5f68bef03b6168445987af0ec5159e0c487cd0acd1b668448ed68bd701d463b44ed89da021a2d3c8f92585168e4a0859923c512be0c3946e86bb09844ff8ed71da904f603c807f104903ee0d581b1058903369a88000811f50e41ae8bc8801317ac36e8dfd006e169c004808f01aa4b047be80cd1f21002607d813d0dba37f42d385a31f1e3e040048e511f221b642398f7928ba59ac4ab84ae8db34d4440c86d68bd7169c36e8dfd219a03ec09e85eb0b463e3c7c086dd1bfa54fc25786bf0d86478476f829b16c912be2d185a5027903ee09e86dd1bfa00dc7dd80090d8212bc07d8017003a362c4258f12895f1b746fe813d0d8200dc2d38fbb0efe44e478940fb8dba37f409e86c1006e3eec25784e9047203ec0fa44af8dba02ec6fe413d8b4e04f47c090e7115504f67c085a31f1e3e4436a813d1a31105e2c98a2a827b3e442d38f810dba37f425584af2236158c7be40cd899a3e3436e8dfd006e3eec215813d0fc6105c74d80cd1ee117ae2d185a70bd659ac50545eb9f02168c7c78f910daa169c51786dd1bfa255c2d245a78dba37f402982f70b463e3c7c08f910daa2fbc23280bb1ef1168e36e856d1bf916161c68bf50a15023e00481dd011e1aaa2c1c7390f161c1c3ff893928c115ee94a89fa8ad7110c000426384c64c8229ace011ca5146e12988070bd624ac48794f310c61cec8ed8469295d134e4fb96ce895b0bdc33d448ba6e62932244c4bd1cd5119e6f484b91bc911662c28fcb0fb11146061903d03fd088e1118b7f118e2e62212c31723220c6a1e6c5db079a260a1c3c3210af631ea18fccaf0a2632aa184c36106be30c41b9831e860b3eac7ad8f2d1d7240041828fde848b379483b8582819b00c419e938680ab15ac6a8402980520c248e4816f00aa10ac0668477070e0d7c1b0824506c20b543db9618870f00a41adc47707790c260148477077a00a4215959f272e00ec02a81191b3e03344c983870612496c1ad430980d6015403a802908e218ac2a3853906be0d841b9830903290d6e014842b2b3e4e5c01d80550232367c066806b00ea0bdc23b862b0f9e00041d983a50cf2065431d84510f6e3fba119c3b10379026e806900f0c462222037cc812a8a1dcc6644055805210ac066806f08b200a4368806f08560d6c066847700760c8402a8fb51c0a51cc78e802b197a12bc25c8fa301363ec202ac0290da201bc21580cd08ee00ec19080551c564054a398f37005632f425784b91fce403c04dd0d70fb10156014806f08560d6c066847708e2118c01d832104663f4471494731e6a00ac477887d20aa232482c842500aa264c7f2405589a646144b4809b09163c2416584ad23ba015480644258d061a347ea8fe4846700ec11986830d121a2c7ea94731e4508ce31187af0da21a94119894f0dd6221c87a8e21124a15046e8406f805210ac1ad847700760c847d28e171fea01bc3688ff30f5e188ca398f27005609ec345934e80df00a41ad842b007602c419094731e4e01bc1d9939e80df3e9423b8e1700563fd44778885107e21f4822862708e23f0c022842508c637dc77d96191fe601bc80f9611278a1a2c04c853488b3282448b435b805210148bd43098a361582066c02908e200ec0668fbb061207743b8840522d90c26066862b005211c4184835a8623480c9188678861300a4238862b0612480c91886fa861318ac01d802908e2033422c8fbb09921f64051816f06be0c24188813b1d2a50c42a685b120d6))) (q (ReplayFast.packedGroup 6 0x3fa401590268ea7297cabc890c8e9f00745be474d9f76095c39c874d249a4f8a3a6c07f04651d2696f8dc12cbd1ce67dd89cc8e432264915471fa552478a229c61308a51bfe9a380088de3151410e457980d615e2040c3e901010d9e36086f0832306441b3415b822e056a36fc23d11a9190603a864083a308f40e840ab987602aa302c11721c516f630285bc826704cc71846d9800e2bba00dc0190035116e01c845a84fb0bdc13e46c9a59a074c37f83dc8d8b183c3a9428b96060a2a137c26f1ad51b0e2ad922e8d5706cc5984665914e36a2166c50f05990abe95982ae8cc736b46674641847221da2e7c6290cc507460e885ce86d706b41b54589a8ee16222aec2650ab90e160c3838489771b2425d45bd8c1e32fa2d5c1170ed50f3603a8ce084db09b48ad437f87a60dfc1e645a9854a3ada2d2ce9b054a0a5c74143259d863d9c19289768b47001c0454491854a4dc46e343e591220d7a0ecc49103b2362421991a0857310544d38e4a827b3eec09e807f05720f922c6c7c11ced15e6ab1871f246914963cb85af1dc908ae401947483df24ac49488632192068411581ee890f1fcc27644178e96271a1c9ca9d07790d3e6848486819b29ac2d2834f0dc6033457b80cd069e1b8c36186bf23c22572066c34f0dc603345c295db0a961c8420b8cf716a90d3e53590df07260bdc1a78a7287270bdc50890e7072616a45b6439387260bdc54084d9869e11e21c9c2f70b190d3e2d580371f760e4c2928871069e448a1c9c5ab006e3eec066839320c613642bc87b68b2f43944f045798db2448a26cc4ed009601341c5866500110e4e52985ab19cd0336540942114d6165c066855b26be152c2bc800100a611cc01b85451f765a645298a3708be3c4c11c8ed713f213641c98d1d147e31442898c5289b315142a58e9b028a136401345979502205c00087851a3a1d2489a895d16790336540855b0c5a03322c6c5ab000115968c18b3c8a6f087429b40bf843a02fa2a7c0a12b5d14ce3138625200114b613f886c8a03045c06b43898fde35f41c4834b1d4113d633591fc89cb1b8c4af44dd8206022a25cc1a90b19125e7dd8ca509da169c7c944959152022220bc62d0dee29621bec05303810cbe4d3832e866b1d344da42e9949248c4521427d8d861b04a90417f90060cd435d802705d2125421d82530bbe0c842318a0b02fe0eb4518870d11ea196c3b486df145e25cc28086d7125e0df20bfc19708c64604401843b1416177c0bf94d304fa105c4558a2f293a196493b892a882f206c17997010e1105fe0cb84632302282c40182530bbe28a40bf817d28d2218ca6d850111561b5c495837d86fa263420b85e6892b118c24a42e9866a118c1748495800e0022174c3350d76009c401843b04a6177c2318a1f092a1404286837d05d228ac5058593289e45d4b814495866a065c23191812a590cd61c9839d166e0e841ce8335092a094c5a48a0b16660bdc5a3850d0d6e580c3268d1c892b0bc45054335873a200c032850f260e0c044f98927125a02c401388b910a2194c116822f1a8a04fc192833515664c4459c443b8a1e069498342e99f7613d41748a2e86fb2ff417b8a2485d3263436b41b79832307c0db8bc6830722acb518916829b05140bd873d05fa4adc0a64081838e4a8a003d0e705ee0ba433f807501020df400380f305e20e3c21d84950306125a24ac38f05d210ec03a82f70cfe02041be800701e610541788495074a125e1c69182892b01d417b81db06fa0ee45ef8e8f06e2460a21dc07505ee2d1459d8a7116922d1c12988f485d301d4040837d000e03cc178841504ca0bdc1d683b3071a4c245ef82e90876460c5a28b3b168e143422b443b84761de42de42f5a4a61de44c342e9a612001c07982f1075a0e341d9807501020df413282f70bc22dcc09589ad2c310206040930905d202041d980750d8e596400380f3082a0bc4210826517be0ecc1d68497249e3b541454081800e03cc178807505d2528493486c72cb2105417b81db21ce0bd41d2808117be3ecc19e8ebe85eb01d417b81db02020ee41908f331cd63fc404889ad09560bd21edc07505ee2d1459d8a7116662d1c12993ea871b526432184e883070e9420a806b04ca00f4423855c81030e940358265007a1574040903d03050df608b808a84632c141ed92dc809f10ac2b8402d809e08c4016808380a6001a016c231005a020c4ee8fa521ce3bac0a942ad86e21252041c42b0462439c1c68fa4809f08c4016804f0ab61514b4c8fa50112444448b404f846200b4041854b0a8e34cc027842b1f6a3ec47db8f651f4a12e43d689d2809f020c2a3854b0f9e08c40168d330a8200dc0358597002e013c02689451db22e3c5d28b9316f210ec7d08f9f0f5a3e72041c0bb055a020c118802d0e71020e118802d006e13740298fa506fa15140418a5310e23b642478ce88107014c8e4901d26c2020a26ed32906f90ab61568fa5085608c40168117106a137476c8152855b00dc118802d06fa14fc2a2842b010e013476c8ea71f6a00247d78ae90c4a0ab226ec4dd2aaa022a1a7c23f04721b6454e4231846211cc965842b00a611dc01b806b069e01e4296912309ca13a43f586c52c8a461c5ab8c571f4a3b64292452d84620d3c23992cb08ee01ac36c805305f21084857445f89ca) (q (ReplayFast.packedGroup 6 0x307c48b8441181908b6547814504aa177c2c781010b5e170c60a850b17fa07242eb90c912521792030c58f021630841a783e917c21e6444f810b1842142412a858f0642307c55489990bd22a3c495892d2dfa21445a38bd502125674928873d00c208b411782fc869f142412a8107155217a48fa8d5e820f240c5a38a8f00c6041a195c7c507fa2f840e38d5f0fa62aa4040889b17a90c961cf8391073a307c5ea82eb151d042e1f7810a862722bc5fe42fd92da22c4033806300ba09542c785c7178e0bf45378afd162600044a0838f082a0edc5798b2d0552201cae9876516361c14358927c85fb25b4458805d151e25040008bd5071e0edc154836d183e2aa417e876521da2602154c2a905420dba159d48b1b710a0e4bb8339064909be6688bfe833f5af43c2418b8c621884248416d8b1e062c0b684092aba08cc2e08b430b222d120b6c58f261e067c0b6422387422d22107c16f0e9905b60c591c9041e28640c584ab0b1e088c5cf955703aa142464a825b16be05b40b189c9139e0d3c20a8cf684cf1054119c25b03aa2654028821882db083c2c7818b0956088c0ea825b02da110c12d800100a20ef410c416d84b607544ca821702da0e4a107c4ab05ee099c1078b9f1746141c5cf807514f2094c17b8ba30e324fa41788b4e841f099c0cfc59d1689062e0c589b71589062e0c596771689066e4088dec8317167c0134181837e06ec03c85a682bf44e48668037009a008a06fc035092d025e40b83b70975024e5a2809301be025c075c5090a0e0c4c50540df812616bc0758a0b0126009c5a28b4b01be2cd41f780970217200c25492c681bf009c5a28b4b238e24b44288929219224ac458880301d6282c04989a90b5a2cf409692c7204243cc116822f01c2038c06f802b16720174ac883f9132e248c09f8b3705f608cc538819b02820db41b48743050503ae0498027168a093c17b8b470b5e2d2c1788b330d6e185404bc5ad1679024e0138b45049e163c5a181c90126025c505856f05ee01d45a388090b862cf428388fb1252432408580eb166a101c1e040eba57605141f39591016203aa085c2651022108cb1983e725762cd2075c18b04ca001c1be82d4816f139c59f40978202024c0138b43168a093c2c785c3167a04b406b8509012e1f4c3ed880710122d245a38725016e256c48a89270bc902de0e4847d167e1b042c48b37016e199c50a83e702f6240c53840b781c6057a04bcb450b862cf42848b430392093c4d4858f130217a44938929125a245447288510216042492880e101c6037c0158b3f16663ab42738c1708f639242b984c323ce1a2cb1882b281272d0c2e58027169610ac075809716821e345a288030392093c2c78b3b0a1e17a42bb892b125a11ec4878851012629c405b810d00ba06044a08b3682bf0bcc59940b7845e038c0728b33167e1f4421c855923e21cec59b82eb1691024e12788030a1e17a44938915190e148c49688511252258c495886303921e342bb830102fa057c3298065016e03840cf809303ce4ae2075c0971682163c505826f01d5025e2558b4510060724127858f0656282c2b782f7168e10ac59d80970a1a52744998a3d01d7083c59b409785ee2d1c3c68b451006072412789a916761434a4e8577125e025c10782f1166e2ccc1ed858701d61a6c34f87410e8620c2195c78d168a200c19580e301ca2ccc59f96a309ce2cec23d850f13810cae5a2842b0202200c1278b3b0a1e17a449691b700ba249c48a8c870a3e200c127832b23022d241309321027e05a40f88b3486572cec5058c65164629c41c7843a83030604208824f2e065a0c49580e301ca243c5998b3f2d7647c2137c1810e8a10443c68b45049e0bdc5a392732e061744b418b3f12561abc06e890f13e213a2107cb4505ee2d1c080856f05e22ccc20986b7041e2d2440b878d075a01f41f3855f0e0a226a107c25305ae1744493873b0e7a24545a08b370582321a106c0750ecd063e2c08213184d054e1a3812f0f4a09ba063cb1100d901461068203041e490c0b7938500d607e40b180390886152c063809d2d82222c98b874700a2063c23c815324a6089c7068b5282a7460c0a9418f831e083403580c7013a00e4101820f24864c5c44593851ab21b5a0c7c20d0a96063c113cff5067e3e92052ccb90149063e106806b0072080c1079243018e4c5cb60888b00a202743a3816f0a9607e40b18443270a0e3c0c78cb9014a1504b3e8227085651cc25a422780d64c5c4458770831f0ee45e483630eb23fd470b8efb2c323f0c28f862709a6089c26f84d716b5031e2a5820303f2058c0b79385041a01ac01c82490ea20ee481e837706f6063c1b9907d018e02842c2832a8ea3080c0fc82490a96058c221820d041e490c0b7938500d632e440b85410ea25444953877d2d620f4c41b89a1134a11e422f800720c61d4c10387588ea3150410688171972152c1018163041e490c0b7938500d618acb3e877f085611c40528b270f6e08340b78cb9014a152c1038750814b0294890475182c6083465c820303f209242a0820f270a05bc921854b102e59f43bf84710a3a35043b9936708561d44221803901aa27f4b1f812a8eff18ac1c78085000e0ca41e987718dae081c39b476996922dc45ba8a7502a634445a94759ac323e9470b8fef1fea) (ReplayFast.packedGroup 6 0x15c606838f075a2f5486084150b8a08cc60a410982125ae45e3881700ae3034b7285c90e4a55746ee88f3075a30545f090bf17a90426b5c8bc7102e015c606805f151e439c60c825307ce4e6c65c838f17aa042461085c90e4a23cc8168be114ee569c73c88b5027e2192084c3eb17c201a62e28061939e014415e405fa1ce09840348bc70762018460f82eb102e0f5c3c9872d02aa017a030c061021227fc5ea410980d22f1c1d88109001101a60308c1900ea28bc0348c1f1552043c1d58b4717aa39f45f78139116a24bc09489548273306402b8c0d145e562c5d8813912e624bc489895523e25aec48b4139871e4a4417d92df082a3982087c069064201844ff843f001101a61db810e80c3306403a8a2f02c605a40138bc704c201a41f383ef07d2240c6108be1225a5bf421f820d11460182034cc1900d205a45e3816300ea28bc087838f041a10ac030c02717fa0c4c2cf80611cd1043e004810b864a2d1a034c169178e055c60c80690ffa2aa440182eb076e07f461080090e4a269a034cc1917de01d44558163004e04fc517930706ca24a460a90c900d2163c2d68313034d01a603a8a2f1832015c6068bef260e24ac4b6813f1156058c0138365182a01a4610819b0e0a1c9460f9547264901a660c88ab0b423fba02bc057151e042c0b180270eda15042a3815702d2152c886908d06362f1c3f4913f183201a40878c61082a0cba085c057151e06240858261141a44940dd80bb178e203c4ce84150a7e36e2087c057151e3eec2cf859517fa3054218885f2a75042e02b8a8f00d230642e680bb04c5041e8738c1880d33084034810682130e645a34107804e015c5478261020e307c3a589eb11c20edc3e6410780ae2a3c13085df020e1d5c94f908d075627fc4a087cd08ea150c08495da820f2d1c02b8a8f0eda09846108075145e09545ea8e7d17de041c63690c5027e05a4a478079178e09b42b481f117c21e8c60a410780ae2a3c03a8a2f17aa30842ef83b1178e1c34085856917fa2f8463e8c152532060c1ea406980ae2a3c03a8a2f0312058c03483b707620eac5a38c1f178e2f542b48e7d17c22fbc4e783fb0b8a08a2034c057151e095c250405780ae01a40a6818305f1015e0348a2f00ae307c0a68c1904a6527c4968851168e0e8c15f40f187462d1a034c057183e053460c810701e22fbc003955d184205fc5e38405168e076c33f83a300d23e1429a89ad0162579a078c057029a041c7dd805301e20bc409c810f01e622f4170819082732f5460f8c1902722d1a087c053029a041c7dd810e81e3014c02b8c1f029a30640838fbb03260634a4f892711ce08bc0ba8c0503322ec4078828702f108be02982f1176206645328c04833313dc8fc418d820e3eec029814d0326043c0bac053284a351c2258b892a01043e59087b680af043c0a68c1900ae2fbc08388172d722f1c0bf8c210e4a5ac2087c14d1832015c0838bef2d722f1c0bf8c212aba102439283ad04760aba02bc14d020e065c7dd8175168e5ae45e3832500ae063423a90cd253e01cc28e899d05f2012c1b5810f03063a620c6c175168e015c083814d2d722f1c3368001075a10542ab82f903061de4b5c8207014a0bd202bc10702ea5ae45e3825b00a600043bc83ad00ae1054178882a82eb1d2c0a68109102e4a143be872d178e105438d872d0a7e152c3808ac8829b4724083d0e7020e30840138c19100605340ba8c1f05ae24ac43188b112da06341d28198831b041c6108c19004e05340ba8c1f05ae249c45c892b12da22c44318803031a06665ea92f10e7a50dc14e8b46831b072c84c41758e961cb440b8198829b306401381071842065c5e383ef028a501460f818d045a053420a8ea7007a05ca0a6ce9b02e20002083c107178e053440587270766417a0a6c14d2cee30620a6cc1f029a041c5e38027155205d45ea822f124e24544cb852517c230540e387910b2a0b042ba422fadee49e460a41b792565bdc2928c1482eb092c4e38c152dee24ac2039082829b1fbc3f481072b1e2f1a083d677004e05141168107029a30644e38c151f76002400381752856105444f41758b2a307cb7b853d124e05d447390ab05e230145d892391a31053660c814504961d5c3a58bd5183e2aa40bd9585029a14f4382876f17c1041e11696770642009c0cb810707ce0fa45f08799113e08bc3ab81b705a2142a117ca2f045a59dc60c8811004e041c1f383e917c21e6444f8aa908762fbc60f814504963eec4e38c150b2a5bdc29e81ef02ea0c4c8a585c323762012116c39d168d041e5178c19028a0c840cb822d020e305420b8529211a06da083c59506ca2aa43a59319082a3e9c08385c317f908b6285842b1155072e17d8307243e2f82084c109025310ac285410980a610ac23c844b0f6d025e94888b72cbd018604b85af0b8630545fe806107ce5064437832a80c3025c2e1806117f9025e610880307de08b412a85df0b1e040404b8c1f0e1a26e43a485d9182a30345f08c7d0a162ff4a8d8c37027e04a204bcc21100608b412a85df0202025ca8d91c7027e24b41db8851037a0174084409798420fbc0f183211f76142c48b88ab0b5a30540e5870512060edc04b840d2bc636ec17c849305761a62116c5df0b1e04047dd8a8f028a08b461083ef02fe5014a5f93fb17de))))) (q (q (q (ReplayFast.packedGroup 6 0x6664ec86ef058906461f48026831b205c0cf41838db22daa0bec117069905e620a898681cb039435a86a282eb0ae472e4165a5d62cd20aac155001a3eec20a8c830b6d05567dd800d235232e4179967f02ca204c0aa86e682cb19d40abcb4514e22cd45a5817f1675055640986bf0d7a1b8c3608b01240a291a0a8c25b139e014488f4129825229da0a6c1630b8e10240e7414b889e2102077c259047e03b40779297042d04e63ff824b12860b5a094c31704fa48aa087d4991189042e27892c0803f000403f810f000201e403f82eb1f76466400f8dbb0215042650e8bc5283e2efa00fc66d00020bac7dd801f02ca4c7c38e401f8cea0414339866d00020bac8cc8fbb0212007407a801f2b8e1c8c3798261120604f420641098cea0414336800105d6466403c807f1f76008c0848eed0e460c54206890282130424b91410f80020bac40b8079020e3eec9af810b985a0bbc00e8109847207d2083d199112504160b183be81e30b2c4cd88f105dd039e1c2932e817b00d42768205029502d614f8b48812f04940204081882a00b203ecfbb02bd01a62ad8b4880bf189480c4057a66a59b2020c6210209003604081e300d20034517831317fa041c0f180d70a12398a006c00d071e0104029897d00be015c5474041801a017c547804100af03c460f404180d22ff404080411832167c02f8a8f04962fbc4d685e5124e22e44958863001a0e3c40b938105e204e45a38bc7072e1cb42038bd51842072c8b14041801a02f49848c1e801b439c02f8a8f0102092c0348bfd00ae30340be89d11832167c04b80e71842421c4018d6f1256249c49481430282218c45c896323b6003460f807d081e1e3c573921f2432071c1f6898513ce4ccc0208960801b092c843892b10c6476c49488e5124e24544b6890f1ade05040a188030b3e1cec4c887070e164c04a7996b7008a11a431881090a4e24244809051001a232c30180b5088a120427784c082134744764847f10f1039e04b8bc7183202040348bfd0b3e015c606805f151e092c0be89d10f4e149460a81c90212307c554873b0e92597c29e81b727fe249c0a1814110c6243c30f88e723b653cc0a88715008a11a4498896108fa13bc43080e72df1042604b8bc70e623064040806917fa167c203881100be2a3c1258fbb225e28bc28587c90bca50ac0d28bee812f306404081e300d22ff42cf8057181a017c547817d06421aec0a28c210a7a45dc60f850b0f6e26b4392805301e615741de8a02810301a45fe80270102307c12d96b9178e025c61085c10e4a0714aae8409183230541d685910b8e100c92183171e91025e04b80270102307cb5c8bc700be2a3c02b8c0d2352306412997031256218c45881090012476c1d68b4717aa018cac58a2f05e22ec2084c0270102307cb5c810b178d025e0408c1f004e01a45fe859d23523062040c0270102472460c408180ae30340348bfd00be2a3c129880701023084b728ddd081230542c8919f0e910206403805f151e094c02b8c0d00d22ff40be959b0b3a24ac4b68827178e10140408bd50736025c29e92fb0e91020602f8a8f00d22ff4acd8057181a201c495896d104e2f1c48794f30872249c48a859d04a605f44cb959917c21fac2078081182a178c8f381cd180a11ecb8588328103015c606805f151e201c0348bfd2b3624ac4b68827178e56643f3890f2602147c5004069810230848738c1900d2201c02b8c0d0e76017c5478253095604242c785c50b5a597c0138c151256249ca02878d03921384431890f116225b448a8bc729e647440878bd5132e2f845738971142e18d468b410f83921e34403873b04a610441cd8d67286e4bc42cd971d0ba2135415082d3050104260408c2100ae3034034873b21ce306402f8a8f02fa04240878129074a2d1c5ea814d004e0b5c2d0892b27fe218c45882a9286d05360878129074a2f540408c2121ce3064034880700be2a3c1298c95080a07548418c151256164cb2f4129810230848738c1900be2a3c5e3817f08562fba087c009021301a405ec05f01e22a3a040c06900be2a3c078806900be2a3c8738c1904a6015c606808108562fbc28d846b08ca275a040c081182a170c8738c1900d2201c02b8c0d0e76017c54782531f764dfc9ae907927fe574c09f843900ba16540138409164217cc48b913709d102068738c1900d2201c02b8c0d0e76017c547825302fa20446ee8525004e2f1c0a283a12a4e1c142d94069983e02f4610806917c20ff42004069817a308460f806902122f1a034cc1f00d2009c02b8c0d00be2a3c8738c1904a605f40a2808110c608b40d04081983e01a401383e900be2a3c0a2810f0fa602f461090e7183221ac45d95f901020f1460a8bd505f61e5c721410f817a308460f8069004e205c02f8a8f21ce30640878bc70e4a04a42ca85b3182904e602f8a8f13122d1a094c2530bce432c4bf410f983e02f46108109880e0ffa05ecc1f00d2009c02f8a8f21ce30642558803210e16844938929117243244b1807d12fe0fb43c7921f15ce25c490c89e70dda02f203ec057181a017c54790871256218c40b817d17c204245e383b307f2265c03e8bd5145e2d1c1cb806325c1042602f8a8f045a1aea034c81702122f84034970082135ae45e3805f151e042411680088213042461096b9178e) (ReplayFast.packedGroup 6 0x245c4c34109821200320d1ca81000e439c2b683b30ef2240c8c08a03178a28749f08bba82ab15b4b0c41518d2e5c8a0a6c6b70501004600b801109d903de01d80d4814f15b405340dd8ada06f2053c00100ef01dc1d880dd0ef218a4aaf877901ba45c4053877901ba3eec66485ce814f1de406e867f0ef2037403b80a7076245c2053c0dd120a43ec314807700ea03743bc833b1992557c33c863b0c7a10ac2f880a7029a1cc49a989051b9a1e5c23181970a96479407b86771ff23bf444e8e1881ef470c2fb8ac8814f3eec05340dd802601de873807701ba1de431482f72abe19e431e88a91b9a2a8c16a8a052c3101de06e842b02a2035c20a807706aa0e0a03bc41502a21de4314842100ee45c419d86791d26557c66480f70c7618f43cb87bd00d6029c2a58fef08ae470a03bc0dd082a01ac335807702aa15140d3416b874a0cc20aac77926fa45bc0e240f7885603763bc86c701ba19fc17b91810a8a49946fd40dd92f20bdc368815506aa0d2419087790c5219f431e860f0d8e454420a806b02a24a1c96581fb01ba08e412180f70bea39bc22a9181004e38140e58dd11be238a46f181e703d632f4a6491ac82ab05543bc841500d618a433e916f0c7a183c0a89377236222320aac7790cfe05ac0aa87790c5219f48b7863d0d8e4544382802507724a7c3b481a32c3105ae3bc8cf082ab1de4b64841500d618a433e863922de173c933415182a205543bc85c704e645bc9be807722e1054620a81550ef218a40a8867900d61de403b81a726f9054612d81550ef218fc1dc815124861544986816b00a2554a0aac7790c520d4c1a4806b03be5b2433e863b0c7a18e410281d10b9e14ec2d8856104b60e9467f82f321fe0554b4841d183a2077c1aa835328a208720e8c1df0d8e1de4314867d06aa0d4c2e2969703a108163bc867f03bf077c1a983550de1077e21583550ef218a40ef93530cf200ec2a281d183a24f8a0fec06b0076235a0efc25b03bd07c67aa8f271fd23fcc3cf8fa483bf15141a982f706aa073eaa989651ab1072e94d8a0b13ea286c50f84f9146107160358076835728e44cf8a5f00b615ea0d3d2410f29029e52984e31896029a012c6e3034e15b40128463060606aa0dbc3a507c906ae1de87ce834f15b40128463034e5b2417b8fbb035601dc2e7863b0c7a4994042854b0e6214fc2b081b700da1b5c22b41b7802606f20d3c02505ee118c0e281a7036e1dac50741c588c619bc19441b79f7659c42bf4025804a2a020d5c80d0c52069c3df89da834f3eecb388712804b118c7dd86e3034e203436887a7242a5b240db81c5082a1f94575856d152a18ac6228025014e0dd425881aa8393004c04541c5836e118c3718fbb242a5b240d3880d0b9e18a44af89db123e18f43df80a70dc6118cb648fbb12be18f43148345261e54a457580be836f118c446841513a906ae3128a03050a17e20d3c60f0c26182463a8d82834b45343c041a184aa143ca4e85d31a89066675a846b1d890596028820d0bb905564678694826f0a9c7ee40fbac3a3fc203dc3b302a901de37284e480b70fbc4b5401380ee152c1d88261082a026c179881b07560edc0cc81650026441c58895391791004e1d8801300ee098403a81ab082a03ec0cc83b70756206c179809b036604dc7dd807b162240c4950812f1a72087c3ce90650ebe1b04adb805a83330ec404d841507560edc03a8d832a7e0abc0cd4165876201dc0b18075082a06cc04d82f307560edc0cc8165033f151c3e741998756206c90986e682cb01ec0b281679b9238220b2cb4902ca3ef45a541378c1a181c309828f0b0240c403d90691ab903ee03b809b05e6206c1db80fb2d92059a03bd53f033e0ec404d881b07560edc130807722de46cc09b8cf31daa09f4373413787620edc1d58415013601d4927819a80ef01d41db83ab0762026c0cd819f082a098409b824300ed04de1db809b034201d41d583b10336067c1798415103609840cc8137249d068603a809b033e004c20a826126423eec5fc96852a8a251429d9240833f54fc1d8809b082a0eac1db80751406066a009c0370025066e5e489191669059e35e86e680f72f2459a8bbb150a191432d8de6802700ec130816726420bcc1d5809b082a206c1d883b700ea10cc21a819b0be241b40098011001e5b246c189db0dc64ce418d8797094e0ba42718ac900f5066e0b3843504c24c84009809b082a0ec41d583b7071e01d40cd864d1b061cd418d90e71b722f246148a1d178a57345dd419b85e60eac20a819b248a439c007828d2306024a0cdc41502ce129204dc19b076254fc179841510360eac1308fbb0856067c89386e30ada11c43328755248a06843db809a83434914a9f84a508561edcb0c8092833f10ac0cd83b12a7e10540cf81b3035a15f4016822910360f44373857902ca1edc4f188571cfd067e0cd83b105e6105440d83ab04c20f440cf409b88560ec4a9f82f3082a206c1d583b704c206ac2a585410a8e1f3c4078199004e026c27984ff03be21a20cfd245085a10aca9f80751f76498423c967b0dce418c15885790d7a598c230849b0a8e11bc2b287b70d02009c34988af1cc9066e1d8953f05e610541d5826100ea3eec215842f03ba035c58b939d0c8251cc926805111b6272452d842511ae5c642c782b31a19)) (q (ReplayFast.packedGroup 6 0x8c6fa86ed07ce001470e8e1b040e494c16e8379001e370c6ed802f11021c44856823b0cae4a3425585f88063008c1f3820724a60a9c6c78ffd1eb200ac87a87af0dda21f44408711119242b4018820905ba145c1bc8fc7001e011497a8041238a42942fe86850d0e1a245368fdd089213442a9404189564a344f440318d160ada007c0a1001d008e7ff82a71c3d002e5408af712ba254c005854b02d21b0a005ca8115ee00f44ae804d010e254c0b181af004608fc3ae82e31b02183c323821f25aa34242a0854b0a8e156c215931b2bb64074005402395022bdc01e895d009a021c4a98163002a20e420c90e70a96151c2ad842b2bb6002e28180ae800b38748f98e028007000c09b80bb259615b4165899b0016020c0118005006204ec04740319cfe36641a18096800b15b40058023008207dc3128e7f0062366405d92cb010600dc13d8883118600140cb8415103e00b48ab89e303ce0fdc3d780978a8a3c0a002c0310ada07dc312827b110a217400281e3012e278c266815a812f079c040404181764b2c04180370ada0b2c4cd82dd05c601340af813b18ae065c0da81ad249a025c0208eb91d0a43c42ea8e3680830b2c4cd80bb2596020c0af8197027615b40208125024e3d3a020c0311a5e010483f8ffd1106047e312827a812f3fdc75a80971ead008e05d92cb0016020c01b856d0596266c0118e7f1d720b74171804d02be04ec7428c57249a023c8788e3701b313c4a2d408f882a2b22011c0bb2596002c041856d0596266c0478023068650e409d8f028047002c0478533006202ec9658083006e0b2c4cd80d9009a057c09d819704f6221442e8d2f004604947ad402390ba00c46978149023e049472784f1004503662b6964e811f00c405d92cb0016020c2b682cb1336023c20a802d03d603641a4813b03ee18943d9827b07ea22141dd885d029e154209dc15f055a277206cc0bb2596020c165899b0276057c0cb80d9028d04ee01881f7043a1894092908481b30494093853f1ea5023e19e8080801700dc2b682cb12ba0b7402684ed032e023c06c800b06420d7467b400b8062002c1528ffd1e561894345827b10fa221482a885d29aa0ad2005c0311e2e3e1c7c2868b0c4a09ec020887d00161e1a06cc5a91d3502be7fb82a51f05023e01b856d12ba01342768ebb010e156caed8bc90616023c05d80d9046a065c17182dd0596266c102887b0276436c011842d015e127c30c8289221d081675d8037009a021c2b6855b2bb62f241b084ed00ea1f2c3a6842b0a0104de275800304620bc4305826324a60b7410482530c4a0b941658137040a387c316825f04f650ec43e81dd20aa25a470841378c16098c129925305ba082416582a7026e0cf420a8fa8826f189413d90f110fa4bd482a81dd12d204da131cdcf054e3ada12fc321067a0cb47018df506e204cc908877684a747347fe42318006586431582f3082a02946e64205868637bca1d90ef03ba3842001c003046200dc102856d082a2572118c3bd0005082679582a71bdd000e10480030462586211dce1b1c3a38443288f72846313ac1bc841f084208a436f823081f7108420f83790c5602944d98dcd0dc602a2007c7a10d2a10842ed40038412003c00180a715ed000eb0a949901f6000c91d8f6e81f73efc7c3400381f60d844c3860b0c4608ec6e78def0d1623bc00188831bea254442a8498847703ec1b089870c16188c13d82a311063a6c78b89510d16000c8508f3b10aa3dfa07dce1f05463e22007c209002a03ec0079618845f1a2c001400f814e261c315863f23ba449ca4c8379001e00641b881df1b9a23643fb82c9060a3e9411d822f1d8508ee3d790b70a7207c2117cf671e5e1e0cb028fe0845b24dc1ef896684530dc420f8421220d08262b682092c9d087e4ae80e7009a13b210ecf5905363b4a0a3c1470c42234210bc81b0eea1b9a104c037040b4cbc02689ff09d9077e20a80a480071bb400182b72449074617b800c839f1a942c1865e812302444179052816b00242ad95db1fe202d477d41cb8bda0a542f741c5a6aa4db418b41ab806a021c02681af00ea2fe457881631f7606ac1fe8811034e16bc3cb82f90f8e150c99382c71859069640581a4835706bc0d9912c834f2bc44a68bf903c1068e3348b3482130144ab640a5902e2a041d981a3014a09940b2854714b902960528a81034e439c3bc86ad08e219d42b683b31206193417c92cb0356081c0848a1d166a2f2c53e8063086d02960d1803d15020ecc48180a527a106ae33a8916834f2a041d981a3075a1de41c78903102e01ac0038aeb13aa439c0d38937083e04a45888736834f2a040d18aeb21ce18ac3bc89d5000e0ecc481867b12ce0be49658157149605520d1c1a3034e2a042b683ad0ef219d423881ab038a0bc489381cb2aa6570c65441cb8356071440b826502220bc498787cf07660eb48d895c504be36e421583c90c2227f47fc41c5a2f6096c0e741aba61e1f3c1d98903043a107c0e282f9259606ac05f41c5a61e07045028536834f2a042b683b3075a1de40d1867508e21ab40d382f1224e07144e5802714062a1470341c584ca0bc487383b3075a240c266803b022214e428e82090b621b3c4208db905aa18444fe963e834f2a043bc81a308e219d4873858f0766193417c92cb0212) (q (ReplayFast.packedGroup 6 0x154099802f11d6564c29c854510f5036e02a800301b63fca04ac0951e4d048e02a8e631fe612fc04a802f0d161a746f781231e5104ce02a8e630006188404a93a9110242b47f986d121523c9a08fc5eb040607e422140a181421f8a08acfbb0b164764074405580060154316854505ee07740588ff30c9a1884b3d89a914162ccc40d930f01c61b9c8578b450d5e296459f82552b3a1ba437a91ff109a214422c868b219e24b45a1896f26163f6c44b40839f76165a02ac0951fe6188417b86d1022a01540ee80830d16047c19081330ff202b2099c321005a5a3c0b28446823f000c3268275220621fc255904d0ae20552041c0031fe618843688f2f1e421a24041802d29820cfc9c8894e8107000c7f982f70da2002c3e5811e80ab025404180410c163fcc17b86d103ba000c08f868b09fa0ef402a411f9d0a3cbc7948f210d1212cc3c4408385ee020c26693d881070bdc3e581151fe6182c4c3811f10fe4134368800300ae020a08ac0950c9a59ec17b84630076077402081150266163c26687cb0482082c06b946d130e182411b824304ba16c418488db1a1904ce020860b00063fcc368813302be3f847fd8e1f0f0612ccb0d415f80063fbc1a186910c02122a099c64d0c163fcc3688ec31b9e3ac40cc86890d21045623180fb81f60bdc45640fb85ee0722056c1791d7502860b184b9022a4b0204ac64d012a028410b4095815a1b443108ff31cc6000c9d48881215a02547ec40db9cc659b443f904d0c4a1b449c48a6305e63f0c04cd4991df5011e3168132805f15b407d82f70da2398c20a80131036107c86690af042e011c7fe8f2b1f5200bc3458099017e3adc19e885704ee085425580db0681026601786d1000a01a427e404781f60bcc40d86e70d5e0bdc009808b08c642bc02e86d11cc6188404c8005005e011a04cc62101f60bcc40d86e70d5e0bdc009808b08c642bc02e86d12046000c023cb331352282c5388b3f08263b841288bad0a2a213486788e712de0b6426d8a63203e1a34023893f013220ca0adc1cf126903ee17980fb08c6010405d9063278e0bdc001815b006e3eec5fc808b207645220adc05d05ee282c5a48b4504aa25544968851175a04343608b5082ab576c1e140fb81f612c42559063278e000c17b8e63017604b45a493b504b62e24aed800b1b3903ee1798e6301f61b4400181551ffa2ab434480ad1fb90556310802f1a16220443f90ad209a298c33085fd0c5e1a9c8f08f0081f70bcc3688e63005e000c07d8f2d1e561884685935b155903ee07d882d1ff903ee31093a9110221fc856904d21524e2453180fa829f15b40ef800081e300d40438b4909da4d7c40b8893035e06a400f82df01e102a636f80a904910526359913c828f22844978954827716ac00041378d9a33ba083d0b1037503d60b08333067a3a6a06ec031035e20ea018c3b7026e457c03a8fbb01ba00c439c81bd1dae00dc23b90430ab618b47dd8817031a0be408380f481bb1b7406e96d702762a5400c9657028e31b411a81bd1dae361444a40199f76007400c81f48277156c2a586fa826f0edc09b812f01ba5b5c2a585410ab636ec315813b107a051e01e80751f7601042b68917037e06146c5413b876e04dc2a589490ab504de1db81370dee06ec39684ae826f04dc0dd81bd1dae156c6dd818911fa225209bd52301ba0ed4919405f8c4e017a06ec3b71a92151c06e4127815a3caa092c037090d048e29c8fe9109e15147fa40ffa9324e8207dcfc929323c0205ac3731da902be32a86591691025e03281a0811f002c0cf40838c3a419c27e40698a8e002c034854b00ab01542da8fac80d33eac2a5805480af3e943d78ff48083002c001804080ab293c52040418a96151c7d28fef1fea3fcc0b681228063152c018400b8006002c02a854b082a0104540806880831d6c0204055882a0116001800b06b60154239854b008a01a202ac0030012152c2a385410f85011623c85212bb5010637e95da80632a042ad40238c5619f200bc24708562be2005c00b0a963fd2005c0030016005c2a0870515123fc477d8f551fe616e430f86330a8e3fa421486ed1fde1eb4246897510b23f644b0802f11fe24d473193a30d06132402a401786a21504544803d025e3fc477d8fe91fe6187c31980170046151c0b992b51fde078c73188eb0f5a12340178fd9087a241c79340238c66187c7f985411fd2065c03a81b302c6385c01585471fde12347ec87d911d6010c32a8270802f04bc00b83b71691005e1a885411fd21bac7f98547256a3fbc73180570e1d002e3828a890169000e001800b082a000c002862b0ada002c011801702c606c40b48031075e449c3bd863f00d60b9416e873f0cca08b43cd8292806318ac6fb809b22a1005e002800b0062005c0b58df6802f01ac020847100ee18fca1e83a90d5a4b2cb638541002e1dcc3bd875b00ee00a431585472d320c842a3816f08563fac5558c10808318fc3159151090a05bc3b983a9126e2364b63841f01fd00c6002800b0d5218fc01e8541006207c416e80fa806304bc1b893d112f6096c390402380060554002c00b000a1484b2740058016001420a84a2800b002c9298005001f04bc1a3837125c6183c14782e508420f4a002c00b0a96008c1f382070062386c70e8df50c4200141178dee800b) (ReplayFast.packedGroup 6 0xe941d98b3702722d2208dd26316890466931807300a601a4132800703822812083ce05054e3eca010c06900a6041a00ec01d24d20082075cb4501d62cf2085c1110192210c2288c9a820f36fc25e8de8819b1784084408b80a6022a054c32d1d4d01fe16e8379074a107c210819d0c8602a200cc07f0032029c838407f8032029c831880d00321efc3e28fbb020d009653889f514f62a4453f8a87151a09fc0a3919a8033203417b8fbb23260bcc00c864d004a1b8c066807f071e105490a87cf1a461f948c08a8314462cec5d48bdb17d6094420980e3039a042c1d28bcf02f60aac44788728217171c2dd802717762f6c5f68bf1284e2faa066c01300ff2a0400cc11900265574892953f04c20bcc8c9880d05ee000403f8035003237b40d34019800200d47dd86ab14a2156c041880d215e00640c0871f087e042c37f8e511efa12dc21580cc82170bdc583800480ff0464009848f0ab6464c000810b224a54fc130880d13fe06ec0948283024601fc08d412385ee066a08dc083101a3eecaf890af13c250b400284c70f6d046682b880d1bda464c17b841b082a10240009139219a0784092408381060bdca4341138c0a0002041c113010610543e741138226020c09d87ce82273eec89585ff0107029c0414107a1ca176a073cbed00d2288c5418bf12302201c16d40bf84c21d2c2b340898dee001c1d595c715e23daa038c053000e0002034c2f100e6001c05f811101120c847f9862500d201cc1c781d100a6040423180e70872526492981070056583c13c8eff10fa2214369883f00e20e941d982d51692112c4f6864f16823b2c59b909303ca1552073c06900a611e2044c08900a601cc03482f12202001a044c0bf023601cc044817900a601a47514089811201a47f8408980d2014c929807301ce022408340e780d2014c9298efb017e046408880530236182c7f981010226583c07383631daa0ef4564411b82ca01ca05fc1170006014c03980bf0236272c04991a305a9046e001812b00e502fe0018123017d01a603980770006046c093811700d202fa093c07300a6046c873800300ee045c03489cb0125046e001862b00e601dc2568533020200ec014816502360904266830f08c61aa40938ef51042045c4c3411b80e6000c256811b2b8a0b5208dc07300ee00a40b282f723621324347902b082a089208bc41500e5044e039808988c6001a039c00100a7014c00380750236044c02996510022045c09b8089154600dc69a80bb024a0cd411e8d4900e6056c394871b26be0f8422f93510c32125426781510006291a0adc0891546156a09bd3090113439c0ad8aa3011207440578ff0811301d401b84ed009602ec0048089092a04dc71f415b801200dc0298aa300ba01d40938d35017613b402590e70112125409b902516c1049e0018107820e000408082f1082a04ac16a8e031b9e03cc19e8b350ade0e941d98b37071a2d244c78de121ce46b2091c54b00d1041e0298b3a81cf349498940a1891207741a04099806a045c0508b1509da058c0d481af1d9d023e04784ab21ce00149a983d10f6d023e04796ed1f76041c0ad815f0132206c179848f08125c040738123140e26aa04cc1270131057e12b881b2e0204a20adc08f04ae497a04cc099011e123c2d5904a8133041c04c815b011e5bb421f82f30709056e047816304ae0bdc4dd8ab305ee2bc404796ed062e0c740c397151036229a04cc5c50131043617b90e70dad041e086808f04ae058c7dd810682ab09ac07a410da1ce0bdc086803301aa158c04e88db02671edc002410d85e6023c12b81632dda439c17b8fbb00ba2eac5fd8a25177a038c12a810d0f6e14c492b8ef100fe3b341738bff0b1e0f9c60587dd1801043617b8a2504aa0434428892d091e1024600921d0b1e412a047c009144e023c87382f7000a206c1e886e710e2255c503408f8856023a093c6752221048e12b8163020d042e1798261058502662b6809881b754a40024099a1ce204c04ac005215e54a2047c2f70115015e0d7856680ab10841d883ab07a500160018055000a49945a24005800a029c034805513520bdc50586e50da2015c05f8095082a2cd420396a907f22d2c01386b9167101a60478068812b02fc20a8eba80af00142b680a700522cd40538001077a05944c340558b1e001406d8b4b014e2a0420a80571fe500be9658b3e800b0bcc02a8ffd000a3e140018123005e042c02a8ffd0da2440cb0d8aad06420ccc19b8e1b1cc63ea43fc8eb6805f01547fe834100aa3ff417b858f097e07742c6400580aa3ff4b3d84151f5200142c787b324aa0252002c81b0dce01547d4841f00260bdc7fb809901b600bc2ef8e1b000a068c1d983a50262484c9298aec800b015419e80051d6d048e02a8ff70132177c7c2800301264ed4b768211166a0cdc75b40db901a02642ef80551f76036c8318ff70dce1e5435f891d20ae302c001809281b7029c06d8a8082171a2434581271fb9036e20a9057004a348c0018b3a805f0bdc017810b0402110a04cd0e700062d1202ac2f300a902560018b4a800b0014034c069169501560208eb31fe6015473180030c424ea443e90550266025488b840f20a6048c43f904d110242b436880db02aa0e3c0af809911d618cc167853902b610a47f4415f80aa19340178e0c82ab)))) (q (q (ReplayFast.packedGroup 6 0x23e0ce8129004214245f6408588ba3812014c02901f600a4042808f021310ac0614085809e00a2041cee3036d00a600280290036439c5024029800a439c1de8083000201dc0428029137a059450140f786a20422069c81b21ce42bc06940e1a1ce42bc08540db96922d2c3ff8aec81a7042c0024083800a020c07b90e702d9020e40d90af000a020c2df842b0215020e01d80c32cf613348d8815b01d204540938367000a0004041881b083e4c3c37389650d7e1a04122815c817f439c09940b38076040202bc057012b27fc09d4057817e1d5c0c9909929a604bc02b881d04d243f4095834b05da038c1e5870880af02fc02b80b30275015e09d80bf032604dc3ab816300ae02544d6867f1cc62bdc0964095817e0254a6940bf81a6439c06d86c1027602fc09a40d3a1ce26b402040bf84c2061ca4281be812b206c17980db021e0252059c8e1017d026e1e680d28123168487b892912c6432449388b91266144c401840f0f76487c0e381f30f1e22fc05987b90dda05dc04d883301c202420a8c0c31cc501c65e2815100e106c63928ccb254e077caf141af836a00c20b9c1870e3d04ae3f38172802b04ac00a41ad80a2186a067c163019d02fe1db80be8357058c10640d380a2034a08dc163023506a6009848e831f092c0f7418183d61b2a0b9c7f1071105765b28074802b0c7c00a406580ca0b320a9c24f049a01ba0a8c5130019038e20e82e506fd037e0d5808a818f109c74d409b8826038c43a403d83fe03a200dc0c7007a006c04d8ed7224611d41e8409b813600f2063c03d0036026c0de406d9c723b047578ebf079e3a0201ec3d1150201dc338801b1de21b0440d82f321ce1054622842f0302280c0368ee302e5006e40d86c10036105406f800080371b0437380a70ce219ac778801b035206240008153188a00f489181510472063c2fa815d018d06a604d848e831300d42764173874a107c0c4835f0ce219ac7a184530dde1fb41888173036d058689b8160834f26b4b5585fa825304a40ce41a39f7649ea003c0070815009600380248343001ca4340a1800e02820cec0070a61066e0038b06822b001c08a40f7800e03da0c1c007030506660038c90831f3eec3a7407d800e01f20c6c00709b906267dd84f4830b001c26c41819f7614aa0bcc0070a9d05ce003952082db001c2c2416b800e0a42069c00701a505867dd864a825b001c096415f800e22aa0adc0072b5d0566003872a82a33eec3fb414b800e219a0a3c00715e104ee0038b228273001c8bc4137800e425209acfbb170d04ae0038a668253001c2824127800e45b2092c0071d9d048e0038b16823b3eec9bb411b800e4d12074c00701d104660038b7a822f001c89c4111800e2fe2085c0070dad0406003947281ff3eec54d40f3800e245a077c007142503b6003918081af001c9ce40d59f7642c2068cfbb0ff503360039144811b001c04640c9800e0352062c00701a1030e00380d680f7001c17c4075800e282a039c007146501c60038a1c80df001c516406b800e27d2034c007146101660038a1e80a7001c5104021800e288a00ec0071455005652b8007800e01c412c807300a610bc00a8cc123a6047448d8fbb01da4a5c4a5401580e63b9c003825900e20074255811100e6014400a80770042153409a80c3095a10b421782f700de47b41788415018a1084940814b0df100860038071003a12ac039801500ee00a4061842f00ea084c187806b207a077c1dc401580d200742558071085e001c8e4825900e6014c03a82f708f203242e385470a72151401080c3042608040358a9f0222042c8f6815900b200541dc89fd1bd24c7403d402180e2014c23c800723920074255806905ee29941108c6300410326003825900a6032408e8fbb01dd0326038805308f210bc06480072392007425582590222030c034805305ee088402c84668193001c038844f022e120a00ec007239201c4215801c818b001c03985b104650076003825900e6014c00e8cc123a6047448d8fbb01da4a5c297401d8252001c12c807300a201c402980c508f2113c216801d082a07f200ec07108961134227800704b2044403980c300a203241c7805305ee26bc02c924d23da042c1788421082a0864618801d031e05642d88db914d227f46f440c5822201cc03882f7135e16f40ef842d0cf100560398075019a30c46dc400780e6046400380c5024d001e039800700a60bc4080811924c601a417b811b025603ccacf89ed082a03fc00a85cb2796048c70492ff001a009c2838c0107da2f72091c073000e04ac07981192bfe16f420a82f7024500560398007025603cc08c80532bfe16f4178959f01fe105400a810105ee3794091c0a50c5619e208dc073082a2044095811b024a1f3a08dc0730232105440885452ac61f247528dae802b046c013801524c6048a095d26302531edc034412380e6001c21584ff17f500562c7810124c601a408d8129002a07442838681004e048c488412985ee0034013806909f61684604411b8b1e046c08c80c500e6049e6938006823701cc408926300d210543e781250f6d0406034926301d60404039811b084210545a58119024e558c26587ce824f170c092c073000e03cc03585bd0e5d048e21881d882370b540394101823601cc20a838f020215bc01386bb166a) (q (ReplayFast.packedGroup 6 0x23a468a88bf0f1e463c34f87070291018e0358062811b0fe40814057801a01643b18bd280a7118c1c7805100d2026400d80532dfe015c1fc8027012600147ae83371d89015e231810280a70e3c231810300a201a400c83e7001a017404c82cb004e2ce403a8b4502a61cccb0188e90ec624b43ef833912b20f1c87886da80a301a404c8463003602b40b180f3001a0064043809f00ae01d45a2809501ca09540298147167e11b43b1838f0d9a10e4382810500a2018a02bc069015a027c23180f30132006c02b8e1b015e058c043846301e602640a380c1000a02cc20a83ab011902ce0028087001a55747a08c1d0aa204ca02bc463015a058c00d8069015e0e3c1cf8399000a2f4cb408405074e061c02b87e9071620d4ab440af88c603cc029838f073e0474002405382c6021c00c8463001a026447a825500a602bc0a380b301830ec47c240b3801a23d412a8053000a35c402c83ab02e63d040718154815f00346ec800100b20ec46b88004813f058c0438463001a026400d805d1bb20254033805300de01641cc8d71000a0ec404f92d0812b058c6ec808708c600340798099167201d45a28b3704aa1ccc6b8892d000a256489292d10db6035404a40ad88c6022c0348099003603cc0768e1a813f03540694069803200340568b49183601a4404809f157a10e49658c06815b306c12a8068814710443a2893c813f019c8fb406bad1601aa04ec005000e48ac74740998eb602ba046c3171d1d021e0038ab281070cdc753407386922482035c35901ea0012032c0630842107c02640618192030c04f93e2809b0e1c0418004806b013401a81890346021a02dc0052de6088a028c41d080a00141bf82828077042c32b8094807300e40b2803b08b6177412d856a8077058c1308a51024900e60b7803b074a00e406280a321ce023400c8a3b0046010201dc099000100a600680ef00510076052801a800f001c0e9809f02b5001e0038001003a00ec12d970108861f9c06783e2807700740038001022605f413096e907c50076003800107f604242d540078076001c04e815a800f00ec093805b000e033407b81ad07b9001e01d8007082a107c124801d132e0dcc00fd24f000900760938cf300a1001e20a801f00b6018400283a50076439c00e80b1003201ac9e583e30fe20bbc81a84e9000e0192035c03b02f101861908db907720dcc411405b8076036409383b104c20eac0d5800500b610546dc875f0f42015202dc3b10756098476a8415007601460bc83dc807701842e280b304b601441d883fb074a0064030969103ae4b343f8803b19120bbc5c88b6f0a72270a01dc03b01f101461fd92cd0fce096c3f89691018245f400c80fd000a014402d80230159016e028825b1b35007e8738817003e0eb41db83b302ca016c12d83fb00c2029403596910d92036c1ab85f301ad01ae00c844302ca00143d082df0cc632242e280d7024606540878ac880b7007c1d98165000a0edc1d6881721ce02c409380db0032107c20a87a103be0b7c0d886630516248c7478705001a009c340805b00d62a345458a930a264a6202dc00d00b62d2c0398c1d054e336206dc3b3000a0eb440b841503be0f74679828a803f205cb80800101d2044c0be8d37003e0062031cc7b06c2001200ec3fd0f32068487d4007871e009c125800d0d02001c00e8005074a04ec40080db168a306c5e980630251036e006851319b2018c06d413b801a308c5a5831918390076006814500b6063c87b8c1c800f001c00e89970009007600e80731b2a01a2032c065000629c207fc6a1045624a447284c48023096c0ea85b104ce00042218117002203fa09bd113014e578a048d0f71252432412a809102864562002cb350006439c0024135a05e544469c40c783be006a05ac243016902862158009026a1bfc06384632bb211cc09b813b014211cc0c291c9018504ee00484630dfe11ccaec81370912439c0c241378ec21b540c58fd2826b156c2398b490006006487392cb033504ce32b898a818f031c75f413189a2008a055c4092cfa15142158409248244dc6ee881104b639ec055821a82571ecc3d890148253195ca6e411d880a040a08cc6b5029902be057800c80e32da455d83e916a500160028070822b00140d7410f800a069a06ec00501b900c6002803081bf001406f410d800a3732085c00504dd0036002800c802b001400a4105800a05aa079c00502bd039e00288d281c3001408240d3800a056205fc00502950256002871880f700140ed4065800a322a014c005023100960028e4480470014079401b800a19fa00cc07b000b0014215801a800b001454080d28027043c6f440058052008c1c780e121be206c00c8013082a0bcc00380ed021a2ebc0988255004a42bc002864d0a1e0252012c10b01b6001c0738baf00ca009204aca83179e53745f84029874a008e0118029082a04ea014c0130052008c40d801904c20bcc00085990c9200d404a4029805202fc812810da1be066400240bf950200a620a802381a6008c0708c448047006c05389d5000a043407081a9004618ec46c86bf0c56360c00d8029023a13a405f81fb20521b1445284a481c300140a7881301c1043e3d780fb96ee377a05fc01b188a131c918406580ca10ec5da8bd90faa1f5c0bd852c8037001405f801b21ce) (ReplayFast.packedGroup 6 0xec401a842b001a00845f88a8306321b845f6401f882a007c002402b80220edc215805a803f007c005800f054e009c74780298a96005200fc00f000602142a58016803b11e42a3801f0039009619380a88047003c7a6833d1d21005e00780031c0a0cf41938dca802b3d1c007c02b000a002c001800f0a960ef4011801506ba3a6c008833d004d0056001802b001e0ef437b854b000a002c20f80b503720044016822905c601ca007c003000200540158005001600c400780170006059a00bc547261e014c210800b004a00d4097801116760eac0b18055003210ac00b86cd00523fba018c00b00be0054015800500065a3c7028fb3004e3a9c0088343032e240c01a80430a323bcc86c8fa0805b009c19e801a8057000c0158349000100ae016802b00120d1c1d88019000e00c417282e300c900c600580110006460a016c02b0642002c001801900120d1c1a483b1074a0ecc20f84212036017c008802704f6220c461802f00fe436417282e3009a229c1dd83f107e600b429c8c130e06176c6628b9116de0922017c05f0006406c13d80270036004c6df888303ce4372016c1ed03021ebc761402b800607a2013c003020d006e001801a804b347409a401b807e0a9c5584015882a002600080038036001400180250012003400881b3002a002c016833d064e5a3c0138e8f15921b5474840278c5a004408a801908e6002c37b93b90bee151440882e302c1005620a8009803600140048333005a00940018473002a02fc0224015804e006c004801513fe10fa013c02500061d6c0058027002a01e40788018804f0094005855b13ca04dc00d801501c20064206826106ba04f2012c003004a009c005854b0ab6016a013c003004a006c002882900120c8c19b83810046009c0238e8c804f009c1308030804f006c002800907020cdc19180372cb2528419a95c71d1900962d18b3b076e00d2011c3330105006e00d81690029007e02081cb01cd007604780408037006c1d88014803715b4001801b014200dc2398015017e10ac2a2820f00c204b4731401ba1ce15b400180112842009459d40158022000e00a80bb1af600ac00140158036022c005807d000611cc00a832108c6439c00e829b1cd640447e7917f10fa232409893a4803b3c1c00e8f08802b008c002808b022e002c03e8003003e02f40b8813900a600b48ea842b067e00540958d8c803f01f40058023000a5a3c040801e80470014045801b014e11cc03e854b0006007c20a802d067a01b200fc009066e169200ec6d50019006e00d801d009e002200ecd370092012c045803d1206007c03d808b07560ec40d98261003a34dc024809c803f34dc024804b007a063200dc01b1a6e0124025803d01160e3c081401b8ada0a5c152801b19d23c1a00dc56d071e00cc2158501023e04048e48057014227fc00c80d70cba018c3da8a3b080a008c67b80048023439c5a28051004e007c873801b00224d5a00fc07500ce014402e800d21ee24a44b18027003e0f9c1fd8b391aae1c5a00fc06714e20174028802700d62ce43c7840f001a43dc49388e71256243c400801f197201a45a48b4129e61cec21c89390d6a00bc00c401f80ce29c402e8051004e01ac59c878f001a43dc49588b1121e24bc289880108c62cdc037838f2a6204fc00f8b4123e2028c08c930480df4e6c71f8008803f2cdc028802714e2007c5a4898f0771007eb5c81c5003d01ae12d800d21ee249c47381d3000e021c10d813f023600041c793fb168201a459b817b0a7a2d2440b80a50a925ac2034c00d253e592c21c942f167d019e00d8b4a80a3006c5a5805108560172028cb3d21ce003403a805116890176873805d0116006c538800d16762d14013809300ea26a45a580ed1eba055c0bf88090602025c058813f0282079c6de80912a850176873801b1676055cb5c803480b700d459d401bacee016c075805d081206c45a496770036377402d8a71167602ac00c80eb001a2cf45a280751686527c49388e7019602da02ec12d02a1016e17f9677168a228cb3b805b081206c400d842b1675016e0068809000a59dc53885c300ba006c02d8067226e4904625842b00e226c4a618aba80cf1054004405d83621c9420a81a480b359dc049830d1671015e0b1808680a7152c0cf40518a1202e42d0825501fd00fe74182991ba9002e00590e700a211c4015c03f0031002e54081df0c5604340288003150201dc238856d1fe63f0c70b8ff51df63bd4311802b0c6e002c13c887d208a519400c400b9fea089c1a1800b1d6501460638a80802f11bc00b80dd006900fe96580228027004c7044035a1ce006e01a8463004a022c03480990036386c012846301d900d623180f2804b01440348025006a00340138b4502a623d201ac05100d20264231801b006a00fc0818fb304c20ec40c180051d1e0224b47403f88c600940348099003610540798f84806b0034231806901320144012801b006a019c2888e1a806b0034013815311ea01ba012c853071e0984028806908c604440a38053027e037c0688035004a070c11f810307ce015c0cc8169000a12741ca803f13de2ae42d08c6e80af006cb32405388c603cc231814700ba0e3c02880690132014c1cf8005224a02344ff8399071e018c1f3800d0032009c02c8bd3179a185c4df80570596))) (q (ReplayFast.packedGroup 3 0x1e210841f082a006400082e305ca004c01c80c30246001c0fe804c8027002c20a80270026005601480168027105400283a5206a00141ec8001001e000c00e835e8023000c0058de91b7e45fc44090ad11062544002800f00220d5400980fb002a25d47444015800603ec6f48121004d0046005802710ae006a006c011003e0004006854b0022026c0b1800f002a04b40ba400d8022003403b801f001e2112006c011001a007e1d88004801b000c008910b001a00040078415083e240c0128e8f1b72366c011803b018604b402c81911c990006001801f0001005e0078db9002e01dc1538e8e803f00ac210801f0766) (q (ReplayFast.packedGroup 1 0x10540138015000a107c20a8001001e000c01c80c3024607f41af40038006001c20a80271b7e00442a5801b0de2215a008c005082a001c017816f0021) (ReplayFast.packedGroup 0 0x4800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36272 : (runProg 6 (evenMask 217) (s36272,get4 s36272 0) p36272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h44 h82 h84 h86 h88 h96 h98 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3266 63),(R (R Z7832 u104 104) u118 118),(R u1 Z3 1)⟩,⟨Z706,(R (R Z4752 u22 22) u86 86),Z706,Z706⟩,⟨Z1533,(R (R Z5389 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2518 49),Z6826,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z185,Z3491,Z185,Z185⟩,⟨Z924,(R (R Z4940 u22 22) u86 86),Z924,Z924⟩,⟨Z1881,Z5781,Z1881,Z1881⟩,⟨(R Z2699 u84 84),(R (R Z7063 u44 44) u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z353,Z3699,Z353,Z353⟩,⟨Z1242,Z5156,Z1242,Z1242⟩,⟨Z2041,Z6112,Z2041,Z2041⟩,⟨(R u113 Z2958 113),(R (R Z7381 u104 104) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3880,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1383,(R Z5281 u84 84),Z1383,Z1383⟩,⟨Z2340,Z6615,Z2340,Z2340⟩,⟨(R Z3120 u108 108),(R (R (R Z7668 u44 44) u104 104) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z726 15),(R (R Z4787 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5416 u22 22) u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6869 u44 44) u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3542,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z980,Z5024,Z980,Z980⟩,⟨(R Z1918 u97 97),Z5808,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2767,(R Z7116 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z408 1),Z3746,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1288,Z5184,Z1288,Z1288⟩,⟨Z2095,(R Z6164 u118 118),Z2095,Z2095⟩,⟨(R u106 Z3001 106),(R Z7461 u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4126 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1410,(R Z5310 u84 84),Z1410,Z1410⟩,⟨Z2364,Z6672,Z2364,Z2364⟩,⟨(R u127 Z3165 127),Z7704,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z750 79),Z4834,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1786,Z5563,Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z6921,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3601,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1070 u86 86),(R Z5067 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1946 u34 34),Z5833,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u127 Z2840 127),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z460,Z3794,Z460,Z460⟩,⟨Z1307,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1307,Z1307⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6424 u104 104),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u63 Z3031 63),Z7575,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4266 u22 22) u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1456,(R (R Z5334 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2390,Z6720,Z2390,Z2390⟩,⟨Z3215,Z7775,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z153,Z3433,Z153,Z153⟩,⟨(R u96 (R u79 Z790 79) 96),Z4890,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1817 u97 97),Z5650,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2670,(R (R Z7011 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u15 Z305 15),Z3668,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1159 88),(R (R Z5085 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2019,Z5871,Z2019,Z2019⟩,⟨(R Z2885 u24 24),Z7339,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z497,Z3842,Z497,Z497⟩,⟨(R Z1340 u82 82),(R Z5237 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R Z2236 u108 108),(R (R Z6516 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R (R Z7623 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z669,Z4590,Z669,Z669⟩,⟨(R Z1496 u95 95),(R (R Z5360 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2468,(R Z6772 u104 104),Z2468,Z2468⟩,⟨(R u63 Z3241 63),(R Z7802 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z3272 63),(R (R Z7836 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z711,Z4765,Z711,Z711⟩,⟨(R u96 Z1542 96),(R (R Z5396 u22 22) u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2527 113),Z6836,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3498,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z961,(R (R Z4946 u22 22) u86 86),Z961,Z961⟩,⟨Z1892,Z5785,Z1892,Z1892⟩,⟨(R u49 Z2706 49),Z7096,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3706,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1264,Z5161,Z1264,Z1264⟩,⟨Z2045,Z6128,Z2045,Z2045⟩,⟨Z2969,(R (R (R Z7390 u44 44) u108 108) u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z545 79),Z3886,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1390 u95 95),(R Z5287 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2344,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2344,Z2344⟩,⟨Z3124,(R Z7672 u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z730 15),(R (R Z4793 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5515,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3559,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z990,Z5032,Z990,Z990⟩,⟨(R Z1923 u97 97),Z5812,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2777 u22 22),Z7125,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3759,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1294,Z5188,Z1294,Z1294⟩,⟨(R u106 Z2110 106),(R Z6268 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),(R Z7470 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z593,(R (R (R Z4191 u22 22) u84 84) u86 86),Z593,Z593⟩,⟨Z1424,(R (R Z5317 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u106 Z2375 106),(R (R Z6680 u44 44) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3186,(R Z7715 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4864,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1791,Z5580,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z6939 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3642,Z284,Z284⟩,⟨Z1075,(R Z5071 u84 84),Z1075,Z1075⟩,⟨(R u98 Z1957 98),Z5853,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u127 Z2849 127),Z7296,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3813,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1318,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1318,Z1318⟩,⟨(R u106 Z2181 106),(R Z6444 u118 118),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3049 127),Z7584,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4290 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R (R Z5338 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2394,Z6732,Z2394,Z2394⟩,⟨(R Z3225 u118 118),(R (R Z7780 u104 104) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨Z161,Z3452,Z161,Z161⟩,⟨(R u96 (R u79 Z794 79) 96),Z4902,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1828,Z5757,Z1828,Z1828⟩,⟨Z2678,(R (R Z7027 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u15 Z318 15),Z3682,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1168,Z5106,Z1168,Z1168⟩,⟨(R Z2028 u104 104),(R Z6004 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,(R Z7346 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z501 106),Z3854,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1362,(R Z5248 u84 84),Z1362,Z1362⟩,⟨Z2241,(R Z6527 u118 118),Z2241,Z2241⟩,⟨(R Z3095 u44 44),(R Z7628 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z689,Z4619,Z689,Z689⟩,⟨Z1506,(R (R Z5376 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2478,(R Z6777 u118 118),Z2478,Z2478⟩,⟨(R u127 Z3249 127),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u96 Z3294 96) 127),(R (R (R Z7846 u44 44) u108 108) u118 118),(R u65 Z20 65)⟩,⟨Z716,(R Z4775 u84 84),Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5407 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6856 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z966 u84 84),(R (R Z4950 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z5792,Z1899,Z1899⟩,⟨(R u113 Z2739 113),(R Z7105 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3721,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1271,Z5168,Z1271,Z1271⟩,⟨Z2049,(R Z6144 u104 104),Z2049,Z2049⟩,⟨Z2987,(R Z7395 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z556 79),(R Z3982 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1396,(R Z5298 u84 84),Z1396,Z1396⟩,⟨Z2350,(R Z6643 u104 104),Z2350,Z2350⟩,⟨(R u63 Z3140 63),(R (R (R Z7680 u44 44) u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3326,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z737 15),(R (R Z4797 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5548,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u49 Z2597 49),(R Z6881 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3575,Z247,Z247⟩,⟨Z1038,Z5051,Z1038,Z1038⟩,⟨Z1928,Z5816,Z1928,Z1928⟩,⟨(R u63 Z2808 63),(R Z7145 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1298,Z5192,Z1298,Z1298⟩,⟨(R u106 Z2116 106),Z6308,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3010 106),(R (R Z7479 u44 44) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z603,(R Z4222 u84 84),Z603,Z603⟩,⟨(R u96 Z1432 96),(R (R Z5324 u22 22) u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2381 106),(R (R Z6688 u44 44) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3196,(R (R Z7723 u44 44) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z763 15),Z4871,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1799,Z5621,Z1799,Z1799⟩,⟨Z2656,(R (R Z6977 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R Z294 u86 86),Z3649,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1145,(R (R Z5075 u22 22) u86 86),Z1145,Z1145⟩,⟨Z1977,Z5863,Z1977,Z1977⟩,⟨Z2859,Z7321,Z2859,Z2859⟩⟩,⟨⟨(R Z485 u42 42),Z3823,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1326,(R Z5223 u84 84),Z1326,Z1326⟩,⟨Z2203,(R (R Z6473 u44 44) u108 108),Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z7605 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4303 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,(R (R Z5346 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6743 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u118 118),(R (R (R Z7789 u44 44) u108 108) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨Z166,Z3458,Z166,Z166⟩,⟨(R u18 Z878 18),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u98 Z1847 98),Z5765,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2685,Z7031,Z2685,Z2685⟩⟩,⟨⟨(R u79 Z334 79),Z3688,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5114,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2033,Z6028,Z2033,Z2033⟩,⟨(R u113 Z2940 113),(R Z7351 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3862,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1369,(R Z5271 u84 84),Z1369,Z1369⟩,⟨Z2304,(R (R Z6583 u44 44) u108 108),Z2304,Z2304⟩,⟨Z3101,(R (R Z7638 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z694,Z4694,Z694,Z694⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5380 u22 22) u86 86),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R Z2503 u108 108),(R (R Z6788 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3298 127),(R Z7852 u118 118),(R u65 Z25 65)⟩,⟨Z720,(R Z4783 u84 84),Z720,Z720⟩,⟨(R u96 Z1645 96),(R (R Z5412 u22 22) u86 86),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6865 u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3525,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u18 Z973 18),Z5017,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1906,Z5802,Z1906,Z1906⟩,⟨(R Z2750 u118 118),(R Z7111 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u88 Z393 88),Z3741,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1283,Z5179,Z1283,Z1283⟩,⟨Z2053,Z6155,Z2053,Z2053⟩,⟨Z2992,(R (R Z7429 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z576,Z4010,Z576,Z576⟩,⟨Z1403,(R Z5306 u84 84),Z1403,Z1403⟩,⟨Z2357,(R (R Z6656 u44 44) u108 108),Z2357,Z2357⟩,⟨(R u127 Z3154 127),Z7686,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z744 79),Z4818,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z262,Z3589,Z262,Z262⟩,⟨Z1063,(R Z5060 u84 84),Z1063,Z1063⟩,⟨Z1938,Z5828,Z1938,Z1938⟩,⟨(R u63 Z2824 63),(R (R Z7156 u104 104) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3771,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1303 18),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R (R Z6332 u44 44) u108 108),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u63 Z3019 63),Z7567,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4258 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1444 u84 84),(R (R Z5328 u22 22) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2385 106),(R Z6703 u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3200,(R Z7728 u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z786 79),Z4878,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u97 97),Z5629,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2666,(R (R Z6987 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z298 u86 86),Z3661,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1153 u24 24),(R (R Z5080 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2001,Z5867,Z2001,Z2001⟩,⟨(R Z2881 u24 24),Z7332,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z491,Z3829,Z491,Z491⟩,⟨(R Z1335 u82 82),(R Z5230 u84 84),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2214 u44 44),Z6492,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,(R Z7615 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),Z4402,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,(R (R Z5351 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6764,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z176,Z3465,Z176,Z176⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4936 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5775,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2695 u84 84),Z7055,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3692,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5152,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2037,Z6091,Z2037,Z2037⟩,⟨(R u113 Z2952 113),Z7376,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3873,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1376,(R Z5275 u84 84),Z1376,Z1376⟩,⟨Z2326,Z6600,Z2326,Z2326⟩,⟨Z3112,(R (R Z7655 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z702,Z4742,Z702,Z702⟩,⟨(R u96 Z1527 96),(R (R Z5385 u22 22) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2510 49),Z6817,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3267 63),(R (R Z7833 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z708,Z4758,Z708,Z708⟩,⟨Z1536,(R (R Z5393 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6832 u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3493,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z940 u17 17),(R (R Z4942 u22 22) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1885,Z5782,Z1885,Z1885⟩,⟨Z2700,Z7065,Z2700,Z2700⟩⟩,⟨⟨Z366,Z3701,Z366,Z366⟩,⟨(R Z1259 u17 17),Z5157,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2042,Z6120,Z2042,Z2042⟩,⟨Z2961,(R Z7382 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z539 79),Z3881,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1387,(R Z5282 u84 84),Z1387,Z1387⟩,⟨Z2341,Z6619,Z2341,Z2341⟩,⟨(R Z3121 u108 108),(R Z7669 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3319,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z727 15),(R (R Z4789 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5417 u22 22) u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2546 49),Z6873,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3543,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z984 18),Z5025,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z1919 u97 97),Z5809,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2774,Z7117,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z411 1),Z3749,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u18 Z1290 18),Z5185,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2096,Z6168,Z2096,Z2096⟩,⟨Z3002,(R (R Z7463 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4127 u22 22) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1414,(R Z5311 u84 84),Z1414,Z1414⟩,⟨Z2368,(R (R Z6675 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u127 Z3166 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z751 79),Z4859,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,Z5565,Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R Z6925 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3602,Z275,Z275⟩,⟨(R Z1071 u86 86),(R Z5068 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1948,Z5834,Z1948,Z1948⟩,⟨(R u127 Z2841 127),(R (R Z7166 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z470,Z3799,Z470,Z470⟩,⟨(R u18 Z1308 18),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2172 106),Z6428,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3036 63),(R Z7576 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z618,(R (R Z4274 u22 22) u86 86),Z618,Z618⟩,⟨Z1465,(R (R Z5335 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u106 Z2391 106),(R Z6724 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3216,(R (R (R Z7777 u44 44) u104 104) u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z158,Z3434,Z158,Z158⟩,⟨(R u79 Z791 79),Z4894,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨Z2671,(R (R (R Z7017 u44 44) u104 104) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z308 15),Z3670,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R (R Z5086 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),Z5968,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2892 88),Z7340,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z498 106),Z3847,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1341,(R Z5238 u84 84),Z1341,Z1341⟩,⟨(R Z2237 u108 108),Z6519,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3092 u44 44),(R (R Z7624 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z671,Z4606,Z671,Z671⟩,⟨(R Z1497 u95 95),(R (R Z5361 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2475 u44 44),(R (R Z6774 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3242 63),(R (R Z7809 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3291 127),(R (R Z7843 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z712,(R (R (R Z4768 u22 22) u84 84) u86 86),Z712,Z712⟩,⟨Z1545,(R (R Z5404 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2529 113),Z6838,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3500,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z963,(R (R Z4947 u22 22) u86 86),Z963,Z963⟩,⟨Z1894,Z5786,Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R Z7100 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3716,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1265,Z5162,Z1265,Z1265⟩,⟨Z2046,Z6136,Z2046,Z2046⟩,⟨Z2976,(R (R Z7391 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3911 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1392 u95 95),(R Z5288 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2345,(R (R (R Z6636 u44 44) u104 104) u108 108),Z2345,Z2345⟩,⟨(R u63 Z3125 63),(R (R Z7673 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3323,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z731 15),(R (R Z4794 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5543,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R (R Z6877 u44 44) u108 108),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3560,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z995 u24 24),Z5033,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1924,Z5813,Z1924,Z1924⟩,⟨(R Z2778 u22 22),(R Z7126 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1295,Z5189,Z1295,Z1295⟩,⟨(R u106 Z2112 106),(R (R Z6276 u44 44) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3006,(R Z7471 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z594,(R Z4202 u84 84),Z594,Z594⟩,⟨(R u96 Z1426 96),(R (R Z5318 u22 22) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2378,(R (R (R Z6683 u44 44) u108 108) u118 118),Z2378,Z2378⟩,⟨Z3190,(R (R Z7716 u104 104) u118 118),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u15 Z759 15),Z4865,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,Z5581,Z1796,Z1796⟩,⟨Z2645,Z6959,Z2645,Z2645⟩⟩,⟨⟨Z286,Z3644,Z286,Z286⟩,⟨Z1129,(R Z5072 u84 84),Z1129,Z1129⟩,⟨Z1959,Z5857,Z1959,Z1959⟩,⟨(R u127 Z2850 127),(R Z7300 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3814,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1320,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1320,Z1320⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6448,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u127 Z3050 127),Z7585,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4294 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1479,(R (R Z5339 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2398,Z6735,Z2398,Z2398⟩,⟨Z3226,(R (R Z7782 u44 44) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z162,Z3454,Z162,Z162⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4905 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1837,Z5758,Z1837,Z1837⟩,⟨Z2679,(R (R Z7028 u44 44) u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u15 Z320 15),Z3683,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1171,Z5110,Z1171,Z1171⟩,⟨Z2029,(R (R Z6011 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R (R Z7348 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z502,Z3858,Z502,Z502⟩,⟨Z1363,(R Z5249 u84 84),Z1363,Z1363⟩,⟨Z2295,(R Z6528 u118 118),Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z7629,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z690,Z4634,Z690,Z690⟩,⟨Z1507,(R (R Z5377 u22 22) u86 86),Z1507,Z1507⟩,⟨(R Z2479 u44 44),Z6778,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7819 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3295 127),(R (R Z7847 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z717,(R Z4776 u84 84),Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5408 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6862,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3521,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z967 u84 84),(R (R Z4951 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,Z5793,Z1900,Z1900⟩,⟨(R u113 Z2743 113),Z7106,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3722,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1273,Z5169,Z1273,Z1273⟩,⟨Z2050,Z6148,Z2050,Z2050⟩,⟨(R Z2989 u42 42),Z7396,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3986 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1397,(R Z5301 u84 84),Z1397,Z1397⟩,⟨Z2351,(R (R Z6648 u104 104) u118 118),Z2351,Z2351⟩,⟨(R u127 Z3151 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z741 15),(R (R Z4798 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5550,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u49 Z2598 49),Z6882,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z249,Z3577,Z249,Z249⟩,⟨(R (R Z1045 u17 17) u22 22),Z5052,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1932,Z5824,Z1932,Z1932⟩,⟨(R u63 Z2811 63),(R (R (R Z7153 u44 44) u104 104) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z1299 18),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 Z2119 106),Z6316,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3011 106),(R (R Z7480 u44 44) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z605,(R Z4230 u84 84),Z605,Z605⟩,⟨(R u96 Z1433 96),(R (R Z5325 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2382,Z6691,Z2382,Z2382⟩,⟨Z3197,(R (R Z7724 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z765 15),Z4872,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1800,Z5622,Z1800,Z1800⟩,⟨Z2658,Z6979,Z2658,Z2658⟩⟩,⟨⟨Z295,Z3651,Z295,Z295⟩,⟨Z1148,(R (R Z5076 u22 22) u86 86),Z1148,Z1148⟩,⟨Z1978,Z5864,Z1978,Z1978⟩,⟨Z2870,(R Z7325 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z486,Z3826,Z486,Z486⟩,⟨Z1327,(R Z5225 u84 84),Z1327,Z1327⟩,⟨Z2204,(R (R Z6475 u44 44) u108 108),Z2204,Z2204⟩,⟨(R u127 Z3061 127),(R Z7612 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4306 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1483,(R (R Z5348 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6744,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7790 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z167,Z3460,Z167,Z167⟩,⟨(R u18 Z879 18),(R Z4923 u84 84),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u98 Z1848 98),Z5766,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2687,(R Z7032 u118 118),Z2687,Z2687⟩⟩,⟨⟨(R u79 Z335 79),Z3689,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5124,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2034,(R Z6076 u104 104),Z2034,Z2034⟩,⟨(R u113 Z2943 113),Z7352,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z506,Z3863,Z506,Z506⟩,⟨Z1370,(R Z5272 u84 84),Z1370,Z1370⟩,⟨Z2317,(R (R Z6584 u44 44) u108 108),Z2317,Z2317⟩,⟨Z3106,Z7640,Z3106,Z3106⟩⟩,⟨⟨Z695,Z4710,Z695,Z695⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z5381 u22 22) u86 86),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R Z2504 u104 104),Z6790,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3255 127),(R (R (R (R Z7825 u44 44) u104 104) u108 108) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u96 Z3299 96) 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z721,(R (R Z4784 u22 22) u86 86),Z721,Z721⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5413 u22 22) u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2541,(R Z6866 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z213 1),Z3536,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z974 18),Z5018,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1911,Z5803,Z1911,Z1911⟩,⟨Z2755,(R (R Z7113 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u88 Z396 88),Z3742,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1285,Z5180,Z1285,Z1285⟩,⟨Z2054,Z6156,Z2054,Z2054⟩,⟨(R u106 Z2994 106),Z7431,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,⟨Z1404,(R Z5307 u84 84),Z1404,Z1404⟩,⟨Z2358,Z6663,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3351,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u79 Z746 79),Z4822,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1770,Z5556,Z1770,Z1770⟩,⟨(R u113 Z2622 113),(R Z6899 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3593,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1064,(R Z5063 u84 84),Z1064,Z1064⟩,⟨Z1939,Z5830,Z1939,Z1939⟩,⟨(R u63 Z2826 63),(R Z7157 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1304,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1304,Z1304⟩,⟨(R u106 Z2168 106),Z6336,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3024 63),(R Z7571 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4259 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1447,(R (R Z5330 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u106 Z2386 106),(R Z6712 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3201,Z7729,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z139,Z3417,Z139,Z139⟩,⟨(R u96 (R u79 Z787 79) 96),Z4879,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1813 u97 97),Z5639,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2667,(R Z6990 u118 118),Z2667,Z2667⟩⟩,⟨⟨(R Z299 u86 86),Z3663,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1154 u24 24),(R (R Z5082 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2002,Z5868,Z2002,Z2002⟩,⟨(R Z2882 u24 24),Z7334,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u106 Z492 106),Z3830,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1336 u82 82),(R Z5231 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2229,(R Z6508 u104 104),Z2229,Z2229⟩,⟨Z3071,(R (R Z7616 u104 104) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4406,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,(R (R Z5353 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6766,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3236 63),(R Z7799 u104 104),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨Z178,Z3467,Z178,Z178⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z4937 u22 22) u86 86),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1871,Z5778,Z1871,Z1871⟩,⟨(R Z2696 u84 84),Z7056,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z344 79),Z3694,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,Z5153,Z1235,Z1235⟩,⟨Z2038,(R Z6096 u118 118),Z2038,Z2038⟩,⟨(R u113 Z2953 113),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3874,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1377,(R Z5277 u84 84),Z1377,Z1377⟩,⟨Z2329,(R Z6604 u104 104),Z2329,Z2329⟩,⟨Z3115,Z7657,Z3115,Z3115⟩⟩,⟨⟨Z703,Z4743,Z703,Z703⟩,⟨(R u96 Z1529 96),(R (R Z5386 u22 22) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2511 49),(R Z6822 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7829 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3269 63),(R (R Z7834 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z709,Z4760,Z709,Z709⟩,⟨(R u96 Z1538 96),(R (R Z5394 u22 22) u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2525 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z189,Z3495,Z189,Z189⟩,⟨(R Z941 u17 17),(R (R Z4943 u22 22) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1886,Z5783,Z1886,Z1886⟩,⟨(R u49 Z2701 49),(R Z7075 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3703,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1260 u17 17),Z5159,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2043,Z6124,Z2043,Z2043⟩,⟨Z2965,(R (R Z7388 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z543 79),Z3883,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1388 u95 95),(R Z5283 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2342,(R Z6624 u118 118),Z2342,Z2342⟩,⟨(R Z3122 u108 108),(R Z7670 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨(R u15 Z728 15),(R (R Z4790 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6874 u44 44) u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z985 18),Z5026,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1920 u97 97),Z5810,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2775 u22 22),(R Z7121 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1291,Z5186,Z1291,Z1291⟩,⟨(R Z2104 u42 42),Z6236,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3003 106),Z7467,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z590 u44 44),Z4134,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1421 96),(R Z5312 u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2369 u42 42),(R (R Z6676 u44 44) u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3175,(R (R (R Z7713 u44 44) u104 104) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3373,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z753 79),Z4860,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,Z5573,Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z277,Z3613,Z277,Z277⟩,⟨(R Z1072 u86 86),(R Z5069 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1950 u34 34),Z5835,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u127 Z2846 127),Z7167,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,⟨Z1315,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1315,Z1315⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z6432 u44 44) u108 108),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u63 Z3037 63),(R Z7581 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4278 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1470,(R (R Z5336 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u106 Z2392 106),Z6727,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3222,(R Z7778 u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z159,Z3437,Z159,Z159⟩,⟨(R u96 (R u79 Z792 79) 96),Z4898,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1824,Z5753,Z1824,Z1824⟩,⟨Z2672,(R Z7018 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u15 Z309 15),Z3672,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),(R (R Z5087 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),Z5972,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2903 88),Z7342,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z499,Z3848,Z499,Z499⟩,⟨Z1343,(R Z5243 u84 84),Z1343,Z1343⟩,⟨(R Z2238 u108 108),Z6520,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R (R (R Z7625 u44 44) u108 108) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z686,Z4610,Z686,Z686⟩,⟨(R Z1499 u95 95),(R (R Z5373 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2476 u44 44),Z6775,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3247 63),(R (R (R Z7810 u44 44) u108 108) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u127 Z3292 127),(R (R (R Z7844 u44 44) u108 108) u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨Z714,(R Z4770 u84 84),Z714,Z714⟩,⟨(R Z1551 u86 86),(R (R Z5405 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2530 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3505,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z964 u84 84),(R (R Z4948 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1896,Z5790,Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3718,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1267,Z5163,Z1267,Z1267⟩,⟨Z2047,Z6139,Z2047,Z2047⟩,⟨Z2978,Z7392,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z3974,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1393 u95 95),(R Z5289 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2347,(R Z6640 u104 104),Z2347,Z2347⟩,⟨(R u63 Z3127 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z732 15),(R (R Z4795 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5546,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6878,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3561,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,Z5047,Z1023,Z1023⟩,⟨Z1926,Z5814,Z1926,Z1926⟩,⟨(R Z2779 u22 22),Z7127,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3761,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1296 18),Z5190,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2113 106),Z6283,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3007 106),(R (R Z7472 u104 104) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z599,(R Z4214 u84 84),Z599,Z599⟩,⟨(R u96 Z1427 96),(R (R Z5319 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2379 106),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3194,(R Z7717 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u15 Z760 15),Z4867,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,Z5583,Z1797,Z1797⟩,⟨Z2647,Z6960,Z2647,Z2647⟩⟩,⟨⟨Z288,Z3645,Z288,Z288⟩,⟨Z1141,(R (R Z5073 u22 22) u86 86),Z1141,Z1141⟩,⟨(R u98 Z1968 98),Z5859,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u127 Z2852 127),Z7304,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3816,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1321,(R Z5208 u84 84),Z1321,Z1321⟩,⟨(R (R u106 Z2185 106) u108 108),Z6460,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3051 127),(R Z7586 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4298 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R (R Z5340 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2401,Z6737,Z2401,Z2401⟩,⟨(R Z3227 u118 118),(R (R Z7787 u44 44) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨Z164,Z3455,Z164,Z164⟩,⟨(R u113 (R u65 Z856 65) 113),Z4912,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1843 u44 44),Z5763,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2681,(R (R (R Z7029 u44 44) u108 108) u118 118),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z328 79),Z3684,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1174,Z5111,Z1174,Z1174⟩,⟨Z2031,(R (R Z6012 u44 44) u108 108),Z2031,Z2031⟩,⟨(R u49 Z2921 49),Z7349,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3860,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1364,(R Z5268 u84 84),Z1364,Z1364⟩,⟨Z2300,Z6532,Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z7631,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z691,Z4638,Z691,Z691⟩,⟨Z1510,(R (R Z5378 u22 22) u86 86),Z1510,Z1510⟩,⟨(R (R Z2501 u104 104) u108 108),Z6782,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3251 127),(R Z7820 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3296 127),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u65 Z22 65)⟩,⟨Z718,(R Z4780 u84 84),Z718,Z718⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5409 u22 22) u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2536 113),(R Z6863 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3522,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z969,Z4982,Z969,Z969⟩,⟨Z1901,Z5794,Z1901,Z1901⟩,⟨(R u113 Z2744 113),Z7107,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z390,Z3733,Z390,Z390⟩,⟨Z1280,Z5171,Z1280,Z1280⟩,⟨Z2051,(R (R Z6151 u44 44) u108 108),Z2051,Z2051⟩,⟨(R Z2990 u42 42),Z7423,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z562,Z3994,Z562,Z562⟩,⟨Z1398,(R Z5303 u84 84),Z1398,Z1398⟩,⟨Z2352,(R Z6652 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z7682,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z742 79),Z4809,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5551,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u49 Z2606 49),(R Z6883 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z256,Z3578,Z256,Z256⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5057 u22 22) u84 84) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1933,Z5825,Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R Z7154 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1300,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1300,Z1300⟩,⟨Z2121,(R Z6324 u104 104),Z2121,Z2121⟩,⟨Z3013,(R (R (R Z7481 u44 44) u108 108) u118 118),Z3013,Z3013⟩⟩,⟨⟨Z608,(R Z4238 u84 84),Z608,Z608⟩,⟨Z1436,(R (R Z5326 u22 22) u86 86),Z1436,Z1436⟩,⟨Z2383,(R Z6695 u118 118),Z2383,Z2383⟩,⟨Z3198,(R (R (R Z7725 u44 44) u108 108) u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z767 15),Z4873,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z5623,Z1808,Z1808⟩,⟨Z2664,Z6981,Z2664,Z2664⟩⟩,⟨⟨(R Z296 u86 86),Z3654,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1150 u24 24),(R (R Z5078 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1989,Z5865,Z1989,Z1989⟩,⟨Z2871,(R Z7330 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z488,Z3827,Z488,Z488⟩,⟨Z1330,(R Z5226 u84 84),Z1330,Z1330⟩,⟨(R Z2211 u44 44),(R (R Z6476 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3062 127),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4310 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,(R (R Z5349 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6745,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7794 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z172,Z3463,Z172,Z172⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z4927 u84 84),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1854,Z5767,Z1854,Z1854⟩,⟨Z2690,Z7033,Z2690,Z2690⟩⟩,⟨⟨(R u79 Z340 79),Z3690,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),Z5148,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2035,(R (R Z6083 u44 44) u108 108),Z2035,Z2035⟩,⟨(R u113 Z2946 113),(R Z7363 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1371,(R Z5273 u84 84),Z1371,Z1371⟩,⟨Z2318,Z6591,Z2318,Z2318⟩,⟨Z3108,Z7642,Z3108,Z3108⟩⟩,⟨⟨Z696,(R (R Z4735 u22 22) u86 86),Z696,Z696⟩,⟨(R Z1525 u22 22),(R (R Z5382 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6811 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3257 127),(R (R (R Z7826 u44 44) u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R u96 Z3300 96) 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z722,(R (R Z4785 u22 22) u86 86),Z722,Z722⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5414 u22 22) u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2542 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3539,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z978,Z5019,Z978,Z978⟩,⟨Z1912,Z5804,Z1912,Z1912⟩,⟨Z2761,Z7114,Z2761,Z2761⟩⟩,⟨⟨(R Z401 u104 104),Z3743,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1286,Z5182,Z1286,Z1286⟩,⟨Z2055,Z6159,Z2055,Z2055⟩,⟨Z2995,(R (R Z7439 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨Z586,Z4034,Z586,Z586⟩,⟨Z1408,(R Z5308 u84 84),Z1408,Z1408⟩,⟨Z2362,(R Z6667 u118 118),Z2362,Z2362⟩,⟨(R u127 Z3163 127),Z7701,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3352,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u79 Z747 79),Z4823,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1782,Z5558,Z1782,Z1782⟩,⟨(R u113 Z2623 113),Z6919,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z269,Z3595,Z269,Z269⟩,⟨Z1065,(R Z5064 u84 84),Z1065,Z1065⟩,⟨Z1940,Z5831,Z1940,Z1940⟩,⟨(R u127 Z2834 127),(R (R Z7163 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3774,Z455,Z455⟩,⟨(R u18 Z1305 18),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u106 Z2169 106),Z6339,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3025 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4262 u22 22) u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1452,(R (R Z5331 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u106 Z2387 106),Z6713,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3209,Z7731,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z141,Z3418,Z141,Z141⟩,⟨(R u79 Z788 79),Z4880,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u97 97),Z5640,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2668,Z6991,Z2668,Z2668⟩⟩,⟨⟨Z300,Z3665,Z300,Z300⟩,⟨(R u88 Z1156 88),(R (R Z5083 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,Z5869,Z2015,Z2015⟩,⟨(R Z2883 u24 24),(R Z7336 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u106 Z495 106),Z3831,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1338 u82 82),(R Z5232 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,⟨Z3075,(R Z7617 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z659 79),Z4570,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1494 u95 95),(R (R Z5354 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6767,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7800 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z180,Z3488,Z180,Z180⟩,⟨Z917,(R (R Z4938 u22 22) u86 86),Z917,Z917⟩,⟨Z1873,Z5779,Z1873,Z1873⟩,⟨(R Z2697 u84 84),Z7057,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z346 79),Z3696,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1236,Z5154,Z1236,Z1236⟩,⟨Z2039,Z6100,Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R Z7379 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3875,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1381,(R Z5279 u84 84),Z1381,Z1381⟩,⟨Z2330,(R (R Z6611 u44 44) u108 108),Z2330,Z2330⟩,⟨(R Z3118 u108 108),(R (R Z7662 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z704,Z4747,Z704,Z704⟩,⟨(R u96 Z1530 96),(R (R Z5387 u22 22) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2514 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R (R Z7830 u104 104) u118 118),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3270 63),(R (R (R Z7835 u44 44) u108 108) u118 118),(R u1 Z9 1)⟩,⟨Z710,Z4764,Z710,Z710⟩,⟨(R u96 Z1539 96),(R (R Z5395 u22 22) u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2526 113),Z6835,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3496,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z960,(R (R Z4944 u22 22) u86 86),Z960,Z960⟩,⟨Z1891,Z5784,Z1891,Z1891⟩,⟨(R u49 Z2705 49),Z7095,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z375,Z3704,Z375,Z375⟩,⟨Z1262,Z5160,Z1262,Z1262⟩,⟨Z2044,Z6127,Z2044,Z2044⟩,⟨Z2966,(R (R Z7389 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z544 79),Z3885,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1389 u95 95),(R Z5284 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2343,(R Z6632 u104 104),Z2343,Z2343⟩,⟨(R Z3123 u108 108),(R (R Z7671 u104 104) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z729 15),(R (R Z4791 u22 22) u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5484,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6875 u44 44) u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3557,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z986 18),Z5027,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z1922 u97 97),Z5811,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2776 u22 22),(R (R Z7123 u44 44) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3758,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u18 Z1293 18),Z5187,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2108 u42 42),Z6248,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3004,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3004,Z3004⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1423,(R (R Z5313 u22 22) u86 86),Z1423,Z1423⟩,⟨Z2372,(R (R Z6679 u44 44) u108 108),Z2372,Z2372⟩,⟨Z3177,(R Z7714 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z755 79),Z4863,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z6929,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z282,Z3620,Z282,Z282⟩,⟨(R Z1074 u86 86),(R Z5070 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u98 Z1955 98),Z5836,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u127 Z2847 127),(R Z7168 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z480,Z3811,Z480,Z480⟩,⟨Z1317,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1317,Z1317⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6435,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u127 Z3045 127),(R (R Z7583 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4282 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,(R (R Z5337 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u106 Z2393 106),Z6728,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3224 u118 118),(R Z7779 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z160,Z3451,Z160,Z160⟩,⟨(R u79 Z793 79),Z4900,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1825,Z5756,Z1825,Z1825⟩,⟨Z2673,(R Z7019 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u15 Z315 15),Z3680,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1167,Z5105,Z1167,Z1167⟩,⟨(R Z2027 u104 104),Z5984,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7345,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u106 Z500 106),Z3849,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1355,(R Z5246 u84 84),Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z6523,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3094 u44 44),(R (R Z7626 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z688,Z4611,Z688,Z688⟩,⟨Z1500,(R (R Z5374 u22 22) u86 86),Z1500,Z1500⟩,⟨(R Z2477 u44 44),Z6776,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R (R Z7845 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z715,(R Z4774 u84 84),Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5406 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6854 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z194,Z3510,Z194,Z194⟩,⟨(R Z965 u84 84),(R (R Z4949 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,Z5791,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z7104,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3719,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1268,Z5164,Z1268,Z1268⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨(R Z2986 u42 42),Z7394,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z3978,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,(R Z5290 u84 84),Z1394,Z1394⟩,⟨Z2348,(R Z6641 u104 104),Z2348,Z2348⟩,⟨(R u63 Z3128 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3325,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z735 15),(R (R Z4796 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5547,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2594,Z6880,Z2594,Z2594⟩⟩,⟨⟨Z244,Z3572,Z244,Z244⟩,⟨Z1037,Z5049,Z1037,Z1037⟩,⟨Z1927,Z5815,Z1927,Z1927⟩,⟨Z2806,(R (R Z7140 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u18 Z1297 18),Z5191,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2115 106),Z6304,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),(R Z7473 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z602,(R Z4218 u84 84),Z602,Z602⟩,⟨Z1430,(R (R Z5323 u22 22) u86 86),Z1430,Z1430⟩,⟨(R u106 Z2380 106),(R (R Z6687 u44 44) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3195,(R (R Z7718 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3394,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u15 Z762 15),Z4868,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1798,Z5613,Z1798,Z1798⟩,⟨Z2652,(R Z6964 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z291,Z3647,Z291,Z291⟩,⟨Z1142,(R (R Z5074 u22 22) u86 86),Z1142,Z1142⟩,⟨(R (R Z1974 u104 104) u118 118),Z5860,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2855,Z7320,Z2855,Z2855⟩⟩,⟨⟨(R Z484 u42 42),Z3817,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1324,(R Z5221 u84 84),Z1324,Z1324⟩,⟨Z2189,(R Z6468 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z7587,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4302 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,(R (R Z5342 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6741 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u118 118),(R (R Z7788 u44 44) u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨Z165,Z3456,Z165,Z165⟩,⟨(R u113 (R u65 Z857 65) 113),Z4918,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1844 u34 34) u44 44),Z5764,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨Z2684,(R (R Z7030 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z331 79),Z3686,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1181 u95 95),Z5112,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2032,(R Z6023 u118 118),Z2032,Z2032⟩,⟨(R u49 Z2932 49),Z7350,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3861,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1366,(R Z5269 u84 84),Z1366,Z1366⟩,⟨Z2301,Z6580,Z2301,Z2301⟩,⟨Z3099,(R Z7636 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z693,Z4678,Z693,Z693⟩,⟨Z1519,(R (R Z5379 u22 22) u86 86),Z1519,Z1519⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6786 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3253 127),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u96 Z3297 96) 127),Z7850,(R u65 Z24 65)⟩,⟨Z719,(R Z4781 u84 84),Z719,Z719⟩,⟨(R u96 Z1644 96),(R (R Z5411 u22 22) u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2538 113),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3524,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u18 Z972 18),Z5013,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1905,Z5795,Z1905,Z1905⟩,⟨(R u113 Z2745 113),Z7109,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3735,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1282,Z5178,Z1282,Z1282⟩,⟨Z2052,(R (R Z6152 u44 44) u108 108),Z2052,Z2052⟩,⟨(R Z2991 u42 42),(R Z7427 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z565,Z4002,Z565,Z565⟩,⟨Z1402,(R Z5304 u84 84),Z1402,Z1402⟩,⟨Z2356,(R (R Z6655 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u127 Z3153 127),Z7684,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3331,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u79 Z743 79),Z4817,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5554,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2610 49),(R Z6894 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z258,Z3579,Z258,Z258⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5059 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1934,Z5827,Z1934,Z1934⟩,⟨(R u63 Z2815 63),(R Z7155 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3769,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z1302 18),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2135 u97 97),Z6328,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3018,(R (R Z7482 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z612,(R (R Z4254 u22 22) u86 86),Z612,Z612⟩,⟨(R u96 Z1439 96),(R (R Z5327 u22 22) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2384,Z6700,Z2384,Z2384⟩,⟨Z3199,(R (R Z7726 u44 44) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z785 79),Z4875,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1810,Z5628,Z1810,Z1810⟩,⟨Z2665,(R Z6985 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R Z297 u86 86),Z3656,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1151 u24 24),(R (R Z5079 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1990,Z5866,Z1990,Z1990⟩,⟨Z2880,Z7331,Z2880,Z2880⟩⟩,⟨⟨(R u106 Z489 106),Z3828,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1333,(R Z5227 u84 84),Z1333,Z1333⟩,⟨(R Z2212 u44 44),(R Z6487 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7614 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4387,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,(R (R Z5350 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6747,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7797 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z174,Z3464,Z174,Z174⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4932 u84 84),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u98 Z1860 98),Z5774,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2694,(R Z7034 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u79 Z341 79),Z3691,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5149,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2036,(R (R Z6084 u44 44) u108 108),Z2036,Z2036⟩,⟨(R u113 Z2947 113),Z7369,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3868,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1375,(R Z5274 u84 84),Z1375,Z1375⟩,⟨Z2319,(R Z6595 u118 118),Z2319,Z2319⟩,⟨Z3110,(R Z7653 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z697,Z4737,Z697,Z697⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5384 u22 22) u86 86),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u49 Z2509 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R Z7827 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3317,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z723,(R (R Z4786 u22 22) u86 86),Z723,Z723⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5415 u22 22) u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2543 49),(R Z6868 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3540,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z979,Z5021,Z979,Z979⟩,⟨Z1917,Z5807,Z1917,Z1917⟩,⟨Z2764,Z7115,Z2764,Z2764⟩⟩,⟨⟨Z406,Z3745,Z406,Z406⟩,⟨Z1287,Z5183,Z1287,Z1287⟩,⟨Z2083,(R Z6163 u118 118),Z2083,Z2083⟩,⟨(R u106 Z2997 106),Z7441,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4058 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1409,(R Z5309 u84 84),Z1409,Z1409⟩,⟨Z2363,(R Z6668 u118 118),Z2363,Z2363⟩,⟨(R u127 Z3164 127),(R Z7703 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z88,Z88⟩,⟨(R u79 Z748 79),Z4829,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,Z5562,Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z6920,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3596,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1069,(R Z5065 u84 84),Z1069,Z1069⟩,⟨Z1944,Z5832,Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R (R Z7164 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3793,Z459,Z459⟩,⟨(R u18 Z1306 18),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6344 u118 118),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u63 Z3030 63),Z7574,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4263 u22 22) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1455,(R (R Z5332 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2389,Z6715,Z2389,Z2389⟩,⟨Z3210,(R (R Z7771 u44 44) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z152,Z3432,Z152,Z152⟩,⟨(R u79 Z789 79),Z4882,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1815 u97 97),Z5643,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2669,(R (R Z7004 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u15 Z302 15),Z3666,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 Z1158 88),(R (R Z5084 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,Z5870,Z2016,Z2016⟩,⟨(R Z2884 u24 24),(R (R Z7338 u44 44) u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z496,Z3832,Z496,Z496⟩,⟨(R Z1339 u82 82),(R Z5234 u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2235,(R (R Z6515 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3082,(R (R Z7618 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z660 79),Z4574,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1495 u95 95),(R (R Z5359 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2454,Z6768,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R Z7801 u104 104) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z182,Z3489,Z182,Z182⟩,⟨Z922,(R (R Z4939 u22 22) u86 86),Z922,Z922⟩,⟨Z1879,Z5780,Z1879,Z1879⟩,⟨(R Z2698 u84 84),(R Z7061 u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z349,Z3697,Z349,Z349⟩,⟨Z1241,Z5155,Z1241,Z1241⟩,⟨Z2040,Z6108,Z2040,Z2040⟩,⟨(R u113 Z2956 113),(R Z7380 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3879,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1382,(R Z5280 u84 84),Z1382,Z1382⟩,⟨Z2338,(R (R Z6612 u44 44) u108 108),Z2338,Z2338⟩,⟨Z3119,(R Z7667 u104 104),Z3119,Z3119⟩⟩,⟨⟨Z705,Z4748,Z705,Z705⟩,⟨Z1532,(R (R Z5388 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2515 49),Z6825,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7831 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36272 ok36272)
