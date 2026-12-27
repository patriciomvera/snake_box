import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s23229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927841589735833654) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 963864884029325356) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 12818284580) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131113) (lf 1044946171204288548) (lf 8121131113) (lf 8121131113))) (node (node (lf 10403029131) (lf 79170474541072) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 1008905279020630068) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956382669815962) (lf 1044957721445335096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 1098989367538040892) (lf 8658067553) (lf 8658067553))) (node (node (lf 1220629) (lf 837769590141796376) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 1008926169741606976) (lf 8120705081) (lf 8120705081)) (node (lf 1990887) (lf 1044909887320260616) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 188431) (lf 8264952078723155656732) (lf 188431) (lf 188431)) (node (lf 11953868503918561476612) (lf 882810539452432392) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7584210991) (lf 801722100888141844) (lf 7584210991) (lf 7584210991)) (lf 1116999919636250640))) (node (node (node (lf 1335435) (lf 10939433024) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 837765192497971246) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158341) (lf 860280998456541222) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 882796790993616934) (lf 2056315) (lf 2056315))) (node (node (lf 95118293082253) (lf 837748701165731856) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299813) (lf 837769591886659638) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555702301) (lf 1044942878508122180) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293443) (lf 9003002015344788996178) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 5100797976) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 1117010363385823308) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908965) (lf 990866690986704904) (lf 1908965) (lf 1908965)) (lf 3293523)) (node (node (lf 2214830105) (lf 1008892084880932892) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 1004393985764278284) (lf 118211393151111) (lf 118211393151111)) (node (lf 7718199347) (lf 9002839851673342902292) (lf 7718199347) (lf 7718199347)) (lf 119859854393368))) (node (node (node (lf 9463472261) (lf 117660831105100) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 8043600170231632674868) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164807) (lf 1044940128051331110) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 8560172049193664806954) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222795) (lf 981870486713761816) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 963872580610555962) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1004423677276291154) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 6107144219) (lf 1117005965339246616) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 1135024762163740756) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 882782497342259212) (lf 16040911047) (lf 16040911047)) (lf 3457393)) (node (node (lf 319523) (lf 1134992876326518812) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 1004423672578670604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 112434676557187077582389300) (lf 91263491948580) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 89620667334684))) (node (node (node (lf 13355835527) (lf 136352529055828) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 98963563216948) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8120868889) (lf 1004411580500721714) (lf 8120868889) (lf 8120868889)) (node (lf 2105591) (lf 7453367412465659838520) (lf 2105591) (lf 2105591))) (node (node (lf 1187981) (lf 1135001672419213336) (lf 1187981) (lf 1187981)) (node (lf 3825655861) (lf 9298276008120105762874) (lf 3825655861) (lf 3825655861)) (node (lf 1153045214564941984) (lf 7748263089678137262088) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506479)) (node (node (lf 51131384569869) (lf 123152819290136) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 9298276029010826690656) (lf 1564855) (lf 1564855)) (node (lf 1925291) (lf 7231952416195958210572) (lf 1925291) (lf 1925291)) (lf 3359103)) (node (node (lf 819750800901554310) (lf 810742498443296812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339913230) (lf 1004413777510744084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135041812513980596) (lf 945857082320945188) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 95668451049518)))) (node (node (node (node (lf 155659) (lf 1116999922186387510) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 1135001672419541036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1089990970954113218) (lf 108864469516324) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554745) (lf 1044956066809085988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624270987) (lf 702640711002193936) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 8265105214304626065460) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057755) (lf 122608700391484) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 1099005860212703292) (lf 8658034753) (lf 8658034753))) (node (node (lf 46732801187861) (lf 100061195714584) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416630964) (lf 1135030259721961536) (lf 12416630964) (lf 12416630964)) (node (lf 1925315) (lf 8117315064743311228936) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 1319055) (lf 819740899725983772) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 945860934235734024) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 945837291111481364) (lf 16040911055) (lf 16040911055)) (lf 95668450738200))) (node (node (node (lf 7158066364012550996100) (lf 119857706909760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 95663149383726) (lf 11611234445) (lf 11611234445)) (node (lf 7852499029) (lf 1004403883113906214) (lf 7852499029) (lf 7852499029)) (node (lf 16980599027) (lf 1098969576328626214) (lf 16980599027) (lf 16980599027))) (node (node (lf 774704907479523460) (lf 927820693713305616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716973740181) (lf 100061195796534) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718556701) (lf 1004413780866187334) (lf 68725718556701) (lf 68725718556701)) (lf 3178765)) (node (node (lf 12282159251) (lf 119852807749656) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 123152819290188) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876165) (lf 9002893888271801679880) (lf 1876165) (lf 1876165)) (lf 3391835)) (node (node (lf 2214797329) (lf 85767544733724) (lf 2214797329) (lf 2214797329)) (node (lf 1908935) (lf 1004400582834143244) (lf 1908935) (lf 1908935)) (node (lf 16443662515) (lf 1098959680723976212) (lf 16443662515) (lf 16443662515)) (lf 13087146008))) (node (node (node (lf 13221601413) (lf 136352529055820) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 837768491838160948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917328870719638) (lf 105014769451050) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599029) (lf 909824986230259762) (lf 16980599029) (lf 16980599029))) (node (node (lf 13892968591) (lf 783720896249823256) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 1116994970222854202) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 1044957723861254236) (lf 778319) (lf 778319)) (lf 3522847)) (node (node (lf 12550643867) (lf 123151745450008) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 123152819290196) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 1098955282677268492) (lf 15503777959) (lf 15503777959)) (lf 3178869)) (node (node (lf 1400995) (lf 8265123215508996046876) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 1099000914021089292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676557187076642734132) (lf 828755793682972708) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 89620667564060))) (node (node (node (lf 7305658333200028598407) (lf 1008923977362178134) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 98961684267060) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248956256280) (lf 1098983324385181746) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056439) (lf 9002893914660080746552) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 819754091852234776) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 123151745384512) (lf 35737953558553) (lf 35737953558553)) (node (lf 827459) (lf 6789068426640514777096) (lf 827459) (lf 827459)) (lf 3424565)) (node (node (lf 121506572230805) (lf 774704902110019612) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601568) (lf 1004379691844468744) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 9002839847275296391180) (lf 16846250155) (lf 16846250155)) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 837764092986343468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 1098983322371915796) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 107756703416356) (lf 8121147447) (lf 8121147447)) (lf 95668451278894)))) (node (node (node (node (lf 1204357) (lf 927843788759089210) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 6715425586424339398702) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 115461539381284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641238713) (lf 7231889380094826070054) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7453250302387237781643) (lf 810727102059282448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 9150566944242804670516) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398294557) (lf 127556167467068) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050873) (lf 8117513256112264724548) (lf 17249050873) (lf 17249050873))) (node (node (lf 99516339626131) (lf 1116992771199516696) (lf 99516339626131) (lf 99516339626131)) (node (lf 16644513972) (lf 117653516222540) (lf 16644513972) (lf 16644513972)) (node (lf 8929278100447367282850) (lf 9002812823478508863496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162443)) (node (node (lf 1269903) (lf 837755300114546716) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 1044957718224109576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1657395039200723048) (lf 6789167512429386874900) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 10939269144))) (node (node (node (lf 2483101701) (lf 10939662400) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1008901980485746734) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 1004410480183771174) (lf 7852433429) (lf 7852433429)) (node (lf 16846315739) (lf 8560280133385698639910) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239499) (lf 1116971880478834704) (lf 3154239499) (lf 3154239499)) (node (lf 101167217918100) (lf 1135007169977516086) (lf 101167217918100) (lf 101167217918100)) (node (lf 139103053766813) (lf 1099000917913403462) (lf 139103053766813) (lf 139103053766813)) (lf 3457297)) (node (node (lf 14429905047) (lf 138546787123224) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 963883575726997582) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 8560280116893024223240) (lf 7047274535) (lf 7047274535)) (lf 3490145)) (node (node (lf 6509830161) (lf 1116978477548535836) (lf 6509830161) (lf 6509830161)) (node (lf 1613961) (lf 882810539720867852) (lf 1613961) (lf 1613961)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699)) (lf 783715955829489692))) (node (node (node (lf 2617319431) (lf 113260637323342) (lf 2617319431) (lf 2617319431)) (node (lf 11678351504) (lf 9150422829054728552500) (lf 11678351504) (lf 11678351504)) (node (lf 6510272597) (lf 990896932791222314) (lf 6510272597) (lf 6510272597)) (node (lf 17249050845) (lf 9003001997752602951730) (lf 17249050845) (lf 17249050845))) (node (node (lf 1224996691971784712) (lf 94562295316504) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 1135009369000869946) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 5460866824533992112136) (lf 1827023) (lf 1827023)) (lf 3309861)) (node (node (lf 12550627467) (lf 981902372551442456) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 138546787516500) (lf 68723570745373) (lf 68723570745373)) (node (lf 16712016103) (lf 8560036924712169029644) (lf 16712016103) (lf 16712016103)) (lf 3342709)) (node (node (lf 1368103) (lf 1134992876326748188) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 1004393986301149204) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028069) (lf 1098971775351734308) (lf 139104933028069) (lf 139104933028069)) (lf 963877534184423468))) (node (node (node (lf 1677860873) (lf 1135024766928781398) (lf 1677860873) (lf 1677860873)) (node (lf 133603213631667) (lf 98963563315252) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 882810542673657912) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 8560280143281303289912) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 927840484519739416) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 117653516222528) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 8117233999950018412552) (lf 942115) (lf 942115)) (lf 3277117)) (node (node (lf 720662262378037388) (lf 783712102706954268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 614467) (lf 122604673597448) (lf 614467) (lf 614467)) (node (lf 16913350884) (lf 1044912086343712780) (lf 16913350884) (lf 16913350884)) (lf 837759150552727568)) (node (node (lf 3825524745) (lf 9150422824656682041388) (lf 3825524745) (lf 3825524745)) (node (lf 1695889) (lf 105014769303588) (lf 1695889) (lf 1695889)) (node (lf 16712130775) (lf 134148203708452) (lf 16712130775) (lf 16712130775)) (lf 98966985769012)))) (node (node (node (node (lf 1204359) (lf 10939367488) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 810743596075876398) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933397) (lf 127556167467044) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315284664) (lf 828753594928267302) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 80999653353768227677749252) (lf 9150395787665754980368) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 1116991671688364084) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555767885) (lf 1004413780731969604) (lf 53332555767885) (lf 53332555767885)) (node (lf 3162371) (lf 9003002007648207601732) (lf 3162371) (lf 3162371))) (node (node (lf 98966516703378) (lf 102260219002904) (lf 98966516703378) (lf 98966516703378)) (node (lf 67623924949035) (lf 136347495596108) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 8117396129536604045320) (lf 7047258149) (lf 7047258149)) (lf 3457359)) (node (node (lf 1564823) (lf 927827290380304412) (lf 1564823) (lf 1564823)) (node (lf 13893165191) (lf 1004384090159480844) (lf 13893165191) (lf 13893165191)) (node (lf 202318730371176) (lf 828743699323617300) (lf 202318730371176) (lf 202318730371176)) (lf 113262784528408))) (node (node (node (lf 4630618117) (lf 113260637044812) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 6863008549512073887796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 945860936248999974) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 882798990016872490) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 85767007469592) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520860) (lf 1044957722653294666) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3277077)) (node (node (lf 3825410069) (lf 136347495530520) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 981902372551442516) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040927463) (lf 7453151215494289850380) (lf 16040927463) (lf 16040927463)) (lf 3285391)) (node (node (lf 15100813457) (lf 981870486714220572) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1004413776973873164) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 9002956945263654748180) (lf 68727597867093) (lf 68727597867093)) (lf 89620667170844))) (node (node (node (lf 10134560903) (lf 123151745450019) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 98961684168756) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 105015306321970) (lf 6510272537) (lf 6510272537)) (node (lf 1056879) (lf 945857082320977976) (lf 1056879) (lf 1056879))) (node (node (lf 9731940489) (lf 963864884028997656) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 963872582355566650) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 6789032397843495747592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162411)) (node (node (lf 1286173) (lf 1135024762163740696) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 9150593984532266614870) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 7453250294686092181516) (lf 7181262891) (lf 7181262891)) (lf 3219847)) (node (node (lf 56628540203047) (lf 810742495222071340) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495245658989821964) (lf 122605479100436) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 1135043461982863588) (lf 1098976173398310948) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 837765199141748782))) (node (node (node (lf 2885787659) (lf 1117015863829921888) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 8265069185507607035956) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675210) (lf 945860937456959544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 990899676335603772) (lf 1958079) (lf 1958079))) (node (node (lf 14161207443) (lf 1008905279020367896) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 136347495596096) (lf 3825639449) (lf 3825639449)) (node (lf 1990885) (lf 765686706262540296) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 990878240020267148) (lf 810733699934355484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 860288693024784392) (lf 1663171) (lf 1663171)) (node (lf 138554170441900) (lf 7748542315054057996300) (lf 138554170441900) (lf 138554170441900)) (lf 927831143100301328)) (node (node (lf 7046897701) (lf 1116987273641459756) (lf 7046897701) (lf 7046897701)) (node (lf 1728595) (lf 101159298072612) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 990899676335603748) (lf 16577781975) (lf 16577781975)) (lf 98966986162228))))) (node (node (node (node (node (lf 90117) (lf 107214598209590) (lf 90117) (lf 90117)) (node (lf 32438747504683) (lf 1008900880974118956) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 14965768228) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131065) (lf 1098989367538040868) (lf 8121131065) (lf 8121131065))) (node (node (lf 11476770955) (lf 1008885487810838544) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 98963563380788) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810525) (lf 1098983324787834936) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 1044950569250865212) (lf 8658067521) (lf 8658067521))) (node (node (lf 29139004497941) (lf 100059853537304) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 1135026961187029056) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 1098953083654012936) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 86441664369572614215221262) (lf 810733702350274588) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940561512599404548) (lf 1004410478170505224) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449731119) (lf 828743699055018004) (lf 7449731119) (lf 7449731119)) (lf 89620666875928))) (node (node (node (lf 1597579) (lf 5637693504) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 95663149285422) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 860285396503117862) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 945847186716327974) (lf 8389615707) (lf 8389615707))) (node (node (lf 702640716170477700) (lf 79170474868752) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299797) (lf 9150422830154240180278) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057693) (lf 1044957722250641476) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178761) (lf 9003056058540317540434) (lf 3178761) (lf 3178761))) (node (node (lf 3691192343) (lf 113254932676632) (lf 3691192343) (lf 3691192343)) (node (lf 855786745484361882) (lf 1008926169741606988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 1044909887320457224) (lf 16443580645) (lf 16443580645)) (lf 3211609)) (node (node (lf 2214830097) (lf 85769423683612) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 860280996711710732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 882786895388966932) (lf 16577896691) (lf 16577896691)) (lf 123156241842200))) (node (node (node (lf 10000343173) (lf 119857706909772) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 8264961099116549947444) (lf 11745419407) (lf 11745419407)) (node (lf 118211661586583) (lf 1044957720237375526) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619388) (lf 828760191998033970) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13892706443) (lf 1008892084880637976) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 981886979388473402) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 1044957723190165586) (lf 794719) (lf 794719)) (lf 3408159)) (node (node (lf 6107389979) (lf 1135020364117164056) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 1008926169741606996) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 909804095509135372) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 352291) (lf 8043744272225569259548) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 1044940126306500620) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582258228) (lf 882796790993436708) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 107212853379100))) (node (node (node (lf 11208417415) (lf 138551552344148) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 1116991671687970868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120967193) (lf 1004418177570586674) (lf 8120967193) (lf 8120967193)) (node (lf 2105583) (lf 7748515317645549535288) (lf 2105583) (lf 2105583))) (node (node (lf 1187977) (lf 95661806960664) (lf 1187977) (lf 1187977)) (node (lf 31339772813337) (lf 5637767232) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 8117197971152999383048) (lf 843877) (lf 843877)) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 1117015860944044056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 105014501302310) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 7453313345080875483148) (lf 16040943819) (lf 16040943819)) (lf 3383707)) (node (node (lf 1035927981531652258) (lf 9150395803058917769260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644899552838074382) (lf 1004418175557320724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135043461982748852) (lf 990893079265738788) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107214061338670)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265520652346) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 8265105209906579554348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981902380672499858) (lf 122608834625572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775456441) (lf 1098999263142838308) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11476885643) (lf 702640712344371216) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 963869283820683316) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555816989) (lf 122608834625596) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 7453376426261984362564) (lf 8657969249) (lf 8657969249))) (node (node (lf 83417800140907063963435012) (lf 963870381587218456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136351858475188) (lf 138546787516480) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 1564833) (lf 837755296893321244) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 1098959680723779604) (lf 16040911023) (lf 16040911023)) (lf 98966985670680))) (node (node (node (lf 1089541) (lf 119859854393408) (lf 1089541) (lf 1089541)) (node (lf 1417387) (lf 95665028431918) (lf 1417387) (lf 1417387)) (node (lf 6241820693) (lf 105014501015590) (lf 6241820693) (lf 6241820693)) (node (lf 16980599019) (lf 7748515307749944885286) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 963849490866536464) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 1008906378532094006) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718491165) (lf 1004418178912763974) (lf 68725718491165) (lf 68725718491165)) (lf 3244301)) (node (node (lf 14429642899) (lf 123151745286168) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1117015860944044108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 9002902895471056437256) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 4362346521) (lf 963856087936237596) (lf 4362346521) (lf 4362346521)) (node (lf 1630345) (lf 860288693293219852) (lf 1630345) (lf 1630345)) (node (lf 16577880275) (lf 7748515297854340235284) (lf 16577880275) (lf 16577880275)) (lf 136350381572120))) (node (node (node (lf 13221666949) (lf 138549404860492) (lf 13221666949) (lf 13221666949)) (node (lf 11745468561) (lf 837768492375031860) (lf 11745468561) (lf 11745468561)) (node (lf 1108007568553951382) (lf 882810541734133802) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245789) (lf 990889780730888242) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1187857) (lf 810742494416699416) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1135009369000771642) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843423) (lf 1098999268176199772) (lf 1843423) (lf 1843423)) (lf 3178789)) (node (node (lf 14698127515) (lf 7516880920) (lf 14698127515) (lf 14698127515)) (node (lf 33538661785629) (lf 1117015860944044116) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266164902) (lf 6789149493632830849036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195253)) (node (node (lf 1466531) (lf 9298140883638609985564) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 105013292859412) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104933028083) (lf 93462515236900) (lf 139104933028083) (lf 139104933028083)) (lf 1116982328255512604))) (node (node (node (lf 1122313) (lf 117660831318102) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 963869282075770932) (lf 133602945179827) (lf 133602945179827)) (node (lf 1794139) (lf 1099000916571226162) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 8117477220718175928376) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 837768490630152216) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 138546787221568) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 666607515668217864) (lf 876647) (lf 876647)) (lf 3424567)) (node (node (lf 88521223348365) (lf 8264916049926136627228) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 860268901815189512) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 882782497342455820) (lf 15772246187) (lf 15772246187)) (lf 10939367491)) (node (node (lf 3825524773) (lf 837764094328520748) (lf 3825524773) (lf 3825524773)) (node (lf 13893165199) (lf 1099000914557960212) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 111055640952868) (lf 7986667575) (lf 7986667575)) (lf 1116988376039227438)))) (node (node (node (node (lf 1335429) (lf 107214866645050) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 6862999539014284247086) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241820755) (lf 122609640030244) (lf 6241820755) (lf 6241820755)) (node (lf 141303956185273) (lf 801731997163995174) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155085) (lf 810727102864588816) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 1008905280094470196) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605901) (lf 127558314950716) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050849) (lf 8560235113882099269700) (lf 17249050849) (lf 17249050849))) (node (node (lf 99516339626117) (lf 1135007169977434136) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 119852807913548) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 828737102253850632) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 1564827) (lf 9150422815860589019164) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 1098983321566609416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 202317723713640) (lf 9002776801278559600660) (lf 202317723713640) (lf 202317723713640)) (lf 13086752792))) (node (node (node (lf 4630585349) (lf 13087146048) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 95665028497454) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 891817740720455718) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 801734196187250730) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723147) (lf 810733698323546136) (lf 5301723147) (lf 5301723147)) (node (lf 134152768102578) (lf 100061195894838) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218653) (lf 1004418179181199434) (lf 139103322218653) (lf 139103322218653)) (lf 3490065)) (node (node (lf 963870385950048390) (lf 5637767192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 1008919572671791182) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927751) (lf 9003001974662858768392) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 6510092321) (lf 1134992876326453276) (lf 6510092321) (lf 6510092321)) (node (lf 15637979273) (lf 1004410478438940684) (lf 15637979273) (lf 15637979273)) (node (lf 16309182643) (lf 7748542319452104507412) (lf 16309182643) (lf 16309182643)) (lf 810737553593761820))) (node (node (node (lf 4764803079) (lf 1117005970372755534) (lf 4764803079) (lf 4764803079)) (node (lf 11678351504) (lf 9297996781644673400884) (lf 11678351504) (lf 11678351504)) (node (lf 8120885333) (lf 1099000916034355242) (lf 8120885333) (lf 8120885333)) (node (lf 16980549853) (lf 9003056040948131495986) (lf 16980549853) (lf 16980549853))) (node (node (lf 1224996691971768328) (lf 94563100622872) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7010591510958326464662) (lf 963872580610719802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 630578717038575624) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 14698111115) (lf 1008923970718318616) (lf 14698111115) (lf 14698111115)) (node (lf 95509714816837451367415836) (lf 1135043453861691476) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16712016101) (lf 9002758782482003574796) (lf 16712016101) (lf 16712016101)) (lf 3252619)) (node (node (lf 3691372583) (lf 9298275991627431346204) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 1004400583371014164) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028021) (lf 828760191729549348) (lf 139104933028021) (lf 139104933028021)) (lf 981891932693938220))) (node (node (node (lf 9739988966106397196292) (lf 119857707090010) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6863008549520194945170) (lf 1116991671688069172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 1004410481391730744) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023647) (lf 9003002001051137835064) (lf 2023647) (lf 2023647))) (node (node (lf 12013707411) (lf 98961684070424) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 119852807913536) (lf 4362543157) (lf 4362543157)) (node (lf 106994141370981130044981282) (lf 8559955857719852957704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 6715425576528734748700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 860278797419986952) (lf 680003) (lf 680003)) (node (lf 138554170441900) (lf 1098955282677465100) (lf 138554170441900) (lf 138554170441900)) (lf 89619861864464)) (node (node (lf 7046897703) (lf 94563637657644) (lf 7046897703) (lf 7046897703)) (node (lf 15101190289) (lf 122606955348004) (lf 15101190289) (lf 15101190289)) (node (lf 16712130743) (lf 891820483057057828) (lf 16712130743) (lf 16712130743)) (lf 98966985867316)))) (node (node (node (node (lf 1335431) (lf 13086851136) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 8043591159733843034158) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 127558314950692) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121531563521933496) (lf 7748461264554416341030) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 81000834017446539126980612) (lf 9297969740255699828752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 1135006070466281524) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057749) (lf 945863686705791044) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 9003056050843736145988) (lf 3187075) (lf 3187075))) (node (node (lf 98966046916740) (lf 102262098051096) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550665754) (lf 138546787287116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 8560117987306438590472) (lf 7852564549) (lf 7852564549)) (lf 3490127)) (node (node (lf 1826967) (lf 85767544635420) (lf 1826967) (lf 1826967)) (node (lf 15503909063) (lf 105012755988492) (lf 15503909063) (lf 15503909063)) (node (lf 1990771) (lf 7231952420594004721684) (lf 1990771) (lf 1990771)) (lf 13086916632))) (node (node (node (lf 2483200005) (lf 5637767203) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 819754092523339828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1004418176765280294) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 990885382684377130) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 927827290380009496) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 102259682181178) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 1098989372571549770) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3293461)) (node (node (lf 2214797321) (lf 138546787221528) (lf 2214797321) (lf 2214797321)) (node (lf 33539064438813) (lf 1008923970718318676) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577798375) (lf 747674506507878412) (lf 16577798375) (lf 16577798375)) (lf 3375473)) (node (node (lf 123156108116112) (lf 1008892084881096732) (lf 123156108116112) (lf 123156108116112)) (node (lf 50033081294923) (lf 945860934504169484) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867061) (lf 9003001981259928535060) (lf 68727597867061) (lf 68727597867061)) (lf 107212853215260))) (node (node (node (lf 11208302727) (lf 123158389325908) (lf 11208302727) (lf 11208302727)) (node (lf 32439284441139) (lf 963869282075672628) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120885273) (lf 122607492366386) (lf 8120885273) (lf 8120885273)) (node (lf 1007727) (lf 990893079265771576) (lf 1007727) (lf 1007727))) (node (node (lf 9731940489) (lf 1008900880973791256) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 9298140900131284402234) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821469) (lf 630578718649188360) (lf 17248821469) (lf 17248821469)) (lf 3195179)) (node (node (lf 33537050976269) (lf 1008926169741606936) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 1117010363386036310) (lf 516151) (lf 516151)) (node (lf 1958123) (lf 8117333081340843999244) (lf 1958123) (lf 1958123)) (lf 3391869)) (node (node (lf 100617059360903) (lf 7600869300864496861228) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 882810540257738772) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513076) (lf 101159096746020) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 95668450885678))) (node (node (node (lf 5033271307) (lf 1117015865977405536) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 9150512901047276126260) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 1004418177973239864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 1044942872669356092) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013756563) (lf 98963563118616) (lf 12013756563) (lf 12013756563)) (node (lf 8120639541) (lf 138546787287104) (lf 8120639541) (lf 8120639541)) (node (lf 1876163) (lf 828737101985251336) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 990879889489035404) (lf 7600869292068403839004) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1728707) (lf 1004403881100640264) (lf 1728707) (lf 1728707)) (node (lf 16913301676) (lf 8560199054298754662412) (lf 16913301676) (lf 16913301676)) (lf 107212048072720)) (node (node (lf 7046733833) (lf 1135001672419377196) (lf 7046733833) (lf 7046733833)) (node (lf 50033618231379) (lf 105015708942372) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 1044942872669356068) (lf 16577781943) (lf 16577781943)) (lf 837769597188259894))))) (node (node (node (node (node (lf 155653) (lf 981884785264377910) (lf 155653) (lf 155653)) (node (lf 32438747488267) (lf 94565516869676) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 107764957872164) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121032761) (lf 990907372917112868) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624254603) (lf 6641530507245635469328) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 1116991671688134708) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555817045) (lf 1099000916973879352) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 1044956066809086012) (lf 8658034801) (lf 8658034801))) (node (node (lf 46731190542357) (lf 100060658843672) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 123152819290176) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515)) (lf 3260741)) (node (node (lf 1319067) (lf 9150395794262824747036) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 1004411577682149384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943823) (lf 81367887282196) (lf 16040943823) (lf 16040943823)) (lf 107212852920344))) (node (node (node (lf 1335443) (lf 13086916672) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 1135002771931004974) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 1004400584578973734) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 990883183661121574) (lf 8389615675) (lf 8389615675))) (node (node (lf 774704907479523466) (lf 1134986279256588304) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64324987297813) (lf 9297996782744185028662) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718556749) (lf 1098986074036666436) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293449) (lf 9003056064037875679324) (lf 3293449) (lf 3293449))) (node (node (lf 5838675991) (lf 5637668888) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 119854284357708) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241477) (lf 7748515291257270468616) (lf 15638241477) (lf 15638241477)) (lf 3277145)) (node (node (lf 4362346525) (lf 1116978477548437532) (lf 4362346525) (lf 4362346525)) (node (lf 1630405) (lf 1004396184787566604) (lf 1630405) (lf 1630405)) (node (lf 16846332147) (lf 990873288056471572) (lf 16846332147) (lf 16846332147)) (lf 123158389325848))) (node (node (node (lf 13221568645) (lf 10939662412) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 9150404814656219037748) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 1098983323579875366) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 9002839868166017318962) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11745222791) (lf 85769423388696) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 1008908577555349562) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 1098993770618060882) (lf 778331) (lf 778331)) (lf 3440927)) (node (node (lf 10537361555) (lf 117653516222488) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 1117012562409111636) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 990868890009763852) (lf 16577781959) (lf 16577781959)) (lf 3506545)) (node (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 1044957718492545036) (lf 120410416439435) (lf 120410416439435)) (node (lf 112434528969722038816768052) (lf 990883183660941348) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 981902379597906006) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 1135006070465888308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248956272724) (lf 1004423675128807474) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105567) (lf 8117450199120411656248) (lf 2105567) (lf 2105567))) (node (node (lf 1319057) (lf 95663149137944) (lf 1319057) (lf 1319057)) (node (lf 66524279136309) (lf 117653516156992) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 8559919828922833928200) (lf 876645) (lf 876645)) (lf 3227955)) (node (node (lf 85837127663781805736280076) (lf 1135030259721961496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 127558314950719) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 8117396131735627300876) (lf 16040943787) (lf 16040943787)) (lf 3408255)) (node (node (lf 1035923583015338118) (lf 9297969755648862617644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1004423673115541524) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 1044936275599491108) (lf 2023543) (lf 2023543)) (lf 981880387217866798)))) (node (node (node (node (lf 1106053) (lf 107214866481210) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 9150593961442522431532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 111063492804644) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283625) (lf 1099005860212703268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13624369291) (lf 9297861653864642740240) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 8265123228703135580212) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398294605) (lf 122609640030268) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 7748542345840383574084) (lf 8657969217) (lf 8657969217))) (node (node (lf 83418980840614172431630340) (lf 1008906378532012056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136351858475188) (lf 1135043453861691456) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990851) (lf 6789167505832317108232) (lf 1990851) (lf 1990851)) (lf 3211591)) (node (node (lf 1826977) (lf 837755298235498524) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 1004423672310235144) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040714415) (lf 747678906030800916) (lf 16040714415) (lf 16040714415)) (lf 107214597963800))) (node (node (node (lf 872488965) (lf 123156241842240) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 927837186387722286) (lf 11611234445) (lf 11611234445)) (node (lf 7852433477) (lf 122606687060006) (lf 7852433477) (lf 7852433477)) (node (lf 16980599003) (lf 9002893904764476096550) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 1008885487811330064) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 100063074844726) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103322218715) (lf 1004423676470984774) (lf 139103322218715) (lf 139103322218715)) (lf 3326221)) (node (node (lf 12282159239) (lf 7516717080) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 1135030259721961548) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 8117513223126915891208) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 6509830169) (lf 981870486714155036) (lf 6509830169) (lf 6509830169)) (node (lf 15637995657) (lf 105012756185100) (lf 15637995657) (lf 15637995657)) (node (lf 16577880243) (lf 8117450179329202356244) (lf 16577880243) (lf 16577880243)) (lf 136352529055768))) (node (node (node (lf 882786900221427845) (lf 113262784577614) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11678351504) (lf 8264979113515059462196) (lf 11678351504) (lf 11678351504)) (node (lf 1108007568553853078) (lf 1004410480452206634) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599005) (lf 1044932977064640562) (lf 16980599005) (lf 16980599005))) (node (node (lf 1224988445433233416) (lf 819749693805658136) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 102260219150394) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 1099000919389798492) (lf 1827035) (lf 1827035)) (lf 3227941)) (node (node (lf 12550627475) (lf 136347495596056) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 1135030259721961556) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 747674507984289804) (lf 1908841) (lf 1908841)) (lf 3277173)) (node (node (lf 3557138469) (lf 9150593952646429409308) (lf 3557138469) (lf 3557138469)) (node (lf 1053962173196812426) (lf 122605478903828) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905641320629) (lf 882798990016725028) (lf 136905641320629) (lf 136905641320629)) (lf 1116999920441557020))) (node (node (node (lf 1677795335) (lf 1117010366271782998) (lf 1677795335) (lf 1677795335)) (node (lf 133603213615283) (lf 981883680853688372) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 105015708975160) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 8117513249515194957880) (lf 2056415) (lf 2056415))) (node (node (lf 5570453523) (lf 98960341893144) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 113255335444544) (lf 3825655833) (lf 3825655833)) (node (lf 942183) (lf 7231790284410349322248) (lf 942183) (lf 942183)) (lf 3506487)) (node (node (lf 121506840682645) (lf 9150359765465805717532) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 1004384089891045384) (lf 565315) (lf 565315)) (node (lf 16980467885) (lf 909804095509331980) (lf 16980467885) (lf 16980467885)) (lf 107212047581200)) (node (node (lf 2617548809) (lf 8043618180232095678508) (lf 2617548809) (lf 2617548809)) (node (lf 8781650092016033906830) (lf 105014500835364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 120952453562404) (lf 16712130803) (lf 16712130803)) (lf 1135002774548742190)))) (node (node (node (node (lf 1597573) (lf 1008908582051905594) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 810743594733699118) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933445) (lf 120959097602084) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315284712) (lf 7231925408891845099558) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 42333143965709) (lf 810727103401459728) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 9150593965840568942644) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398229021) (lf 134155384815676) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249018081) (lf 9002956971651933814852) (lf 17249018081) (lf 17249018081))) (node (node (lf 810733704834072708) (lf 102258876825624) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487979) (lf 123151745450060) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 7231952413996934955016) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 1826971) (lf 9297996768450533867548) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 1099000913752653832) (lf 14430101703) (lf 14430101703)) (node (lf 202318730371182) (lf 801722101559345172) (lf 202318730371182) (lf 202318730371182)) (lf 10939367448))) (node (node (node (lf 1409392645) (lf 136350381572160) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810471) (lf 1116988373153251374) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 1004411579695415334) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 828755793951522858) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154239495) (lf 837755296490422296) (lf 3154239495) (lf 3154239495)) (node (lf 134152566751380) (lf 981884780365381686) (lf 134152566751380) (lf 134152566751380)) (node (lf 138553499295962) (lf 990902981514461258) (lf 138553499295962) (lf 138553499295962)) (lf 3522833)) (node (node (lf 31337759285257) (lf 117653516156952) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504365) (lf 1117005965339295822) (lf 33539064504365) (lf 33539064504365)) (node (lf 7986798663) (lf 9003056017858387312648) (lf 7986798663) (lf 7986798663)) (lf 3162467)) (node (node (lf 10805813393) (lf 927827290783072284) (lf 10805813393) (lf 10805813393)) (node (lf 1908873) (lf 1004411577950584844) (lf 1908873) (lf 1908873)) (node (lf 9224480056519836713138) (lf 8117513229723985657876) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 819744752848519196))) (node (node (node (lf 4765048839) (lf 117660831105108) (lf 4765048839) (lf 4765048839)) (node (lf 1425552) (lf 98961147297844) (lf 1425552) (lf 1425552)) (node (lf 5839167513) (lf 860288695843356722) (lf 5839167513) (lf 5839167513)) (node (lf 1153060609606975708) (lf 882806686598266936) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731956877) (lf 927836086473162776) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 1008908577555513402) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8657838173) (lf 6124949611188743929864) (lf 8657838173) (lf 8657838173)) (lf 3375401)) (node (node (lf 14698373275) (lf 117655261069336) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 8265123247394833252438) (lf 1564735) (lf 1564735)) (node (lf 136355080093924) (lf 765688906493804556) (lf 136355080093924) (lf 136355080093924)) (lf 3449251)) (node (node (lf 3154436103) (lf 783720898799976492) (lf 3154436103) (lf 3154436103)) (node (lf 51132458688525) (lf 1004403881905946644) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905641205941) (lf 97860561813540) (lf 136905641205941) (lf 136905641205941)) (lf 810743601377476654))) (node (node (node (lf 79174032212100) (lf 1117012567442522202) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273753084066) (lf 1135006070465986612) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 1004411580903374904) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 909834881834975292) (lf 2023615) (lf 2023615))) (node (node (lf 14161191059) (lf 963869282075574296) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 123151745450048) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 9002677715489687502856) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 990879889489084564) (lf 6862999529118679597084) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1614019) (lf 1004393985495842824) (lf 1614019) (lf 1614019)) (node (lf 15705342124) (lf 8560172032700990390284) (lf 15705342124) (lf 15705342124)) (lf 107212047908880)) (node (node (lf 7046750217) (lf 981879282807078956) (lf 7046750217) (lf 7046750217)) (node (lf 1843345) (lf 105015306240036) (lf 1843345) (lf 1843345)) (node (lf 16577880279) (lf 909834881834975268) (lf 16577880279) (lf 16577880279)) (lf 98966985932852)))) (node (node (node (node (lf 1597575) (lf 113260637044800) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 8264952088618760306734) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 134153237332004) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315186360) (lf 8560118003799113007142) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 81000834017453136196747268) (lf 819734302656217104) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864341) (lf 9298276004821570879540) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555767837) (lf 1004418178778546244) (lf 53332555767837) (lf 53332555767837)) (node (lf 3219847) (lf 8560280153176907939914) (lf 3219847) (lf 3219847))) (node (node (lf 810733704834072708) (lf 1116994970222805016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 981902372551442508) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 9002839845076273135624) (lf 7852564517) (lf 7852564517)) (lf 3539279)) (node (node (lf 1826959) (lf 963856087936139292) (lf 1826959) (lf 1826959)) (node (lf 14430036103) (lf 122604942032908) (lf 14430036103) (lf 14430036103)) (node (lf 7852679251) (lf 7748461254658811691028) (lf 7852679251) (lf 7852679251)) (lf 117658683621400))) (node (node (node (lf 4630683653) (lf 13086916684) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 819754093328646196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839151175) (lf 990896932522786854) (lf 5839151175) (lf 5839151175)) (node (lf 2072701) (lf 1044928579018129450) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 85767544340504) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 927843783054721082) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 1099000918181838922) (lf 138553297944732) (lf 138553297944732)) (lf 3326229)) (node (node (lf 3825410057) (lf 113255335444504) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860061) (lf 117655261069396) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 828739301008506892) (lf 15638257863) (lf 15638257863)) (lf 3408241)) (node (node (lf 1335331) (lf 85769423847452) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1004418175020449804) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727329169461) (lf 9003056024455457079316) (lf 68727329169461) (lf 68727329169461)) (lf 89620667269148))) (node (node (node (lf 13355786375) (lf 10939662420) (lf 13355786375) (lf 13355786375)) (node (lf 32439284424723) (lf 981883680853590068) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120967253) (lf 882810542271004722) (lf 8120967253) (lf 8120967253)) (node (lf 115457138689183988937637950) (lf 1044936275599523896) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805715085) (lf 94565516541976) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 9298167921729048674362) (lf 1515577) (lf 1515577)) (node (lf 15101304993) (lf 7231754255613330292744) (lf 15101304993) (lf 15101304993)) (lf 3244331)) (node (node (lf 51129237020685) (lf 1117012562409111576) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 9298167939321234718810) (lf 516143) (lf 516143)) (node (lf 2056427) (lf 801717703512834060) (lf 2056427) (lf 2056427)) (lf 3416479)) (node (node (lf 127005875364007) (lf 810742496564248620) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339946054) (lf 1004410478975811604) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135043461982863540) (lf 882806686598234148) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 107214061174830))) (node (node (node (lf 5033517067) (lf 702640708586242064) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 963869282075836468) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 1004423675531460664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 1098986069003108412) (lf 2105473) (lf 2105473))) (node (node (lf 14161240211) (lf 1116991671687872536) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 1008923970718318656) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 74770817515528) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 270363) (lf 810733700471226396) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 105012487749640) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 9002956940865608237068) (lf 1957999) (lf 1957999)) (lf 963877532305375248)) (node (node (lf 7046897673) (lf 94563637755948) (lf 7046897673) (lf 7046897673)) (node (lf 63228026216531) (lf 101161445556260) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 1098986069003108388) (lf 16577650871) (lf 16577650871)) (lf 100066497396790))))) (node (node (node (node (node (lf 155655) (lf 100066497790006) (lf 155655) (lf 155655)) (node (lf 58827831894059) (lf 1116987273641623596) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953375891) (lf 122608700391460) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554793) (lf 1098993765584617508) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11476787339) (lf 6862891436130552741904) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 1135006070466052148) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555817037) (lf 107764957872188) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034785) (lf 1098999263142838332) (lf 8658034785) (lf 8658034785))) (node (node (lf 46732801155093) (lf 927841584031383576) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297269) (lf 1117015860944044096) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990891) (lf 747672308961034248) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 1319063) (lf 9297969746852769595420) (lf 1319063) (lf 1319063)) (node (lf 97926681115943859833552900) (lf 1004413776705437704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943791) (lf 882786895388770324) (lf 16040943791) (lf 16040943791)) (lf 94568939094040))) (node (node (node (lf 1597587) (lf 117660831105088) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 927837185985052718) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820741) (lf 860288695038050342) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 1044926379994873894) (lf 8255135803) (lf 8255135803))) (node (node (lf 774704907278172292) (lf 79170474967056) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 100060658925622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995575837) (lf 1099000917779185732) (lf 51132995575837) (lf 51132995575837)) (lf 3326217)) (node (node (lf 5838921751) (lf 117653516058648) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 1135026961187029068) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2007269) (lf 8117450172732132589576) (lf 2007269) (lf 2007269)) (lf 3293529)) (node (node (lf 6509830173) (lf 1134992876326354972) (lf 6509830173) (lf 6509830173)) (node (lf 13356277897) (lf 860285394758287372) (lf 13356277897) (lf 13356277897)) (node (lf 16443662547) (lf 1044916484390223892) (lf 16443662547) (lf 16443662547)) (lf 10939662360))) (node (node (node (lf 10000375941) (lf 136350381572172) (lf 10000375941) (lf 10000375941)) (node (lf 16040452239) (lf 837768491032854580) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553951430) (lf 1099000915765919782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227422780) (lf 882803388063383602) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13892706439) (lf 1134992876326060056) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 102262098100282) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1099000918718709842) (lf 778327) (lf 778327)) (lf 3490079)) (node (node (lf 10537361547) (lf 119852807913496) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 1135026961187029076) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781927) (lf 1044912086343516172) (lf 16577781927) (lf 16577781927)) (lf 3539313)) (node (node (lf 1368227) (lf 963856089681149980) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 1098983321835044876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434676543674628493180980) (lf 1044926379994693668) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1008895937198424092))) (node (node (node (lf 13356032135) (lf 1008923975214694486) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 927840484519936052) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248285167640) (lf 1044957721042681906) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105535) (lf 8560172056890246201400) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 1116988373152940056) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 119852807848000) (lf 4362543159) (lf 4362543159)) (node (lf 942181) (lf 666607514057605128) (lf 942181) (lf 942181)) (lf 3309875)) (node (node (lf 86322065875085) (lf 136347495825432) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 860264503768612872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 8560117989505461846028) (lf 16846250187) (lf 16846250187)) (lf 3473791)) (node (node (lf 1035927981061849222) (lf 6863008545114027376684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1044957719029415956) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 1098979471933243428) (lf 8121147479) (lf 8121147479)) (lf 1008901984982138926)))) (node (node (node (node (lf 1138821) (lf 102265520750650) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 9298167914032467279916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970752647314) (lf 122609103093796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283577) (lf 765703200144965670) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624500363) (lf 783705505637187600) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 981883682330198068) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605909) (lf 122610311200828) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657838145) (lf 8560199085085080240196) (lf 8657838145) (lf 8657838145))) (node (node (lf 83418980840616371454885892) (lf 100063074762776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16644513974) (lf 113255335444556) (lf 16644513974) (lf 16644513974)) (node (lf 1990819) (lf 765686707470549000) (lf 1990819) (lf 1990819)) (lf 3342663)) (node (node (lf 1269911) (lf 8264979100320919928860) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 1044940126038065160) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1076488969238724782) (lf 9002758786880050085908) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 107214866432024))) (node (node (node (lf 1409359877) (lf 123158389325888) (lf 1409359877) (lf 1409359877)) (node (lf 1417357) (lf 963865983540953134) (lf 1417357) (lf 1417357)) (node (lf 5704818709) (lf 882810541465698342) (lf 5704818709) (lf 5704818709)) (node (lf 16980598971) (lf 9002920926362240368678) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 79172354080784) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025301) (lf 1116992771199598646) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977949) (lf 1044957722384859206) (lf 123709890977949) (lf 123709890977949)) (lf 3375377)) (node (node (lf 14429642887) (lf 136347495432216) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 138546787516492) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 9002956938666584981512) (lf 7047274567) (lf 7047274567)) (lf 3473761)) (node (node (lf 4362346513) (lf 1008892084881031196) (lf 4362346513) (lf 4362346513)) (node (lf 1908933) (lf 122604942229516) (lf 1908933) (lf 1908933)) (node (lf 16846315731) (lf 8560172037099036901396) (lf 16846315731) (lf 16846315731)) (lf 138551552344088))) (node (node (node (lf 1105927) (lf 963883583041880142) (lf 1105927) (lf 1105927)) (node (lf 1425580) (lf 837768494254080052) (lf 1425580) (lf 1425580)) (node (lf 9076798001593970114710) (lf 1004411579963850794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050869) (lf 1098976173398392882) (lf 17249050869) (lf 17249050869))) (node (node (lf 1224996691971784716) (lf 837764092583575576) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 1008908577555447866) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 1099005867393450088) (lf 1827031) (lf 1827031)) (lf 3260709)) (node (node (lf 14698111123) (lf 138546787287064) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 136347495825492) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098345) (lf 7231871351402665394188) (lf 8121098345) (lf 8121098345)) (lf 3309941)) (node (node (lf 88255274414894044026257412) (lf 9298167905236374257692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058124478159274122) (lf 860278798225293332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664576181) (lf 990885382684229668) (lf 139104664576181) (lf 139104664576181)) (lf 927848737165393964))) (node (node (node (lf 1677795333) (lf 1117010368419266646) (lf 1677795333) (lf 1677795333)) (node (lf 102816619585683) (lf 1008905279020564532) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 122607895019576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 9002956965054864048184) (lf 2056383) (lf 2056383))) (node (node (lf 10134659219) (lf 98961147199512) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 1135020364117164096) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 7748299118475156291592) (lf 942187) (lf 942187)) (lf 3359035)) (node (node (lf 121506572181645) (lf 9297933718055750565916) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 105012487553032) (lf 581699) (lf 581699)) (node (lf 16980418733) (lf 990868890009960460) (lf 16980418733) (lf 16980418733)) (lf 734172510832263184)) (node (node (lf 7046750245) (lf 8264979109117012951084) (lf 7046750245) (lf 7046750245)) (node (lf 1843407) (lf 122606686879780) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 127550328635428) (lf 16712130791) (lf 16712130791)) (lf 837768497676632116)))) (node (node (node (node (lf 1138823) (lf 102265521045562) (lf 1138823) (lf 1138823)) (node (lf 8633913991695816810658) (lf 810743595539005486) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7852433491) (lf 122610311200804) (lf 7852433491) (lf 7852433491)) (node (lf 9445854497302812360888) (lf 9002812839971183280166) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 42334217707533) (lf 7896017190651223769104) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325524332597) (lf 9298167918430513791028) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 1004411581708681284) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304157634784) (lf 8560280149878373056580) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85771907383428) (lf 102259682131992) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 7516880972) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 7748461248061741924360) (lf 7047258181) (lf 7047258181)) (lf 3408207)) (node (node (lf 1237135) (lf 85767007764508) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 860268902083624972) (lf 15503843527) (lf 15503843527)) (node (lf 1657395039200723048) (lf 9002812830075578630164) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 13086851096))) (node (node (node (lf 2483134469) (lf 138551552344128) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 1135002771931168814) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327672045589) (lf 1004413778718703654) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 8560118005998136262698) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723143) (lf 85766202163224) (lf 5301723143) (lf 5301723143)) (node (lf 134152768102548) (lf 1008906378532257846) (lf 134152768102548) (lf 134152768102548)) (node (lf 123160135155868) (lf 1004423676739420234) (lf 123160135155868) (lf 123160135155868)) (lf 3178773)) (node (node (lf 1677893641) (lf 123151745384472) (lf 1677893641) (lf 1677893641)) (node (lf 33539064504349) (lf 1135020364117213262) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 6789068428839538032652) (lf 6912794663) (lf 6912794663)) (lf 3342691)) (node (node (lf 15100813469) (lf 963856087936303132) (lf 15100813469) (lf 15100813469)) (node (lf 127556637982856) (lf 909804095509356556) (lf 127556637982856) (lf 127556637982856)) (node (lf 2007157) (lf 8560235087493820203028) (lf 2007157) (lf 2007157)) (lf 837759151358033948))) (node (node (node (lf 9597689991) (lf 119859854393428) (lf 9597689991) (lf 9597689991)) (node (lf 1409168) (lf 927840484519837748) (lf 1409168) (lf 1409168)) (node (lf 8120967255) (lf 1004403883919212594) (lf 8120967255) (lf 8120967255)) (node (lf 1056891) (lf 909828284765143096) (lf 1056891) (lf 1056891))) (node (node (lf 1187983) (lf 94563637493784) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925142) (lf 1135009369000935482) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321697) (lf 6272523563778688778248) (lf 6510321697) (lf 6510321697)) (lf 3424553)) (node (node (lf 8043618171440365453450) (lf 1117010363385823256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 1008923971792142422) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 7231889365801174908940) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 30239724199943) (lf 6715425585324827770924) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458639373) (lf 105013293056020) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104664461493) (lf 990889780730806308) (lf 139104664461493) (lf 139104664461493)) (lf 819750800632234030))) (node (node (node (lf 1138699) (lf 123156241973344) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 927840484922605620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855819) (lf 1004413779926663224) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 945863679390810172) (lf 1958111) (lf 1958111))) (node (node (lf 12013723795) (lf 981883680853491736) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 7516880960) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 747672307484622856) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 990879889489084556) (lf 810733699129049116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 1004400582565707784) (lf 1630403) (lf 1630403)) (node (lf 16913350828) (lf 9002893890470824935436) (lf 16913350828) (lf 16913350828)) (lf 89619861962768)) (node (node (lf 3825508361) (lf 1008900880973955116) (lf 3825508361) (lf 3825508361)) (node (lf 15034073232) (lf 122607492284452) (lf 15034073232) (lf 15034073232)) (node (lf 16577880247) (lf 945863679390810148) (lf 16577880247) (lf 16577880247)) (lf 1008905283517022260)))) (node (node (node (node (lf 1204363) (lf 113262784528448) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9150395804158429397038) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 134155384815652) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410180968632) (lf 9002839861568947552294) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 86321394720901) (lf 837748699823554576) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661720085) (lf 837769590544482358) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057741) (lf 1004423676336767044) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227907) (lf 8560280157574954451026) (lf 3227907) (lf 3227907))) (node (node (lf 98966516703364) (lf 1135009369000722456) (lf 98966516703364) (lf 98966516703364)) (node (lf 138001260109995) (lf 1008923970718318668) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 882780298319200264) (lf 6778560549) (lf 6778560549)) (lf 3162451)) (node (node (lf 8191210140627507527822) (lf 981870486714056732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 860278797688422412) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679219) (lf 8117396136133673811988) (lf 7852679219) (lf 7852679219)) (lf 117660831105048))) (node (node (node (lf 4630814725) (lf 117658683621452) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 819754093865517108) (lf 11745452199) (lf 11745452199)) (node (lf 7986667603) (lf 1004423674323501094) (lf 7986667603) (lf 7986667603)) (node (lf 70926889361469) (lf 1098971775351881770) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 11745239183) (lf 963856087935844376) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 102260219052090) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 990907379560972370) (lf 138553499295900) (lf 138553499295900)) (lf 3391773)) (node (node (lf 3959660571) (lf 963883575726948376) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 1117010363385823316) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638257831) (lf 76969840771084) (lf 15638257831) (lf 15638257831)) (lf 3441009)) (node (node (lf 303139) (lf 1116978477548601372) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 990896930777956364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 112434676557187077582389332) (lf 828753594659684388) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 927831143905607708))) (node (node (node (lf 11208351879) (lf 13087146068) (lf 11208351879) (lf 11208351879)) (node (lf 63225878470707) (lf 1008905279020466228) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510256153) (lf 1004410480989077554) (lf 6510256153) (lf 6510256153)) (node (lf 2105595) (lf 1098979471933276216) (lf 2105595) (lf 2105595))) (node (node (lf 10805715085) (lf 1116987273641295896) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 1135009369001164858) (lf 35737953558581) (lf 35737953558581)) (node (lf 141302345474209) (lf 7305541231908302716936) (lf 141302345474209) (lf 141302345474209)) (lf 3359023)) (node (node (lf 51131384569877) (lf 1135026961187029016) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 1117015860944175200) (lf 1564859) (lf 1564859)) (node (lf 1925323) (lf 828739301277106188) (lf 1925323) (lf 1925323)) (lf 3539325)) (node (node (lf 127005875298439) (lf 8264952087519248678956) (lf 127005875298439) (lf 127005875298439)) (node (lf 12322920488879339945998) (lf 1004411578487455764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1117027414004498612) (lf 891813885987192868) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 95668450983982))) (node (node (node (lf 9597722763) (lf 810727101253746704) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 981883680853753908) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029609626) (lf 1044940129259290680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 990902974870536252) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 1135006070465789976) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 1117010363385823296) (lf 4362543129) (lf 4362543129)) (node (lf 1925351) (lf 990866690986508296) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 270351) (lf 8043591149838238384156) (lf 270351) (lf 270351)) (node (lf 55531042086981) (lf 122604673794056) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211023) (lf 8560280119092047478796) (lf 7584211023) (lf 7584211023)) (lf 89619862257680)) (node (node (lf 1333122668064718884) (lf 927836086876094508) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 50033618214931) (lf 122607894986788) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 990902974870536228) (lf 2039929) (lf 2039929)) (lf 100066497495094))))))
set_option maxRecDepth 524288 in
private def p23229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cca77dc5491df506c60d88f109dcf1a3c7734f178ab23c5a1e4c37907913c0e2d98f029dd70de47754ed783963b5a30fc36f0c3d3b261af8ec88bc712c42f1424986c609221f6c4d107d908560e482148433072410c42178392085a23cc4cd08f10f3e1bc83ce878f0de41e34ebb83963aea16ac36105a90b661b082d885b70d8416d440986f61022195c35f06550c961af832486470d7c19141e7838e079a0f1c1c703c507a60e381e88437072410d4273839609ca13bc1cb04ed10461bd841088170dec20541e1838e0782227c4cf089d1136267844c8897133c22542d386c20b4a16bc36105ad09ee0e5827a84eb072c13a4279839609e210ec1c904390e8e1bb83a287970de41e543cd86f20f32207c37b081d111e26784468893133c22444e189961382240c4cd090111f6266847c88f7133423d447f899a11fa75bc3791d6d3d261bb8f489e570dec7954ed1899e3b42772c1cb1dc93b6e1b08eda9eb7012c7604f598bba079c29f83b683cb15240f2447588ea067a361c6c3030534ce69983848daf1d5436b46eb8eaa1baa7abc20f06453d560a481709ea717147a8c3850e0e1d3a7a7c6bb0e9d3d360a9811e9e97016c03383b69e93019c2a483a29e8f072c317862904f53d1606280c100510e161b683849e87105c218842d1b553d0631684b10ca910361bd840c9e7f0694198813f02c53cf62128e909e7310e42128e9299e318bc192495388c21174229895285df0c1417783011205338e050817899a33ce4671815f02c23342671ccf102b6338a79dc53f0aa93ce66758cdb02ba348279bc05b008601d279ac23f042d3c966d884191d292abe6dd8e9908463a824f8c36d007a04346998384881b16cc2064911955e24424b6c9f1134a264c197896c939b133c2fc839b0899103607f840c93633c944e6849913613c9624e84a716552476497891d065e237a4fcc3b707ca0e8a4f8cf2513f20cc44f8432786be0c9a557c2ff05da2aba488c91105ce24ba799c0f5081d3cc602181171e5f006403a4f2d80b6079a795c4cd099e1022794c5470a8619ea793c20f0649098e0e282629e4b0cec1a28ac89e470dec07a840c9e4318bc1934f1f86f61032352c72b0d493ace33a86731d651c2e0e3853f03c51b7e38586de9e3b02b411e432986be0ca278dc35f0c5e0ca278cc14902ed36462c585870a21119e21e846687030db41c04d0d838601e41064b2f876e0fa41d14a459a1a04dc6c842e385c62cbc78c8a3b0606291278cc2e905e2298a597c2e311fa23a417588ec965319a432f861c964b2c94597848916513c5e0e1807d04191c1e39587069d9b03ac01d82a5084a3b4c766810c8d771cac35d4d338e121af637986bc9a5b34b469984211a4d18ee27b84f90c7517762a485dc9e2b148429f80a88e7b19bc335866903ba0b6c0cb82488d0319fc31184930c8e16543ad875d0e790da6340835703660d1c1b44f138d060d9a788c4c30d161362787c6d90d953c3605486910cf53c2e1bb84d1099e0e8a784c60b0c2619ea044c249011203241e54f0780fa082a371c7570dc53c1628885cb0ae13c0e07f8410857b0d6c15e4f0188a211644994ee786ae3b9a77fc03307053bf61bb806101920e8a0f2c1c700ce09140f24efb8582177277cc45108b2253a1e4c14b028e0f2277bc6f51deb1d8c36f46bf8eba1afa315c70b0e2902a631586290a210296052800f01513bce0e381e48bbb071c2ee4ef18a4618442aa4eef828211ba776c58103a608f2775c08507993ba626181b31dce136437e87318e661cc2773c1b306d506061ad81d30b0208f40c082be9dcb16cc07f827682f7168c28885ef0bbd05e60bc818502f53b8e148843901d2043a553c2ff05da2a9a30fc53700aa0e4a30dc61f0cc2186a770c1bf054208840e74edf81c601d276ec0db00e93b6e2fe813105ad3b660b781169daf16c431c82789dab1094075810e9da7147415281ce9da317f4098844a9d9f043c766c6cf0d731ce435c4ecb8c0e183433d411f8c5a11f208cc11f00220462764c637064903c6041823f043103be07880ef033d3b1e268858d07d91c460e582ad1d751c2e3b1873a8db71d5c388469d8d3a1b6a34dc69b0e153b16079811a8db31d5c36c43898a520e22386c01f022d1a7634e870c9d870dd41c4402d806600c40168d41075e351a760c3750a560e22561c0f3023927d637286dd8ea61b724f6c1ad098601c426c80d30e5e1ac63a186b08af704ac09780288aef15ec27b8576825304b409480288bc718b40a5847c8bbb019c0f342fd86ae0da2172c5e309f21772171c9ed05c60bf4172890285c727b455782e3125d27b617b82df05ea24424abc45f08ba11444ab4335866a0cfc19689ed13de12144f543359d822b0c19a89f5090a27da561cac5090a2b0a760c9f31d7f0cd455f4ebd8826109c7314ebb81e616a413b4e6b830e063c0bb4e619cc239941e98e6a9cc30f541eb8e609d7324e4595845916413ade0a3814b07993ad633386651d6705a40b6819e9d6306240c881769d5f39cc1508de29ba7374c7588eae9abb357469f828f1ae53ac67588df10502393a6e9cdd3052e09fc1498dd89d630a1414d8dd49d5f3abc6e9ceb105160a846e94eb19bce0a1c7224eaf9bb6390c1478e5e9d5b01241c44eab808e0472754c415084e36d2753c1b306cd) (q (ReplayFast.packedGroup 6 0x3ee42d48c39179e28ec1018c45043e1d5417f8fba9f7f073c2e287390d9d28465f683611f7e3f34101c36106c63ef4508835f1472275c101821718413f367de8c2b06c20d7c51c8fcb862a08ac6104fc9862a30827e1c3b3185d3ef61b083091f7914962928f5c9f7b3ef47e18c269f8f0d8c07182549f8b169c7994fc385ce0bb44764fc186c20c227dfc2811f753ef67dc8c2317da0a1c6154fbb8612309a7dcc35f06c209d471285a9179e31141528bec9f6f0d841b1805b03c13dde1ac86250d9116c634681af1eed16b62d885ac93db02e44f64fb5836a05da05ec6950c3102ee05d80bd00513ece34a82be9f633d841b5431b827e189418d42bf836e1382093c5eb024e0afa7d7c51f07093eb6094802904d20b5a7d5c49709222d327d4c2f1024617a415f4fa788b6118459d4fa58262113a7d1c489118d3e860a2817081fb03f407c819e9f3f127c250849913813e760d583430d060bd41b34f9b86be05240cf4f9982920ca2548c12715213e5e025811a9f2b158410c4f5f83663d7a7c9c1491e413e462d485de9f1b083c1944f739ee6053c1394f739dca3dcc13a4f87820606840b14f858cd217dc2fe8f2308f93dce2d8847c8e5f1c643974e2581e609ca54ec13108992a661bd837908f52a462f582bc8d8b1b1438e4a8580920e2202bc05700e929ee6908e2503da37b211ccef5047129ce0a584af02ed298e29185de94a3090c16c4a1f8d821bf24f1cf7d070923f60ed826f0051016602c83f5150922662c08eed0dbe1652358c145028e00a202cc89911fa2a1402c867d0d6206dc54c867f153a12cc2704059950a226450f8058812f169c791405991322a64539805913c6025c7c38a8480b32a1444c8059143f02bc7c24059950a0fbc50f8a6314e62a643588a85036e226453d857f1dfe024c02c4a1f9ee6287c53183630d622a140db84cb090612bc2598a91153a188c17e833314a205243b1820f065219ac3198f8d0156067c12480f7059a09da7c6ca850d6212cc54e8f73143e298c2578a910c46120c5398a9905fa0ccc5288149041e0ca4319866b0ec60d8c0db84cb11323e1c049817101e609dc7c68a7b01923e3e0cf82cd04913e362bf83bb1f193dce7b9822f150a1ac40db8a9914e6298c02ccf1914a2016454e869309c13e362ca862b07bd3e2e39487169ee72a6444c80ad14e62a143588f850b0212bc5488f1d0e2a1cec2ca48fd835223f254ac1491e352a1654a8a990d16298c5398f73150a1d9202cc68d0c4a0ccc17e8483092601627c4c5f50cf53c761dd89ed8b060f7a2d6c5ad0cf508ee2c1823a930b18dc194405980b205da358ca9913da22644c28a73012a298c34681a31e3a1ac437d8f7306d53c760d18f1c9f0f3bfc2bf8f8587de29ea7b5c3491ed527b644c898514e62a5454c809509421a2c4f688fc9f07076c16c8f818ce2092210bc561042d0bf617e86471eff1d3437b4f1583663c527bac68d1ee93df6369870888df189c1dd846e9ef704a416c4f798c7212027bbc2fd1ec2033a7bacf650d873d4c2ca46bf8d7e1b0a7b9c2ff11f93dc629f8f6f80b63bca7b6c53f1de53dae34182fc9ed3052c23f4f678afe0f7a32cc1550c7211fa2ccc6710899164e2cc86590b253d960d28f638d1a0bf27b0c6b30df92a1624c8a849ebf1a3c17e4f158d1e3c527acc7410b2d3d5e316847e9e3b0fbc78e80ce9ea71bfc3a34f3587263c9e39887449e4b160c11e4eef81a23bbc2cb4f1d815e29ea78ac2fd1e271bf4398839280b3052c548405780ae01640cf4f078a7a3c1629085548e6b060c39a4eff819e1654777c6b50e8d3ba600b80749dc7146c7a94ee18a423cea769c39508993b3607f85b304f13a9e0068019023927e61bc89f89223149c7824769838e3d62044c37901111d9e7a18f248ecb0d5c774476386be3d5a3b0c1c71e691d761ae8f1c8eb70d8c79342ef85de24423acc1c71e291d5e1ab8f128eab06fc766475386da3bfa3a1c5591e0d1cce2628eee8e5700ec769471b8a3a3b8226cc03d1dc503c60e480f086d70d5c1b5423b86ba08ea106c1c30419082e0e1820a8727130c26c436f86de0e4a15fc35b057d08f61ae823c877f0dc41df423986ba08e2104c1c30411073e0df81ce84cb07141324261838a0982380c3571d4d0d9e1ab836686cb0d5c1b2438386da0e0a1c3c36d070d10061b98400871f0dbc1c7439186de0e42237c4c508dd0f7e26483de8d8b1c0436246ff8e021bfa35ac7010d69060e39981828d831ccc36047138e661c4a379c7330e351ace39986b28da71bcc36946ad8de61ab2353c6f30d4d002e395800a8e4f1cac39347218e561c823a0c7430e811c663a187188dd31d54374474d8eba1d6a394c75d0e511b263b186c88e2b1d8c38a46ef8ec61bba39cc7390e991c9639c87248de31ce437846ab8ea61aaa391c7590e4513ce3ab84f28d331d5c34c471f8eae1c7a32ec7670cb91cde3b2865c8e6b1da432e46c98ec21972279c73509e51b1e39b84f283071b1c0c146c58d92060a350c6c50305002e350800a8d3f1a7c00546998d32002a7aec04b1d850c6e1ac831a87c713241f143dd89920f721f0c4c907c10f061b883c088070dcc2014ea9885e3aa21c4c37507113d362668f4c99e30d7c678411f899a047a796c1c71e593ab61ba8eac9e430d7c7904f3386f6) (ReplayFast.packedGroup 6 0xd8477682ef18d93bb601f89e30e353ae627c85071dd9093600281eb0499020e1af83630105332e00281eb1d7132fe0238ccb008e10842198ed9197d3bb611785789997331420d8ed919953ae61b0835f1c4a0aa413e8c2f0b3609641268eb90b893bae00281eb03da2de275cc36106be38941548fc904b2093463cc42118f13ab60f7800484a708bc1294ca186be0d8c2b08082878311b41e04c5582720432613c5ff184d16e62d38f1e849b0d84641871118a90016002824d0b713116075835f06c23f2413d85a9198931065fa8fc9182130f661e85190a2e301261ecca10a3e3062350c6eb0d41308627f85708b7300142dc8c2098730adc61782b29867149c2ec85070ae130be1af8361185703cc13d40b18a4e02c2613c36105de0c3c5fd4c238cce19d430e4c2183d23edc1db430d8bfe0b8c1868c708bb7141c2ed4bed8d321aa404c4bcf801a006408d4b9f86be0d846528fbd18b9020e041821c8b7300141b083630b7213d40f14b7386c20bba510c0111d85208e21d8eb908ae116c49b45b98b720012376c51505221bb23aac68f090e1d92376c59f0eb916e61b083631d8600340f041e986c20d8c2a4806703d109361b083630e15080e2af8eea812f18042e2400597da001461783af18820ec45104005800a30f404b83d7173e042e1b1822f01c2094a04bc005187a109c5f6803f0a3e080c13e83870e121b4c126400b845e029a002c6ed000a2f3c5f6820304fa002c6208525185e147c01f81cf0da21c1c0858bed007e147c0028bcf033219d42268385082a10b461c80971889042e00583a91881002e0058c390a9a1bb40028bcf17da080c13e81990cce19d4225810b185e3d6c6228615074a180420b8c3306ab10f459f410b8a3200fc20a89e3039d002e5f685190a9a1bb40028bcf040609f4333867500163d74617803f039e1b443838385085a311415785a70c3a02c632985d8801700145e78bed0a321bb4101827d09f23c8c0058c2f007e073c368870717da00fc28c8385085a149c622400b833219d41d2844c800b001400584311889002e3aa820304fa002c5f6803b06aa1b4435d810b000a10bc617873b1fb1002e002842f026e208c61740058eaa0d543678739040609f45f6803b0da21aec08780b1000a002c6224005800a080c13e85b90b8e0d24615400b97da00ec3aa820304fa002c61e83550da21aec087800506be194c61589e986620d2456b40b181622fb21aac6ed17da00ec101827d039e02c628f8519185e0ebc620400b97da06fc1b1800b188a02c41aa872a81632fb43aa803b040609f4058400b8eaa2fb401d820304fa002c4f480b181621b424f4cb7317da00ec1b089e90a3231040fb8c2716c7184418749e997da080c13e824d8dda073a005cbed0076080c13e8363076230bc28f89e90da2073c10f800b1842088c12680d9173d27a65f687550076080c13e80b18d7602c40874005800a30aa411c3b116e51d7630084310b890016376882302020d7c0c58193000a308c3ae8b9f02e2056c4b48fcb13151d760028c230dda1d7239dc52b1d5900164f48c4517da0014620820305561cea4f4cbed000a310428c820304fa1bb4411803b039e1b3c39c86d10d7604041af85b70b720ad47e48c391daa10940ad85c7173e0cf411789e890470014333867504062f3c41182af06c2185418745c18d9e1ce42e04a2183f62dca411cbed000a310439dc1f9184d1bb65108c2a800b0d8c0028355843e093a005c21f042d001600580048163057c615400b97da147c1d78c2e800b2fb4002803b040609f40e786d10e7631147e78eed0d761d545f6803b037e080c13e8b6306be0d541b08363021a043c0d08afb157e288c55488230ba604fc0918af91f521bb40c180b50162002a7e7cfcf1ddb1cec622852317da080c13e80050076073c36886bb0eaa10bc6178eed02163ab47eb4eed826e10bc7764fd7973e3f5c0024fcf97da080c13e80050076073c36886bb0eaa3f3c0874fd9973e3f5e0ad8c2a9f9f0d7c55f833d185516e62cf85b918451d5607580e918723f24611473b97da080c13e80050076073c36787390e761d54611859f0862080c13e83610b8a17fc187475597da080c13e80050076073c36787390d961c7c2dc8fc9187210943aa80eb0b8a116c2004fc986be0d847e1c0ff0b6609ea4fac55f0ae11cee10185b7000a040415b45b986be0d842cd859d04f603fc61c4005979e2fb4101827d06be0d846158a210e76308c15482ad01e6309c622827b0a3a166c4fa8fc3039e1b3c39c80050b7217127e1cbed006200fc776cfc316e527d61af836101e609ec2d98c3904060ab420b8c448b730d842dc8aa905e22492002c35f06c203cc13d859b17da080c1568c450a3a0aa4613827d0c061702001c003000a08344fa826494432fb410f82211f9d1d761178fc88e773f5c1b1835f1442153456385810e76227c3ae86df0b251cee1b1835f14420d8454f83550b261cec77a8eed01720fc455e4fd798560c546108fd58456085a7e9c36304a93f261af89e91f723f227e8c0d904993ee61af83631f713f3e610821786be0d8c10b4fcd95620bb44984fbd8b5209d2529c33114a51b3635586cc9f7705bc755497592ee25d419989869f73020c10a4a118a5e014c1b7420386be0d847de8bed1422308c13a8ee51c4a))) (q (ReplayFast.packedGroup 6 0x1344267893f099a254451f8935077632e25d4cf7f0c890d461a88bc5173a07bc0fd8ba116d22e9602d80431dbd13c607a841086a32f1428b86650ce62e6401e842f070a1c2438286bd0da61ce45d28bc90c2a18041a8805905462eba1a8c601175209f43ae85c9021e2ebc5ce84f106a21caa5d2cb99178a10bc01e8517070a149c38486d30d7a2ea45d78b9d053e043c126815f043e08845e08ba50ca615842b94bab88b62a225d4c4cf099a039c07580e9177a2ea42d98410974f194c25a4ba3899e13345524b978b4e3caa558c171096d2a9607a840a95470dec7814aa18572098a54fcbb51e922e8251fc4cd09a228e62af83c6944b1a4c25982be9433270424489b893cf18e40aa8328922b0d2419e891485fb1a0c31182fc93af23047d188c292e714fc15d43c180f60f541e046b9844e1ae2480c2c104e51b961fc84830dc91c86151815b1da91bc631684788dcb11e423683d516251b762368b128d9f15842ba46c7847e3e5235cc29f02b63b3c0e7466f8abe0f2a320c93308c62c52274c1fb1b150d4e25a814b097d0c0e0a5848085770b040f3425f811a023c19442538bfa3e92126c03f039d08a601b803119b904d6076828704ca04d40e74217855a3e42103c01f014d07065d381c1050e2eb20e0cbad0382081c1578427082a2efc5dd85a703b1081e1268004838300fc28f8217039e1b2c1b6800506be0d84103831503822a8415782bb1755081e7ea8ba2826b1b8c36540a581c20292058c11d00a202c462c8c8717ae00fc28f828d026a1b443838385085e2f5a0ecc65303af149c2f041c1800a07041af836106c628fc5258a1904be081a058c11d00a200140c5819302162ec45d38b9702e200fc28f828701d2085c0e786cb0da21b3c36986e30d761bc40ec82b1056a075c132859b016218440f78bc28163149c05885d9177e18f40af835283af03a40eb842f021d075e18a8ba301d20db41b0836302be0cf41988bbf0ca62ac4512825f000a07041af836303ad0766074836d04a608a4181831503b22e8a181c00506be0c0a0ecc00503820d7c1b1825f066228540ebc1d903ae1b1c34c855700ee0872114c42f12f9085e10f8221042e2e8a09accbf039d04760288bf5180a2e6c09a8229023a2f2c6008289000a0d7c1b0836319422fc418a846b9426074c51c411d80a230145cd8135045230045fa836108d60474274825b065a2aa2274cc05023a30041af8abf067e08bc4f5411d808e10542138c11182a03d40b7811c88d70d7c600805117ea30145cd8135045232845f8831506c228e4002830386c6074c509422997ea08a45e5830317f60abc60e84e90a36011c13e8c010cde0d7c333831508d6039c320811702de195456b464186be190460a816f131a0d2455f446b862a167c13286e70dca1b8c39086dd0e9211aa274c047084210cc6088c1501ea3b62235c5c70c7a190460a816f09d23c5c606820308d611c42018c10845309f46008bf50452056401e80e9085e043c35b86b90dc61c146508bf1062a09942738384845310bc600835f045e3ee45f88315045226341a28abe89d30d7c2748995068e262a274c35f068a0d44565422986be27aa09acb9b026a2fd400282bb06be0d846008ca117e20c5454f8aa5068e08bc4f34135826a2fd400282bb05ba3004274827f000a0aec1af8361147228ec18a832f17e208a44eb44e998022fd41af83610566174c5518315060732845f8425386be0d8451c8a3b066225ca09acbf5026a2fd400282bb19422fc41af836118020c54480413599422fc400282bb06be0d841818a9f062a3002041c2dd056501461af83611f92020c0288c0517363044274827d1812307415685a919962f2c13d82530846004400f8bcb17f600f4699810f021a056409a80a301b62dba613c33d157d30260418fc900a22e6c274827d180a30246178bcb182210842ce8c45184e1712622c03d08423d42604c50709f208bc2ba44e99f920d7c1b082731c4a09d4008801f0b5230746088c051796108c01e859b18020a8c75c863d0b8e08bc3a780a70d76056476a40518106014428d8c0480a3020c7e4835f06c2301460e85a904f609d415680e718222f2c211803d0a2e139c274800503820d7c1b085a9199609d413e8c1917362fec6508bf118aa1adc38f840308d6080c606807d0d32014402a8b6f075a3022041c259000a020c28f851d18a1020e0418fd2971307ac63f4b6b8022007c0514083800a07ac041425381ce3112041c25301063ab400281ed17122e5c06c8b6a9713001401f8fc903822e245dd8bab197e332c5e382a518da1caa665c35f06c23baa5c4c00503da332c1528b88999703646654eeb8b520aac13a4ccb86c22de45c98b8f0c220aac1854b89800a07b401f8fc9197e073c06c8c6d171132fe10f8b8186c6093a129c0051762094c0f68b8098db167421280eb0d961b44367871f0d761ce4200810d08b61712628cb9f194a0aac6244b8181b22e02129c36304a5020e002835f06c238941548083189307ac638420783b2081c279408386c20d7c71282a904fa00141b1803f01061d4436981cf03d63bac10f8fd11755020e1b0835f1c4a0aa40028083049b07ac5d5408386c20d7c71282a904fa30bc283859b01e61c447e48259008e32fc6658083049a171c6368c490c823b646284c6d8bfe) (q (ReplayFast.packedGroup 6 0xe343e8446d855219b40ca82c1065238921aac23f049d093602a80b3831a065404981710996133425b4055812606340ca824d00aa2f940b980b2838b133c26885310a5e2f447a48bde81672fac0248665099619cc30a8601085207145a5848b137d015612680b300aa0d5426c83d51746199433984cd0c2a14dc2368413168914de663842916311366059824d00aa0d545d184cb099e133429b8cc70826136229bc60100910d560248cbd0a6e18041aa45378cca19cc30a4355997a2e8c659841d174632cc26783a506aa32a21ffc4cf09a214c42978c371e9232a21efc6c507bd0e361ff838d0d310f8e26784d10a6214bc1e0cc311e92325a02ac0b3049a012433286730c2a015464c8ca70c0210a40e2846d077b2e8c64e41c5899a2d1202ac673049a199430a80b30092015430083e280ab012402a85310a5e130202ac0490072145c21389d70e061b6c65e83c10d360db433986650c2a133c26683e30a6e15ac1bd8f03071631ac0e284f300aa311c5d283b680ab132c266861f00aa115c22d83bd12b515ae02484c119620eac0fa8b948a6f132c26784cd198e13662368b4308ae2ce2260c4cf09a2311c7a48cb087c70f8c65e842717461334663846d16890ff626784cd09e10f0626784cd09de166c1e084f1198d0f8e3368665099613342198b451696122432a8b52877f03cc13c4387851e316a059c24d016600dc60b40b3999a2e8c660859d0092145465b807b077e257464f842107a6133c26684d116222c4c587838707fe0ef40598702877f06fc60b4391899e1344298852f187e3d24656424d849a3d6c1f1839107fa327a059c6db06e202cc1df43fd87a600e40248517172e330403d8371099e133426884c116222c4c587883b070e0ff41ff83bd0e0602ce34c84f3009e0e3405944c1972e1054660439187c6130421383d501260e42260c3d5172e024c33684cb031a06542668c9d08da1b94591849d02ee26b221fcc07044e32221f1cb97012632cc65b8c9907ae106c1c8c4cb031a06542668b13162a122c0bb89a8849b2e5c049818d032a13345f28be102e62f8c236824d082626e2126cbe502c22f620afc519006e073a059c52d1e1632b2047c51f0499012626c808f194614ac7ad8ec3009202ca0adc15b0996133c6048b3e82b7132c2678bf081672f1464984d9172e330c0af84cb099e06340ca8be702e2056c20c80b2816f1cec265818d032a13347ad8ab0811f13645cb8cc3082a02dc047803f183502de28f8c1a816726dc22c89ba80ab015429b8390811f0e142b584cb099e134459984d9172e330c1b988590e0613345a18b3b07fe02cc21f843d011e02dc3298cc8816f11b451f8cb8811f132c26c84d1099e32bc7a48b33099a2d0c5cb8cc316ca19dc0ce84c1169a188c05b8cc908da32e404782491462160c1f187190cba18fc649456b8e06057c33284cb099e19cc266845908c62ce459f861d0ad62d0424484b5199115ae0af8459099e118c59f871f09b22e5c66185d314fa208c20085a118ce15ac5f38103136e13640c6819512be05d22b5c4d91d7603cc2b5482389b22e5c66180e701d603b45f38c671d7615ae08d82c10086310c5dd8b9089b3132c26784cd199e208c6068ca3147e146c65c83d107a633245e288bb096e12d40ac816f0c7a2f9c01e856b1796330c1bd8f031e56319c2cd84d8979716745e58ed4981b057c4ae8be7076204dc5c84c0988b22d2a411cc09099e208c5884c09999e30242188be69813333c5d1841719852fc62318fa692cb017478548bb8872108445d8be68ad70a9460d44d98522132c2668a850ad612d425b8ca30c7a056428d85c71e9e13624afc653016d25762948f5c92870f4c1c3456b899e133421c84251946330c1c480110815023e26684d1011e15ac1e7493f8b5209e245dcba31985057e45d863d02be02de26584cd096902ce05980b70d3122ee0af84cd1176257c329895c917728fc65c88bb127e13445d1896507f6330a411c665099619cc41148bb899a134451f8cb91176257c4a183bb127522ee5f38a3f1972057c26684d10ca6333c45d8a85194610e44a3896592660eec49e495d899613344ad893f0cca19cc30a895c9047185441148bb99262f9c0c68195099a13445e2817102b622e446083bb1175057e0af8cc9099a259466484cb099a30244ad4965891230320afccc9099613340af895f17e225925fac4cb099a31125ebc4cf099a2a8a4ebc3d7070d057e4eb818d032a324c5eb815f17ea05dc0238c1b050e3b14633495d88ae25725fac15f13ae04620afcc931992132c0c68195099a2f9c0ba815f1186230424388b893af275c664866d0cca06340ca8655055e05d46284bcb9e9e171a4ebc66d0cca275c32a8cc909962fd466484cb099a30424ebccc9099613345e58bd7182a31444eb8c5512b6128c4af4c558916125c4b24c51899613342e78f2b1986104c622c9471292122c45e4c15999206340ca84cd02ee05d45d18cc3040632e4209846d128d30464ad895f181b126c4a34bf597ea2594604c48f12912fd62448bf1890a253a5ebccc90996133447c88f7090a23ca5e5cc8118360a4c649423b817208ea5e1c1a7177f1aac1c94bbb83da306a4a8c68d0afe06bc4a8836a976b1a2c0d886ab9e4e165a34fc09b0d561a7a5d6c68d06c925467ac86fa927f) (ReplayFast.packedGroup 6 0x2c72078c0f1021f132c26880e307ed03c601d838b0a9a0eda075cb97193903a650c89ba81b7036c5fb829f18b5036e1468289180502ce14f829918dd024e04980b31741024e0498c310a2e00ec2a68a3f186e133c2668055006a06741e9807d0e0a1ce406d8c3b06f63c0c5cb8c250dda311a06dc43d162102ce049803b071615341db84cb09a2036c1fb409381262a145d04093831a06542a6809300aa040403e80b3187e05cc1d8815d16ea04dc45e40b38a9a015408080b281cf06fc3958f0f0e85021611f832880fb01f4042842f0862329a042c41900fa2e5c2178c9c80fb14a41d884cf099a01f4510840a80fb01f420c8b8a80fb07ec20c8c12807700ec02ec4cf09a2136202dc4cf09a20f0201dc3910756322c1d58c0b007607142ab403b80b6043c280854d0a32015402e803b0d722e5c20c820280bb133c26680e701d61044101405b821e140c260805d0756016a02ec4cf099a16742cf82031e060ae202dcc0b037e30d42608515021e140427f80030a9a01f402d805502be155c1fe8085040632a41b984f30ab203c4627405b9816017461a805b0982302c03e86e3054a03a40f0803b0a2a08fc627875d0ea21b4c38d8c8a80fb14543a4807d054a1d72087c96518160e9c15c810f00bb07e402e43a792ca30d402d819b0ce609641d382d703cd0e9e4b28c351e5a3dbc605807d00760a3428c8231186a07142ab823f189e088c03c81cf0d961b64371820b09de03a20e2cc3500b6010476e407d986a153402a815f049a155a001c52d0a6214bc00183cf00fa259423681c5074e0ae20e2c52d0a6214bc1e7807d12ca043c0e2805c821f259408743cf83f611b21d3c28719150d4600c82ba8573133c2688350838b000c297846d0526322a0adc01903cd03a615c82c118c203a4131400382b614bc298800309821804339854d0cca18541e7894c82b719cc2a68665000618541e7815a821f30d402d82ba800714bc2988003172e080a001c3cf0996133c08780031502116453e400380060f3c0e2846d0a6214bc1c8c1fb00f907161ff852f0a6213b4296854d074e30d4796805b05760ae4630846d01da098c37386bb038a3d6c0af41c580760432087c003079e0ffc297853109c613b429682af055611b40e2803b01d6043c08686b70dc607ec03e83a7186a31845508f2c821f00ec09b807d074e011461a8c8b00b61ae403a80d90aad000e1f183cf07fe14bc29884e309da153425c83910006138c27684cb01d600f44f8838502b61c0c384871f0d7a1004201810f08b22a042e98faa8973132c266856b01d600f44f8838502b61c0c384871f0d7a1004087845902b22a042e984b88ad701540af8557055e13ae0b78118879f14bc29883cf09822e5c2758203082a0f8a1e7c52f0a62153420b8431079e080a275c52f0a6215345cb82030832015439d855687ff14c4297805d03f211b21e7cba302bd0d466308f491849080e26784d118763d24655407d899e13445c28f4916e9017626784d118ea3d24614400386a20f3c02a80490a5a14c4297846d0982155c0018c351e16017429b40038092133c2688f49045a14bc630828f099a080c1ff84ed09d6313c03e8c8b062a088410680030db21b2c38d4557899e134454f453783de07ec5ba435182be0aa407980550a6e0d447cb8bb28a6f0aa40798047023511b626784d10a6d08b62b080f1845a03c2189c09706250a0623682810526316a236cc6f050e315a21fc6a70e1d0f3e0af8055079e025c7ad8bb2879f015404b8350870f106c1e886dc86db0db45d588f886db115c23188f486270d445d9424d81b23cda0afc055012e2e62042c4cd09a202141e7409789a2132c07083f680f709f408d4055947e093402a895d00f6025c01b815e812f0db404b8ba3182601244ae83131806257c31f8c1f0e0a10842ce87390c0217141a685be812f257c113836d009225741898ba30c7e3254024895d06262e8c6468421039a2e8c646859d0e0a1ce404b436d92ba10fa189c5190a2e301a0afc039180d01ee02a824d00f601244af895d17460db4115846c813b158410d407b9746132c2668ba7006e012428c895d013a32f4653807b07a618fc38486ad0136032c0f781fb188e3cdc5ca409d806e012428c809d062618fc38486d302be0dc615083868627012428c81bf013a257464c8c9d07c6317c1b880ed0b420a3c0af86cb0dc613cc13285570ab20c4c626822b0ec207bc618409d92ba0124336819517ae03cc1c6809d04560ca41b681bf0a3200dc2b586cb0da21c1c31f8c99194e32741f18c4d06e216742ac84f28c7f0e140ce8cb3084232f22b5c15f0ad607e40f7827d190a2404623456b82be07e40f7827d054209cc63782c118590db626784d1180e307c6098c0f17e60db428b80390b3a10844a181c30ab21c0c27985378a6214bc26ccbef1e92302a04ec38d17ae257404e846d980e307c6098c0f08420f4c4fe438d8b520ab40ec419d87a60e0a04ec037009214640798bd712ba06741c682a908da07bc0fd8c31188e30ec61b8b7507a6108403d80431286045438481590d5a0272236c5a903b10e3602481f903de30a20cec0370a3206fc0798bd703962574049819d099e065426684d11e920d5404881f903f611b46398c7b18ee31d45bd836d07a601ec021805b070600a438187d30f9e)))) (q (q (ReplayFast.packedGroup 6 0x2f860fb81ed1c3d2f2e1128cf8978b14a42c44bbf99aa07bc6724bbd9a8e07d469d4bbb9c1207d46e249e3811e147c01f89e2974f2e9c1874bb59b3636842108d9c89db023c7be84ec95630edc1f88ab097570adc5d3c2c105692e965d38ba51a0233dc0f98cfa974b2e940fc81eb1a152e965d28d1a974f2e9c0fe81f103ee371a5d3cba71b7e07d46f24ba783f607b470e4ba583de34125d0c0331dc52e662ce8ee28cef19dc21c84231cdd19de73484251cc511d633c867701fa103c23a8f1e97232e446768cef084233d25c8cb910872108c6974b919a5210946924b898846381a103c011040d2e165c28d2319fa07bc6834b85970a37bc0fa8dc0970b07b40fd8e2696f737dc6c384251bf92dd615982db061d2d163458bbe9657174c0784b1d848a093a570cb45169527de331867113dd00f601e84391dc522362d9888c86770cec4d0495795c2255a43ec3f110f91aae34586aa86772b1419d89f69627122c589499596ea2caa35bc6b7117f22fc58e4957932a255a5bac93708c22c5223ac6790cee3b44098847496cb19e433b8b5b81fa102a5acc1b303561e8a5aacdb5084236b25a3c68d06d52d165f88948963b2c744954b3f8d1a1652597cf270b252c7622e892492d719541578178868b0d144c7832f12d5164634685909617174c30b4b05967e11644a649ef8ba618621a2c345066227ba4a9cbf112a623f647e894896030ddc1ba83b695c326540d581a511852b1e56383330692263a563cadd0662273a107c20f1f31274e373827a932709ec15a48a5914a0ccc1a48992914b274c1988ae0910f221c45245638cc61384256856307ce0f1a55dc3391575227e452834f1121221e4438889067a227a558c5410b1d2a862e782b4953f0cdc19c89a6953b12bc7b44a738082028a510c4ab092a129c5a3488786660d244434a198ab615c24cfc489133d28366cc8e43051a376a503c55b113715bc288488d81fe103a442c88d06860d24442488d911a0d0444d43a1874201a24f8c11102e11d96264876493af0f441eb8d7a8ad705242b583269387173c13582b28dcf19e433b80f70dcd0846108809093472684562833d16111b1636289c3134625824e1c46308b62d5a4d1c45712a91a1e3438689160926560d981a7035a22da4b4c01f04f106e60dc84e0928713d44a149679616268c19e8ac692cb397c6cc82911c851e7e3e9879e92b70cb41a083431329255e49581a1134125165978541076d250e27b858e925312ac24b8b2290fb140c43e40818ac60f2a03fc08100fe067a10cc5650431240612d8a9091fb115c4a240a7801a005c05348df82621f4416d48bf88c6118457a48bb893e12245364405880a16d243cc9e7096d1cde28085070b1d11be264846f0c4e1cda3e7cf770de91e7616b82d5025a3bca138c66b0ce209c443c82da8ddb1e7446f86ed14191e763ce87cf140521f6284858e90f3063c195486d8ab615ca42cc1c703960b5239bc7290e6d20ee29c85548b13156c2ba41c58b120712411c34f12d11f4e1bd8377088d1f460e5837b0b6614423e7c79d0dda235a3cfc57b08991e76230845d11b51d961dd83de8e43113439084468ec311bc7c5852c8ebb12c47b4475184ce3b6a3a1c13105b51cbe33186710c291cae13382b48e4304ac207471f84ce3c840c782da857b048c15e470f88fe11e40a78f1e8a2b1a3c78985148e0f1234580470188b22cf2376c45f08c6281a373c0fb033d1b960aa814d081d1b7609882d88db70d243ab46c596be259c22c8b5a8d7b018c0f346b99d9a0b6a31fc63f12ce2d3c22f8b5e8d6f24bc583845f15f11a9e0aa832a8d33019c77945e380c6178a31fc63f12c211744a5463f88c611845a445e3858e079a2dfc0f304ed15ae15481708ab306d40b84557802e086209ac5a1026914c60e588fc89b317d426c41c180a20702044c363011114be21684e2880314e4200420392a6080a01ac0350e4114b605c8f1c88df050c23744ed8a3e13b2114c03f04510c6e19e831a8a3306947b54517836e29ca0e1c1c30e851456347870089e713342f144ed807e0e0a271c51b07091366287850d0af600a41ce844c8983010c08d44b98bfa2a7223ec5390a7619ea236c5a90556177a15ec5e9057910fe10789e687c30e4c39783e08807052c23e44018ab61484288406180c2067a1ffc30703c50ff600281ef171107060e08bb087c716b413c43cf8f3a1e7c28843c1834a06bc0d5887c874f21b422c8878821306cc0d58962820f041c0848a5902062492084c109020a23b2083c8b712ee041c4cd4391924a249c49488b707f612446da42b9865a0cc44c0420392ae258c4ab845516b107162c28510837f1a3c3b2419d815e15fc1f040f18d221852075c57f176902de20c8431085e03ac653403b854a0a445fb400381e22e5c0ce8003016e3302001c19d007606fc07880030a9a10f4267818d032a02dc7ad815f02e6080c0e283b1171a04dc45f420382be133c1d88b8d026e24d20e2cbc1006a02540e283b117190716029813706de10fc039419d807606fc07884cb099e06340ca84cd0906071421e8f5b02e6080c0ce8b1f092a2d520cec4cf099a0672101c4cb099e13344d589c3090e27120e2c483037e03c45cb818d032a15345de8055020201f40b983b1171604dc5fa41bf8e7603c20cec4a10916) (q (ReplayFast.packedGroup 6 0x7045cd4b21911a3f1415948838a02155238dc415085a35f2366c037039e1b3404c46d38a4213bc2b846d185fe2dd22d0c5a10da22c8422a89388da3114c23089348b4324cc588845b163113be27f84f70aa911ae28284fd0aa90c3628584fd0ae10bde28484fb0ae10a9e796824884cb072460d42619da21772106c4b90d321b72104c2f7068616ec15340518be60b5a01ac6b102e100266438b81110630140028009062a317401a8ca51996312201acb8100120c5462e8051180a00dc1b0835f1f86326c186827d043e1c6c36886bb006a2f6c15480f30b4231c2004c30d180a0d7c1b0800918ba3f0c0288c9b006e08341548ccb04122f6c65286d10d7600d2106cc0518920012004cc05000a31240048b81180a082401b822f17610826186827d1702087c6028361039e1c6c61e8b6319490026186827d1702087c60280050d961b6437181eb18e20834277826504c200240e98208841b1b8c36c830d04fa2e0410f8d0d041a02c400482af0da60992186cc05000a0d7c1b08363061a2e34643828708d52e361868b81190e0c54441c22b18950c365c0821f180a0d7c1b08c5d173e3f0c0288e2504ea326c01b8bdb0b361094152830d190116861af83611f8609cc1568c2f193632942cd84170b411d4e1af8361055209ca369c59f194909360d581af1105023e4d48b1b09462c5203ecc17012e09345e08037011e2e341da807c811f023c51f8cb6811f2f94666851d178200dc126807d075e327c1e987530e121b4c04782a1191d284621e8a1097cb2f0401b824d00fa07b40fb8c3f18fa14fc778424d991e089c04b8bc0812714842b9407d809207ec0f78b8d1602024c6668c65049a01f41528601190109365f28055049a2f02632c59f0b3a31945eb8cc08cb71a0c32d86c299ab14a44fa4ccf829606dc2578174999317c4223458b86c6162c33d4cc3836a02840bb4cb1895a047a0a9c153196132fe3188ca308fd32f62938570878718c428883c308fd32e62f88ed2996713f428785d899470de42938ca29963053c0144caf943e0d9a628cc510a2132b631684808c6b05547bc46318c6218d4288470d801e1c32655c53b0bea1442654c23f0d31328e2af8510994313fc2ba4c978032045a2d0c6031901098e2d082628dc302e4370451583661452649c3610be619ea644c5f90899320628e8fbe8b5716bc2d5867a889f17d433d85af089d31ee20e8df698ef108470245a38b4a168c33d4c758222044c7a24c7381723c92636c5ef0bda144232dc65b0c85226e2b6889a98c306bc6304c67835e01c4630cfb101a131562a88c5498b318b4314866901e21744390839b015131562a980a898a300841e64c4f8b9603c2622c361061e0bbc1fe8bfa988717c42264c378a8a19ea61ac41b08663a8a60dc1c7049127b60d785d693d73e0416d46df86720d0c55f45958b02165436f823c8dc3160c4f686e1047927762d38408865f306c19789dd065a27aa197c33f065e292a60dc9f31d7e2962211c4231d35303e2bf85d6981315fc36149518a9e25425f8c4f509fe15ca5e1c189032202842ac89f1022602ea2b3c567078d2c162ae85728d7304c425c8ed10d321ae211dc23b13da1b8637986e09603000c02446c38d1a1b0c1b24aef8a4213fc2ae8f090aa92b1e11586ce957b1a2c5e149d186a6156425f49a38a5215c23d5c3770f55243617f82e7121926664cc8abd067a2bba343c33313a114be56389a285e31a1434342bd85e20af2019c0330a5d1d76316875c8dbb17f436e46998a921a621efc4c907bd22661ae8898929b0d8c7c749459602251247ec653056d219e17f830112991eae2a085108f47080c47e8b0516950e9e3d183a70f551e8e5f887a308b6219a5f8c46308ae0f3a47ecbf111f9280646b8a0308b228025f9c45108be236246fc8df1da12eee1ca84b88ecf1d9c7a1842f082a36e2380c70116910e260228388971312542508b4287d3038c1f44ae595ca303a211cea3084636f2572c221044e355a570cc091a7d2b3e5678b891b152b3e21084391b112ac67448e2903de37c2556c22301cd281e1808962923706945ba43e987ea0fa22c7c331159d14e65f98bbb03f607b471844758662246a1f4c67107d22cac29c858f08e921e643c8b4692ab248422c8ae48e031c044a5887d88a22552380c45f0e011b1655682ed12590fa623a856f1076092c43e83e9174a071c2a18a071386078a1f4c47501c2156c2b7883b04960c3c55883a505ba15f425c86c515c2120c1f48957183530a63458f350b29306e35b8b7598362d1a58ec26719e1163e2ad824b07e2163a4b5c3f50dd90fa6335866312d50d162a083e90b1d0cee1a2833a90f33d4c2c845d798363d8a23ac66b0cc60fd41f8858909f213ec2eb89430a52148405f80e5163a090432a8475056621e41db867105b21b7461444758b12175c58e86710a4203c429484fb08ea0aa41db8671061e2dd40328131128911d616e866b0cc616242eb865509060fc44a180e50a4219c407880bf09f20fd415a830f058611d42258ae18d6e080c0df8ae0985301944a24c1b9ea62cfa60ac41908563a82608c4310852105c6da4c0f9b9a08946a04135862a04d2606c22119ad30266f483d31bd52fd67a6866e93a710cc20d8d2e90f3274c54a887897e7342467f81ef1a612f9e6a381ed1aa1) (ReplayFast.packedGroup 6 0x1d840058fb30f99002e00587150f9a0594011801507ea2034051432786f20dec1fd83bb0c6a10bc6d9400b8016203438e84c48017002c0b242f790de118442a400b8046005400542538d5a10b420a8e6e82cb059412987dd057b117c3be425382ca1c740d0c4d30a1a13ec28485030f9a1eec42a41658d7e05940d0871d0d5d06861bb837906f6068442a879b0fa611241298cb70cd219c40c7819706b60fd424083ed0ef6215c42f884d107a06a43f18ccd07760bdc1ef814108dd06860d0886f0f5a0af417b41a18a1a009c00e84fb00461424281801506ee0de41bd8461079e1f4c22482530bca19a4338818f032e0d6c3d483f509020fb4342876d0f421e645f38797077602bc2bf8f670e32197431187af0342096419346bf90b61f34434871d10f611843d2463586ea0ddc1bc837b0f1905961fa83ef0f0a049422a84c709060de41bd883d10be206c3bd884d03460254057857f1006215c31a87931026218c1ac813f0d7e0592401c14107762edc1ef478587ea0fbc013801d004600541bc837b0eda1e5c3cc879b05ee28943c987850f4202541fd83bb1af11d864048802898b1d843c784c50f491e3e230878e8ec321ec3b087ac905715fc5a2478f9996216a237ca250f0a1f0c1bb837b0892063c1bc87d30cd2120415e84bc864f0ddc3e9867106f20dec224819707da063c334848104a60d6c2f2871d09061eb43d087990f521a142bf846f064e1e3a3bec45d0f591c5641588690d5f1abc40687c48d5f20ac434886b07ea1df442086af07de213a357c1a3012a15fc0578bc1019e21c435787930e2a21941dd8f669057215428684fb0a12140c3dd482587a63a0240fc3491f0e287c7ce481b88aa1f0c406ca2505ed202622d84530f35200e43084550f591f363e6885b0fbb332c3cd47cd88a211543d247bb88be0f3a3c6ce8d087a3a2a3c0c22713c51d8622f8cca898b11743cd425386ee0dec38e82530f1a2024230880283430ddc1bd8449032e0de43e9867107da063c334848102421c741298027003a008c00a81a1057a1e843c687ad0f320d6c22e87a5144a0fd43d487850f2e1db42bf81410776068c05783de857b0ddc1bd8449032e0de43e9867107da063c33484810e3a009c00a846108be21d4429887b144a0fd408b87cd10921e040828095077634e20d0c37706f611240c783790fa619a424081970e3a094c40188610f36215c1ad8ccb098a216c51283f50f861dec0d081410fc60af2399c68306c9058e0d2814102c5191631186830c891ca60ca867a8e2f0abc08d42d58be60b5235ac1490645195e529895a8a5b19a432f861887271a444f7423b831e046c2ac4201890e1d82068cced004e0074011801507e2206c068882b19b620dc656818f104a33bc417837706f6114435a40d199de207c4178cdb106e03443ee8487077614b43b087170e2a2034394872d07261eec54a820104750e4e3998657072533be1fa8ced81a20952656c37906f632b2672c5811851336e31e82f68f2712b43c940d181a2092c27d85090ae930be6178c1a906720cc0b84cd18d0a02bc2bf854f1ddd303616481e697cf13243cc4bbd977a07ec5f34833829209ea413ccdb181a334a3c9c37906f61bc23bac07119a1059604a81648e3b17c43e946b58892209a068c2f719da0de41bd80d1105618b423c84ad07ed03463ba8ce5106633b440f80af19de3d9c38e86b501a206a43c94cef804e007401180150776206a676c58d06ee0de406483ec99cb1dd4038879299af06241244ccd86ee0de42be857f07da21323f1c37706f202b405787e29997118c22c8ccb10c217c442a4cb786ee0dec0918125196d332e22c87d310a933060648ec6996f200c12988548fc7213476387e2996b16bc2044a53869225d24adc97512b6294a61fc5270ae92a6e54d82a118352a6e54d8d8b0516360254dc2890546376228aca4f14c22a6c199851488ef19ec23b8c3e994b1944326867a84230f94337415182a2084264fc487094212644dc458387ae0f4c65a43e18ab6157433d40b98172160c1f04adf8736237e2fe88de9323169c2f049678d221872343c9670d0e26441a48ade8d0f0cc434345db89ee176a64dc0ff1da1323e4a5845b16792d5e22f8b56990f19c4331861c98fb172c2e8851098e31204206805095972b2c6d1842d1b512b2e21784311cf903061b180c1011a067a384c34f15951b66095844a8d5b398c20b8e688b8f36c42148dac89cb15142f883a287073d442e3420b8be2112a04dcde50c02379a03cc03900f2026c35486ad0db21c2410584e5070531963298cbc8727069c245839298bb12846144c4b88be29623a1c5fd0e8509861308f489893092412a4c3f8b56103a61ec1fb1a2130be14782a1054a365260dcc1b051a0a7c7274c1b9b520a1c6cb46a1893a06fa066cf6101990af609186a10579305e1988f64980b0ba45ba4165827e0cf40b2498b89ee141c2f0473b8e7605c24bac97512b62a7c4c54be5899e3e225edc5ad04f52f0633f8efe976b13e42b8444584863bca069c44507450336066817f01a506c62a781b08aaf078c0f084ff0aad2cbe05c889883632cbc0d8462b8c5614b25d8c5f30c3919de33b8bb4973f0be4182805897372234129481b9036206401447978f2e1e54014426381da098a4a1c94314312e362af83cc8383))) (q (ReplayFast.packedGroup 6 0x8e60d983b30035048626181cb038e1d0c00d835d01b206cc7af86fd0306048416d85f31e2a08e425083b38f9216042eb4239907e115c42340d9803603643dc40278036009c3dc882d01b3069c41883cb1031009e11c802706620cb43d987c9003616043e381b316ea0b9c19587b4804f09940e48dcb039638cc0e38e0f003608c427e850504aa009c0f581ef1a1e38d471e80d9076615547788d551c7217fc71f8037051e167c2168c808797160462e4239839607241868cf1102a072c0e4830d19e21edc0e581c9061a33c4405801b102e203c2c081a709423c4455e81bf0e5a07cc11c42658036087c13243a783a6006a1bdcb59105a06b43c8436781c62e121acc01b04620952132c231049d009e0e381c91c1e07b46e5401b804e006c05f8265049613f42c4432b8a1e072c27e850b038e14143a182f5060e0e9a17ac1cb038e1d0c28784fd0a16141416a83a6824b0b740e582b30ba60bba00dc01b004e04941fb40af815e31820d4c7c706622052055c5911ea62eb203ac1b3185100860d78b468037009c01082e907ea04940e584fd0a16071c0e4822f0ae233c4512801b00ea02ac3b787c90f7206bc2bf8b7505ba0c0417387cb05aa1ed2055c0950efe1dcc3b8857f06623dd203ac779012a1efa00dc1cb039213f4285857119e2049400d877910a21efc40e80ab1021006e0e484fd0a1615c434981c70a0a006c16e81a900ea0bd4778865509c219ac66b42f5838e033e5de8bbf19a501d627e850b0ae2143c01280130ca612b4761840f00ea1c6c0e38d4f19ba07b46a0407590ba1f04410857f1235006e27e850b0ae2072c0e48cf10036004c03a81cb09fa071c2828ba50a9a155416a82f5019e20c41738806819f164c3a287470d661bfc19587730f7202bc0d180ce86570b9c28142f5838e352c69e81ed19b102ae19880aa85d7065c12441a98036004c03a4143835e303a055c1af0b6202ac2eb857d04c900861fa8777004e008442287bd0286212c0138125107215fc0d185091032203c19885d6828718f418640218eee049401084b31096211433f8795024a20e4057881905fe319a010c02110890496064858d04c900863bb80210a160f2c41c84c90afe02bc175812505ea0992092c1cb038e1d0c41f8025003600840e480130322065c16d85e50cd217cc54e832b108e1e5c421880f0d0a04940d483590c4e050c39a42eb907215fc26481b70eee072c0e381c90ffe0bd4124819109c228947d9867d0cbe212c4238819065617a40d782eb06d61f3c40742f58cc60afa013c02705d313f42858574828315fc041c1b30bad009e04181410f62009c51287e6804f1f6c01382f505d206fa18dce871bda0a3c72542f583961462174c027010605043d887df0fc2126424687e70fca1a4c7a04141810614243ec80270fb61fa434681cb034a0ba419882b50566040416e814085d31f5431580830a121f643ed87d5068206943f4868d05ea05061b386fd0d823cfc2418083004e1f6c3ef86af092a1f9c3f286930c5a1952041c0270fb61fb417487b10692020c3ea86bf0dfa1bd436086ef02821f941bd87d9063612a408082910a1905063ed8141092e207c3c440838fda1f6c17487b10692069401381cb01061b6c37e86c1056a040425487d906f61f9424b816289531f6c2548f3e8107009c0e5808285d3009c0e582e90a330b7431a82f58fb60bd43c442e98fda1ab43ec86250fb60ccc3f4868d0f121f840d587570dee1d3432384a50fbd009e3ed86230fda009c1a483330f621ab43ec40278fd2188c3f685b70fb61a3401387b10d5a1f6431286430ebe1bfc5d687db0396071c16e878919660ba416a87d6804f188c3f685b70fb6009c3f285190c89009e3ed87e90c461fb42db868d06f61f6431284a9004d14663af86ff0a31191624b86448d7f1f6c7ce87888d5b072c0e486b48c471ab43d886230fb609543ef86af07ea1f9a357c4a11e291ab612a8623004a13f40e385050026194c67180e3170a15542e9811a8c471f6c0e581c919e21f6419687d50ba6188a32ec1cb09fa14142aa8e4c8c6b0acc3ea46238fd6188c3c4462b82061e22311c4610fc114360e58c1b1be10dee0aa837a8a13072c0e48cf0895312a43f045038ff6305c3da44fb8b0e0922040c58d010113160d9847b8afe21e2237c34313650fee21684171d210fb6214842708263a521efc491095212745ae43cf867a29921bdc1cb039218e41954379890211ec31684be86ef0ddc1a1834113810dde543834912f90dd6290857086b716043158b3e86af1a4458543278cd6195210bc5f305b105d6317869309663e4c0db81490caa085c0ba42f784960fda15ece611ac90686334865482cb3a5c6ba83d51d1d04166b583d11ad903460d58b46814739ac16d40279752146200ac1850651002e00587dd0016005438e82bc80170ddc1bd80150892061c00587d30cc2138438e87a50f1e21ea00ec4191d210056005850d09f6142428181a1003a0f3c43480151f660bda00ac01d0f8a142428184fb0a1a0f3c005802706ea00541bd8855022e04147548dad0047104c6d5401d8016009c00a80a30ec21f3408b869507ea0fbc06884e107820d5c0c281891532007422a81250f86217c42b877b109a33343f1883d02821d9200ec027003a008c00a87a10f361e6419387968147) (q (ReplayFast.packedGroup 6 0x302a2bdc2f305f2133c493454584260ca202ecc13087a017229bcbd105322fba140c281183e0a5c601428185360a4c64a427f85ba1c441408bf704fe300a298cf4b03cd100620084a3091225fa059c53101662f541498bd88a632ffc5e682951805147e26784d10a7a0e8a08ac04302290dc61b88c95050e31aa28ccc2d03da2dfa0c6c43d0c3d00ee26684cf00762a8c0c68be28a2316742cf8c1317ae2fda287c00d192d14360e8853703ea2dc2245cae709122baa04bc0970916133c285cf01126a117c588448b899624dc2678b1f08aa2c52189c48b09462c9a146c45714e9063666382a5182500ee01d8beb179a0a3c5e9403b807631ac1468c1e82e705cc24e8b1282e726b424289a882bb141c27c8574812f025c51f815d02e5025e1e883d502ba025c5d9415d875e28fc0ae83d5062628fc0ae83d5031a0ec404b8b68831b01240c681f51601063633284cb099e19cc30a87a282bb05740b9cc9907ae025c5dc415d8906132c0c68195099a0ec45c38097177201540ae8101026e05cc46184871181142629485748a0b16742cf8c9d17ae317a281c40f0b4e18a432a43fd893e06fa0bfc3fd02fd13260028c9103de3002261c915116a0ccc45b44a9801e3ba224bc5d50b9a06f2249c49311ca118c51a449388ba117c473446b8d3212e21c1c51f007e10841c1412b93ce09ea003c0070256112222bc8bb14de124c54644019302125c54643fb9d5236b21e5c68b0b2d0f0e29185e0877728045f988db08aa282a030c06500c10ece2a9855103790e9e24f8f10852337c41488dd4821b027c2ac4007888e12e42fa827680030004003810c86f7141429f853d00d200a21b9c49f18510d9e2a08c368017002c63e435d801632fa1acc00b11350cae00583c28633002c3184317801632aa0a9c00b02a500d6005803485d3002c35842d380162f0a132c00b18a9098e0058c5884bb002c636425b801631d2126c00b1ef5071600581c4847b002c20040bb801602ea11dc00b1f5908e60058d90846f002c298423580161d62119c00b1e190816005891082f7002c0bd40a9801602a2094c00b02510756005857a8053002c01441bd801614420d4c36d00b1060e3a1830e82ff001460c81f317f505f60c98728827f0d1c399412588520fea069c54501a5048e0d9824c81db08ac36340d98bda313a05ac0f30ea502b6005823100363d1204cc4a71711020e2188c14806f0cb454f4027828a27c2012c30d004e0d6417481230eba028406c82650196020c05a81590036143c0e58025038e072400980ed1c1e384c6e08d4d040a00dc04c86a90dc602b43a18125082211ac7118e2704c607e4146828f1c32363438b8ab0815b0d6417480ed01b2006c3fe88070ffe1a342ca817f015903b6186802706b20ba4091875d01b202d40768deb027e1ffc40283bb07e2200209fc0b506b20ba401380a1038e0494235836681db006c0ea82e9004e0d6405081c9061a048c3ae80d904ca032c04180b502b2143c0e58025037a071c0f581ef027e1d0c092841108d619747418e3d1ae20dcc0768205006e2fb209fc01b0ffa201c2c080aa824b009c0e58025038e004c2f982d505b60c1c11d40d9803608c4127808300360364102826506b2032c05a802702b2072c27e81c7002602840e98e131b82353412d86cd0a3e04fa06cc0b50036071c0e481d31c1d020e0e581c9061a33c40418771016a006c40b858113da202a041c1cb03920c34678808307ea2052041c01b039607241868cf1102e202c2c08083016b0ba41ac8027039607241868cf101420364091875d02fa02b440b883110e60cb43fc80b507ea1d5443b40ad804e028418681230eba006c2c08183015a0fd40924183803616045ba82ff05e602d43c5417d81b2009c1ac80a1061a07240e58cf10036203c40c8845065a16045ba80b50fe504965ba882d1052121c614412380160c34013850f09fa142c2828eb718a204862588cc281b30d641fa837a816b009c18681cb038e0b741598653024a39ac16940ad8f220b740e581c705da0c143fe82d51069009e00d823104aa0fd401380d91059009e0568027039607241868cf1003606a411980b50f9216046028782816b006c19888170796203a056c027039607241868cf1015a1ff43dc880b066e0cac3f840ad83920c3401381cb19e202b43db87b5065a0cac3d940ad83920c3401381cb19e20cc41a087fb06561fba013c12102fa009c3da87fd0d5e1ffa013c17d039607241868cf1004e1edc40581cb03920c3467883b2804f05f411984c3004e006c1ae81cb038e0e9c7098317015a160411b88311ebe1bf40c181230f4d02b605680d902f902b60e581c7074e384c12e8027003608140be82e9046a02b405a81c71b82087c0de822f0472353401b86af0ed61a7a11acf5f1dee08f2119c1b3034e1ee20bec7c7003621dc2c08f75105904fe7618e208243006c090882d0f8e21dc2c08f74824304840e581c9061a33c40be880f027e1ef20bec17d004e006c0e581c7046604fc18b87b91baa384c11a87c903d607bc43c4233839607241868cf10f6e1abc405412181b208e40908f5f0dea1a3c26186af038e009c00d82330396384c11b874303920c34678835d046200942828013101e20fc18c86c90bca179c3ce8847060e04543ca87f3020636321d9c6af101d) (ReplayFast.packedGroup 6 0x1a7e503892a8d1f130c463468580d20ba233dc15f01d60ad2339c33f06960d344d341338be204ca336c46315011996045821a8cbb18dc31983b28c8f14842ba4645885e36ea321c6710cc6186231ccc9b1db518d629e8c888c6319d40cc844c8c57097430a46278946267a312c30b0ae5188e07b84188c3b18e435346178a4e176c2b940d580020e8a03fc0d500fe055a2fdc57900b917d62858b148bd317cc18383568bcf1a4407e45e1812e079a2e2c2c900b9001e77280068b632bcc571848715e910d621a838488730e1421c8aae8b5b157431981bc8b572f942fc81bc8b47128c4bc45979a8e0f4c700405380a616564928af108b22bd2029c05308be115457e45918c0a35fa202c3190809162e3008d66885f10bc218842b1d3115ee6cf8e73084a39b22bcc5fb0bee06f22a2c233001514de304860f00b914962b081bc8a37146c30286031d11147e12e86168a37397c3008e5c8a330c2c1448578811b023433745118a8e3032286c4cb0ae514160e8800501d60b3c18581bc89d717f4098807f04750de61bc84b689a319a432f8616899f2e9c18844cd9cbe0a946cc44cb84ba021223fc7370479037614e8df081ab037406a805a88fb14ac4c8447784ba0fa40424467812200a2227c6750cce186220cc0eb04ed1046261895888030c6423f43f9880227921e6c08d07990f8e29089f487c3279c4464291985e0a446c243bd815a09221d6c06300be016a1c6c01f02350e161c2838d1b7210cc6d5438d883610746d8438596aa36ea1c1c23506e90dc6293898b0ae504de2f8861c80c3018409e81371b05018667d813919cd0006000806080af000402b436780020d9a060c00101810c2e00083e08577000423b428980023292140c00117b508ce000858a83a700045ad419f8002113a0cac00107c501fe000807e831b00042d5415f8002168a087c00115dd03f60008c9281df000423e40eb800216b206dc0011f3502de00080fc816700044a6409780023ca2042c001046501f60008eca80f70004077405d800219ea02dc001033d01560d28331195e3cfa029c92b08a2249a024c25d0c3100060878000807b074c370403b88be2a22019c59d070500c6492894f06662462000c07d000200cc5ca803b0c2200c2019c6650996133c33985b700662db421887a312a6185401e859f0b3a017201ec5b7075e00f2019c5b717462e2c2ce84170066257401ecb71170600fc03d40338996133c4a9403180921434580400180fa000401d400389f21552000c66d0cca06543398001060e000c2db80310c2a166c288859f0b3a15440f6803318c630ec0e582bb07fe0ecc00c854504f500ce26784cd17ae10440ad8c24800700cc0018611183e0ebc02a4033800200cc60f8b970c220abc609841902bd00ce00086650ce600cc1578615075e02ca019c033010a02da019c15f0c222faa018c5ff0cca19cc2db8615075e16dc01980b31742301c0188c81043e07b4618825706aa31340708223176500062ff8033012e133c001854d0c2200f401883af0166015428e80db0a0a17143a4874f0d361aec352872703da016c029800117ba2e8c64e8467087a04ec1b7846515163c4429986aa81b717fc30880550a3a00c40198faf13c61c1410f87390b9218f42bb40558066329c4f18055192902ce05b80b3194e2fac20a8ba3198d02ce05b842d082e0ef45ee40018066025c26584d1026e000447888f911f603ac039403d8066307c288803d179a2e8c609841717421494603403d8a2200cc01e83af180d000e3328673009218542868002810b07ec1d7804880fb199426584cf0ce61e8c30c809712be01f203dc03317063b8c5ca405d899e13345bb8aa3171500ce019805d160201240f7803301b62fdc2d4827d012e076403e405d80660174308803b8996133c3d1403381b609f40198c1f18d6325414f8beb01e6130401d8b9480ab087c1108c530a421b3a01dc033183e325401d829f17d6036c635805d04fa19b40ca81ed010a311a01dc29f01b631ac5f580f304fa025c03e80551f762f22019c03301b6316c60182a517b203cc13e84c10066300c06d8c5b00ba00ec1608518807700cc60182a517b2036c62d80f304fa389413b85010076078c28c403b8cda0654194823f0a3100ce06d827d012e01f415082a317ee2f34079803300aa3eec5ce403380760a840598c0708420a8c5e680db17ee017401987030d3606345f78973001a01ea019c51b01b62fdc13e809700fa00cc5b88043158605bc5ce803907090636150803b00f6003428f818d18150216160870b010a389203dc2a105462f3406d8bf701e601ea059c2a105462f345428b9d0a4a015201dc03b1826331c1508c8c80770fe45cb8ba30075017602e80b3190a31bc1508bfe8337007c10d40b38166017406d8c57012e0e3403e40db80ba09f406d828b05120a1c60f8bff0502148c308819b1e762fba0cdc2590ce6066c0e882db0c220c2a140c09700fa057c02a84eb1739036e12c80db04b20a041b88c02850309f41408bd9012e01f402a84eb175d0a0602e8c6f04fa09fe30881f38a46220c531405d85022e5c16e819b099e19cc268857b03e601741d6829304fe323416c843d1e92322a1d6c281172e15ec0f9805d0532133c26885371e922f8c21e8bde83e707cc0f881eb0092304c5b8843d075a))))) (q (q (q (ReplayFast.packedGroup 6 0x38c01283b504aa0a9c2b6856f0f990a9e071825504560eac1d8877f054e0c24260857307de032466083e70faa09244fa82c109f20a442374573854e038c1da87d50f8e0fda153c0e304aa08ac1d58307101e15cc0648cc107ce1f0c153480f81c61dfc1da8043055e3cdc056872f049115ce18380e304aa08ac3bf8025076a1f0c1fb86e11e5a1a5439787a1056a092414081910651141e28385728f27203c3c98c2715f5205633d86ba86732b1419c8b0888231ffc452880f08a6118420848138d0e153c45248118a4e08e42ec856d0fd100de01b8657157d203e4f48792901b22ac440845b1161202e5678b7a815f02bc2a78c8e815f2d3c59a80af1161039e0738dfa90130d6411c854a82531dfc254802500863cdc1548129015a27aa403c30b06e9015e021816d02d2015a402c5f107d21a44131805c900702644dd4801956e28c401e8b328fff1ffc400845308b62492400c92f08aa2be23ffcaff124e118457847fd940a27fc4f984c514051fee380887900a517d64f18c811cf9142e28585f4869f0d3c52a8979069229d22a0c7b70a821d223dac56d0f691eb66fe84171bed199e7168e9b03de37f2148ca9b052111be3d68666869f11bc575834f132d11be1a0846e8ff323bc535845914dd142e2858b1f08aa24da3f9c053068e1fc65a68ef916811fbe59e894b08b62d3a073ce9b1d1e39040738dae8fdb22944d247eb84d62a823f4c64f0c9217ea3f3c69706151dbe5a08489167119ce0c7867288fb186c2f88cc912ce11f2333ca7d1502116447944398cea199c30a40f781ee1dba21bc7890aed107e18c805c870b10e41c28437083d1f9634a8bb08fc70c4418486950f7f17cc30a47a588b228ba15ece61057a1efc1e88d628e031e9438047e193b20bfc46545db98ca194c2ed47df85f20bcc46847dd914e2c5c5718b0f015f1a3405747db85f20bcc17089028fb315f45ba47378e6e057a238c47108151f5e0da8f548fab262c65e47d38bce0c223e7c0fd0bc11f3606c82390e911f2e2c088788f930094042403b88aa00ea3e3c72f0d2a186c3d080fd06111f161b085f306151f0e27a8c208f8315dc34887890c2916662bb869112ce185418483610f11067e2cc819e8f7f39846b0451f8ade147a3dec6950c291eee34886548c6318c42d545fb86c217ea3dcc2e908cd180617f82e71225026e04d89e31cce180473447b781b20d623dac56f0e911ece4c4899b117a26f431989708f6315b42bc87af87d20a223d6cf1f0ecd1ea608786468f4f1e6c029890d05fe0b9c228890a8f4b1e9443e89608f4b11545ab47a18cd2197c30a40038a02000a3cdc76b15520bb44924799881a0ac23cbc02519461e5666083f68e931a443a44793931a2704199899a8f2326ec4db845911791e3e0c581708f1b28a458b8ae3156618cc49946e18c1e1b822b9c4f90ae51e26293864f061615d20d1c1a319a11e1627a8ca08f07141c5da477f80223cba3bec6b90f451dee3bd877d1bf20f546a0477d87a20f4c6a2477b9a8637d41eb8dfe8ec3099c1924673830e05c2319c1ab0ec100d6012803483e319cc0f846238332188a1c1c55d07050c4e250831284db16a4095426384ca098a069c63304d900fe01f8fae80cb0194069409783a2025a3b0c5811809196e1a3865a80eb15fc03a46b995be12e22adc5fd0d71043e2ad810e8477216411d47578eae1d844dd46459db607743e8429f853e0a846d045c7884e1912217c42f0b8d1de64f38aa28c8b10b4322476d954e1db2399c7790ef60d0c1a4898085170a841458dd6886b0bcc17c893085f71ccc4bb82fb1349107e20f84351d291a7e34f82ff060a2c1a3bdca5f069e26823bcc9cf16120d0454b477795f60d3c4cd47739e461202126c8590499080650a8a4714ba297c1008a56831b063422547718996002c227476f81f6016a136c26d06491db649082e712091dae17f82e712111d9601280ba85731d9415c8a5f066e2b1215cc2b9068229323b2c9a10572263a3b0c4a709562d323afcb4d15aa0ccc57a43cf879e291a384c0370e111d660ea844a843b06b4490408b8116087221ccaaf08723cf41c2475789a63e7c047849b093a26ca3aac9d119c51d4e24f849915f51d3e24f8499166d1b9e2f889668b5716ac02e41f183e2208c4fd42738dce09ca3a4c25d0c56192402e4739875a3bca39ac15f14c51cce179830100b11cb634c8ba48e530444089802883e30d0c1a0896e83d707ac0fb81f11b8107ae67e81eb1a0d1b6e36d87291bde07dc691472983f207f467e468999d636340f68d8486cb1a241b24727800a2df40f68c008e3b001438e81f103d62dba38ec00516f207b45fd4097800a025a235c46b0e851c660fd8de88e2f37b469081fb1d09088e1118d0e8e2b35141128dce8e23089c1108d5a8e17063c04881288ddf0ad4371c40d0ecd1b8630484968db7344c6ed81fb1cb90536194814d08320c92363ce3b1ade088c6f641c18a4e1762058c1c101611afe00f866e8d7720cc15a46b39a3239c40fd8de28d63251c4a48489129d125e18584968d5f255457446ad80f6045a248c17316462c5424889ae82e7327c0b9419f833e32240de46ab9c6e359c1118de48d532e7c35482f305f624ba354c6a900b117e62fc854a8d530c1418088ec8d4f12144e546418c822c62352c4b90f45) (q (ReplayFast.packedGroup 6 0x3c8c1294033805e0e4c2f885f300660bb455b8455157100ce01783930be217b42e982b70ba618f42a6827d1e462574129813b1a3a345c68a803319f504ee380813b00e222b41f887fb0afe2cca084c5c909ce170a049c58b1ad100be01786ed005e024c08488f900b211744794109805e024c02c846308c22a02049c093005e18fa049c02f0d52073401780930a9e04fa049c093005e095c4978109067e303c1f88940827f027c6f24093839a018401780930a4e05742ef411b87e20e8a049c093005e04640ae809f174a0d5454a83bf1ba5027e2778646812700bc172809308c2118c0e68de70b762d32049c09308be07340178b53069a376a049c1cd005e2d846f385bd169501ce120821880771f6c01d88ed05ce23a201dc2ff05da28ea017c02f00762e9403985dd076e11f41dd40738076186c5d2802f190e2ca43bb85e7049e08fc1dd8edb0c7224fc36d8f9913ce07c439983f9037e276201dc5510aa600bc01d860700e61c742e5802501260212039c03b07760f0c2d383a9199100ee01787770a9a00ec4ef89e113b2131412b83f113b500ee321803b005e1ddc38e85510aa61534039878711b6237446888cd03662d1c26286f90dea23543758ef5013e1dc404285e50be2060446c88c91202049c06488cf03a2084c124409f91ba1ddc46888db03662d1c37e873111c20e9c4694073805e01cc34886190be20eea039c03b005e1ddc2a8854d077601bc12b83f10ffa117c50785bd1a3a01b65f08de6807700bc04f83ba805f00bc01d8c87165201b408d88ed05ce23a42f388ff068e1b6a036c02f00762ca464382f305c20be421a403b805e1c7409f806d02de23e447682e711d201cc01d416f85fe0bb452f8a3b08b201cc52d413f8a9a00bc296864300da046c47c88fb11da0b9c47485e711fe013c1b4411b85fe312c52f406d805e0bcc17082f9120601b404fc3a9097101b601782f300a500ee47a845111e500be01d806d0e3a16dc017809f0f1623ec47687e111fe1a442e585d111e6114447a81370be215342a883b3010a13142c288f0813f00ec036871d005e116422f809f0d22172c2e887f514b22a0c53e81370be215342a883b3010a13142c28a76813f01b408d8ba504ae0d5404f8061148a088436d411b80da1c742a986070c1a1892039c55305ea1b741068edb0c723b44322893f0b0e197403e403b80da1c7401788f914be00ec54b813f0dee1d340398a9280771fdc34885cb0ba22a0401d813704c601f4049c239049d01ce2db865b152d01b630d854d005e01cc47c88fb00da23b2039c2570c361534017807308be2a0c52c83f1098a29da039ca5f152606ac43c83f10afe29e2037c5dd0d7a310a036cee7009f1bec3a08592805f095c0e6806f19f61c7403680cb0126321c5948ba51bca05bc6c1802f023604dc07e87cf0bba013c00c8ddf00e616e43518de10d36284208dc69106e1024e03780250e3a15442a9824f0236161c00580928237183430387de80df073430d80250aa2154c227864300da01bc04285f10f3e014a037cddb067e0d34498406d84ae0734036861b19f604ec0378de700c21534227824f017e07fc08c81b500f6046c0258ddd085a0fc457a8b4908f62cca0ffc61b049e02fc6f38061089e190c296845908be04640da807b023600340258ddd09c60ea42bb87031bbe1a4434d87cf0c3e36fa036c1cd00c201b412b816f974a027e1f88f5b076e3d2c272859880db07340128cfb00da01bc030871d0aa6181c306855103fe027c12886250b9608e4042409f86de027c08c8de302de16946ed8d3d00fa089412782411b910dbe05f824e813f04640da807b0236012c04f8ddd1a7a109c1eb8b1483ff073422c845f03fe378c2d281191bb601f40b4832f049e090419441ff839a135412b83a91bbe0ebc6ee854d17fa2fe40708d3d07ae0e04381869b071e0dbc30f85350a6636fc0ff86d50dae3bd4364873f18e618841e5807d048a28aa2d2c5a50c960f0a2a3ced10bba111c22485470d791f867738f7f0cb51f7e042815f078510d648185e7086a0d3436d41e1841a078434c81e3025e32223e3c0fb065113362668dda8f3f0cfc6ed479781ee09e23bbc7df0fc11dbe67d8d13044e3362353c28104f613e450c46a587ea095a350c6871026153c153466793762bd41988ad485e32d1c1b582f116bd17561ef849b0d4d171e55d8aea8b2f29341998a9687f70cb41a18ad0867b197419242a78fda2b2419e8b0c82530ddc3bb8a5880833f1c071804104ad02be3e1879704a90106071802500820c3c18882a707de095405780e79022173c61940af87620c441d5830f097204a4377827d05ba038c03587dd04aa08c410f83b109520ed4117822b0cde1ffc05780e713c6165a153c04107561a94187412986220c3c0718255045604a2020c3ab004a0ed415385f109720c2459580410d2a1854195c7c30dc1010607182a70be20ed41d584b906120094254879f008611340c7844707f6038c15385f1076a0eac25c830916560094254879f0082010c2268187031e17340b88721097e17342ea80e3004a0fdc3e1832a87f71e841fd8254885714bc22f868f09861a8449843fb9f1a3f0c15a402386862d3200ecea9003a10ac011401d9d5200741fd457387ce1ac2260c5c7085d11be21384290ccd0f9e22c876e854f) (ReplayFast.packedGroup 6 0x8ac1178055055201341aa87930ac2099c1878349004a082c2a38cc90be21d640cb853902a2097c290853d0b590d5601282dd0ade15b428186670ad2163c3dd830704ba18a41aa8599837e014a2c7c30f1da21e8a2b4c7d1081a030409889cc8a0718bc13387bb061d015611580550f26158419283230cd2063c22583498b2a1fc41a4879082c737b44f18e7880ab15b42b782dd0456255c15a810100aa00942b4858f0f761e8412e80a90a7a111c0df859480ab2bd45a489bb168e1a3437e80550d822b544f38cf116862d341a48162857308ac09285610b16140c15c831b050e106c22f88eb11fe0ccc476441b8b2e297a15cc22f057205e41548503024a010417b8307083608bc0bc85878f063c8a20dce6b188617741d4841a8a07049411782b902f203d423586910622049415c822f02f203d4235869105520bda235cf410a050bde18787a317760bdc23542b9845604942b0858b0572161c22f823e8b0f0494012822b0ade161c184831106361eec054862d196a1cf4235458f856a03d42b486910f7618b428142b9845604942b0858b057214ba2b0c9e7111a1582092c1251d321054750458b9d0e10b473c42b98b0e0c4408c87bb05722b2a2c3c56d0ade08ac2c382b508de0c1c5d5877c8b0f15b42b78025055216162b4825d04cb1eec13280f08ad31c3418787a302af08ac678846b0496055a2b3c567093212744bc45679302129c5374561864a0c8c2d786e48aaf1c1c57445359d2e35fc1e98e9c857318bc15c45338922123425389c887bf14bc4f383df091f273c24789c889d7279c04c44d589aa2bd20ddcaf50cce2d246048b3282af1d0c09880250ade15b42bc836104aa06ec0ee824306b201ec02d840502ad0f161e283f689cf1cac5d5879317090f8612a83e107ed023e3ab808e89c718bc31681730571135658a8b4914622d0c1ad8b32898703e41fb437785823bcc5e78290806f00dc399837713ce189c57d447d884e10a423dcdfd1a5207b471644738cd219c42d5446f855203041c244578932123454644518ab61e8a18dc31b1119113e0bc8f19077d10ce3d18bbb07ed0a36146845709322a5a20dc46f0a710c6e4f38ecc850f0a1c18d42fd8866106c70341a3912629c453381a312f1069652c897d150e29fc0d2837705f90336446843f1d99008652c8a69112a2a0c4be8021012a0332036c06d137d0fe63c183f9097910d64f384bc884b063c4e6442387a6380a145c10f06e90a1e1458e0b050e394220fc6690ce219d42d543cd8abe0f321fcc9e704f10f8607c85dd198103061f08fc281131b8c14840818abe0224060808087972ba42c789ae878718dc3b0431f9bda0a646d241fd83ee07f4704429d88463ce46db84211b5d066e2b4831f03360a02142c3190901027600b809c85070a0c14e82851b290a0e6d482831c9d021e000805b010e00a21d0c0eb05650e566a484ed1aed04be78f8676818f04bc06383a0871f221444f8888818700a406183c501210e060cb870a86e33e644f3856686df19044ca845f08ba24e21b4cb6b1d550d5613d8fc30db10c5e16a803a860317c462187210332107a0c6c635037a0c5c0c642f99a3a33a42128d1685eb219c492830515f10b861598c2b056d0a9e02c845d08c223e2120c52f047e118c116423f89861a3c4988331123d08b645282a6813f006404f42258ca615da10cc6011f9900be352802e82df28942bb413b88e60172036c45b136d01a61d48068806701b420b8e1b03da3782017c02f02de04ec01941f19bca13b4733416b87521e52019c0330dd903e62c6806181920922023c5dd076d00ce07c87a3006605bc023802f00c20bbc3a886db0d6e0c0448e40f982de2e0407c81678be61f0207cc16f008e00cc5d2816b005e17340b385dd0f4e17c42a38c430e4203e413682b0806705ac0b78047006600bc15686db03e23b6c3d185d300a61fcc17f834708a225620f8c16f02d62e942ee8f5b076d05ae0b5816f0c36011c01786db0566099c0f8891d05fe1ada0f8c6030c0a07c2109c44b0f4505ae023816f0c360bba0b3c23f0aad046e08d83b6813f005c0ab83ac808f059c04f8025008e00bc0b582b1174a149c1db8f4b0ed215dc0f285490c9e14120b5c5270d9e089204fc02f004a059c0238b810562027c2d486070c1a0c2c1d94167808e0adc017413d837e1ada052c18909f5011e09e8ba5043200945c0802f045a0d541098047014a059c0b587a3075a13ac3b4422d827a2e941aa8225950a084a10cc13d027600ba09ec13d013d084e36d86ab0ede07ec69e82251b9107fe07b827a82df00bc04f813d0aee174c15b413f84ae07fc127413d8aee14845c0802f072627dc2e986690bda17bc2f980250f760acc26580f30ac209ec09cc9e71f3212da019c0330d3e05ba030c13d027204fc03041f19c1a07dc69a416f83e2258401989630a9e05bc5d28de50db608841138e37045a359a0ffc0d7049107c60b781ff03e2018429386db04421b3c52241ff805e0adc0f8c57702de2e940198b81005e25743d183b70a8e177465481e5072a110458e828916421b6c12b833b01c203943ae83c902ed0736070825682df027c019c02f006604ea09fc1f919e504ee30d85d30aed00ce2bb8033005e0e4c2f9813b121a24aa09dc033005e0e4c2f685f10ba6252415b85d312ba))) (q (ReplayFast.packedGroup 6 0xc415f8661144a04947d9822f036e05dc7358179004a0aa408982e9061e3d2c16d404f809e0bf4051403783f600da023cd2d009e07ec0234031804608ac01881250d26195411a84e1037219ac10441258da61a5430584e10316201a018c02300621f8a081ca591506302453b40318062008c020822b045e058c154804d020608ac34a83070f42185421c872f09c206e43dd85ef030a062412a8329024a0922081c30f02060b0413486930caa06e4335815682c709f415a802304561c3428781630d2a1e8421c872f09c206e43e78209831231220b1c22b00460bdc018822f043e0b74187820907ea1e4c0b142f7864a0c8c32f820b830a13820b1c16307de19bc10582590ef612ac4f189bd137e153c73d42598fba229c038893284172bec5a88c09166d0826012822b0ade1a4c32a81b901521cf412a4157877a0952092c3510d4d02d605a897082070aa4273830e816b266c4de89a9136a0d6c4dc4099986a0262018c22b006202d4081831b023f0fb40924103855211bc13386ef060e040478384b8816b00c40118041045e02d4188869509c206e408c818504aa2b2c3b18975047e1dd41c741018202097c350842708523a6a080c58b0d423a942168e96816b0ad40188023045604041f680b504bd0406092858b016b1584055869509c2061c2c385f118860ea430a40ab847e118411640a398f637f204cce93083a3a6a040c4a5094e12344e5404f9c1631dc6fc40479d4a3a5c2108e9e8063008c34986550c5a00c4446838505520462018c0230d2619542b78025015208ac01883090e7a06e412a403180461a4c32a862d0c520ad479983ed006100de4e98d25083a34a2018c0230d261954314862d056a3ccc0924023808208ac1178031008e028c04c831b006e05e4735810101e602d4027802301020c243588ed107cd020676b84028047096416e8af516922a045a68023175a1be437486eb04122d2c1058b3b15222adc160828b1709013e1178179016a03cc11580ab062100de115804701320c6c051803100820994027803706123b440ab4037806e26ec184811912920b040818688809f08ac02380990636028c01882dd009e05cc4f3862d1ee6047c7a6847905860b040c280810cde0fc412a404f9376013c2758b1485772a1c2448a7e857329fc2438a6882870f541eb8e74813308ac04c86b5045e39ac05180470062010416e8309062217cc16d82b905760bdc1968142831b15fc59b414386220c242f982dd0f860ddc125818d093e2c5c571850b114e2eec0a18b0e831b1fc40c68b1a865b1b7c57d832d15ad0bde543849f14d10aee57a8b49150205445d68d5d0df61d0458a83d70b261c6468f42b98f7608d407840998146011c018826502320a42027c9bb009e2c543dd862d01310996540897d094229a20cac45714da121453740a38062011c11583090622028c18d83ec83030cb456d40ab8d221eec54a866b0329028e12f822b014602ac35a81510932126c22f893a82a3106c19c8343065a2b72055c1190522159a051c5f3045e1eec07884e3046a028a027caf516922d2c33383650a9e013a023c031045e054402382a902f202ac04741578f22128c3f840ab855205e405587bb0c5a049e0b98803092102ae2b6856f061e0b043be404782a200c4020822b045e0b7415a8157011e3ac408881130d6a099418380ab0fe2014c38081270ae6135c773814b16ea1bec661857d0e8209542c982490a9a011a093c68312922cec55b8ad501a2131c2f586f90dea1bac77a8f77024e06042be81d1077a28c2055c22f1cd600c402082dd0be211342ee80ab031a077c5c287270c26201a0efcb1b15c60ccc566418d89ae1d4c24f8b5116ea3b4c2bf874e8157009416e8af516921d7c5c287270a9a14840878613031a15f40554157856a0104012822b045e15bc2b681570ada15bc15a80250b09054601881510552109c2174151806208ac15a815103be044408982b9060e0aec018858707d90aee115803103be08bc73580411886177423e42b9845e08ac01881df04cb3ac4012830f0d2e1e8c1b08ed10bfa12e43a1806703ca00a417482bb0121077e12f83df0baa12744f3845f0d1d054615a803104be077c0a8425f884e10a473e41df8ada15bc15a8041004a08ac11781579cd63ac4088811302ae1a443dd825d0c2a19ac054838304920dec12a81471985055e020830f004a15bc2b68579045e39ac16d81df06b202a42da8ee11d6208ac0ab825e83bf00940ef81dd05d2330c12a425f9e46102c280875d0296330c12a81db13f1055e2b7856d0af212e4033854900520ba41ac8091080a0f941e3415182a21eec31681730a650546386822b19e20c3c4d8815702a2126424e89ab08b622e20a8c3cb094e114c4e2413d8cc211ca018c2b9008208ac16e803106120c442f98055050e0c6c16182c1089604f453d805306861fc2011c02315e904f6012826480ab29640df8a8080630ae4020822b045e087c13e816300aa05e415486b502a200c43af813d08b20c1c12f80530fe20ccc569425f9cd6310c2ee83a90a71054602a822f02f20444735802505ba15bc2b68151027a1a4412e846b0896166209ec2dd027905462b6856f00aa08bc0bc82a90572009416e8af51692252417b80d10d22097437d86150e8215342c94055843e010415c827d02c6) (q (ReplayFast.packedGroup 6 0x193c17e8109812e0d6206ac0e704a9033e2c086c2805720946b94023804600ac18440cb812a033a05cc36104860b1c01fc16d02d2016a011c0b904960d84015802300820094115822f043e0b7406a84d307de13740848521021e0ea41458579097218f43268a25095a0a2451c857d048a091c11e883b16ca166c13885ff0b6a04643718259007e03d43448ae101960a9408b80951ae503d607a811706820cdc55f4109804608ac01580b904961f8c06ac36109060b741fb82fd019216345dd82c105920b1c14484bf06a61ad402d816d05220154565859902a102e61b0802b00460104012822b017217cc12a813507ea0fc407280d50a42043c2a8828b08fe132a06ac3b701e21f0c1a980d4817300ac011822b017202ac084413b86363b4209ac55b0ac23b42084c4b513ce114205cc361008200942b7856d0c9a19442bc805d068a20ec1db407788a6225a034c00f071900f651c866f0a2e1c3201ac0951102228c457889d0c66223a015c0b90056008c020822b045e00d412a8363007a1e0c3e1828b076e01a40db83ef095e009c207826100ee0c1c39786bb02260ef203bc26105ba0c3c7688efd049215f440687ff035e2dd43f7406984aa0d8c01282fd0bc617740f48baa807b00d412a83630172008c0208025045615bc2b6864d0ca2289401e80ef1e0a182c03b403d876e0ce417e4035817200ac0118041004a08ac117824b07ea0fc4034816902121e0c3e184b5128600d429083a907c61b4c18c87730c260c0201ac2a907e20fd40da824b05ba0edc34c803506c210e4187403582d2120c00083a30e8600d41dc8801037e288c554803d15d90426034811302d208bc0da8027004a0b4c125848304560b742b7856d0ca212c40318a3909aa0c3c04881bf0c560ecc26c85948197228c4578c09115102e60158023008208ac05c84bf097a136c1fa83ef13ce09543c9836305160edc5c2813b1e9102e6015827d00460104012822b045e087c16e863d0ade15b43268651017209541b180cb01de0ea47828359099617fc2cd80d30afa0914123858d05fa134c26e84ad0ac6096401fc03f15c208a42fa403f81ea045c04a803f08ca11a421d807103a6337c21e8ce0807f1c9439187050e96042423d803f1a91032e16e8023005602e412a83630ca219342b6856f008200941db87cd06720d9c0658358822f26f44cd81af16e903d6451888b06622282065c025061e1fac46f83428173120c012822b04960fd41f88063096e279c0dd81bf15ee266c5118aa915da1a2c0d38899007a0f6c05c407785860bf2034c22f036a009c01289d10ab219441f4806303262052031c3610ade1ec201ac1690226096c12f809103a900ae01a830700460104012822b045e00ac19182a900c601dc1f1860b0c26032c0b481110226096c0488029100e066403440cb80ee201c25f836301570fd412a4077804a08ac191806304fa08bc10f83b708721cbc3e180f502b205a4088811302da097c05583bd000201941d1825500521ef422180cb00ee12d403c8513022e1eb411481350d9a060c6bb41178e3610b420a86cd1c0d03d628784bf07de13943de406383a21da4002806304be143a063c1f516dd01e63e189f5050900ae01a830700460104115822f043e15bc2b683230552009412e8b2b076619342da80f501a6166c2a882c30c7a17fc13e83a9065a0954118836301f21f241fb84dd144a12b42b18117154a00ac21d81c308f6031c27683951a0637646e88df1062a01e40388916818f0dfc19081cf0d961a6c063861f03da34aa0e1c42d069237cc6fa8dc31b9a187c34e81c2869314742e081ce865b0974348864d07ea0fa43d78631001211c4216850b19760f4c5e34323856a03043b3425f82da097a0f4c4bf06a605b40f442c383a200143d78289048a095212fc16903d3096c02d4183882e07bc74940c387ee02ae1cc83eb07ca119a01ac25f0da6097c055802300820094115822f076e1f0c01a86ef02da05a4089825b061e0d84000805b13f21c2a01ac7c30f060edc012839d03d2060c02682b50ece00d4174888d080e06dc0da80c283070aa40c141e99df6151c0f486990486178c15a8eb502763cca12fc0ab00460104012856f0ada193432882c31076097a161c025076e0ce419186ef02da05a418783610bf600044a240ab804a08ac19682b515961d9c3778561018216cc16189cd06b202aa196c02300820cb436983b70f8612f425f83f507de136c12a83490a1e0e8a1a4c3630552060c09dc5dd0592151c0f2813a865b0aa401180410ade15b43268651065a0d440018f051e460d2407743518ca21934012834286930024216841519890d0e187850f128a17ea19cc5dd03ca17ea196c0230ca219342b6856f004a0cb4782883b0a7a18c2196c0250ada008c328856f083e01041db839b06b2101425b83f504aa0d8c14481e506471ae41874321885a108c6a440c7885a354c1e98e2e818712d41fb80c701850bf6261825484b70b4c12d8254826b38547108e2b026a384216dc0ef1e09097e2fd830e846b19b4479420988a6118447a41b984be162a0b1cde91c8e0a3c73e415794be290c50e88f90c662a4a081ca8714b2292c1998102824b155c24c848515cd02d602d83210f2d028e1f7878d144202d2018c793011e1c5a011c0230062289409287e30046) (ReplayFast.packedGroup 6 0x6fc4bb404b802a068401282b301e6020413580c30a52012c05682548187005404080c303420acc13380eb05160202075c6d3097e040404787931cb5030e12a801503420acc040826b01e600940618529009602b611c80ad01961f0c34b85710456141427d40c381860202065c56f06b208e40ee822b0779030e00a81a10566099c13e821f05161b4c25f8101011e1e4c6f681f9037502064ae80151e62143c3b4822b05f901e67578e5a80ef16b4194406d85320a4c14d8da8808b20ac52b4033804a030c1db402182c604a42b08676802b01dc08a86a90066005401a806d09521dfc539822b04aa0084118878304f210fc5c680b5069e01e42948045143208dc1de4079897a0af2036c077022a1aa401986d3002a00d410f822b00da0a4476d80eb00b2268c104809a80db00cc00a811504aa08c4117822b00ee1aa401a802500da14a466a8571143202d41a78163087e26140c8824900f209c42068129010215ea05acddb1abe366471a8e5f155a395a03cc529143208ac1b087830f86141412184df00f21e5a036c2550da61e0c3e183b7016a032c2608067073a01b42d040b589b613745d2836103ca0b341678243016901de08a86a900661b4c00a80350f061f0c0ce84a90efe3cb453982770456095407c829100b2146c0498077071d067608a86a90066005401a822f033a00861488020833b08ac369878304ee09d407d89850ae214a41164115802a00d415b40eb9d92058c28d805905062592065c13b034501e613783f8808701e425e4015806a00cc36980eb002a0da4354804301e62b0c08a800f00960edc10882bd069e1b6a021c0351ba608ac02c82f70195005601a80330456095415980f3002a099c0ce84a900863cdc126867107790676369895d0339005601a82b301e6095411580eb00661e0c170827300863cdc1de86630cd600542704273806600d4369895d045b0edc2ee8ba481d703ac08c41a3876e0fbc1d140eb9e62257401986d3006a08ac15980f301d6099c0cec6db0d4208b411f86870b260c140ce40eb85661e0c21a827a819b164404940cb82c6146a036c06d01962032019c0330d2609541b1803505660adc079828b12ba143c7988f470ed20b6c5d24033806a1a4c012822f0d5209540108dd3045615bc2b680cd0066107c09d844b031e061c0cb86231e3609ca019c119099a374c06683630ade0c840448ec30022011417c8033048a03ac20c81dd06b1008602c83ef034623cc01088948347046415282eb00ef01dc04a81a311dd01de4bb898312a225ea038c077041223cc010c07100410c863ff834100d90bae230887e854b35a42188d36827704ec76d428b806a15bc2b680250af208ac4e1835904aa08e40ee82eb05b1097e494825e806b068401a81b7045e008c294828b0d2a28947ae89a30f061f14147c1af06110a2e0d08035045e08ac011852912ba05e425985710622070c5d384fb04a909964778a3d14aa285c3198a7083ab3924740828f1bd500d60ea80230a5215c401a81a104ca1a543e2830883ab008c29481a10ada009413283af03a9099601a831084b33bf47a48248814700440258992806b008c294828b0ae208ac7ae8ec3002200d40518561130a063c1d2844881470ad43c1827104f500d601185291eba0ad41458571034208ac1be82dd081a09644f3872b130a12f40c2819109c219f434a8ba709f616843ff83c106d61bf438982650f66028c01a83d884b3008c2948ec3008a00447ae82b505161e0c13d830717561b4c2088b84834f069c12c8455138e0cc456c428b80460a941d283af004614a47ae8025004614a412a828b061d068601181a119aa0e941fb8cc104a90c6e0a3809085a70d84162830a818312fc25a80c10605068612a83630ada08ac01280230a520ebc3e681a0858f121c250897e834325740d042c3951e297452088f70c66286a152c529004a15b434883af0c550a2e2b6857917561fac40442858fce15c2138c3a5097109960408083182236ea130c20900b1048e31f81230d6d01de03b889480db01b445e425984b2231212fcb2d092a2d72091c12316e9096623a892c834701c40d142479166118c4c042298ace0992100ce7907a639fa0f4cd2713c633fa01ac0350f19075634a862a811705dc78c808a83a7136c185857083a31f0c3708c328213192432785cf0211073e1008a5482e71cdc2ef412782e614cc09341c58252058c2b08384838706440c4817082fb15fc51340b5816a05f402d419d8e8a1d1c37986ff01a20fbc1fa83b71332221c1c5819c837737bc4f18e7a82c7058c4ba86570e11058e32b83cf12e900ae5708d5d02c60f4c015828f1c9106be01386ba83430c441878bab05f905660e28158826b198c19341178ef23b3206ac0f7050102c633081a0804706bc01180d50c12183c30880410faa0edc2938025045e15b432986490b96002c2a087ab02fa025c1cd8397031600240588177026a138408b84810b06124429c41af81aa008c2e982af05561824307861100820094115822f05ba06bc12a8363065506be1fa8cbd0eaa27441858ec9006210ac26441a787822dd208bcbf514710356188802301aa045a0c1c6531865035601283f501aa0c3a08bc0231866149c012856d022e0fa43f4830e82b30e7c2fc413588123c7c35f870e822f009411586490b9e)))) (q (q (ReplayFast.packedGroup 6 0x842e985cd074a02ba00ec22b045e008403c80b504aa00442e98cbd0f86007434a84e10fca062429884fa803b08bc01080b5045601e412a80110ba60ac42938a19197a27d42e683e100e20f0c1348025009a0edc01983bd07ee019c0a98bbb13ba0072008c5d306c60ac465e855d0f861734293802500863b0c00880bd0d2a1f94353826d019a12f205ec2b113ea1f0c01280df04e20302021c2b10aba27d43e18025017a04a43f2840d0a6213ec0c881c3008502f601284bf01be19cc65c83f6816b008403c85d3197a08ac1568ec91eb6157429389f50f8617341178025017a1f9402882d5016a39ac79b80310db502f612a80250a620f8427d8129018a096c79881a2816b1f9476d80de812707f469881f919fd01e630d801480e30eac057402180f20084293822b0bb60b9412a856d0c9e0d8c04982bf09c2061478d811909c2061c0c282bf0d5200942ef817b0b4e16a40af8cb1089615f403880f5141901c6354807100b1024e12a836300f20084172864f0d52149c2ef815f0afa048a03cc0210a4e009403c856d0c9e097403740798faa0082037c0250faa09542b686490a89011e03c80c9052e0a4c705402181260094010856d0ade1a440244021845e008402381790f0609541b18231012608ac012861b0c8614b42a983b313ea05ac34a87c5029a00ec075404780420954049822f045625743c187c3004a04647358eb1008e0efc6e980510076186c3218fb30aa609244fa806f057a1fe2023c0cd1f32148426840218126186c1f1852d0f060954117822b02da02d4023875b004102d629685f3027602f425f84b506a619cc638402180da186c1f180250f060ecc2a986430f8608c41d783a919820fdc34a84dd0f8a0c0401d8103016a04bc7d0802082db024c296878304aa046410783bf1ba604644ae861b07c600943c183b3075233041fb8695095e1f14799803b04a6040a07ac0f5034e041c1c88455133a0cdc5604031847e1e4c22f852e803b05e400e803081bf12d425f83530606037c3cc416182f23ac408887b881f30a3407c415b8ada194428f41378626097a084c1c7021104860a5812082531a5409b412581421f5a08ac1c90a49037e18c877280ff037c03f41018a4e0d7207dc1250b6103a607485d5091d03e615d8a80818701cc06140eb82c602d206ec93d1666118c59a40db80da16fc6e940cd8b5a3e6201ec03d0e2a1b1a04ccbcb19f9013e1748176808f09dc3e38274806f013c02380370131032e1138ae504420f446ac40c38336017205bc29d101607ec5c840b3911a10242078743048602da04dc27704ea03ec78d404b832a0ae45404015802a095a01ec7110d8d005601a822f009600f400a809305660adc0db8027004a08ac12d825506c6026c2b781750d2612cc09a828081370adc08987c30f060b847cc80db0cd61af41de403d845e00540258093056e00f415940619d6239ac3428176807b044c0db8027004a08ac12d825500c200f42af8eb70b1a02ca030c38106363e0c01440578a0217dc3ce404b802a015c04d8093022600941158a950566095402582e11f86140427983e114722e342c680c280af1e0c04d8093002a0444089822b045e015c12a80cb00c227d2065ce6b1d62009418d802901963e0c17040cb8566099c1f0406189ee39ac3c18c3905661a5c3e181131d6e032c17080611f0a0b640ed83c50475018651c863b0b1a0184167805c8197099c7cc89e706e219ac5c680c381ba018202bc22f04561e0c0498c39013600544ae8111022600940b484b513ce0b84061852100ae00ca061c7830f8627d414283190bfa1dca04dc2b7012700d4117822b019a1aa4061809b0f06005410f8255012606dc06580f901d6145c0db86d300b205dc1e6895d057a29c42a781f081d71b4c1b187c302d203aa07cc783077e3b6c07c8e6b05ae198415f40f9836e1b4c1b187c312ba05a402b81a300020eda065c6b502923e642df86690cd6032a075c16d00ae2e941d681e681bb005c0f340cd802a026c3c180c31ba60efc0a485bf04563e64334866b04aa10cc0db80cb8166065c52840c99bda0a6c74340c380da026c3c18015045e19cc35480c3036e333c7aa8fa1081e0fbc0818677074a112413040c38136095436986a9002a08bc0bc848300da016428d80c302a206fc28a81b11121030e21f84b4815b29d452a8333149101b6056806d018603746c240c3852e0a546c540ad899a0a7c6f382a31b05026e01a8015144a024e049809580b20a9c11a409384aa0fdc064858d1ba608ac12480c30f4502267798ba481031cb41db404b84d209ac0654015802a0684025808107ee374c04986970f860adc012822b04aa03e41b1858d018602240ad84188113374c34b87c30a0a14a404484bf056e02b40e2808f063d020600a81a100960adc04980590da6068428d822b045e058c1c78733069e279c25d82c7019a025417d80808127095400a81a100960adc354856f043e08ac04980eb00b21aa415383890135024e2b7822f045600540d0804b056e1aa42b6821f012603ae6e983f7099a03e406182030641030e5dd8ee50a8d024e15b80590d5200941b682a70136030c1d786db0d66024c0b0824681870d8c328864d05b616ac1228ba48137026c79d82fc815b03ac25f843f0ac2049c12981291cb5012e02581188103) (q (ReplayFast.packedGroup 6 0x30742168ee30b3a167c6204117823a042e08b810b000a3f1c0f68b66822f0d8408b8b63027b3f1c38e4117822e00247e38b7d17260a842168780822f07b40024007800e045a09cc143040104ce16e802e825f06ac0ac405f80be1112090cee705e102ce1b080b2809f00940274111804a0cf2056c5270fd101c603880ac821f0c1c10640ed8456036e00c8ac681332e043d4408b8aa211da030c17f01b5005e6c580611b7a0ed467a81ed03ee363c00b8da080d708bc0e6406180c213a467a4017813214fc7b681e3002e0b0403580ed011604446c9408b97d2043c04583f501323b8429f81c70a9a0b747b681e307fe005c16080ed05220cf45278a4701e61f2c5094099848a14fc118801b17d2027404c4111862a36a2045c5210a7e022c77041098a2204fa081c3e9074103ae09f83e90621039e1f4867a81b7321c3a440d58abe1422069c6b105fe2bd4579848915f5015e1358056818b19a43308097021102ee09e8446812b157403e408d8a4e2c1443685370c2d01ae0358e171bb207b40f780951a2101ae035808d013b092c0084095876a394a035c08d18d2071c12280951ca614fc03580998a42054c782406b80d63444071825680d701ac01740959bb2018461e408d811a0184688408d811a394c0fd8dd8811b3dc46888dd918d207dc72283af00461ea2045c1c700220944122850c80c3038c02140498022038c008824b00c20124011808080c3257400880a10ada15bc0248025144a338c339808d18ca19441d2819f0c561e8a024c22f0a4202542aa853d0a7620ec0018f3b09de01241d78025043e008c008812104963ccc030864d18ca0a24328812f0bf630e406d800917f603144f1406181c606d400184ef144a39ac030808b05b2044c04d82e303e6374c0754095802200942b6825d075e008c34881b50c321a4401286530c9208140bb819301dd012604a869102f20ebc012856d00463194024409582f202342aa883b0a760a22046c1930f1d01e61fa801080c3009403040738436085427f856506c60212026c6710cf21e2409a401984ae038c00c802e80573c7c08f401981c6013429485270a4213e427b84f50aee0fa407080d701ca2e0412783f507e20edc00c80f1061e00ac08d8f4904b2000438f866480570c3c1f482890262112c02d86e5011a1994376809906de1dec0fd80d2803315dc5c0804d09fa006440285fd061d00662bb80e501ae2e041f880e30a5214841db806500b60fd4127804d07d200ac29384fd09ee13d408d8259001a0064332831d016201e425b406986221efc184404d809a148402a831102ce0c22015c577039a00ac0bc81cd0056095c293852109fa13dc03481490cca038c75b80b1026a03c4017824f06220c3c09f811303b60582034c1cd00563ed412b405581c600ba026c5270a4210e4622402b84ae038412b80d70aee12c412b804d0ab201540348b8d0a42149c51284f91e66027432681b50a52016c04a828901e201cc09c83bf005502562908527144a12c427c8f33013a01ec0348b8d179e193432885290ce204cc05d802b8d6e0254074836f067e00aa05dc2d10b7d01562bb8257009a156408884fd022602ec2908527144a12c427c8f33013a038c02a409d8cea066421c821280ab15dc1f485590222193432881b50f5e039c02a856b005d015602a82b30596040c187813f013a04ca02ac2d101a901362bb84b1144a095c0da85290a4e148427e84f90322064c0b4814702920514071804d0052103c3b380550f5e23f415a82c5035d0156197879705223d2c0f5805482b7395c72c8e5b070e3952099c0fd0265056617f836a82ab157c61f4153821e14320a6c3170d5104ee321883a826f04dc57481ab126d04de0d9821c825f3194144836118720b8a094cebd1cca10547364123895e0afa084c2c903c502664138099044e088a081c3ad0a2103ae075826502ae121c16140f381e623e40d58a5e81cf06d40bb81110226039a074c6ed01d20eea07ac529004503ae07580a481e706b40d988ec81d7055c0df88ed142a06b467240e98be203c2073c765007d037e019853881a714d44eb8164819b194c0ad40c997363b6a03bc02500ed031663c8c828127024c35940c18c5a1c3a05ec2450b8902be295846c810f3b240434021817a008405740bd94ea168c53740b5837e073a057c98709422a5a052ca61037e2a4a043c0d3037901e61af8155010e1872038c3fb0b8d001e25c800680ab012c02a40358916127c01a406f865e2e12033c1270079010e0088256806b122c2438b02806704dc0744021893e12ac4c0401d99d6369c0fd8d848023004400e8021004a095418880e7061d008600e80110c121844307802504aa01bc1b18b2b03a1007601a8010802b15b426540118022007400a86d31e0a1924327853b0466095200ec0110aa20084012825506c600743068607092d0076008825506c615442908021004a00742b689f70995007601082b7056603cc008825506c61544290822b004a27d40b585710d2a1f1435389e7130a033425e820a8023004403c8527004208ac0128c330ca615b432781090b9e007412a823904920624270401d8a4e30cc2e787a3004a06f40ac83f68023008403c85d30a4e08bc1158cbd0aba02d412a836300220074761800d00661a5427087e50bc20292019c01d00f2) (ReplayFast.packedGroup 6 0x5c40a3814b0522073c05281bf0b2e033c50e405f814206d41474041836a03b400c822500ae15dc3c2815d0aea162432680ef0132012c09f806b00be01a42f980411d6606ba039c1f71cb5005e15a801701fe22342d9840d0cb212e413d405d813e079a020c0970bc500d6038815101f200d4243849f030100f60f08ba4803f1a4401e8f4080370aac18882ab0b521744304801b0082008a00dc6910396007c160824f003602fc07e82490c5e25a4039401f84ee026c00f80c280830aac13f80af0d220c2416082ab008216a41fa80af007a01740c28191028e0c744f3865300ed017616282ab0a5616a40e5864900ba08e4127822b065209e407280d701ed01e604b8ef2809704fc03c824e8013012432980910a4e2b1c01e8a2502aa0dbc376806b001100f601286490ca6172c2e885d30d2228940428083022e017407e86e70bde054c08a8ca3152a1d744ee808b0122012c01e4091950a25740bc403d8776038401e408b8d22174c3248085010600940a982568097012c07d833502b60b7c0458427082639da045cab3156e121c55a40858ba201242c4401b8462006c11c408380fa025203cc0bd061d01de093853880eb194c25f406f8a4e193c2b8405b87ea010a02bc6510aed014e188830f056a0b1416981590d2d00ee15a82b7060e059a016c3f1002100a601d80510d51009e0718133004e012410c876d0f360fc403c84a500a5009e01386a90be604cc125804900520b7406b802d036a057c3ce81490f06051a016c13300921f0a013c02d005204cc12580490f863bcc00681b502be052c07082dd00ae009c34c840f00b63b041db405b85ba2eac4ae8169006e186c17a402d805204cc12580490f8606d40af814b031e038401282dd00ae009c13e8699043e15341c186d3047a0ebc03c80c900fa17fc028840d06a600ac06981e903ee00b46fc8e0b17323812014c1330092016c369855305ba04cc024805b036a009407086d3042e04b40cb818f05aa03b41ba87c30f0628644fa80770aba01f40488029028d016e16e8ba480a7016c012824b00760bbc16e806f0432174c348856d00a6040c1d9406f8cfe01bc17f82e7121a01d4483406f80de238c4918b2f120501be176845f1555016e36282ff05ce243a029c0cd0ba602c41ab401d80a601bc1fa8a31003a016c18480e311ca0bfc5198459145e07841f88a2d098a15345d2406f80a601bc34c88e507ea12e43d28a3080df016c00e805311ca0bfc51980d10dfa1bcc1fa8a31037e11642418a2f17761d0c25c855b1da228b41c5888d0afe0f741dc865880b7014c02d83f51461016e00e805311ca0bfc51980d10dfa1cc40d5805b146e0e9c514405b80a6124c02988e5003605143d24053849600c602d801d00a60fd4037803101062d341a383f1181e2cca041c031003a016c02983f500de0fc40428347031a020a042cf1502821d3c5874083868e1b444a740318106007400d805307ea01bc071808500620fc4045403185ba0bcc3b582ff006223ca045c06f16ea15fc5988b3308b224f2042c6910be2098c017805d05ba1f62041c01d00a60fd403782f502421bec3a083f101ba15fc59f405387ea28cc00e894b05fe038c00d8b490c7e1c0401785f101062d44029809901e1020e1fe8b1680df06cc0d5894880b7007400d89d500b60fd4502868d11ae04bc37e873103560bfc501808300de2822041c3f1140628144ff84c50a9a03a202dca050d1a235c09786fd0e6206ac02d8a0907ea280c037c3a713f9016e071896b00a7172c2e882390ba600bc3088609022e0c24042862f03ba01ba014c1b50e52043415a80f7005100760418a2300a6022c35b801d043e05ba00ec01d14b1014e52c824b13e6014c00ec99b0232041c1a5801c80a7092c4f98af714b2014c57a8695144a2b8c57d834d07e62bb42bf868102462bca029c24b00b6134c029405b95ee02fc0718925035a134c0da83f1005e2bb4184857f026230a402d814b01f5020e0418af900360fd402983f1028a2bb457b857f15f6249457a81ad06e62b8a045c24b13e5020e1fa88be802f020c6088016800b00140454167800a07fa081c0050205059600286ac81cf001407340bb800a02ea0b0c00502e502f600280bc82bf001439c40c3800a030a00ac0050029056600281d2807f001401f4153800a1ed20a3c0050f2d027e002809e81ef001407b4145800a20120a1c0050e6d04f60028436827300143a4411d800a1b8203fc00500fd045e00285368217001428c4001800a0002082c00506cd03be002830a819700140774085800a021203ec00500f901ee002807a80bb001402e405b800a016a063c12d05c102ae07a8570811b0014011808c807300143298523007102560028734803b00746d38d85012a07e46cc4095812a010467540959b0a00740fd8da6803b0ed41d7801d1b0a008c6cc81f719d500761da83af003a00ba01ccc650da6286404a401d800a010c01180e3003a1ea46d3401d8a9a0072018c5f3072500263bd803d019604e4082400580120ebc1d880050062308c5b98c7f03ea2de2018c67500120ebc1d8818b03260d841b1830f06122cac21c82af0e7602ac1af80310e4d00260048039018e2e3c00281ed1831031e01c800503de031a01cc04102fe002609e8009022e00e408583611f820c3c13e85ff0c22))) (q (q (ReplayFast.packedGroup 5 0x1b4c0028003002203b4071800100b6027404980810db6024412089e700650016008800301ea092c01189f501561e0c000805b00161a5c077855d075e0044071805b061e031413880048017008c00880e3000603d450c80ab0aba045c12583af13ea1f0c186878301da000402d800b07fe0c1c009809101bd004e200814f0256257415a400b80460044071800301ea2864055855d022e092c1d283af13ea0b743e1878301da00b4000805b061212e400582c11de60c9400980151d4e0a44010401581423da407c80351aba07541ea81370d5e2c942eb80cf02f9004e38b828702c605447b480b480170044071805b000b024438780de80070044071802d0002016c2b780490ada000c01183af074a3b0c00780130cde001409c87b701b20fa42a183090972030403b40058ade000c0118ec3002625741d283af00020014188830f016204d426787eb0a960d62002c56f0006008c0088ec3002615b4188830f07d202b2001c05b0092255c0168001000a00e42a683af0006130403682b704522a04541882b14ed000e01c83af004a15b4008801506b2002c0014039804a15b4008856f005a016c030803900de192404e814302c20d641f481050c621e8a01cc0110496038c01e856f0ada0094030800500b601b415b81a8800b009400880490ada15bc0168001007200fc01281190e1a2c84002866f1eae3c140018425018100fe1d4856d002201242b7805b0176046400287a28073257400880e3013a020200ac0e300de192402040018002016c03a805b000212fc01f80390086027401280e30ade19443268015075e3b0c006807917490056020808106b215bc09d8015000501060658105076d00fe01c80010086016c01183af12ba03d407684bf096e3b0c328865313ce004c034806301ce028a01cc00101da016c00c822500ae05742ba84b70abe279c01c809900d200fc15a82d304f63f0c0a78378807f00e400c858900ae042c00080ed0a1e042201cc0550085000602180e3008200bc0298043008201243e1830d0f06092c05081b507e203b402d80d7000214b430d8f990a9a0f8c18d89d1090605a401f815f0072051c0a68dd305aa02940798157037e011201cc0c70e51000602180d700921f0c186878301c602840da80ed00b6328c01c831b13a23d6c0b483b700021ca40ec405380921e0c0e0805b0082010c02483f104961f0c05081b509063c14029812502e201b415b814b00b21aa40e7851b037e165a029c0e312ba0202020c04307e2010407a802300922574055805f0306014a02fc049015615743c1824b1286008c4ae81b501423d5416e848300b6045c02f83070386) (ReplayFast.packedGroup 4 0x1fa009c0670dd900462938025002200145f88507023a1762008c0070119003e003800300460262006c0e30235002e0dc896d08ba0cea001c00300a9001e0058007000614242ae8577178a1f4c188400b800e010c00180db074a2f1400c8001027e093c11880d512ba3b0c018800d002e144409e400780060e2401740038022038c00187c3000a001c29483af04963b0c0068088800f004400280030f0600b40008007036a02846718cc31e320f240a58f330016009c0ad400b804e0af409481de800f00440058007000a000c3e1878301c6000402d809d01ca035c00a807b001e17cc087879d055a099c0158165001a3bcc047879314f5003e00a8011005a000c04e894301ae0394117800b000e00143e1830d0f0603b4071800102ca003c33780210052004c17040298ac2047c29382ad010d00863c6879b05790056008802d000602744a1800b000e001407182b7002732f42ae807d0101001e005800500061e0c00381d70c35001e000800300221e0c3e180050016004c18680ed01c6016c1d783a906ea08f42ae807d01ca035c00a8147000e279c08f8033008e069200ac1111ba6058c0108d2100e637b2009c01101c600b40da80a10496338c661844f1e3239ac1e4814b005201440f18ba5075e0ea415e8c4300e213c40ad400b8006)) (q (ReplayFast.packedGroup 3 0x18bc31680e500ba04fa000c009000e00043dd401181c6001c0028009049e08c400e815d01da003c008895d002a007c7998001006d0056035824f036a0c4418783e9022604fc0ed80b9009d00460048007000a03b40088013899e03aa008c0e3000e0014004824f0462007405f815d01da2a540da800f0d2200ec00f830901661f1428480b6801300142bb4007800a03b4008801b0c920c943298009001e038c1f880070f0a04f40aa83b700ca004c053801507461104378401381c6001c00783b70022194c0aa813d02ba1e14012801302021bc40a784410b71004e00886490ca6013408b83f5001203b40094015840e) (ReplayFast.packedGroup 2 0x10c0018009002a0fd400080ed001e001c0028011002e2c742f4878501c6004c4ae850f05520edc00687430d3208c4005801c802717a400940158012000400780ed000e001400a80170bd20fa4328804a802f0c4434887be802b00143c28025001200640544001800a1e14008800901da0c2418783e90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23229 : (runProg 6 (evenMask 217) (s23229,get4 s23229 0) p23229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h118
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4438,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R Z5397 u106 106),Z1023,Z1023⟩,⟨Z2107,(R (R Z6190 u82 82) u94 94),Z2107,Z2107⟩,⟨(R u44 Z3085 44),(R Z7269 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4744 u76 76) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R Z5568 u106 106),Z1290,Z1290⟩,⟨Z2347,Z6484,Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z7711 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z459,(R Z4979 u76 76),Z459,Z459⟩,⟨(R u20 Z1412 20),(R Z5743 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2531 113),(R Z6761 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620⟩,⟨⟨(R u15 Z735 15),Z5111,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1734 u36 36),Z5990,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2815 63),(R Z7040 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4526 u96 96) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,(R Z5443 u96 96),Z1081,Z1081⟩,⟨Z2144,Z6234,Z2144,Z2144⟩,⟨Z3124,(R Z7343 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z287,(R Z4842 u106 106),Z287,Z287⟩,⟨Z1306,(R Z5591 u106 106),Z1306,Z1306⟩,⟨Z2363,Z6558,Z2363,Z2363⟩,⟨Z3325,Z7839,Z3325,Z3325⟩⟩,⟨⟨Z512,(R (R (R Z5003 u76 76) u96 96) u102 102),Z512,Z512⟩,⟨Z1492,(R Z5805 u102 102),Z1492,Z1492⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6835 u94 94),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3704⟩,⟨⟨(R u15 Z759 15),(R Z5144 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,Z6040,Z1809,Z1809⟩,⟨(R u49 Z2932 49),Z7117,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4600 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1159 88),Z5516,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2229,Z6282,Z2229,Z2229⟩,⟨Z3196,Z7450,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z340 79),(R Z4916 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z5657 u96 96),Z1369,Z1369⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u15 Z622 15),(R Z5034 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,(R Z5842 u106 106),Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R Z6907 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,Z6088,Z1896,Z1896⟩,⟨Z2987,(R (R Z7177 u82 82) u94 94),Z2987,Z2987⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4668 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1257,(R (R Z5539 u96 96) u120 120),Z1257,Z1257⟩,⟨(R u44 Z2258 44),Z6416,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3249 127),Z7644,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4951 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u20 Z1396 20),Z5707,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2503 u108 108),Z6725,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3542⟩,⟨⟨Z691,(R (R Z5051 u76 76) u120 120),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5871,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6972,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3880⟩,⟨⟨(R Z964 u84 84),(R Z5337 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2002 u40 40),Z6140,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3016 u106 106),(R Z7232 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4342 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4464,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,(R Z5402 u106 106),Z1044,Z1044⟩,⟨(R Z2130 u106 106),(R Z6198 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3101,(R Z7287 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z233 65),(R Z4757 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,Z5573,Z1294,Z1294⟩,⟨Z2351,(R Z6496 u94 94),Z2351,Z2351⟩,⟨(R u63 Z3271 63),(R Z7731 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z478,(R (R Z4984 u76 76) u106 106),Z478,Z478⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5749 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2535 113),Z6775,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3641⟩,⟨⟨(R u79 Z744 79),(R Z5120 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6006,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2849 127),(R Z7047 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4534 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1105 88),(R (R Z5474 u102 102) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u44 Z2148 44),Z6248,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3151 127),(R Z7352 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4876 u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1317,(R (R Z5601 u96 96) u106 106),Z1317,Z1317⟩,⟨Z2367,Z6572,Z2367,Z2367⟩,Z3372⟩,⟨⟨(R u79 Z550 79),(R (R Z5007 u76 76) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),(R (R Z5811 u102 102) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6847,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3735⟩,⟨⟨(R u15 Z763 15),(R (R Z5158 u102 102) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6052,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2947 113),(R Z7127 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4616 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,(R Z5523 u102 102),Z1181,Z1181⟩,⟨(R Z2237 u108 108),(R Z6306 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u118 Z3208 118),(R Z7580 u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4937 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z5661 u96 96),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6692,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3467⟩,⟨⟨(R u79 Z647 79),(R (R Z5038 u76 76) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R (R Z5847 u106 106) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R Z6916 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5183,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),Z6100,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2991,(R Z7190 u82 82),Z2991,Z2991⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨Z139,Z4680,Z139,Z139⟩,⟨Z1264,(R (R Z5552 u102 102) u106 106),Z1264,Z1264⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6446,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3253 127),Z7651,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4966 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R (R Z5721 u96 96) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2512 49),Z6736,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3566⟩,⟨⟨Z704,(R Z5077 u96 96),Z704,Z704⟩,⟨(R Z1630 u24 24),Z5956,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),Z6981,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3885⟩,⟨⟨Z969,(R Z5352 u96 96),Z969,Z969⟩,⟨(R u104 Z2009 104),Z6166,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4482,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1057,Z5418,Z1057,Z1057⟩,⟨Z2135,(R Z6210 u82 82),Z2135,Z2135⟩,⟨Z3112,Z7297,Z3112,Z3112⟩⟩,⟨⟨Z244,(R Z4815 u96 96),Z244,Z244⟩,⟨Z1298,Z5579,Z1298,Z1298⟩,⟨Z2355,(R Z6522 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3291 127),Z7755,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z491,(R Z4989 u76 76),Z491,Z491⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5796 u102 102) u106 106),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2540 113),Z6817,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3661⟩,⟨⟨(R u79 Z748 79),(R Z5135 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z6020,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7070,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4542 u96 96) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5490 u106 106),Z1129,Z1129⟩,⟨(R u44 Z2152 44),Z6256,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3162 127),Z7392,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4887 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5607 u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2384,Z6600,Z2384,Z2384⟩,Z3395⟩,⟨⟨(R u79 Z557 79),(R (R Z5011 u76 76) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R Z5817 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6878,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3762⟩,⟨⟨(R u15 Z767 15),(R Z5163 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6062,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2956 113),Z7136,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4638 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),Z5530,(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R u44 Z2243 44),Z6334,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u118 Z3217 118),Z7629,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4941 u76 76) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,(R Z5679 u102 102),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6713,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3495⟩,⟨⟨(R u79 Z658 79),(R Z5042 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R (R Z5851 u106 106) u120 120),Z1520,Z1520⟩,⟨(R u100 Z2681 100),Z6929,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3849⟩,⟨⟨Z917,(R Z5191 u120 120),Z917,Z917⟩,⟨Z1929,Z6108,Z1929,Z1929⟩,⟨Z3002,(R Z7201 u82 82),Z3002,Z3002⟩,Z4292⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4692,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1274,(R (R Z5556 u102 102) u120 120),Z1274,Z1274⟩,⟨Z2326,Z6454,Z2326,Z2326⟩,⟨(R u127 Z3257 127),Z7682,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4971 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R (R Z5732 u96 96) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2522 49),Z6744,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3602⟩,⟨⟨(R Z718 u94 94),(R Z5095 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z6989 u94 94),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩,Z4002⟩,⟨⟨(R u20 Z978 20),Z5361,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6174 u82 82),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3050 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4518 u96 96) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R Z5424 u106 106),Z1072,Z1072⟩,⟨(R u44 Z2140 44),(R Z6222 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3120 u108 108),(R Z7332 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z268,Z4824,Z268,Z268⟩,⟨Z1302,(R Z5584 u120 120),Z1302,Z1302⟩,⟨Z2359,Z6540,Z2359,Z2359⟩,⟨Z3317,Z7765,Z3317,Z3317⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4995 u76 76) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1465,(R (R Z5800 u102 102) u106 106),Z1465,Z1465⟩,⟨(R u49 Z2545 49),Z6825,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3684⟩,⟨⟨(R u79 Z752 79),(R Z5140 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),Z6032,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R Z7107 u94 94),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4590 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),Z5509,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2156,Z6270,Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R Z7434 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4912 u76 76) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z5639,Z1341,Z1341⟩,⟨(R Z2397 u106 106),Z6620,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3417⟩,⟨⟨(R u44 Z581 44),(R (R Z5027 u76 76) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1507,(R Z5838 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2621 113),Z6893,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3823⟩,⟨⟨(R u79 Z793 79),(R Z5173 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨Z2977,Z7162,Z2977,Z2977⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4657 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,(R (R Z5535 u96 96) u106 106),Z1235,Z1235⟩,⟨(R u44 Z2249 44),(R Z6406 u94 94),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3234 63),(R Z7637 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4946 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1392,(R Z5695 u120 120),Z1392,Z1392⟩,⟨(R Z2478 u40 40),Z6719,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3517⟩,⟨⟨Z671,(R Z5046 u76 76),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5858,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z6938,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3868⟩,⟨⟨Z935,(R Z5329 u96 96),Z935,Z935⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6128 u94 94),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R Z3012 u106 106),(R Z7226 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4714,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,Z5562,Z1286,Z1286⟩,⟨Z2342,Z6470,Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z7693 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4975 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1408 20),(R (R Z5736 u96 96) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2527 113),(R Z6749 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3616⟩,⟨⟨(R Z722 u94 94),(R Z5106 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5982,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z7010,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,Z4018⟩,⟨⟨(R u20 Z985 20),(R Z5371 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2083,(R Z6185 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z7253 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4410 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4444 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,(R Z5399 u106 106),Z1025,Z1025⟩,⟨Z2108,(R (R Z6192 u82 82) u94 94),Z2108,Z2108⟩,⟨(R u44 Z3087 44),(R Z7271 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4747 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,(R (R Z5569 u106 106) u120 120),Z1291,Z1291⟩,⟨Z2348,Z6490,Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R Z7720 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z471,(R (R Z4980 u76 76) u96 96),Z471,Z471⟩,⟨Z1413,(R Z5746 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2532 113),(R Z6763 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3632⟩,⟨⟨(R u15 Z741 15),(R Z5112 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1735 u36 36),Z5992,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7041 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4527 u96 96) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5457 u96 96) u106 106),Z1082,Z1082⟩,⟨Z2145,Z6242,Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R Z7347 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4852 u96 96) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1307,Z5596,Z1307,Z1307⟩,⟨Z2364,Z6560,Z2364,Z2364⟩,⟨Z3351,Z7841,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5004 u76 76) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u94 94),(R Z5807 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),(R Z6836 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3726⟩,⟨⟨(R u15 Z760 15),(R (R Z5145 u96 96) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z6042,Z1817,Z1817⟩,⟨(R u113 Z2940 113),(R Z7118 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4602 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1161 88),Z5517,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R Z3199 u54 54),(R Z7567 u94 94),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4917 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5658 u96 96),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6664,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3462⟩,⟨⟨(R u15 Z634 15),(R Z5035 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,(R Z5843 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2633 113),(R Z6909 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5178,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,Z6090,Z1911,Z1911⟩,⟨Z2988,(R Z7178 u82 82),Z2988,Z2988⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4672 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,(R Z5540 u96 96),Z1259,Z1259⟩,⟨(R u44 Z2261 44),Z6428,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3250 127),Z7646,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4955 u76 76) u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1397,(R (R (R Z5718 u96 96) u102 102) u106 106),Z1397,Z1397⟩,⟨(R u49 Z2509 49),Z6727,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3553⟩,⟨⟨Z694,(R Z5052 u76 76),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5891,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z6974,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3881⟩,⟨⟨(R Z965 u84 84),Z5338,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2003,Z6148,Z2003,Z2003⟩,⟨(R Z3017 u106 106),(R Z7234 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4344 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4470 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z5404,Z1046,Z1046⟩,⟨(R Z2131 u106 106),(R Z6200 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3106,(R Z7289 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z237 65),(R Z4761 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R Z5574 u120 120),Z1295,Z1295⟩,⟨Z2352,(R Z6500 u94 94),Z2352,Z2352⟩,⟨(R u63 Z3272 63),Z7733,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z480,(R Z4985 u76 76),Z480,Z480⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5751 u96 96) u120 120),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2536 113),Z6776,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3642⟩,⟨⟨(R u79 Z745 79),(R Z5127 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u127 Z2850 127),(R Z7052 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4536 u96 96),Z35,Z35⟩,⟨(R u118 (R u88 Z1106 88) 118),(R (R Z5478 u102 102) u120 120),(R u118 (R u88 Z1106 88) 118),(R u118 (R u88 Z1106 88) 118)⟩,⟨(R u44 Z2149 44),(R Z6250 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3152 127),Z7356,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,(R Z4883 u106 106),Z300,Z300⟩,⟨Z1318,(R Z5604 u96 96),Z1318,Z1318⟩,⟨Z2368,Z6580,Z2368,Z2368⟩,Z3375⟩,⟨⟨(R u79 Z551 79),(R (R Z5008 u76 76) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R Z5812 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2575 113),Z6855,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3756⟩,⟨⟨(R u15 Z764 15),(R Z5159 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6054,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2952 113),Z7131,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4618 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1211 88),(R Z5525 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2238 u108 108),Z6310,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3209,(R Z7584 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z353,(R Z4938 u76 76),Z353,Z353⟩,⟨Z1377,(R Z5662 u96 96),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6698,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3488⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1517,(R Z5848 u106 106),Z1517,Z1517⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5186,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),(R Z6102 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2992,(R (R Z7191 u82 82) u94 94),Z2992,Z2992⟩,Z4182⟩⟩,⟨⟨⟨Z141,(R Z4684 u120 120),Z141,Z141⟩,⟨Z1265,(R Z5553 u102 102),Z1265,Z1265⟩,⟨Z2295,Z6448,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z7663,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4967 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R (R Z5724 u96 96) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R Z6737 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575⟩,⟨⟨Z708,Z5084,Z708,Z708⟩,⟨(R Z1631 u24 24),Z5958,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6982 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z3939 u102 102)⟩,⟨⟨(R u20 Z972 20),(R Z5356 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 Z2010 104),Z6168,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4488 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,Z5419,Z1064,Z1064⟩,⟨(R u44 Z2137 44),(R Z6212 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3115,(R Z7321 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z247,(R Z4817 u102 102),Z247,Z247⟩,⟨Z1299,(R Z5581 u120 120),Z1299,Z1299⟩,⟨Z2356,(R Z6524 u94 94),Z2356,Z2356⟩,⟨(R u127 Z3293 127),Z7756,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z502,(R Z4990 u76 76),Z502,Z502⟩,⟨Z1447,(R (R Z5797 u102 102) u106 106),Z1447,Z1447⟩,⟨Z2541,(R Z6818 u94 94),Z2541,Z2541⟩,Z3677⟩,⟨⟨(R u79 Z749 79),Z5136,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z6026,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z7081,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4544 u96 96) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,(R (R Z5491 u106 106) u120 120),Z1141,Z1141⟩,⟨Z2153,Z6258,Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R Z7412 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4907 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5618 u102 102) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2390,Z6608,Z2390,Z2390⟩,Z3397⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5022 u76 76) u102 102) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,(R Z5819 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2606 49),Z6880,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3763⟩,⟨⟨(R u15 Z768 15),(R Z5164 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1860 100),Z6064,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2958 113),Z7146,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u88 Z1232 88) u96 96) u120 120),Z5531,(R (R (R u88 Z1232 88) u96 96) u120 120),(R (R (R u88 Z1232 88) u96 96) u120 120)⟩,⟨(R u44 Z2245 44),Z6348,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u118 Z3220 118),Z7631,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4943 u76 76) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1388,(R Z5687 u106 106),Z1388,Z1388⟩,⟨Z2454,(R Z6714 u82 82),Z2454,Z2454⟩,Z3496⟩,⟨⟨(R u79 Z659 79),(R Z5043 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1525,(R Z5852 u106 106),Z1525,Z1525⟩,⟨(R u100 Z2687 100),Z6931,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3854⟩,⟨⟨(R u20 Z922 20),Z5192,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨Z3004,(R Z7215 u82 82),Z3004,Z3004⟩,Z4296⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4698 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1282,(R Z5557 u102 102),Z1282,Z1282⟩,⟨Z2327,Z6456,Z2327,Z2327⟩,⟨(R u127 Z3258 127),Z7684,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4972 u76 76) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1405 20),(R (R Z5733 u96 96) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2524 49),Z6745,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨Z719,Z5102,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u118 Z2801 118) u120 120),(R Z6991 u94 94),(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u20 Z979 20),(R (R Z5366 u96 96) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2065 104),(R Z6176 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3051 127),(R Z7248 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4386 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4520 u96 96) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1074,Z5426,Z1074,Z1074⟩,⟨Z2141,(R Z6224 u82 82),Z2141,Z2141⟩,⟨(R Z3121 u108 108),Z7337,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z270,Z4825,Z270,Z270⟩,⟨Z1303,(R Z5585 u120 120),Z1303,Z1303⟩,⟨Z2360,Z6546,Z2360,Z2360⟩,⟨Z3318,Z7767,Z3318,Z3318⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4999 u76 76) u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1470,(R (R Z5801 u102 102) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z6826,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3686⟩,⟨⟨(R u79 Z753 79),(R (R Z5141 u96 96) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1799 100),(R Z6034 u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2912,Z7108,Z2912,Z2912⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4593 u102 102) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),(R Z5510 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨Z3175,(R Z7440 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),(R Z4913 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R (R Z5654 u96 96) u102 102),Z1343,Z1343⟩,⟨(R Z2398 u102 102),Z6626,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3418⟩,⟨⟨(R u44 Z583 44),(R (R Z5028 u76 76) u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1508,(R Z5839 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2622 113),(R Z6901 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3826⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5174 u106 106),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1873,Z6078,Z1873,Z1873⟩,⟨Z2978,Z7169,Z2978,Z2978⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4660 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,(R Z5536 u96 96),Z1236,Z1236⟩,⟨(R u44 Z2252 44),(R Z6408 u94 94),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3238 63),(R Z7639 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4948 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1393,Z5701,Z1393,Z1393⟩,⟨(R u104 Z2494 104),(R Z6720 u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3519⟩,⟨⟨Z688,(R Z5047 u76 76),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5860 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6942,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3874⟩,⟨⟨Z960,Z5332,Z960,Z960⟩,⟨Z1990,Z6130,Z1990,Z1990⟩,⟨Z3013,(R (R Z7227 u82 82) u94 94),Z3013,Z3013⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4716,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z5564,Z1287,Z1287⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R Z7694 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4976 u76 76) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1409 20),(R (R Z5737 u96 96) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2528 113),(R Z6752 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3617⟩,⟨⟨(R Z723 u94 94),Z5107,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5984,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),Z7013,(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u20 Z986 20),(R Z5372 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2084,(R Z6186 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z7254 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4450,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1037,(R (R Z5400 u106 106) u120 120),Z1037,Z1037⟩,⟨Z2121,(R Z6194 u82 82),Z2121,Z2121⟩,⟨(R u44 Z3091 44),(R Z7279 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4754,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R Z5570 u106 106),Z1292,Z1292⟩,⟨Z2349,Z6492,Z2349,Z2349⟩,⟨(R u63 Z3269 63),(R Z7727 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z472,(R (R Z4982 u76 76) u102 102),Z472,Z472⟩,⟨(R u20 Z1414 20),(R (R Z5747 u96 96) u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2533 113),Z6767,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3637⟩,⟨⟨(R u79 Z742 79),Z5113,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),Z5996,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z7042 u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4528 u96 96) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1084,(R Z5463 u96 96),Z1084,Z1084⟩,⟨Z2146,Z6244,Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z7349 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4858 u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1308,Z5597,Z1308,Z1308⟩,⟨Z2365,Z6566,Z2365,Z2365⟩,⟨Z3357,Z7850,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u94 94),(R (R Z5808 u102 102) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2570 113),Z6842,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3729⟩,⟨⟨(R u15 Z761 15),(R Z5146 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6044,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2943 113),(R Z7124 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4610 u102 102) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),Z5519,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,Z6290,Z2235,Z2235⟩,⟨Z3200,Z7577,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4918 u76 76) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R Z5659 u96 96),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6670,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3463⟩,⟨⟨(R u79 Z645 79),(R (R Z5036 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R Z5845 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2634 113),(R Z6913 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5179,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,Z6092,Z1912,Z1912⟩,⟨Z2989,(R Z7184 u82 82),Z2989,Z2989⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4676,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,(R Z5541 u96 96),Z1260,Z1260⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6436,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3251 127),Z7648,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4959 u76 76) u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1398,(R (R Z5719 u96 96) u102 102),Z1398,Z1398⟩,⟨(R u49 Z2510 49),Z6728,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3557⟩,⟨⟨Z695,(R Z5053 u76 76),Z695,Z695⟩,⟨(R Z1628 u24 24),Z5942,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),Z6978,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3882⟩,⟨⟨(R Z966 u84 84),Z5339,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2004 104),Z6156,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3018,(R Z7235 u82 82),Z3018,Z3018⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4472 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,Z5413,Z1048,Z1048⟩,⟨(R Z2133 u106 106),(R Z6202 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3108,(R Z7291 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z238 65),Z4767,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,Z5577,Z1296,Z1296⟩,⟨Z2353,(R Z6512 u94 94),Z2353,Z2353⟩,⟨(R u63 Z3273 63),Z7742,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z483,(R Z4987 u76 76),Z483,Z483⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5752 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2537 113),Z6781,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3644⟩,⟨⟨(R u79 Z746 79),(R Z5131 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,Z6016,Z1783,Z1783⟩,⟨(R u127 Z2852 127),(R Z7057 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4538 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1112 118),(R Z5481 u106 106),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u44 Z2150 44),(R Z6252 u94 94),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3153 127),Z7361,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4885 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1324,(R (R Z5605 u96 96) u120 120),Z1324,Z1324⟩,⟨Z2377,Z6588,Z2377,Z2377⟩,Z3380⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z5813 u102 102),Z1501,Z1501⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,Z3758⟩,⟨⟨(R u15 Z765 15),(R Z5160 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1854 100),(R Z6058 u94 94),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2953 113),Z7133,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4624 u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z5528,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R Z2240 u108 108),Z6312,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u118 Z3211 118),(R Z7585 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4939 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5673 u102 102) u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6700,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3491⟩,⟨⟨(R u79 Z656 79),(R (R Z5040 u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1518,(R Z5849 u106 106),Z1518,Z1518⟩,⟨Z2647,(R Z6921 u94 94),Z2647,Z2647⟩,Z3847⟩,⟨⟨(R u20 Z875 20),Z5188,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1922 u102 102),(R Z6104 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2995,(R Z7192 u82 82),Z2995,Z2995⟩,Z4184⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4686,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1268,(R Z5554 u102 102),Z1268,Z1268⟩,⟨Z2300,(R Z6450 u94 94),Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z7674,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4968 u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1402 20),(R (R Z5725 u96 96) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2515 49),Z6738,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3578⟩,⟨⟨Z710,Z5086,Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5960,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 Z2788 118),(R Z6984 u94 94),(R u118 Z2788 118),(R u118 Z2788 118)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u20 Z973 20),Z5358,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2029,(R Z6170 u82 82),Z2029,Z2029⟩,⟨(R u127 Z3045 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R Z5420 u96 96),Z1070,Z1070⟩,⟨(R u44 Z2138 44),(R Z6218 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3118 u108 108),Z7322,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z262,(R Z4819 u106 106),Z262,Z262⟩,⟨Z1300,Z5582,Z1300,Z1300⟩,⟨Z2357,(R Z6532 u94 94),Z2357,Z2357⟩,⟨(R u127 Z3296 127),Z7758,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4991 u76 76) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1452,(R (R Z5798 u102 102) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z6819,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3680⟩,⟨⟨(R u79 Z750 79),Z5137,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),Z6028,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z7096 u94 94),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4546 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,(R Z5492 u106 106),Z1142,Z1142⟩,⟨Z2154,Z6260,Z2154,Z2154⟩,⟨(R u127 Z3164 127),(R Z7423 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4909 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5633 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6614,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3399⟩,⟨⟨Z579,(R (R Z5023 u76 76) u102 102),Z579,Z579⟩,⟨Z1505,(R Z5821 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2608 49),Z6882,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3765⟩,⟨⟨(R u79 Z786 79),(R Z5165 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6068,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2961,Z7159,Z2961,Z2961⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4652 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R Z5533 u96 96) u102 102),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120)⟩,⟨(R u44 Z2246 44),Z6402,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3226 u94 94),(R Z7633 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4944 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1389,(R Z5689 u106 106),Z1389,Z1389⟩,⟨(R u44 Z2466 44),Z6715,(R u44 Z2466 44),(R u44 Z2466 44)⟩,Z3508⟩,⟨⟨(R u79 Z660 79),(R (R Z5044 u76 76) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,Z5853,Z1553,Z1553⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6935 u94 94),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3861⟩,⟨⟨(R u20 Z923 20),(R Z5320 u106 106),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1933,Z6124,Z1933,Z1933⟩,⟨Z3006,(R (R Z7216 u82 82) u94 94),Z3006,Z3006⟩,Z4314⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4704,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1283,(R Z5558 u102 102),Z1283,Z1283⟩,⟨Z2328,Z6460,Z2328,Z2328⟩,⟨(R u127 Z3259 127),(R Z7689 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4973 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5734 u96 96) u106 106),Z1406,Z1406⟩,⟨(R u113 Z2525 113),Z6747,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3614⟩,⟨⟨(R Z720 u94 94),Z5103,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5968,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u118 (R Z2802 u102 102) 118) u120 120),Z6998,(R (R u118 (R Z2802 u102 102) 118) u120 120),(R (R u118 (R Z2802 u102 102) 118) u120 120)⟩,(R Z4008 u96 96)⟩,⟨⟨(R u20 Z980 20),(R Z5368 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6182 u82 82),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3056 127),(R Z7249 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4394 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4522 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,Z5427,Z1075,Z1075⟩,⟨Z2142,(R Z6230 u82 82),Z2142,Z2142⟩,⟨(R Z3122 u108 108),Z7340,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z272,(R Z4831 u106 106),Z272,Z272⟩,⟨Z1304,Z5586,Z1304,Z1304⟩,⟨Z2361,Z6548,Z2361,Z2361⟩,⟨Z3320,Z7812,Z3320,Z3320⟩⟩,⟨⟨(R Z510 u106 106),(R Z5000 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1490,(R Z5802 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z6828,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3688⟩,⟨⟨(R u79 Z755 79),(R Z5142 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1800 100),(R Z6036 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2920 49),Z7112,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4596 u102 102) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R Z5512 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2191 44),Z6278,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3177,(R Z7441 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4914 u76 76) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5655 u96 96),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u106 106),Z6628,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3420⟩,⟨⟨(R u44 Z585 44),(R (R Z5029 u76 76) u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1510,(R (R Z5840 u106 106) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2623 113),(R Z6905 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3827⟩,⟨⟨Z811,(R (R Z5175 u106 106) u120 120),Z811,Z811⟩,⟨Z1885,Z6080,Z1885,Z1885⟩,⟨Z2984,Z7171,Z2984,Z2984⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4662 u106 106) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1247,(R Z5537 u96 96),Z1247,Z1247⟩,⟨(R u44 Z2254 44),Z6410,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3247 63),(R Z7640 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4949 u76 76) u120 120),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1394,Z5704,Z1394,Z1394⟩,⟨(R u104 Z2495 104),Z6721,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3521⟩,⟨⟨Z689,(R Z5049 u76 76),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5865,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6960 u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3875⟩,⟨⟨Z961,(R Z5333 u106 106),Z961,Z961⟩,⟨(R Z1998 u40 40),Z6132,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3014 u106 106),(R Z7228 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4733 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,(R Z5566 u106 106),Z1288,Z1288⟩,⟨Z2344,Z6480,Z2344,Z2344⟩,⟨Z3264,(R Z7696 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z450 65),(R Z4977 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,(R Z5739 u96 96),Z1410,Z1410⟩,⟨(R u113 Z2529 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3618⟩,⟨⟨(R u15 Z726 15),(R Z5108 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R Z5986 u94 94),Z1712,Z1712⟩,⟨Z2806,Z7026,Z2806,Z2806⟩,Z4028⟩,⟨⟨(R u20 Z990 20),(R (R Z5383 u102 102) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2095,(R Z6187 u82 82),Z2095,Z2095⟩,⟨(R u127 Z3063 127),(R Z7256 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4426 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4458 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,(R Z5401 u106 106),Z1038,Z1038⟩,⟨Z2122,(R Z6196 u82 82),Z2122,Z2122⟩,⟨Z3099,(R Z7282 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z232 65),Z4756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,(R Z5571 u106 106),Z1293,Z1293⟩,⟨Z2350,(R Z6494 u94 94),Z2350,Z2350⟩,⟨(R u63 Z3270 63),(R Z7729 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z475,(R Z4983 u76 76),Z475,Z475⟩,⟨Z1424,(R Z5748 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2534 113),(R Z6768 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨(R u79 Z743 79),Z5114,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1737,Z6000,Z1737,Z1737⟩,⟨(R u127 Z2847 127),(R Z7043 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4532 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5473 u102 102),Z1093,Z1093⟩,⟨(R u44 Z2147 44),Z6246,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3140 63),(R Z7350 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4869 u102 102) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1311,(R (R Z5599 u96 96) u102 102),Z1311,Z1311⟩,⟨Z2366,Z6568,Z2366,Z2366⟩,Z3359⟩,⟨⟨(R u15 Z531 15),(R (R Z5006 u76 76) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),(R Z5810 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6844,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3730⟩,⟨⟨(R u15 Z762 15),(R Z5147 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1848 100),Z6050,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2946 113),(R Z7125 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4614 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1165 88),(R Z5521 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2236 u108 108),Z6292,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3201 u54 54),(R Z7578 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4920 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R (R Z5660 u96 96) u120 120),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6672,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),(R (R Z5037 u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R Z5846 u106 106),Z1515,Z1515⟩,⟨(R u113 Z2635 113),(R Z6914 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5180 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),Z6098,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2990,(R Z7185 u82 82),Z2990,Z2990⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4678,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,(R Z5551 u102 102),Z1262,Z1262⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6440,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3252 127),Z7649,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,(R Z4964 u76 76),Z406,Z406⟩,⟨(R u20 Z1399 20),(R (R Z5720 u96 96) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2511 49),(R Z6731 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩,⟨⟨Z702,(R (R Z5054 u76 76) u120 120),Z702,Z702⟩,⟨Z1629,Z5954,Z1629,Z1629⟩,⟨(R u113 Z2743 113),Z6979,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3884⟩,⟨⟨(R Z967 u84 84),Z5340,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2006 104),Z6160,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3024 63),(R Z7237 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4478 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,Z5414,Z1051,Z1051⟩,⟨(R Z2134 u106 106),(R Z6204 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3110,(R Z7296 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z239 65),(R Z4806 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R Z5578 u120 120),Z1297,Z1297⟩,⟨Z2354,(R Z6520 u94 94),Z2354,Z2354⟩,⟨(R u63 Z3274 63),Z7745,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z484,(R (R Z4988 u76 76) u120 120),Z484,Z484⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5789 u102 102) u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6782 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3651⟩,⟨⟨(R u79 Z747 79),Z5134,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),Z6018,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2855 u120 120),Z7067,(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4540 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 (R u88 Z1118 88) 118),(R Z5488 u106 106),(R u118 (R u88 Z1118 88) 118),(R u118 (R u88 Z1118 88) 118)⟩,⟨(R u44 Z2151 44),Z6254,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3154 127),Z7376,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4886 u106 106) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1330,(R Z5606 u96 96),Z1330,Z1330⟩,⟨Z2378,Z6592,Z2378,Z2378⟩,Z3392⟩,⟨⟨(R u79 Z556 79),(R (R Z5010 u76 76) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,(R (R Z5815 u102 102) u120 120),Z1502,Z1502⟩,⟨(R u49 Z2597 49),Z6873,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3761⟩,⟨⟨(R u15 Z766 15),(R Z5161 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6060 u94 94),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2955 113),Z7134,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z88,Z4628,Z88,Z88⟩,⟨(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),(R Z5529 u120 120),(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120)⟩,⟨Z2241,Z6316,Z2241,Z2241⟩,⟨(R u118 Z3214 118),(R Z7587 u94 94),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4940 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,(R Z5676 u102 102),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6708,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3493⟩,⟨⟨(R u79 Z657 79),(R (R Z5041 u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,(R (R Z5850 u106 106) u120 120),Z1519,Z1519⟩,⟨(R u20 Z2665 20),Z6922,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3848⟩,⟨⟨Z889,Z5189,Z889,Z889⟩,⟨Z1923,Z6106,Z1923,Z1923⟩,⟨Z2998,(R Z7198 u82 82),Z2998,Z2998⟩,Z4284⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4688,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1273,(R Z5555 u102 102),Z1273,Z1273⟩,⟨Z2319,(R Z6452 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3256 127),Z7677,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4970 u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1403 20),(R Z5731 u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2518 49),Z6742,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3589⟩,⟨⟨Z715,Z5087,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 Z2797 118),(R Z6988 u94 94),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3978⟩,⟨⟨(R u20 Z974 20),Z5359,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6172 u82 82),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3049 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4502 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1071,(R Z5422 u102 102),Z1071,Z1071⟩,⟨(R u44 Z2139 44),(R Z6220 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3119,Z7331,Z3119,Z3119⟩⟩,⟨⟨Z263,Z4820,Z263,Z263⟩,⟨Z1301,Z5583,Z1301,Z1301⟩,⟨Z2358,Z6536,Z2358,Z2358⟩,⟨(R (R Z3316 u96 96) u120 120),Z7763,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4993 u76 76) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1464,(R (R (R Z5799 u102 102) u106 106) u120 120),Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z6823,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3682⟩,⟨⟨(R u79 Z751 79),(R (R Z5139 u96 96) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),Z6030,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7106,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4552 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,(R Z5493 u106 106),Z1145,Z1145⟩,⟨Z2155,Z6264,Z2155,Z2155⟩,⟨(R u127 Z3165 127),Z7431,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4910 u76 76) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5634 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6616,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3412⟩,⟨⟨(R u44 Z580 44),(R (R Z5025 u76 76) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1506,(R Z5822 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2610 49),Z6889,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3774⟩,⟨⟨(R u79 Z788 79),(R Z5172 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6069,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2965,Z7160,Z2965,Z2965⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4656 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),(R Z5534 u96 96),(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120)⟩,⟨(R u44 Z2248 44),Z6404,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3232 63),(R Z7635 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4945 u76 76) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1390,(R Z5692 u106 106),Z1390,Z1390⟩,⟨(R u44 Z2467 44),Z6716,(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3510⟩,⟨⟨Z669,(R Z5045 u76 76),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5857 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z6936,Z2700,Z2700⟩,Z3866⟩,⟨⟨Z934,Z5327,Z934,Z934⟩,⟨Z1942,(R Z6126 u94 94),Z1942,Z1942⟩,⟨Z3009,(R Z7223 u82 82),Z3009,Z3009⟩,Z4318⟩⟩,⟨⟨⟨Z194,(R Z4710 u120 120),Z194,Z194⟩,⟨Z1285,(R Z5559 u106 106),Z1285,Z1285⟩,⟨Z2338,Z6464,Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R Z7691 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4974 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R (R (R Z5735 u96 96) u106 106) u120 120),Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R Z6748 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3615⟩,⟨⟨(R Z721 u94 94),(R Z5104 u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u118 (R Z2803 u102 102) 118) u120 120),Z7000,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R (R u118 (R Z2803 u102 102) 118) u120 120)⟩,(R Z4014 u102 102)⟩,⟨⟨(R u20 Z984 20),(R Z5369 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z6184 u82 82),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u127 Z3057 127),(R Z7251 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4524 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5429,Z1076,Z1076⟩,⟨Z2143,(R Z6232 u82 82),Z2143,Z2143⟩,⟨(R Z3123 u108 108),Z7342,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z284,(R Z4838 u96 96),Z284,Z284⟩,⟨Z1305,(R Z5587 u96 96),Z1305,Z1305⟩,⟨Z2362,Z6556,Z2362,Z2362⟩,⟨Z3321,Z7837,Z3321,Z3321⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5001 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1491,(R Z5803 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R Z6829 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3697⟩,⟨⟨(R u79 Z757 79),(R Z5143 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z6038,Z1808,Z1808⟩,⟨(R u49 Z2921 49),Z7114,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4598 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1156 88),(R Z5514 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2192 44),Z6280,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3193,(R Z7443 u94 94),Z3193,Z3193⟩⟩,⟨⟨(R u79 Z334 79),(R Z4915 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R (R Z5656 u96 96) u106 106),Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),Z6658,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3452⟩,⟨⟨(R u15 Z621 15),(R Z5030 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,(R Z5841 u106 106),Z1511,Z1511⟩,⟨(R u113 Z2624 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3828⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,Z6086,Z1894,Z1894⟩,⟨Z2986,(R Z7176 u82 82),Z2986,Z2986⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4664 u106 106) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1248,(R Z5538 u96 96),Z1248,Z1248⟩,⟨(R u44 Z2255 44),Z6412,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3248 127),(R Z7642 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4950 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1395,(R Z5706 u120 120),Z1395,Z1395⟩,⟨Z2496,Z6722,Z2496,Z2496⟩,Z3536⟩,⟨⟨Z690,(R Z5050 u76 76),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5869 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6971 u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3879⟩,⟨⟨Z963,Z5336,Z963,Z963⟩,⟨(R Z2001 u40 40),Z6136,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3015 u106 106),(R Z7229 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4737 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R Z5567 u106 106),Z1289,Z1289⟩,⟨Z2345,Z6482,Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R Z7708 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4978 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1411 20),(R Z5741 u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2530 113),(R Z6760 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3619⟩,⟨⟨(R u15 Z728 15),Z5110,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1729,(R Z5988 u94 94),Z1729,Z1729⟩,⟨(R u63 Z2814 63),Z7031,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4038 u120 120)⟩,⟨⟨(R (R u20 Z992 20) u24 24),(R Z5390 u106 106),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2096,(R Z6188 u82 82),Z2096,Z2096⟩,⟨Z3071,(R Z7268 u82 82),Z3071,Z3071⟩,(R Z4434 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23229 ok23229)
