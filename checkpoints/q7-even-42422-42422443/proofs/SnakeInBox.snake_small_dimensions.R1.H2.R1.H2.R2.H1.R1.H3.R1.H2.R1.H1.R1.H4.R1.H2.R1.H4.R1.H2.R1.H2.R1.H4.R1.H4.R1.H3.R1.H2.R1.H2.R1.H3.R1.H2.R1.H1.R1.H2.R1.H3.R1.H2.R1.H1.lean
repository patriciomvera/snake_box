import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954483052598) (lf 846774591849726002) (lf 57349)) (node (lf 101716168335497) (lf 1004423672310235144) (lf 101716168335497) (lf 101716168335497)) (node (lf 7852499033) (lf 1062972121162809418) (lf 7852499033) (lf 7852499033)) (node (lf 114852675792889672121417788) (lf 990893083024130104) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5033517067) (lf 1080966174814453776) (lf 8117459208518689669180) (lf 5033517067)) (node (lf 4094107685) (lf 107762072412228) (lf 4094107685) (lf 4094107685)) (node (lf 16980353181) (lf 846758102933405704) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 828755793682972708) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 8264979100320919928860) (lf 12013756563) (lf 12013756563)) (node (lf 16980091037) (lf 860285396503117862) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 81373256548364) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 111057654333476) (lf 3260743) (lf 3260743))) (node (node (lf 8117414155484147122316) (lf 9298023806540972556346) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772377291) (lf 1004410481660166204) (lf 15772377291) (lf 15772377291)) (node (lf 7852679219) (lf 91269397528612) (lf 7852679219) (lf 7852679219)) (node (lf 16107462723) (lf 972870983906623530) (lf 16107462723) (lf 16107462723)))) (node (node (node (lf 1335435) (lf 131954483134528) (lf 990889780731052082) (lf 1335435)) (node (lf 15906349227) (lf 1004393985764278284) (lf 15906349227) (lf 15906349227)) (node (lf 9076798002144061472918) (lf 972892981051457618) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104127525053) (lf 107762072289348) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1206973497100812292) (lf 1080987065535692816) (lf 972885277557784644) (lf 1206973497100812292)) (node (lf 9076653869361651925142) (lf 9932963935) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471083827036192) (lf 1098953083654012936) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490073) (lf 120952453464100) (lf 3490073) (lf 3490073))) (node (node (lf 12282159239) (lf 9298167905236374257692) (lf 12282159239) (lf 12282159239)) (node (lf 106115557171361) (lf 860288695306485802) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 1098955282677268492) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 1098997064119549988) (lf 3277139) (lf 3277139))) (node (node (lf 1826971) (lf 9298167925027583557696) (lf 1826971) (lf 1826971)) (node (lf 120959836651660) (lf 122608700489796) (lf 120959836651660) (lf 120959836651660)) (node (lf 138554908754148) (lf 91269397610534) (lf 138554908754148) (lf 138554908754148)) (node (lf 117658683621400) (lf 945857082320945200) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 13221666949) (lf 131956429316192) (lf 882806687403638840) (lf 13221666949)) (node (lf 131403384971431) (lf 909804096918732812) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 1062968272133914712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 1098989369685868618) (lf 2105535) (lf 2105535))) (node (node (lf 9731956875) (lf 864793387331960856) (lf 1098987168514834502) (lf 9731956875)) (node (lf 94905178124558541550665754) (lf 105015708942372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 846751502105542664) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 972878680487821348) (lf 3162407) (lf 3162407))) (node (node (lf 10537361547) (lf 1135012670488936512) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 118760074313776) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484331) (lf 7231925394598193938444) (lf 16980484331) (lf 16980484331)) (node (lf 3473761) (lf 7969840207837843128358) (lf 3473761) (lf 3473761))) (node (node (lf 6509830161) (lf 1135039061855010902) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 909835982755938374) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248985273) (lf 1098971777499824170) (lf 17248985273) (lf 17248985273)) (node (lf 1008895937198424092) (lf 107759119401008) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 1122313) (lf 7895909104260166680592) (lf 101162049732664) (lf 1122313)) (node (lf 92487031319406406267060242) (lf 1098955282677751820) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8389369947) (lf 134148204068959) (lf 8389369947) (lf 8389369947)) (node (lf 17249050865) (lf 120956212019292) (lf 17249050865) (lf 17249050865))) (node (node (lf 44533509398541) (lf 1135030259721961496) (lf 1099008059235991632) (lf 44533509398541)) (node (lf 4094124061) (lf 115461539381284) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 990866691792273416) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 107757508788260) (lf 3506491) (lf 3506491))) (node (node (lf 10478164998020038606860) (lf 1080977171944161326) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14564253833) (lf 1004423675128807474) (lf 14564253833) (lf 14564253833)) (node (lf 16175194287) (lf 9002857861673805905932) (lf 16175194287) (lf 16175194287)) (node (lf 3309933) (lf 846770192460939306) (lf 3309933) (lf 3309933))) (node (node (lf 1315106069256880132) (lf 1004403881100640264) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 1098987173548294214) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 882803393432158258) (lf 16980599019) (lf 16980599019)) (node (lf 119859855032410) (lf 129749620490288) (lf 119859855032410) (lf 119859855032410))))) (node (node (node (node (lf 90119) (lf 927848738104918074) (lf 882803388868755506) (lf 90119)) (node (lf 12349415560) (lf 1062954524547579912) (lf 12349415560) (lf 12349415560)) (node (lf 1531287651155066948) (lf 122609640030288) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 139105067245789) (lf 882808890990297148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13624254603) (lf 1080969473349386256) (lf 103361072988220) (lf 13624254603)) (node (lf 1387172460931514418) (lf 111060607295562) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 778331) (lf 945837294735736840) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 990885382684229668) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 8265006121918684200988) (lf 85771907383428) (lf 85771907383428)) (node (lf 516151) (lf 1004406082137194534) (lf 516151) (lf 516151)) (node (lf 197919140266084) (lf 76969035464716) (lf 197919140266084) (lf 197919140266084)) (node (lf 3195211) (lf 120952453726244) (lf 3195211) (lf 3195211))) (node (node (lf 778273) (lf 9298140900131284402234) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 1004418178241675324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 101165002326052) (lf 16443662547) (lf 16443662547)) (node (lf 878301992559493136) (lf 846774590507466800) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 1089541) (lf 1008919579315667022) (lf 972875383026942002) (lf 1089541)) (node (lf 15839232170) (lf 860285394758287372) (lf 15839232170) (lf 15839232170)) (node (lf 5973401625) (lf 1004423677276291154) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513899808129212) (lf 107762072485956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86321394720907) (lf 819740897712504856) (lf 7969939303522319876164) (lf 86321394720907)) (node (lf 4362543159) (lf 129757338566764) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564941984) (lf 882780298319101960) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 828760191729549348) (lf 3490077) (lf 3490077))) (node (node (lf 10330428900450345598984) (lf 864791195288076342) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9445602264933595545760) (lf 105014769614890) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943787) (lf 6789167508031340363788) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 134148204068900) (lf 3408215) (lf 3408215))) (node (node (lf 1564815) (lf 1080981572138221646) (lf 1564815) (lf 1564815)) (node (lf 129757137633420) (lf 990899676537126980) (lf 129757137633420) (lf 129757137633420)) (node (lf 2023655) (lf 91269397872678) (lf 2023655) (lf 2023655)) (node (lf 16107724824) (lf 1062950674377408560) (lf 16107724824) (lf 16107724824)))) (node (node (node (lf 4764803079) (lf 702640708586242064) (lf 9002893914660080746552) (lf 4764803079)) (node (lf 1071961176664260774) (lf 122604942393356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139091) (lf 1098997064119607384) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 9932963920) (lf 2056383) (lf 2056383))) (node (node (lf 11745222795) (lf 1008911876090232856) (lf 1098987168515031110) (lf 11745222795)) (node (lf 138001394393267) (lf 107764957872164) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 7748515291257270468616) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 1098979471933243428) (lf 3195179) (lf 3195179))) (node (node (lf 14698111123) (lf 131955758006358) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 134153237332016) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980517101) (lf 7231952416195958210572) (lf 16980517101) (lf 16980517101)) (node (lf 3162467) (lf 8707745999584586399782) (lf 3162467) (lf 3162467))) (node (node (lf 15100813469) (lf 1135039062526099552) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412305) (lf 1004418178912763974) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753999134904) (lf 107762072191024) (lf 140753999134904) (lf 140753999134904)) (node (lf 1134996726765027356) (lf 972886377069330480) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 1188963496839159812) (lf 9297861653864642740240) (lf 972878681561825336) (lf 1188963496839159812)) (node (lf 133603213598867) (lf 122606687780902) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321693) (lf 630578717038575624) (lf 6510321693) (lf 6510321693)) (node (lf 2105569) (lf 134150351650920) (lf 2105569) (lf 2105569))) (node (node (lf 720655664502898824) (lf 864783497901375516) (lf 1098993765584797778) (lf 720655664502898824)) (node (lf 8389140541) (lf 118753631862820) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 81373255991308) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 107759119400996) (lf 3440961) (lf 3440961))) (node (node (lf 121508719730843) (lf 8265006136212335362102) (lf 121508719730843) (lf 121508719730843)) (node (lf 13289160840) (lf 860290895269298232) (lf 13289160840) (lf 13289160840)) (node (lf 16040911023) (lf 882782499758440460) (lf 16040911023) (lf 16040911023)) (node (lf 3252619) (lf 972870983906361386) (lf 3252619) (lf 3252619))) (node (node (lf 10847144912192639614982) (lf 1004411577682149384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970954113218) (lf 122609103142986) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315707) (lf 945853788215459890) (lf 16846315707) (lf 16846315707)) (node (lf 16107724968) (lf 1062968266563715120) (lf 16107724968) (lf 16107724968))))) (node (node (node (node (lf 1204357) (lf 131954483085370) (lf 8707746006181656166450) (lf 1204357)) (node (lf 12550791339) (lf 1098953083654496264) (lf 12550791339) (lf 12550791339)) (node (lf 103366625961301253300994070) (lf 122610311200848) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304224719085) (lf 945859285773598780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13624369291) (lf 8265069165716397735952) (lf 9002983988851651575868) (lf 13624369291)) (node (lf 31339772698647) (lf 115461539922002) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827035) (lf 1062930885047582728) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 97859890708516) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 8265069172313467502620) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564855) (lf 1004413778718703654) (lf 1564855) (lf 1564855)) (node (lf 24160051302) (lf 891789696731217932) (lf 24160051302) (lf 24160051302)) (node (lf 3359055) (lf 972892974139195428) (lf 3359055) (lf 3359055))) (node (node (lf 1319067) (lf 1080977173152120896) (lf 1319067) (lf 1319067)) (node (lf 15906611403) (lf 122608163815484) (lf 15906611403) (lf 15906611403)) (node (lf 16846315731) (lf 111060607123492) (lf 16846315731) (lf 16846315731)) (node (lf 89620666875928) (lf 97863514603568) (lf 89620666875928) (lf 89620666875928)))) (node (node (node (lf 2483134469) (lf 1008923975214694486) (lf 1062947375842918450) (lf 2483134469)) (node (lf 1433647) (lf 1004406080392364044) (lf 1433647) (lf 1433647)) (node (lf 15101272279) (lf 1062972121699680338) (lf 15101272279) (lf 15101272279)) (node (lf 1056887) (lf 990900779605524550) (lf 1056887) (lf 1056887))) (node (node (lf 10537279629) (lf 102265856147480) (lf 9002983993249698086980) (lf 10537279629)) (node (lf 106115288719529) (lf 105014500835364) (lf 106115288719529) (lf 106115288719529)) (node (lf 876647) (lf 1062924286098276360) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 990889780730806308) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107210760) (lf 864793394311331898) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581699) (lf 103360468844592) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 846753699786522636) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490139) (lf 91264834207782) (lf 3490139) (lf 3490139))) (node (node (lf 2214830105) (lf 1080987069696442446) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 107759119622212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 1098969578476568614) (lf 16577880247) (lf 16577880247)) (node (lf 819744752848519196) (lf 990895278289027120) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 11208302727) (lf 963849490866044944) (lf 8707755016679445807160) (lf 11208302727)) (node (lf 35737416622097) (lf 1004421473555382284) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191345281055680184474) (lf 1062970465587028060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 990907376675291218) (lf 1958111) (lf 1958111))) (node (node (lf 13892968591) (lf 981897974504865816) (lf 115455700910160) (lf 13892968591)) (node (lf 9224227824150620029098) (lf 108858027065380) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 8117477194329896861704) (lf 1990819) (lf 1990819)) (node (lf 3211569) (lf 103359462211620) (lf 3211569) (lf 3211569))) (node (node (lf 8043618171440365453450) (lf 131956429095008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14430101703) (lf 882803389875388466) (lf 14430101703) (lf 14430101703)) (node (lf 16980484325) (lf 7969822179145682452492) (lf 16980484325) (lf 16980484325)) (node (lf 3178857) (lf 972868784883367974) (lf 3178857) (lf 3178857))) (node (node (lf 1008911880453062800) (lf 105013293678600) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1513262256791076880) (lf 990900776048754758) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753864687800) (lf 115458653700144) (lf 140753864687800) (lf 140753864687800)) (node (lf 100066833752118) (lf 111056043720752) (lf 100066833752118) (lf 100066833752118)))) (node (node (node (lf 11342520453) (lf 1008898685172187152) (lf 1062950674377801784) (lf 11342520453)) (node (lf 1089973376418857106) (lf 14966489136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101305051) (lf 7231754255613330292744) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 882796790993436708) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 131952670900252) (lf 1099008059235991656) (lf 1204243)) (node (lf 106115557187741) (lf 12818645028) (lf 106115557187741) (lf 106115557187741)) (node (lf 134156258156740) (lf 846758103201841164) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178821) (lf 108857020432420) (lf 3178821) (lf 3178821))) (node (node (lf 121508719763613) (lf 1080981570527608886) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663051) (lf 1004411580903374904) (lf 1663051) (lf 1663051)) (node (lf 140753663541484) (lf 8117477196528920117260) (lf 140753663541484) (lf 140753663541484)) (node (lf 3391869) (lf 7231925411090868355114) (lf 3391869) (lf 3391869))) (node (node (lf 100616656707719) (lf 105012487913480) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056095482002) (lf 972888576562495562) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 1062947378527305778) (lf 2072701) (lf 2072701)) (node (lf 131953073610798) (lf 129749620686896) (lf 131953073610798) (lf 131953073610798))))) (node (node (node (node (lf 1204359) (lf 981890282822516800) (lf 9002902918560800620594) (lf 1204359)) (node (lf 15772115115) (lf 105012755988492) (lf 15772115115) (lf 15772115115)) (node (lf 118211661586583) (lf 129749620613200) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653501) (lf 1062952876085444668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15944059559947) (lf 9298122862643030704144) (lf 891820483728162884) (lf 15944059559947)) (node (lf 101717107957927) (lf 122610043224152) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555800657) (lf 846751500763168776) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490065) (lf 108856349163556) (lf 3490065) (lf 3490065))) (node (node (lf 5838675991) (lf 8265123215508996046876) (lf 5838675991) (lf 5838675991)) (node (lf 96716463925156082222497824) (lf 105014501376038) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315742795) (lf 972854491231846412) (lf 7315742795) (lf 7315742795)) (node (lf 3244369) (lf 1098993765584617508) (lf 3244369) (lf 3244369))) (node (node (lf 1826977) (lf 8265123235300205346880) (lf 1826977) (lf 1826977)) (node (lf 14832672909) (lf 909834889686761540) (lf 14832672909) (lf 14832672909)) (node (lf 2007157) (lf 120956211920932) (lf 2007157) (lf 2007157)) (node (lf 107214597963800) (lf 882806686598234160) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 10000343173) (lf 1008926174237950042) (lf 846777890384609336) (lf 10000343173)) (node (lf 61026049810471) (lf 891817738975625228) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398278219) (lf 990910671653404760) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 945866982354993226) (lf 2105595) (lf 2105595))) (node (node (lf 1286285) (lf 16107503640) (lf 9003074065242245660740) (lf 1286285)) (node (lf 105565532897448) (lf 12818186276) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925349) (lf 9002812823478508863496) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 891813885987192868) (lf 3195173) (lf 3195173))) (node (node (lf 3959660571) (lf 963875884648546368) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 122608834625584) (lf 1630403) (lf 1630403)) (node (lf 200119438647402) (lf 990868890009862156) (lf 200119438647402) (lf 200119438647402)) (node (lf 3318163) (lf 801731998506172454) (lf 3318163) (lf 3318163))) (node (node (lf 2214797329) (lf 1080983771698380886) (lf 2214797329) (lf 2214797329)) (node (lf 113813078204559) (lf 1062972120760156228) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896665) (lf 882798995385647146) (lf 16577896665) (lf 16577896665)) (node (lf 864780749122306076) (lf 107757508788272) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 11208417415) (lf 1134986279256260624) (lf 8707773031077955321912) (lf 11208417415)) (node (lf 1466419) (lf 76972794044428) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 129755190755432) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 990910675210174552) (lf 8658067553) (lf 8658067553))) (node (node (lf 26939175854089) (lf 1008926169741606936) (lf 1098997064119550032) (lf 26939175854089)) (node (lf 1548349) (lf 122609103093796) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1098953083654373384) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 1062952873400696868) (lf 3424565) (lf 3424565))) (node (node (lf 10478020867438799962124) (lf 1080966176827719726) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14430036103) (lf 909832140035276850) (lf 14430036103) (lf 14430036103)) (node (lf 7449731119) (lf 7231970430594467725324) (lf 7449731119) (lf 7449731119)) (node (lf 3342697) (lf 972868785957175334) (lf 3342697) (lf 3342697))) (node (node (lf 417827) (lf 105012487651336) (lf 417827) (lf 417827)) (node (lf 7718232147) (lf 122608834904134) (lf 7718232147) (lf 7718232147)) (node (lf 8389615707) (lf 129752305074224) (lf 8389615707) (lf 8389615707)) (node (lf 105564391891008) (lf 115454224498736) (lf 105564391891008) (lf 105564391891008)))) (node (node (node (lf 1006739467) (lf 8264961079325340647440) (lf 8117450201319434911804) (lf 1006739467)) (node (lf 7852204083) (lf 101165002645560) (lf 7852204083) (lf 7852204083)) (node (lf 139103053766813) (lf 81372987555848) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 990883183660941348) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 129757338239012) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 81373256351756) (lf 7986798631) (lf 7986798631)) (node (lf 3342661) (lf 108858631045156) (lf 3342661) (lf 3342661))) (node (node (lf 121508719730829) (lf 9298167919530025418806) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175328519691862294538) (lf 105015709335608) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17181843692) (lf 8117540246923703418892) (lf 17181843692) (lf 17181843692)) (node (lf 3539325) (lf 882798992432857130) (lf 3539325) (lf 3539325))) (node (node (lf 6715398561535624495238) (lf 972882532000006152) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241804357) (lf 111063493050442) (lf 6241804357) (lf 6241804357)) (node (lf 68726792364093) (lf 891813891221798968) (lf 68726792364093) (lf 68726792364093)) (node (lf 927848737836482614) (lf 828760193340211250) (lf 927848737836482614) (lf 927848737836482614)))))) (node (node (node (node (node (lf 90117) (lf 1135014320695902262) (lf 7969840214434912895026) (lf 90117)) (node (lf 12349415590) (lf 105012488110088) (lf 12349415590) (lf 12349415590)) (node (lf 7852466245) (lf 1098989367538212938) (lf 7852466245) (lf 7852466245)) (node (lf 114852565098911132447113276) (lf 101165002719288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9597722763) (lf 9297996761853464100880) (lf 8117477222917199183932) (lf 9597722763)) (node (lf 7852236857) (lf 122608701046852) (lf 7852236857) (lf 7852236857)) (node (lf 1135030266232520860) (lf 882786899952435208) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 846770192460890148) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 1080966175619760156) (lf 14161240211) (lf 14161240211)) (node (lf 1135012671898730652) (lf 1004400584578973734) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781927) (lf 1062930885316018188) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 1098989367538040868) (lf 3293511) (lf 3293511))) (node (node (lf 8117414157133615890572) (lf 8043708259921224646714) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14698504331) (lf 1004411581171810364) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 93468420816932) (lf 7718199347) (lf 7718199347)) (node (lf 89619861536784) (lf 8117540263416377835562) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 1335443) (lf 1135012670153392192) (lf 97863514849330) (lf 1335443)) (node (lf 15906201741) (lf 860280996711710732) (lf 15906201741) (lf 15906201741)) (node (lf 9076798001593970114710) (lf 972892974609006674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 945863683820109892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1206980094371930122) (lf 9298167898639304491024) (lf 107759119499332) (lf 1206980094371930122)) (node (lf 9076653869361651826838) (lf 14966489192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564942040) (lf 801715503818473480) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 6979715108) (lf 3375389) (lf 3375389))) (node (node (lf 14429642887) (lf 1135039057962696732) (lf 14429642887) (lf 14429642887)) (node (lf 141300197728441) (lf 882810541734133802) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 7231871351402665394188) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 120953259130916) (lf 3391829) (lf 3391829))) (node (node (lf 1237135) (lf 1135039060378615872) (lf 1237135) (lf 1237135)) (node (lf 129755929673868) (lf 945863680263340100) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 801732003069575206) (lf 2023543) (lf 2023543)) (node (lf 117660831105048) (lf 972878680487821360) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 882786900221427845) (lf 1135030264486920288) (lf 7969876246530466807864) (lf 882786900221427845)) (node (lf 131403384971407) (lf 1004413776973873164) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357895706) (lf 1062968266563772504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 115458653700176) (lf 2056439) (lf 2056439))) (node (node (lf 9731956871) (lf 131953878056984) (lf 8117540278809540624454) (lf 9731956871)) (node (lf 94905178124558541550600218) (lf 122607894986788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 8117414143935113560072) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 990893079265738788) (lf 3211559) (lf 3211559))) (node (node (lf 12550643867) (lf 131955221135438) (lf 12550643867) (lf 12550643867)) (node (lf 1876165) (lf 12818645040) (lf 1876165) (lf 1876165)) (node (lf 16980484331) (lf 801717704855011340) (lf 16980484331) (lf 16980484331)) (node (lf 3490145) (lf 7305793449980110340134) (lf 3490145) (lf 3490145))) (node (node (lf 6510092321) (lf 1080987070501748826) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998050958) (lf 1004413780866187334) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443449529) (lf 97866467393584) (lf 16443449529) (lf 16443449529)) (node (lf 1008913529384468508) (lf 1062957271447273520) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 13745036271621) (lf 8043483056850111528976) (lf 1062950674377605176) (lf 13745036271621)) (node (lf 102816619585683) (lf 12819005476) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241869853) (lf 134155384815720) (lf 6241869853) (lf 6241869853)) (node (lf 17249050849) (lf 1062970468271489116) (lf 17249050849) (lf 17249050849))) (node (node (lf 44533509398537) (lf 138554572242968) (lf 8117540285406610391122) (lf 44533509398537)) (node (lf 8389107771) (lf 115455096930340) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 8707854069482969071624) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 945863679390810148) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958028) (lf 1080981569990737966) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14564237449) (lf 105015306682418) (lf 14564237449) (lf 14564237449)) (node (lf 16040943823) (lf 7305793435686459179020) (lf 16040943823) (lf 16040943823)) (node (lf 3342701) (lf 882798990016774186) (lf 3342701) (lf 3342701))) (node (node (lf 1368103) (lf 882780300131205128) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 1098987168514957382) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 891810592686915634) (lf 16980599003) (lf 16980599003)) (node (lf 123156577935456) (lf 134148203872304) (lf 123156577935456) (lf 123156577935456))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891933633462330) (lf 7969876243231931924530) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1062924286098661384) (lf 1400875) (lf 1400875)) (node (lf 1531287651155116100) (lf 118753631862864) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 139105067245757) (lf 891816090245054524) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11476787339) (lf 9298023783451228373008) (lf 1062952873400860732) (lf 11476787339)) (node (lf 1387172460931514404) (lf 122609103700042) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 778327) (lf 972858892500008968) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 93465468026916) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1080969474154692636) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 1004410480183771174) (lf 516143) (lf 516143)) (node (lf 197919140266084) (lf 828739301008506892) (lf 197919140266084) (lf 197919140266084)) (node (lf 3244363) (lf 6979977252) (lf 3244363) (lf 3244363))) (node (node (lf 221207) (lf 1080987068354265146) (lf 221207) (lf 221207)) (node (lf 14832722117) (lf 972882535489667132) (lf 14832722117) (lf 14832722117)) (node (lf 16443662515) (lf 103364025614372) (lf 16443662515) (lf 16443662515)) (node (lf 878307490117713936) (lf 882803388063301680) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 872488965) (lf 131955221094478) (lf 9002983983354093436978) (lf 872488965)) (node (lf 15839084684) (lf 1004400582834143244) (lf 15839084684) (lf 15839084684)) (node (lf 53332287348761) (lf 115455701016658) (lf 53332287348761) (lf 53332287348761)) (node (lf 9335178535360133824700) (lf 1062957274131955780) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537246859) (lf 864776894657298456) (lf 8117513256112264724548) (lf 10537246859)) (node (lf 3825655833) (lf 134153237594228) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564909216) (lf 74772159791112) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522845) (lf 846774590507466788) (lf 3522845) (lf 3522845))) (node (node (lf 10330573015638421454856) (lf 963870387090407478) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1153027620231151776) (lf 972882534281707562) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250187) (lf 7231889365801174908940) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 1099008059235991588) (lf 3424599) (lf 3424599))) (node (node (lf 1826959) (lf 8265123242996786741326) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 1004423676336767044) (lf 1695823) (lf 1695823)) (node (lf 2023639) (lf 945847191145693222) (lf 2023639) (lf 2023639)) (node (lf 138551552344088) (lf 1098979471933243440) (lf 138551552344088) (lf 138551552344088)))) (node (node (node (lf 4765048839) (lf 92368640606224) (lf 891813886658396216) (lf 4765048839)) (node (lf 1071961176664260750) (lf 1004418175020449804) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139083) (lf 1099000919121363032) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 129752305074256) (lf 2023663) (lf 2023663))) (node (node (lf 13892706443) (lf 131954280759320) (lf 972888576092667978) (lf 13892706443)) (node (lf 138001394393259) (lf 107758515421220) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 7969876220142187741192) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 882808885621522468) (lf 3309867) (lf 3309867))) (node (node (lf 12550627467) (lf 1135024765116842070) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 1004403883919212594) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980517101) (lf 7453313345080875483148) (lf 16980517101) (lf 16980517101)) (node (lf 3195235) (lf 9002893904764476096550) (lf 3195235) (lf 3195235))) (node (node (lf 12953329809) (lf 12819005535) (lf 12953329809) (lf 12953329809)) (node (lf 184724396580942) (lf 972886383981690950) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153056760913395896) (lf 108861583835184) (lf 1153056760913395896) (lf 1153056760913395896)) (node (lf 1135014318951071772) (lf 990900775847247920) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 9731907719) (lf 837761899331797008) (lf 8707836081472738623544) (lf 9731907719)) (node (lf 837769598262853778) (lf 105014770171946) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057693) (lf 6567671468958578475016) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105537) (lf 1099008061383540844) (lf 2105537) (lf 2105537))) (node (node (lf 79724123619464) (lf 963862689703706652) (lf 9003002018643323879512) (lf 79724123619464)) (node (lf 68723839311901) (lf 122610042732580) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 81373256089612) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 1062957271447273508) (lf 3506497) (lf 3506497))) (node (node (lf 88521223348365) (lf 1080969475899523126) (lf 88521223348365) (lf 88521223348365)) (node (lf 118760544960648) (lf 1004406083345154104) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040714415) (lf 8707745985290935238668) (lf 16040714415) (lf 16040714415)) (node (lf 3449251) (lf 990885382684278826) (lf 3449251) (lf 3449251))) (node (node (lf 100617059377319) (lf 909832137216704520) (lf 100617059377319) (lf 100617059377319)) (node (lf 981902380672499858) (lf 945866978798223434) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250203) (lf 972875385979732018) (lf 16846250203) (lf 16846250203)) (node (lf 138549740724348) (lf 120953259130928) (lf 138549740724348) (lf 138549740724348))))) (node (node (node (node (lf 1335429) (lf 1135009371618508858) (lf 9002893911361545863218) (lf 1335429)) (node (lf 11745452171) (lf 1099000913752653832) (lf 11745452171) (lf 11745452171)) (node (lf 103367511432038939215151126) (lf 12818645072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719069) (lf 972880883537870908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13624500363) (lf 1080977169930895376) (lf 990895279094595644) (lf 13624500363)) (node (lf 65424767508519) (lf 122609640570962) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827031) (lf 1098959682066612232) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 101158828245028) (lf 3375377) (lf 3375377))) (node (node (lf 10470203524) (lf 1080977170736201756) (lf 10470203524) (lf 10470203524)) (node (lf 1564847) (lf 1004418176765280294) (lf 1564847) (lf 1564847)) (node (lf 24160051300) (lf 909804095509135372) (lf 24160051300) (lf 24160051300)) (node (lf 3490127) (lf 990907372917112868) (lf 3490127) (lf 3490127))) (node (node (lf 1319063) (lf 8043744292016778559552) (lf 1319063) (lf 1319063)) (node (lf 14832722061) (lf 891820491177246788) (lf 14832722061) (lf 14832722061)) (node (lf 16846315699) (lf 9932767268) (lf 16846315699) (lf 16846315699)) (node (lf 107212852920344) (lf 1062947375842476080) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 4630618117) (lf 1008923977362178134) (lf 1098976173398753330) (lf 4630618117)) (node (lf 26941189349415) (lf 882810539720867852) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777879) (lf 1098993765584724050) (lf 1777879) (lf 1777879)) (node (lf 1056863) (lf 1062958373643583558) (lf 1056863) (lf 1056863))) (node (node (lf 10537279629) (lf 105564391079960) (lf 9003002007648207601732) (lf 10537279629)) (node (lf 12953526455) (lf 122606686879780) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 1098953083654111240) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 1098976173398310948) (lf 3490079) (lf 3490079))) (node (node (lf 10330573028833030774792) (lf 963872586113663034) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 614467) (lf 107764957872176) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 882782497342357516) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 972868784883105830) (lf 3539291) (lf 3539291))) (node (node (lf 2214830097) (lf 9298167932724164952142) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 122608700686404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781975) (lf 93468420866090) (lf 16577781975) (lf 16577781975)) (node (lf 878301993364799516) (lf 103361072824368) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 13355786375) (lf 981863889643962384) (lf 7969903268128231079992) (lf 13355786375)) (node (lf 167130062790702) (lf 990868890211549196) (lf 167130062790702) (lf 167130062790702)) (node (lf 9224371956933029675162) (lf 1062972122370768988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 115458653880402) (lf 1958079) (lf 1958079))) (node (node (lf 7600842263877932630150) (lf 131955220398104) (lf 990910671452045392) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 122608834625572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 945830694042075144) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 972880879511109668) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 1135030262674980960) (lf 1286173) (lf 1286173)) (node (lf 15503843527) (lf 1004410480989077554) (lf 15503843527) (lf 15503843527)) (node (lf 1941733) (lf 8117396131735627300876) (lf 1941733) (lf 1941733)) (node (lf 3211625) (lf 91266445082662) (lf 3211625) (lf 3211625))) (node (node (lf 303139) (lf 122605479723016) (lf 303139) (lf 303139)) (node (lf 184724396580880) (lf 1004423676470984774) (lf 184724396580880) (lf 184724396580880)) (node (lf 2056315) (lf 118757188632624) (lf 2056315) (lf 2056315)) (node (lf 107214598897718) (lf 972888576092618800) (lf 107214598897718) (lf 107214598897718)))) (node (node (node (lf 11342585993) (lf 131952670801936) (lf 882808886426894396) (lf 11342585993)) (node (lf 8929061901273685835922) (lf 105015307042866) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890977949) (lf 7969624018563054534664) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 91264834125860) (lf 3162371) (lf 3162371))) (node (node (lf 5570453523) (lf 1134999475544096796) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472891) (lf 6980100132) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 882786900220870668) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 945864778902454308) (lf 3195205) (lf 3195205))) (node (node (lf 103914386137229) (lf 8265123229802647207990) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519692063694914) (lf 122607895183416) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175186156) (lf 972854491232206860) (lf 16175186156) (lf 16175186156)) (node (lf 3416479) (lf 801734197529428010) (lf 3416479) (lf 3416479))) (node (node (lf 127005875314855) (lf 74773166686216) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241853523) (lf 1004421477716131914) (lf 6241853523) (lf 6241853523)) (node (lf 68727329366109) (lf 1098976175546335282) (lf 68727329366109) (lf 68727329366109)) (node (lf 131954482987054) (lf 134148204068912) (lf 131954482987054) (lf 131954482987054))))) (node (node (node (node (lf 1335431) (lf 981891934036115520) (lf 9002920932959310135346) (lf 1335431)) (node (lf 102816082649227) (lf 76972189581324) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571270) (lf 129757338239056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664527069) (lf 1098981673104474172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944059559941) (lf 8265123208911926280208) (lf 8707755023276515573828) (lf 15944059559941)) (node (lf 101717107859607) (lf 120959098060892) (lf 101717107859607) (lf 101717107859607)) (node (lf 106389051217826615441096736) (lf 74772159692808) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3375385) (lf 111055640854564) (lf 3375385) (lf 3375385))) (node (node (lf 5838921751) (lf 1080983767806066716) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 122606687420454) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 990868890009763852) (lf 7315742763) (lf 7315742763)) (node (lf 3293521) (lf 990910671452045348) (lf 3293521) (lf 3293521))) (node (node (lf 1269911) (lf 1080983770221985856) (lf 1269911) (lf 1269911)) (node (lf 15906414733) (lf 909834883244310596) (lf 15906414733) (lf 15906414733)) (node (lf 1024117) (lf 9932963876) (lf 1024117) (lf 1024117)) (node (lf 107214866432024) (lf 891813885987192880) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 13221568645) (lf 1008926176385433690) (lf 8117414170323392626744) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 891789698409218060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626206978123) (lf 1004423677678944344) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 990902978628780106) (lf 2105591) (lf 2105591))) (node (node (lf 3154255887) (lf 131953072652312) (lf 8117477228414757322822) (lf 3154255887)) (node (lf 1531963) (lf 14965669924) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 6936804508817045258248) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 909828284765110308) (lf 3227941) (lf 3227941))) (node (node (lf 6107144219) (lf 981890283158061120) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 111057050353712) (lf 1663171) (lf 1663171)) (node (lf 1639378441399517284) (lf 1062926485121531916) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375457) (lf 9002812839971183280166) (lf 3375457) (lf 3375457))) (node (node (lf 4362346521) (lf 9298140915524447191126) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717199) (lf 1098986074036666436) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896633) (lf 93468421128234) (lf 16577896633) (lf 16577896633)) (node (lf 878307490923020316) (lf 945863679390810160) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 13355901063) (lf 756690508969115664) (lf 945857082321141816) (lf 13355901063)) (node (lf 3959873587) (lf 122604942589964) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 129749620686943) (lf 6510321755) (lf 6510321755)) (node (lf 8658067521) (lf 118757188763736) (lf 8658067521) (lf 8658067521))) (node (node (lf 44533509398543) (lf 131956025802776) (lf 1062970465587003472) (lf 44533509398543)) (node (lf 4362575931) (lf 12818448420) (lf 4362575931) (lf 4362575931)) (node (lf 7047258181) (lf 7969939270536971042824) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 1098981670956531748) (lf 3359031) (lf 3359031))) (node (node (lf 10478164982626875817996) (lf 8265006131814288850990) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489704943750) (lf 97862910869554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 846753701128798220) (lf 16175194347) (lf 16175194347)) (node (lf 3178861) (lf 8707836071577133973542) (lf 3178861) (lf 3178861))) (node (node (lf 1368227) (lf 122604673695752) (lf 1368227) (lf 1368227)) (node (lf 7718264915) (lf 1062958376529264710) (lf 7718264915) (lf 7718264915)) (node (lf 8389615675) (lf 134150351650864) (lf 8389615675) (lf 8389615675)) (node (lf 113262785265742) (lf 118753162035248) (lf 113262785265742) (lf 113262785265742)))) (node (node (node (lf 1812045835) (lf 1080963975791165456) (lf 882808888037507132) (lf 1812045835)) (node (lf 4094058533) (lf 105015978131516) (lf 4094058533) (lf 4094058533)) (node (lf 16980386013) (lf 81372987654152) (lf 16980386013) (lf 16980386013)) (node (lf 3285391) (lf 91266444738596) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 1080963976596471836) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 134153237332004) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 945837295004172300) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 1062958370958917668) (lf 3162439) (lf 3162439))) (node (node (lf 6936696433977169445004) (lf 7896071256936496496698) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698537163) (lf 122607895380024) (lf 14698537163) (lf 14698537163)) (node (lf 1990771) (lf 972854492306014220) (lf 1990771) (lf 1990771)) (node (lf 3359103) (lf 8707746001783609655338) (lf 3359103) (lf 3359103))) (node (node (lf 8486285992611741450374) (lf 972852292678778888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852499027) (lf 111057654505546) (lf 7852499027) (lf 7852499027)) (node (lf 114852675792889672658419804) (lf 909828289731313720) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 963877534855512118) (lf 8117396152626348228658) (lf 963877534855512118) (lf 963877534855512118)))))) (node (node (node (node (node (lf 286725) (lf 864793393975787578) (lf 8117414167024857743410) (lf 286725)) (node (lf 11342758024) (lf 74773770788872) (lf 11342758024) (lf 11342758024)) (node (lf 7852499013) (lf 1099000918181838922) (lf 7852499013) (lf 7852499013)) (node (lf 114852675792886373586534460) (lf 1062950677062189112) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10403029131) (lf 7600923328666862616592) (lf 909830485801779260) (lf 10403029131)) (node (lf 7852204069) (lf 108861584040006) (lf 7852204069) (lf 7852204069)) (node (lf 1826911) (lf 891794099207192584) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 882798990016725028) (lf 3227913) (lf 3227913))) (node (node (lf 14161436819) (lf 9297996768450533867548) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 1004403883113906214) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 1098959682335047692) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 115454224498724) (lf 3342663) (lf 3342663))) (node (node (lf 270363) (lf 8265069188806141919290) (lf 270363) (lf 270363)) (node (lf 15772246155) (lf 909830485197799484) (lf 15772246155) (lf 15772246155)) (node (lf 16577896691) (lf 9932505124) (lf 16577896691) (lf 16577896691)) (node (lf 734172510832263184) (lf 972870984980430890) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 1597587) (lf 1135014321366990912) (lf 1062947375842721842) (lf 1597587)) (node (lf 15906349197) (lf 105012756086796) (lf 15906349197) (lf 15906349197)) (node (lf 1777753) (lf 1004421478253002834) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 972885281584382020) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1206980094170578948) (lf 1135039057157390352) (lf 1062957271447371844) (lf 1206980094170578948)) (node (lf 9076653868811560468630) (lf 129755191083116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714764448) (lf 828737101985349640) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391773) (lf 129749620228132) (lf 3391773) (lf 3391773))) (node (node (lf 14429905047) (lf 963865989043896366) (lf 14429905047) (lf 14429905047)) (node (lf 869299194305118368) (lf 882798991828877354) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726059) (lf 747674509326467084) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 1098999263142838308) (lf 3424597) (lf 3424597))) (node (node (lf 1564823) (lf 8043744299713359953998) (lf 1564823) (lf 1564823)) (node (lf 129757137682572) (lf 1004418178778546244) (lf 129757137682572) (lf 129757137682572)) (node (lf 7986667575) (lf 846767999343362086) (lf 7986667575) (lf 7986667575)) (node (lf 123158389325848) (lf 990893079265738800) (lf 123158389325848) (lf 123158389325848)))) (node (node (node (lf 1105927) (lf 138554572562556) (lf 882806689014251576) (lf 1105927)) (node (lf 131403384938639) (lf 105012756348940) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825607806998102042) (lf 1062972122102333528) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056431) (lf 118757188632656) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 1135009369000722456) (lf 990900776652734534) (lf 11745239183)) (node (lf 103916399648939) (lf 105015977410596) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 846751503716155400) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 101162049536036) (lf 3309863) (lf 3309863))) (node (node (lf 14698127515) (lf 981902377785966678) (lf 14698127515) (lf 14698127515)) (node (lf 1613957) (lf 129749620613168) (lf 1613957) (lf 1613957)) (node (lf 1941739) (lf 8117369110137863028748) (lf 1941739) (lf 1941739)) (node (lf 3514795) (lf 882796791798988838) (lf 3514795) (lf 3514795))) (node (node (lf 10805813393) (lf 9298167939321234718810) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998018190) (lf 108858027147334) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17248755897) (lf 101165002326064) (lf 17248755897) (lf 17248755897)) (node (lf 131952335355932) (lf 1098986069003108400) (lf 131952335355932) (lf 131952335355932)))) (node (node (node (lf 1188959098322862084) (lf 8264843985735028801552) (lf 1098979471933440056) (lf 1188959098322862084)) (node (lf 133603213631667) (lf 14966489124) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 1099008059235991647) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050817) (lf 1098999265290518620) (lf 17249050817) (lf 17249050817))) (node (node (lf 44533509529617) (lf 819747501627588636) (lf 9002984000946279481426) (lf 44533509529617)) (node (lf 68723570860061) (lf 122609640030244) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 9003001974662858768392) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 972885277557686308) (lf 3375425) (lf 3375425))) (node (node (lf 103914386186389) (lf 1080987067548958766) (lf 103914386186389) (lf 103914386186389)) (node (lf 14497136836) (lf 122607492726834) (lf 14497136836) (lf 14497136836)) (node (lf 16040943791) (lf 7453367388276404027404) (lf 16040943791) (lf 16040943791)) (node (lf 3285391) (lf 909820588183650346) (lf 3285391) (lf 3285391))) (node (node (lf 56628003266567) (lf 891817738707189768) (lf 56628003266567) (lf 56628003266567)) (node (lf 133605092909203) (lf 1099000917913403462) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 909824991196430386) (lf 16980598971) (lf 16980598971)) (node (lf 123158389915744) (lf 1062964968028782640) (lf 123158389915744) (lf 123158389915744))))) (node (node (node (node (lf 1106053) (lf 1008913531397734458) (lf 8117450195821876772914) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1062972116733624328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 122610042732624) (lf 1761367) (lf 1761367)) (node (lf 139105067180253) (lf 909830488754569276) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13624270987) (lf 7896134284241535614992) (lf 1098981670956695612) (lf 13624270987)) (node (lf 1499191) (lf 9932890192) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 990873291009523720) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 1062942977795899428) (lf 3244301) (lf 3244301))) (node (node (lf 10470203538) (lf 9298023790048298139676) (lf 10470203538) (lf 10470203538)) (node (lf 1581247) (lf 1004411579695415334) (lf 1581247) (lf 1581247)) (node (lf 197919140266084) (lf 846753699786424332) (lf 197919140266084) (lf 197919140266084)) (node (lf 3293515) (lf 129749620490276) (lf 3293515) (lf 3293515))) (node (node (lf 778267) (lf 9298167921729048674362) (lf 778267) (lf 778267)) (node (lf 15906463941) (lf 990896933999181884) (lf 15906463941) (lf 15906463941)) (node (lf 16577880275) (lf 107762072191012) (lf 16577880275) (lf 16577880275)) (node (lf 131952335257616) (lf 909824986230177840) (lf 131952335257616) (lf 131952335257616)))) (node (node (node (lf 2483101701) (lf 131955221356622) (lf 990889781536456754) (lf 2483101701)) (node (lf 129754989936780) (lf 860288693293219852) (lf 129754989936780) (lf 129754989936780)) (node (lf 6510288921) (lf 122609640210514) (lf 6510288921) (lf 6510288921)) (node (lf 9445872510601273245884) (lf 1098986071150985284) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537246859) (lf 131951864545304) (lf 9002956971651933814852) (lf 10537246859)) (node (lf 35737953558553) (lf 134150351650911) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 972852292208689160) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 97861903990820) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028833030774806) (lf 1008906383364194358) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1153027620231119008) (lf 105014769811498) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 801717702841729036) (lf 16846250155) (lf 16846250155)) (node (lf 3359067) (lf 828753594659766310) (lf 3359067) (lf 3359067))) (node (node (lf 8191210140627507527822) (lf 1080983771161509966) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 107759119401023) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023607) (lf 972868788909965350) (lf 2023607) (lf 2023607)) (node (lf 92369916755996) (lf 882808885621522480) (lf 92369916755996) (lf 92369916755996)))) (node (node (node (lf 9597689991) (lf 819734300642705424) (lf 7969885253729721565240) (lf 9597689991)) (node (lf 1071961176664227982) (lf 972882532268441612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 120953259155548) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 134150351650896) (lf 2023647) (lf 2023647))) (node (node (lf 11745222791) (lf 1135012667535654936) (lf 8117540281008563880010) (lf 11745222791)) (node (lf 102816351084699) (lf 122608700391460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 9002893888271801679880) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 891816085010481188) (lf 3326251) (lf 3326251))) (node (node (lf 14698111115) (lf 1008926174573494362) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 1004406082942500914) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974509) (lf 828739302619283468) (lf 1974509) (lf 1974509)) (node (lf 3309923) (lf 891803991053746214) (lf 3309923) (lf 3309923))) (node (node (lf 15100813457) (lf 630578720997998600) (lf 15100813457) (lf 15100813457)) (node (lf 1513262256791076880) (lf 972886377539240006) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 135256306548920) (lf 111060607123504) (lf 135256306548920) (lf 135256306548920)) (node (lf 95668787241006) (lf 1062958370958917680) (lf 95668787241006) (lf 95668787241006)))) (node (node (node (lf 11342520455) (lf 864783497096069136) (lf 990893080071340088) (lf 11342520455)) (node (lf 1089973376620322978) (lf 122606956216362) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389369885) (lf 6789032397843495747592) (lf 8389369885) (lf 8389369885)) (node (lf 17248952545) (lf 91262686642212) (lf 17248952545) (lf 17248952545))) (node (node (lf 87970662170764) (lf 981877088213221404) (lf 1098997064119681112) (lf 87970662170764)) (node (lf 8389107741) (lf 120959097602084) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 801722106928054284) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 1098986069003108388) (lf 3522881) (lf 3522881))) (node (node (lf 103914654638229) (lf 1080977172481032246) (lf 103914654638229) (lf 103914654638229)) (node (lf 14497136776) (lf 882810542673657912) (lf 14497136776) (lf 14497136776)) (node (lf 8855513644349823500462) (lf 9002893890470824935436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3187075) (lf 1098971775351783466) (lf 3187075) (lf 3187075))) (node (node (lf 96218610196615) (lf 909801897895477256) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089988771729391762) (lf 1004418179181199434) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846119099) (lf 990889784489246770) (lf 16846119099) (lf 16846119099)) (node (lf 138551552704636) (lf 1062970465587003440) (lf 138551552704636) (lf 138551552704636))))) (node (node (node (node (lf 1597573) (lf 1135014320964337722) (lf 891810588123512882) (lf 1597573)) (node (lf 15772016811) (lf 105013293711372) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215052822) (lf 6980100176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719037) (lf 990895282047385660) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7453250302387237781643) (lf 8265105194513416765456) (lf 9003002003250161090620) (lf 7453250302387237781643)) (node (lf 65424633258007) (lf 118760074805336) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827023) (lf 74770012209160) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 103358119936036) (lf 3408145) (lf 3408145))) (node (node (lf 1237015) (lf 8043744272225569259548) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1004421475300212774) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 76971182948364) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 115455700910116) (lf 3178833) (lf 3178833))) (node (node (lf 1319055) (lf 8265105220901695832128) (lf 1319055) (lf 1319055)) (node (lf 15906463885) (lf 891820484734795844) (lf 15906463885) (lf 15906463885)) (node (lf 16309182643) (lf 115458653700132) (lf 16309182643) (lf 16309182643)) (node (lf 11275624472) (lf 1098976173398310960) (lf 11275624472) (lf 11275624472)))) (node (node (node (lf 4630814725) (lf 131955757965398) (lf 9003074055346641010738) (lf 4630814725)) (node (lf 26941189316623) (lf 882782499154460684) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843417) (lf 1099000918718709842) (lf 1843417) (lf 1843417)) (node (lf 1007711) (lf 1098987170662613062) (lf 1007711) (lf 1007711))) (node (node (lf 1187981) (lf 117659019165720) (lf 1062957271447568452) (lf 1187981)) (node (lf 12416639145) (lf 105014769303588) (lf 12416639145) (lf 12416639145)) (node (lf 106994141370981130044981282) (lf 801715505831755784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 846777889042399268) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 1008908582387449914) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 107758515421232) (lf 680003) (lf 680003)) (node (lf 1639378441399517284) (lf 76971183046668) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277149) (lf 1062940778772693030) (lf 3277149) (lf 3277149))) (node (node (lf 4362346525) (lf 1135039061318139982) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644899552838074382) (lf 1062957277017636932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781943) (lf 801734202092830762) (lf 16577781943) (lf 16577781943)) (node (lf 837759151358033948) (lf 1098981670956531760) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 11208351879) (lf 1008885487810838544) (lf 8117477220718175928376) (lf 11208351879)) (node (lf 167129056133136) (lf 1004423672578670604) (lf 167129056133136) (lf 167129056133136)) (node (lf 9224371956933029609626) (lf 1098999263142862940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 1062964970713350226) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1187857) (lf 1008923970718318616) (lf 118754235842640) (lf 1187857)) (node (lf 9224227824150619963546) (lf 111063492804644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 972852292208951304) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 990895278289027108) (lf 3326257) (lf 3326257))) (node (node (lf 33537051025421) (lf 138554572603516) (lf 33537051025421) (lf 33537051025421)) (node (lf 13893165191) (lf 891817741525762098) (lf 13893165191) (lf 13893165191)) (node (lf 2072813) (lf 828739304229896204) (lf 2072813) (lf 2072813)) (node (lf 3228009) (lf 1098969576328790054) (lf 3228009) (lf 3228009))) (node (node (lf 319523) (lf 1004393985495842824) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 108864469794886) (lf 1728595) (lf 1728595)) (node (lf 8389615731) (lf 120956211920944) (lf 8389615731) (lf 8389615731)) (node (lf 102265857007674) (lf 1062960569982206000) (lf 102265857007674) (lf 102265857007674)))) (node (node (node (lf 756683911430455428) (lf 1134999474738790416) (lf 7748515319844572790844) (lf 756683911430455428)) (node (lf 4094107699) (lf 122607493087282) (lf 4094107699) (lf 4094107699)) (node (lf 16980353243) (lf 8117197971152999383048) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 945847186716147748) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 1080959578549895196) (lf 10134659219) (lf 10134659219)) (node (lf 12685107357) (lf 14966128676) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 891794099475628044) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 972886377069330468) (lf 3227973) (lf 3227973))) (node (node (lf 121506572181645) (lf 9298140897932261146678) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175256455500754599946) (lf 1004418177973239864) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541484) (lf 990868890010124300) (lf 140753663541484) (lf 140753663541484)) (node (lf 3441021) (lf 7453367404769078444074) (lf 3441021) (lf 3441021))) (node (node (lf 100617059360903) (lf 122604673957896) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973368901) (lf 990902975072010314) (lf 5973368901) (lf 5973368901)) (node (lf 68727329366077) (lf 846777894948012088) (lf 68727329366077) (lf 68727329366077)) (node (lf 878304194132918326) (lf 1099008059235991600) (lf 878304194132918326) (lf 878304194132918326))))) (node (node (node (node (lf 1597575) (lf 1008913531800387648) (lf 945853783786258482) (lf 1597575)) (node (lf 8633913991695749628042) (lf 122604942032908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191327264458147414166) (lf 134148203995216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527037) (lf 891820488291565636) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 9887580933094851559428) (lf 1080983767000760336) (lf 9002902928456405270596) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 120956211945564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 990866690986508296) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408153) (lf 5369102372) (lf 3408153) (lf 3408153))) (node (node (lf 12282159251) (lf 9298140883638609985564) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288176160) (lf 1099000915765919782) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7181262891) (lf 76972793561100) (lf 7181262891) (lf 7181262891)) (node (lf 3342673) (lf 118754235842596) (lf 3342673) (lf 3342673))) (node (node (lf 1269903) (lf 9298140903429819285568) (lf 1269903) (lf 1269903)) (node (lf 15906611341) (lf 1004413780731969604) (lf 15906611341) (lf 15906611341)) (node (lf 16980549875) (lf 129752305074212) (lf 16980549875) (lf 16980549875)) (node (lf 105564055535640) (lf 909828284765110320) (lf 105564055535640) (lf 105564055535640)))) (node (node (node (lf 10000375941) (lf 131956026400858) (lf 846777891995222072) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 1004411577950584844) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398212635) (lf 118754235899992) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105583) (lf 111060607369290) (lf 2105583) (lf 2105583))) (node (node (lf 5301739535) (lf 1008906378532012056) (lf 945864778902536262) (lf 5301739535)) (node (lf 33539064487979) (lf 105015306240036) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 828737103596027912) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 101160438923300) (lf 3309861) (lf 3309861))) (node (node (lf 6107389979) (lf 1008911880922333248) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 122609103093808) (lf 1728707) (lf 1728707)) (node (lf 200119438647396) (lf 1098955282677366796) (lf 200119438647396) (lf 200119438647396)) (node (lf 3408225) (lf 6936804525309719674918) (lf 3408225) (lf 3408225))) (node (node (lf 6509830169) (lf 1080987070233313366) (lf 6509830169) (lf 6509830169)) (node (lf 131405532684431) (lf 1098986069003329604) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577667257) (lf 972870987933220906) (lf 16577667257) (lf 16577667257)) (node (lf 981874339434151964) (lf 972885277557686320) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 13356032135) (lf 6715317483540607893520) (lf 972878680488017976) (lf 13356032135)) (node (lf 3959840787) (lf 1062926485121916940) (lf 3959840787) (lf 3959840787)) (node (lf 68725987057755) (lf 129757338239080) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 1062968269248233560) (lf 8657838145) (lf 8657838145))) (node (node (lf 26939175837705) (lf 1135026961187029016) (lf 1098999263142838352) (lf 26939175837705)) (node (lf 35738222026781) (lf 6375997476) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 9002956938666584981512) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 891820483057057828) (lf 3359035) (lf 3359035))) (node (node (lf 10478164998020239958042) (lf 1080969475362652206) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14564253893) (lf 1004418177570586674) (lf 14564253893) (lf 14564253893)) (node (lf 16175194343) (lf 7969840193544191967244) (lf 16175194343) (lf 16175194343)) (node (lf 3195245) (lf 801734195516145706) (lf 3195245) (lf 3195245))) (node (node (lf 1400995) (lf 1004400582565707784) (lf 1400995) (lf 1400995)) (node (lf 63228026183699) (lf 1062958370959122502) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255135803) (lf 828760197903614002) (lf 8255135803) (lf 8255135803)) (node (lf 117660831776854) (lf 120952453726256) (lf 117660831776854) (lf 117660831776854)))) (node (node (node (lf 2885787659) (lf 9297978747454954586128) (lf 9002893916859104002108) (lf 2885787659)) (node (lf 7852236851) (lf 122608164175932) (lf 7852236851) (lf 7852236851)) (node (lf 15101304989) (lf 801722106659618824) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 1062940778772611108) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 7084387479601361141788) (lf 12013723795) (lf 12013723795)) (node (lf 16980123837) (lf 134148203995172) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 972858892768444428) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 111056043720740) (lf 3211591) (lf 3211591))) (node (node (lf 8117288054694580748428) (lf 8265006138411358617658) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772278987) (lf 882810542942093372) (lf 15772278987) (lf 15772278987)) (node (lf 7986913395) (lf 9003001976861882023948) (lf 7986913395) (lf 7986913395)) (node (lf 3383707) (lf 9002893906963499352106) (lf 3383707) (lf 3383707))) (node (node (lf 8486322021408760414342) (lf 1004421473286946824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7852417093) (lf 122609103339594) (lf 7852417093) (lf 7852417093)) (node (lf 114852675792889672658419772) (lf 101165002522680) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 1008913531129298998) (lf 9002839868166017318962) (lf 1008913531129298998) (lf 1008913531129298998)))))) (node (node (node (node (node (lf 548869) (lf 878307492936286266) (lf 9002857882564526833714) (lf 548869)) (node (lf 101166412513416) (lf 122604674154504) (lf 101166412513416) (lf 101166412513416)) (node (lf 1531287651155116114) (lf 115455096930384) (lf 1531287651155116114) (lf 1531287651155116114)) (node (lf 139105067245805) (lf 1098979474081218616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11476770955) (lf 8265006115321614434320) (lf 990895278289190972) (lf 11476770955)) (node (lf 7852236837) (lf 122608835264582) (lf 7852236837) (lf 7852236837)) (node (lf 794719) (lf 909808497716707336) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 972870983906312228) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 7896071240443822080028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 860290894061338662) (lf 516155) (lf 516155)) (node (lf 1108016365720617126) (lf 747674506507878412) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162443) (lf 118753162035236) (lf 3162443) (lf 3162443))) (node (node (lf 270359) (lf 1080977172749467706) (lf 270359) (lf 270359)) (node (lf 129207314768011) (lf 945860937725395004) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 97866467393572) (lf 16846332147) (lf 16846332147)) (node (lf 92369916657680) (lf 828760191729549360) (lf 92369916657680) (lf 92369916657680)))) (node (node (node (lf 7158066364012550996100) (lf 1008919577168183374) (lf 1098976173398556722) (lf 7158066364012550996100)) (node (lf 12617859212) (lf 76972189679628) (lf 12617859212) (lf 12617859212)) (node (lf 6510288983) (lf 990907373118521426) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345000124) (lf 990899680093896772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1206980094371930116) (lf 92369445945368) (lf 1098986069003206724) (lf 1206980094371930116)) (node (lf 1515577) (lf 129752305074271) (lf 1515577) (lf 1515577)) (node (lf 9445746397716005191840) (lf 846751500763267080) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440925) (lf 134148203610148) (lf 3440925) (lf 3440925))) (node (node (lf 963870385950048390) (lf 131953073651758) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151800) (lf 891817740988891178) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 765688905688498188) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 129749620686884) (lf 3359063) (lf 3359063))) (node (node (lf 1826967) (lf 8265105228598277226574) (lf 1826967) (lf 1826967)) (node (lf 1062970471896088716) (lf 972885278027612228) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2023667) (lf 882796796362391590) (lf 2023667) (lf 2023667)) (node (lf 16107462680) (lf 101162049536048) (lf 16107462680) (lf 16107462680)))) (node (node (node (lf 2617319431) (lf 138554572824700) (lf 8707746009480191049784) (lf 2617319431)) (node (lf 855780147877691534) (lf 76972189941772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 1098997069152944216) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 120956211920976) (lf 2056415) (lf 2056415))) (node (node (lf 13892722831) (lf 963875879145439256) (lf 9003002008747719229510) (lf 13892722831)) (node (lf 103916399648923) (lf 122608163455012) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 882780299124572168) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 1062950674377408548) (lf 3162411) (lf 3162411))) (node (node (lf 12550627475) (lf 1008923975550238806) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 129757338239024) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 9002812825677532119052) (lf 16175177957) (lf 16175177957)) (node (lf 3539297) (lf 882796793409601574) (lf 3539297) (lf 3539297))) (node (node (lf 12953329821) (lf 1135039062123446362) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 122608834707526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753999134936) (lf 103364025614384) (lf 140753999134936) (lf 140753999134936)) (node (lf 131954482839580) (lf 108857020432432) (lf 131954482839580) (lf 131954482839580)))) (node (node (node (lf 1188963496839159814) (lf 1080949682139791376) (lf 8117540271112959230008) (lf 1188963496839159814)) (node (lf 133602945163411) (lf 105014501736486) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389402717) (lf 666609719791681544) (lf 8389402717) (lf 8389402717)) (node (lf 2105585) (lf 129752305074280) (lf 2105585) (lf 2105585))) (node (node (lf 82209907429036952849072140) (lf 837761900137103388) (lf 9003002015344788996178) (lf 82209907429036952849072140)) (node (lf 4362575901) (lf 118760074313764) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 1098953083654569992) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 990899676335603748) (lf 3408193) (lf 3408193))) (node (node (lf 121506572230805) (lf 1135039059170656302) (lf 121506572230805) (lf 121506572230805)) (node (lf 118760544960648) (lf 1062954527366152242) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911055) (lf 882782498147827724) (lf 16040911055) (lf 16040911055)) (node (lf 3482023) (lf 945849385739485226) (lf 3482023) (lf 3482023))) (node (node (lf 10847144907794593103878) (lf 891787499385962504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605361344659) (lf 111057050402890) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 97866467639346) (lf 16846315739) (lf 16846315739)) (node (lf 16107503779) (lf 118754235842608) (lf 16107503779) (lf 16107503779))))) (node (node (node (node (lf 1138821) (lf 131953878917178) (lf 882803390479368242) (lf 1138821)) (node (lf 10994736881380117200906) (lf 1098983321566609416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106587207) (lf 120952655151184) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067180221) (lf 103364025778236) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11476885643) (lf 8043708236831480463376) (lf 972880880585080892) (lf 11476885643)) (node (lf 31339772796967) (lf 14966489168) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 81372988112904) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 1098971775351734308) (lf 3293453) (lf 3293453))) (node (node (lf 10000416900) (lf 8043708243428550230044) (lf 10000416900) (lf 10000416900)) (node (lf 1564859) (lf 909832139229970470) (lf 1564859) (lf 1564859)) (node (lf 197919140266084) (lf 882782497342259212) (lf 197919140266084) (lf 197919140266084)) (node (lf 3342667) (lf 134148203872292) (lf 3342667) (lf 3342667))) (node (node (lf 86441664369572614215221262) (lf 8043708263219759530048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13624713357) (lf 1004423675799896124) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 108861583835172) (lf 16577880243) (lf 16577880243)) (node (lf 131954482741264) (lf 97861903990832) (lf 131954482741264) (lf 131954482741264)))) (node (node (node (lf 4630585349) (lf 1135020368882270286) (lf 9003001997752602951730) (lf 4630585349)) (node (lf 15839232140) (lf 1004403881369075724) (lf 15839232140) (lf 15839232140)) (node (lf 15101272279) (lf 1062964968028889170) (lf 15101272279) (lf 15101272279)) (node (lf 1056891) (lf 945864783331737670) (lf 1056891) (lf 1056891))) (node (node (lf 1155211) (lf 100066832859160) (lf 8117540277710028996676) (lf 1155211)) (node (lf 4362543129) (lf 134155385077876) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 990866690986606600) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 972875381952888868) (lf 3408159) (lf 3408159))) (node (node (lf 10330573028832560988168) (lf 131953610522678) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 122606955855914) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 828739301008605196) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 846767993437683750) (lf 3391835) (lf 3391835))) (node (node (lf 1318945) (lf 9298140911126400680014) (lf 1318945) (lf 1318945)) (node (lf 44535523106831) (lf 107764958167108) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880279) (lf 1062940781457539110) (lf 16577880279) (lf 16577880279)) (node (lf 107213659275292) (lf 103359462211632) (lf 107213659275292) (lf 107213659275292)))) (node (node (node (lf 10134560903) (lf 864770297587499024) (lf 891813888269008952) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 972854491702034444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 122610311299164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 972892978165776466) (lf 2023615) (lf 2023615))) (node (node (lf 13892706439) (lf 963883575726948376) (lf 990902975675990090) (lf 13892706439)) (node (lf 7010609527555859234970) (lf 108864469516324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 8117459179931387346952) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 909830483788398628) (lf 3359023) (lf 3359023))) (node (node (lf 14698373275) (lf 131956026441818) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 882810542271004722) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484325) (lf 7748461250260765179916) (lf 16980484325) (lf 16980484325)) (node (lf 3342691) (lf 945847186716491814) (lf 3342691) (lf 3342691))) (node (node (lf 15101075617) (lf 1004379691844468744) (lf 15101075617) (lf 15101075617)) (node (lf 184723389923344) (lf 1004421477447696454) (lf 184723389923344) (lf 184723389923344)) (node (lf 140753998905528) (lf 9932767280) (lf 140753998905528) (lf 140753998905528)) (node (lf 107214062026798) (lf 1098987168514752560) (lf 107214062026798) (lf 107214062026798)))) (node (node (node (lf 9731907717) (lf 963862688898400272) (lf 9003002001051137835064) (lf 9731907717)) (node (lf 1089971177395601554) (lf 12819005488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12839492374438441861148) (lf 6936606350433440595976) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17248952513) (lf 846767993437601828) (lf 17248952513) (lf 17248952513))) (node (node (lf 87970662154376) (lf 1008898685977493532) (lf 1098999263142936668) (lf 87970662154376)) (node (lf 12953559227) (lf 122610311200804) (lf 12953559227) (lf 12953559227)) (node (lf 16443547845) (lf 828743704692326412) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 909835981346619428) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 8265105215404137693238) (lf 121506840682645) (lf 121506840682645)) (node (lf 14497120392) (lf 891817741928415288) (lf 14497120392) (lf 14497120392)) (node (lf 140753663541484) (lf 8117459182130410602508) (lf 140753663541484) (lf 140753663541484)) (node (lf 3219847) (lf 6936777505910978658346) (lf 3219847) (lf 3219847))) (node (node (lf 127005338443943) (lf 1004413776705437704) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089990970752647314) (lf 972888583004946506) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9298289549712696230074) (lf 97866467835954) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 878301994572759086) (lf 1098999263142838320) (lf 878301994572759086) (lf 878301994572759086))))) (node (node (node (node (lf 1138823) (lf 927848738507571264) (lf 891810589734125618) (lf 1138823)) (node (lf 12550758539) (lf 122605479755788) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748167) (lf 14966128720) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653533) (lf 103364025974844) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1155085) (lf 1080981567977472016) (lf 1062952873401057340) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 118757188690008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 801715503818375176) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 107756703318052) (lf 3457297) (lf 3457297))) (node (node (lf 3691192343) (lf 8265105201110486532124) (lf 3691192343) (lf 3691192343)) (node (lf 70922862534705) (lf 1004423674323501094) (lf 70922862534705) (lf 70922862534705)) (node (lf 8255283307) (lf 945832893064970252) (lf 8255283307) (lf 8255283307)) (node (lf 3211601) (lf 1062964968028782628) (lf 3211601) (lf 3211601))) (node (node (lf 1564833) (lf 1080981571198697536) (lf 1564833) (lf 1564833)) (node (lf 15906611397) (lf 1004411581708681284) (lf 15906611397) (lf 15906611397)) (node (lf 9224480056519836713138) (lf 118757188632612) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 13087604760) (lf 846777889042399280) (lf 13087604760) (lf 13087604760)))) (node (node (node (lf 9463472261) (lf 131955758227542) (lf 7231970454783723536440) (lf 9463472261)) (node (lf 61026184060967) (lf 1004410478438940684) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794139) (lf 990910678095855704) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 111060607172682) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1155205) (lf 123156577386520) (lf 1098986069003403332) (lf 1155205)) (node (lf 12953526441) (lf 122606955348004) (lf 12953526441) (lf 12953526441)) (node (lf 1892581) (lf 801715507442368520) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 882806686598234148) (lf 3178789) (lf 3178789))) (node (node (lf 1946378259) (lf 131953878958138) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 122608700391472) (lf 1614019) (lf 1614019)) (node (lf 200118431989860) (lf 972854491231944716) (lf 200118431989860) (lf 200118431989860)) (node (lf 3342685) (lf 6936777503711955402790) (lf 3342685) (lf 3342685))) (node (node (lf 6509830173) (lf 8265123247394833252438) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 1062957271447494724) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 846770198366617642) (lf 16577650871) (lf 16577650871)) (node (lf 878304192388087836) (lf 891820483057057840) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 13355835527) (lf 131951059206160) (lf 909828286778523704) (lf 13355835527)) (node (lf 167130062790672) (lf 105012756545548) (lf 167130062790672) (lf 167130062790672)) (node (lf 9224371956382669815962) (lf 1099000919389798492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 1098993767732379730) (lf 2105473) (lf 2105473))) (node (node (lf 26939175854093) (lf 131955757334552) (lf 1062968266563715152) (lf 26939175854093)) (node (lf 9224227823600260169882) (lf 111057050353700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 990866690986868744) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 103361072824356) (lf 3162419) (lf 3162419))) (node (node (lf 51131384569869) (lf 1080963977804431406) (lf 51131384569869) (lf 51131384569869)) (node (lf 15503909063) (lf 1004411580500721714) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 8117540261217354580006) (lf 3309929) (lf 3309929))) (node (node (lf 352291) (lf 860280996443275272) (lf 352291) (lf 352291)) (node (lf 6107619411) (lf 108858631249990) (lf 6107619411) (lf 6107619411)) (node (lf 8389615723) (lf 9932963888) (lf 8389615723) (lf 8389615723)) (node (lf 107214867333178) (lf 1098989367538040880) (lf 107214867333178) (lf 107214867333178)))) (node (node (node (lf 1138699) (lf 1080959577744588816) (lf 7969876248729490063420) (lf 1138699)) (node (lf 3825623077) (lf 105015709696056) (lf 3825623077) (lf 3825623077)) (node (lf 14832853149) (lf 9002641686692668473352) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 972868784883023908) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 6863008536317934354460) (lf 10403094675) (lf 10403094675)) (node (lf 16980091067) (lf 129755190755364) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 909808497985142796) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 990900775847247908) (lf 3293509) (lf 3293509))) (node (node (lf 121508719730837) (lf 1080987068085829686) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328513094792527882) (lf 1004423675531460664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17181843694) (lf 1098955282677628940) (lf 17181843694) (lf 17181843694)) (node (lf 3506557) (lf 882798990822244394) (lf 3506557) (lf 3506557))) (node (node (lf 127005875364007) (lf 1004418174752014344) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852466259) (lf 1004423676739420234) (lf 7852466259) (lf 7852466259)) (node (lf 68727329235005) (lf 882806691967041592) (lf 68727329235005) (lf 68727329235005)) (node (lf 864791194952532022) (lf 6936804531906789441586) (lf 864791194952532022) (lf 864791194952532022))))) (node (node (node (node (lf 1204363) (lf 131954281570368) (lf 972875381953134642) (lf 1204363)) (node (lf 12684976269) (lf 860278797688422412) (lf 12684976269) (lf 12684976269)) (node (lf 9076798002144061571222) (lf 134155384815696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 909834886801080388) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9887580933094851559428) (lf 9298140877041540218896) (lf 9002920942854914785348) (lf 9887580933094851559428)) (node (lf 9076653869361651925158) (lf 122610311659612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 74773770305544) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424537) (lf 118753161773092) (lf 3424537) (lf 3424537))) (node (node (lf 14429642899) (lf 1080987066340999196) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268019740704) (lf 860285396771553322) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 1062926485121433612) (lf 16040960235) (lf 16040960235)) (node (lf 3162451) (lf 1062968266563715108) (lf 3162451) (lf 3162451))) (node (node (lf 1564827) (lf 1080987068756918336) (lf 1564827) (lf 1564827)) (node (lf 129757137682628) (lf 107758515519556) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980549861) (lf 134150351650852) (lf 16980549861) (lf 16980549861)) (node (lf 113262784528408) (lf 101160438923312) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 13221601413) (lf 131956429054048) (lf 9002857885863061717048) (lf 13221601413)) (node (lf 96218744414351) (lf 909832137485139980) (lf 96218744414351) (lf 96218744414351)) (node (lf 104575551798932480008470554) (lf 122610042863704) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105567) (lf 1062960572666839114) (lf 2105567) (lf 2105567))) (node (node (lf 5301985295) (lf 131953609588760) (lf 972886377069412422) (lf 5301985295)) (node (lf 32439015923739) (lf 122607492284452) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 7969822176946659196936) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 945857082320945188) (lf 3326245) (lf 3326245))) (node (node (lf 10537361555) (lf 131954281611328) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 12818448432) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 6936777489418304241676) (lf 16175177963) (lf 16175177963)) (node (lf 3440993) (lf 828753596270444582) (lf 3440993) (lf 3440993))) (node (node (lf 4362346513) (lf 9298167937122211463254) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998051014) (lf 909835989198389318) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248985305) (lf 1062942980480794666) (lf 17248985305) (lf 17248985305)) (node (lf 981891931620196380) (lf 990899676335603760) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 7305658333200028598407) (lf 7084252365015470014480) (lf 990893079265935416) (lf 7305658333200028598407)) (node (lf 7718002739) (lf 1062972117002059788) (lf 7718002739) (lf 7718002739)) (node (lf 53332555816989) (lf 134153237332072) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105597) (lf 1098997066267263064) (lf 2105597) (lf 2105597))) (node (node (lf 44531361882121) (lf 131956428505112) (lf 134148204068944) (lf 44531361882121)) (node (lf 68723839311931) (lf 14965932068) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 9002983960264349253640) (lf 7852630117) (lf 7852630117)) (node (lf 3440955) (lf 909834881834975268) (lf 3440955) (lf 3440955))) (node (node (lf 85837127663781805736280076) (lf 8265069182209072152622) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277897) (lf 972882534818578482) (lf 13356277897) (lf 13356277897)) (node (lf 16175194319) (lf 8117414146134136815628) (lf 16175194319) (lf 16175194319)) (node (lf 3244397) (lf 828755793683021866) (lf 3244397) (lf 3244397))) (node (node (lf 1466531) (lf 860288693024784392) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 1062972120894373958) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 846774596413128754) (lf 16980599027) (lf 16980599027)) (node (lf 119858043052122) (lf 6979977264) (lf 119858043052122) (lf 119858043052122)))) (node (node (node (lf 5033271307) (lf 8264979093723850162192) (lf 891816085681651772) (lf 5033271307)) (node (lf 7852154917) (lf 107764958527556) (lf 7852154917) (lf 7852154917)) (node (lf 139103322218653) (lf 828743704423890952) (lf 139103322218653) (lf 139103322218653)) (node (lf 3318163) (lf 93461709930532) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 7896044218846057807900) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472861) (lf 860280998456541222) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911015) (lf 990873291277959180) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 972888576092618788) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615939724) (lf 1080969476167958586) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893197963) (lf 882808887433527356) (lf 13893197963) (lf 13893197963)) (node (lf 7852679251) (lf 1062926485121990668) (lf 7852679251) (lf 7852679251)) (node (lf 3506559) (lf 8117477213021594533930) (lf 3506559) (lf 3506559))) (node (node (lf 8486322024707295297670) (lf 990866691188293640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241853509) (lf 1062960569982378058) (lf 6241853509) (lf 6241853509)) (node (lf 114852675792889672658288700) (lf 972878684514615352) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 131953610481718) (lf 7231970451485188653106) (lf 131953610481718) (lf 131953610481718)))))))
set_option maxRecDepth 524288 in
private def p28371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x460a1f8c59507e144c60ef9130a29f0c1c8ab51078662453a23cc479220d09261898248849f0c4c12743c7892a0f1a227c491089d0e2619d8388a1ff077c87f43c1892a0f021dfc495077d0f1624a83c4853f0c4414f42a386220a8a152c31105490fa619e83e885af0c3c16b42d1861e0b42167c30f059d07f60ed81fc83ff076c0ff426b83be09aa137c1df04dd0fae19e83ea83f3076c0fc44238926108a210c4930841107e249841e853b0c4414e42a186220a82837c0c920dd0bc618782f084e7077c139426d83be09b2138c1df04e108760ee821c86b70ce41ad43ef867a0fba20dc49308351076249841c864f0c341934329861a0ca2192c30d0649129e24784a688af124422b44538922114a228c49108a111562488454894b123c25244a3891e128a254c48f0951475e19c91d6a35f0cf48d742ff838e0bfa897c493225d45460ef9150a26b0c4489a51e1825a477e39f869f8ed61a7a125c1f903fa13fc12546af8d5e063a8eec041021136c610882ce9b5736ac6d851db838e0caa1b5c05106d5476632a82450359475e02e850506b5475606680c9004d474e262801d03f54746243865d0939156e2ad856ea39f473c1fb84031c45473e72783fd1c490fb619e83ec9b5736ac1fe8da6a24f0c4c0629126a39b04e40ae51cb8e8e0574355c6ef0d55110609e85dd07ae11028e4c5e505a115768d38d8c8943121c250455b8aba156c26951c7827e009a8e2c487036e11a424e51c3932e0f5c4cd51c180a200e403a51bf8c76190c31143ed8b2a0fb2055c141015605ea8dec4930b660d5c21043ed820a0fb221fc13b07ae10fa8ddc33b0a5e134a169c30f05a51b3637186cca37303ec1f751b7802a007403a51b5803201d28d9d1b307f20fcc77251b39e220ffc77151b180a207f28d7c49109260fa2281c50309fe19528d6c21105a146ae19e80fb07d946a62f282d2a34f36541fc8d98a2ab19848aa51a5867a0fb28d1c7570d0f1ce434351a19f9e3f5c1d68fe2a33f02ec11e42d5861e0b528cec30f0bca0b528cdc14302fd46660e280b101d90936189824ca32f0c340e38324994b3294107519589b6143a8c9c2490acb15a42b284d2841f075c03e820e865b19c41964ca58d8e1a22636cc6d194a037c6974c6d81c2038c63651918c8618e42e7518f861e161c2c582d6a31b075c040820e8def1ce437b518b8982130c2f751058a0a44128c4c6710951461e3328628a30b19c40e7832aa307031407642ff85fe4606332832aa2ff196c18d517d83960caa8bdc32f09c20d028bcd1650cbe19528bbc339092a124c1ad44ab8ce212aa36bc081041903be3b686d681d703bc0ca80ea8957123c0e784aaa2eb45d427384e3217145d677584df1dd90fc608283f0852f0c2414b5159860a45628b9c02f068145c619c805701a20d6a8b7c299220945b6013910904ce0a828b5c6e50d9f1df43675169832e06a407451678ee61a928b2c5e10bbe134a8b1c5270ad907ee0ed81faa20b076c8825161861a19ac159832ca2bf0c34196511d892a034488e43c3867209341e1805d06b5457624381c322b2127c8adc6eb0e871d143a1515983860c7a8abc5dd027a0b028aac55b0ca9454e248830f0bda19528a8c595020a09ba0c1c5850b52134a0c0c1810322060a8a7c4fb00960d3a8a6c1e12297019435c86838ede1a0a8a4c5610ae9451e07c9145807a17460b9810886d701741b545cd8ba218ec2e651438ebe1aea8a0c12d227f1c9c3be869aa27b00ac06f80a0a277146429b51398a3614da89bc3410a761bd43afc7690ebd44d62db812505411c1e383876d0de144ce0ba810aa263164c2f68270a25f16dc092841ea25b1c1c3b68688a257157c2ba5129832a064c126864b0545449e2b0824c8227178c229410d82260044086453d891e12aa29cc53d095e14e22bcd11f021115ce2b9863d0af1449628c853aa247134c2b685870ca94486258850ca23f03dc07a81aca22b13dc88c86c18a1e4454360511d8ad60f0a316c313049518ae31586390c59401e0ef90068e1b001c001870ca23712541e147038e721c0a37dc76d0e0d19d633a86faa233001400084f703cd445e37d91158eda1d42363c76d0d8d444e37e8708a2230014001851b04191c8628d85191ee919ee33d8720a21f001c000875389ea0d3233cc6790ea51bf633c86fc8e1b14641bb46c98a761c1c3b6875a848f0c4c123467f8cfe1c32361c6c30ede1b22886c76d0d81442e27b850e8ecf03ec08846978ece1a5a091c11f0246009a884c121023a009a195c30d0655441e2f1814508a5441602e81fca20712441bd83c285e30bc40e3832a863b0c1418e50ff81f209ba837c6410c7a084c125500781f2162c1374ffd8326066c0bf4ec3832a06740bf4eaba0de0a1c76141e183a60782754cea91d563ff26b0d0ff1ac209d41408eac9ac3400413b8ed09a7f34fc686827f1ac13aae7558edb04ee401a754cea9050609d41408eb29f573eac14182811d4d3aae13c82851d55440641087f38fe609443c7503f9d2a09fc7c44ffda07e3aa67fe827d050e3aa27fecec904f63ff27d5ce93050e3eaa81fceb51fee09fc81f50ff9ff23af413d9038a1fb015402c81aca1f700f408850f987ea0ffc72850f7a1ee00ac0168ce8a1ef31e40188c66a1eb1344267806d00e2009a879c1c30635) (ReplayFast.packedGroup 6 0x4ace16f811b0b4a096c15482970ea61b6c37252b1806a36e2957c1dd03b60922442c1c3038222122c7c5930b1d4ab62ed8600a4c3009c8ea9260a55718b4126821503de134a917c0bf245d02360468083074502ce05981c502fd4aa60a785ed08a54a9e33485ca818703040618026a54b19a425351f98cc647e2160c1390bb60b02951c2f723391d960e78764a54316d415244a78392129a94fc1cd0a794a7617d832aa5330adc94c529b88d6057a94cc66b22bd260e2ed85d913054a5e0928422a43306f490c5295837a04c2949c1bb05d2196c157831aa52305141c08454a51f15ac06883c4a3e3032c8f8528d86be0812945c35f04114a260b6911ea50f492c1a0521d8602155405c822e8d5b050c8d441598276118c0ae40d98286487206bc139060e06cc06c815901ae037435686a78d3e04a206cc6a70d461a7c33e80d9025149ee93d814904d54a1602381e8a4df15ac9375283848e068c152527ba2a249ec13652818362057293fc5d90c0149f613f8cb2a4f7164c229519b81720bd48cd5279817205ea8a7c25b229d46b623381bd235949de07c826aa4eb049421051ad885a12748d685fea4e747541265271867a0cec228526f81a20932936c383029a1152934c37b24d149ae2cd8e64a4d318e431e8455033a446a92ac2b122be18ec31e92548d571aac0af52678d3e1ab2932c4db0681498e0ae86ab0bfd1a9623586a4a4c3084c316525f8dc21aa40ae525d833a115292dc67909694966216812ca4af025c115525583d609340d182a2a43f0bbc90f52538422473606891cca4a30284927c6910df1493637c8340a497143c924c6790de5491e21691d0a38f12541e281ad06aa471a922c351078948b6187922c8d6700e43598026a48700e43598074a48346b424e523f86aa0f0291bc1b7085a48dc8e251e38386478a91dc217247548f6395873e8cc319b48ae454b8cc2152c8a4521fa44208441958191032a487a0fac1f52477098c013521d842246720a0c139243904fe09f8141004d48e6299822ea43b0b9490e51818396460291bd1df026548d631d86430c5148ce3488762a46316bc32a522f8ab20ec2916c5e905a6163e2c78654a457143c914c6790d71489e375874309414896175865b0639488e2358659093d488610886390c7a0b540ce9206a43f481c32282d4a43b176c161521b8e9a1b9a23fc66308fd47d60a291f4a43312848ef8130a42f19e43ae521586361a840985213a2120a8a908c0bf0765483e2f68456826f04dc0ae520d8b4a482e08d84148d33094405d831d0d32039a904c5e9028e09a416b5207842218b2902c72d0d451abe8b386aea40715342b9520187120e8a355c6ab0ef147fe03980eaa3fb03148cc51fb80a207ea23fc1c908fe12a28fcc47b095147de0a28454888704ec23285d9088547d61bd8454a287450c29d51f3816607148f451f186fe02528f7c37b22391b360e486cca3db053c2f68454a3d70d441e2864b084147a606380eca3cf0c4c24a911d0caa0df42c284d28d331a6437551e5818a18b28f1c65d063a47668ad849e8d431a8437551cd8ad618b211ec559047946b63a6873c865b0c34196519f816605f2366c47d09511ad636686b4a327046409646b3809a013c0d6400b80161aca31bc18f0c6d46262af83c4802f005c03a517f86a210828b9ce9709ca3a9a8b6c3fd1b9145762a69148a2ab15841245137820a16541385129801a006408850f38bfe137c30043c386260f0a6d8c31323b11dfe188916c8efb0cbc89b424b83b6092a3bdc31323251dce016914c8ee3473c716443f891210fa3b7c30522b91db61878db08883122422045e18bc245523b5c30b233d1da618991ac8ecb123c8c44753860a45fa3a7c32f22e51b5e28e86d68e8b065c894473986621d4a398c4dd03c10c7e182831e84770c2c11d420d83ae083224fc487093d0d261988348869f0cc41a741e983aa07a20f3c1d503cd08f6185823c86ef0ccc1bb426183b20982377c30521e50c6e182831a86330c1418c4341865e0d021a5c33106950d36198834c87bf0cd41ef44438912110a1d8c48d07611ac637786b08ddb1bbc376418f8e8a063a354c7450d511c4e3a287128dc71d1439846998e8a1a62350c7450d411b5637186d48d7f1b8c35f46918dc61a42005c73900151c6e39c871a8d1f1ce434747258ed61c9236cc76b0db11cae3b5872a8e9b1dcc3b8472f8ee61cba391c7730e451d2e3be874a8cfb1df433e472d8efa1cb2393c77d0e4d1c463be87108dbb1df436e46db8efa1b6a39ac7650e691c663b487188e171da438546d38ed21b4a346c7690d191c5e3b787168da31dbc36847498eda1d22339c76d0ce51c7e3b6871e8c6f1dfc31b474b8ef618da25ac74b09691d263a484b48d6b1d3c25a46b38e9a12d20c7c6b3031d1ac635a818e8d5b1ac40c7467d8d5a063a005c67d001519de33b800a8ce719cc00546a5836e121c24f873d0ee61a948e642c1860e0b02161c3070585111624484448827122c20944118916104220ac48b08290ed624683b4876712341d9437586660dd21bcc33306f10dce1998372893b121c24e449b890e126a8e8c1c323a1472618791c882271244089432d839e0cb28d8c1db236146ee0ee91baa3530c3c8d451b9867a46e28b7c50522dd456632e9158a31b14748c651578396)) (q (ReplayFast.packedGroup 6 0xc0a514ca291579287e55e8a1f145309d45624a1f943e288e5708a63141300f45044a1f87fa0fe457d861f15d9283e5708aed01f644ca504c1730ecd280e88681e693e3007c13549d9861e0c4493b89d916320c3c1888a9107fa2c0455549d9861e0c4493b8a7e813b27c450184dd144602744b0c02d15690276507896113e2280c26e8a1f13b200c4504809d25fe0e6c5144a0992c2287c188831316ce282455280511776130c0ff49d99406288c4ec89f09447258450f92e11445283e4b08a1f141e4bc4522851b147d29165018961143e4b844f28a22947f4bfc58f4a0f92c2287c9708a0f14474bfc5aa4a0f92c2280c50f89e50a324bfc5ac49df8092295a4b0c9f113be280c26e81e10d7219e45b48a0f12c20e3c1cd89df13e2280c26e8a1f25c22f6c5df8519159d25864ef89f11406137450f92e112c2078451186bb0ebe2c1c28d8519164e4bc45df4a3989ba2ac24b0c961143e4b845ed8a2393be27c450189d989ba2ad24ebc67916d125865078a1f25c2194c0d48641032e0c4c186838d078a03b42bb89d71472291451f92e5144a0eb44c8825112c1275e4ef89f11406137450f89d700c24bd40f086b90cf2144450149d78ca6190450785770352065c076838d13be27c450184dd143e4b84187831313b22cfc0f086bd0d1e4bdc05089d700ee4c024ebc9df13e2280c26e8a1f25c2288c59389d71652012406f914c941f277c4f88a0309ba287c9708a0f17262ad627a8ab1a4560782507c9df13e2280c26e81e113e2280c26e92d493bf27c40168035143e4b8413b827f1562277c50785c306d92ac650f86410c9e317c9608b6c94af0eb41a64a03943e280c62f8b7913e209dc5b14a03943e4b845018ab518b20e6c1b44a039406295c55a8c59156212bc5ea4ab194ae2ad462c8a03143e2e3428a8ab1165a14745fc838d01392ac64f8802d061e0c4c10e80771686037455881e097ab287c9708bd5009212b4927838d18262fe41d6807f26220d325c6cab518b2295c4f88a03005a078450f92e117aa1adc35e86fb0dee2e345d7838d18262fe41d6807f06ed2e364f8802d06812bde01681e0956b2ad44f884e3140600b4567d2dd03c12ad628d8519165a4bc45fc49f195e227c4567851b0a322ad2567ca1f13e24b844f28ace95b70eb43869113221d27c64f88a1f25c22bc45678af709ea2e3498a839509b62b5456d83ad221e4c4e33a92e38ea214325c6c9f115ee287c9708acf0ca606a43208197143200cc9898ac893e32e3497189f1262b2b241cd8af693e34b8c5c68a1f25c22bc45678ac9071e27c2341c68b0d060192971d31515ee08ac5788a1f25c22b3c97889f195aa27ae28c89e589ae13d428692170a6d27660d48653078a27944ec89f113d603849715315971a287c9708653035219040cb8acf15922864989c38d078a2b6c56a83ad1572224e2bb80ed01c2224a988d11306ed2e3619f8a1f249e2bc41a086f30cf22e32987c58923491df62f9877ca61b0c3c1899304956b2ad49788ad4a6171624269530980fa01fc59192f117314c1611782272603149410e52fba5aa07825b1d2ff16c5493e92784dd09b62b22927cbaf09d22bc25f0c6790a152eee187831101f209ca5c6d2e1159e2da627a850c93a3111c1f4409da5fe02745648b4f260209ec5dd8b7d14fe13ac30e9308813b4bfc04e8abd13a22bec13e8a63158a2e343108b68971b0c3c186830302ee2da62028aec93a3027497f8abd13a22b0453184eb0b862b9c984861b07fe2bb2535c58923552746187830d04f209d457d8a63158a1874181815302e6088450c8ab500660d049278afe813b4b8401a930525f609ec13b8be109d62e345b48221044a078435e86b90d1e19e404e89d118be2de49648b6e93a34c244e8409d861e0c341818153261228545358a6f01ba01f404e530986220c4c2d084c303fe2e1e0068019021d2da65b485c317160fd42d08589170d2e3630e861b16d22e342e183ff1715317e10092b897c300d49708be118be4c1e27a9286a60718742d052fba5fe4b8497d8b63006a4c0a982c03525fe4b8413f8b5516c64c0e0f086b90cf24b22980cac904fe2d3a97fc30f06220c4c97ec26d04d6130c00c81fea5f70c3c1888b5516022f8297cc1110602168297bc07d01414bd69708311062613cc27a81ff00a22792979c4c103fd4bc6187831325df14bc049821ca5db14741bb4b3f81ba037c59f52eb891a02fc0c752e98dfa19da973c6750e714b9632986410aee06a41e28a39147e4b8e1d68892a5c30c4418992df8a0a01740ff52dd8d764b6e3af8536a57f01fc95f434989ea0d2296cc07f01494afe35e868f01492c661878311020a16541394ab1961e028250fca1f15612c1e26b85369603162c1364aff80fa0292533c4d70a25287e95f8b0104f6299c5838b1909ba04340b98a1f0062078457f8b0f8d1a1aea57fc30f0626054c0b98a1f014a01dc03e807f15fe2c3c297821ca5af446c1ad52d58d7a1bdc1a052d382ea43ea968c5890c361682967c6b90cf21aec3af84dd259b448429b52cb89ea01241a752c989ea4652963c41723554b1601c92c381f6043a960c3630b9d4afe187831124ee299a95ec58923714aee32083110c9e0c3415c85c8a5730c4418981f980a207e295bc2e90ea54ad618385db0e9549e60ca819d24f1) (ReplayFast.packedGroup 6 0x475c5f248958a92315c5df8c2917ee025c0d58199112a2eac60883f718760d8c1ae80e913c1225604b833f0741218e249849509ee13d458b91d717a515262a486848d1b1a449264685812e0e822a4cbbb012e123c2498495074a25cc4ba8549187630a460886850d1a0d7c5e9840f075a269a346cc11012e06ac2478493033212440748a0101be226c1eb88948d0b304461d80970356124c0cc842d084e1a145e9835f01d2280406f88508d0b124c24a83ad119d15265dd8549184a302424c8c0900fe025c0d58493033212544fe83ad1792475c1af8b1301d227dc023802b01be0194431868508c61a3404f49fd891e06640d08491092a26ac2318461122226cc30e817e8a93123c248849508720fcc6068a0701be27f41af8bcf075a26ac23389af0a9226b2503cc0d00fe025c0d5848f0332124424a886301d20d7c5e78aeb075a00c44d5837508d21c3c348809e90c7123c248886308d2226a4bacbed17e60fcc5fb4973812e0e945dd81ab03320d8c074897517da2fdc5f489ef12e6037c247849307ae116c44a4975812e06ac0cc836301d20d745dd8975185230444f0ca0110c22f4a4bac097035606641b180e906ba2eec247849512e610e460489f71792037c1d6845b112125ce04b81ab03320d8c07481a112ea218c4b9817f140d25d6247849108d211b42aa89c492e70d8c27781a7091e1934248861d0b42170c2c582a112ea23644b982ab16e6037c4f049758922125423389af11ba25d41e482ab16e5218e247819903421244431889b02fe119c30e889e940f123c248891908ce155448e485381f209c2341c299200d1a0660b8681187e318c5dd8c2d0d060fcc627468390a61a0461f8c6315ea2ecc5dd8c2d092612541cc8a5b07162ff4551810d02a62cbc5ec91d706be2c6c50380470056037c3418b26965f103c1d6848f0926125421689a68d03318c57a8bb3177630b40d5819906c60d745038c1717b21a0462783990716296c0748bfd10c3037c1d6931a8d032bd45d98c6306ba2f6460b868117222eec61686470c7e1164430839b071e31743148bfd0bf20eb496a486188b22bd45d98c1718c60d8c503868117222eec61681ab092606640d0849114b605fc07480df02ae21841eb88628d03318c57a8bb3177630b419a8b79189e2a8c020810f021a03c407c817316ca296c0ec8b7b140e00ac9908c3f06ba305c5ec80df00920194340867300fe01f4597532196f2313c6318bbb07e630b25bdcaf51766318c5dd8c2d06c60fcc61f4b7998c6123c248861f090605dc5514af598c62eec616848f09220fe45518c4f15ea2e4430f8b7895eb2bd46318bbb185a0fd461f85c305022dea597cb2f17f94c7e02584fb06994b562488495135e10e41c78bfc98c74b546318bb2a63b124c24883eb235e0064261917698c72a8c63181ab03322efc61683fb07ee313c61f839906ba0d8c52d8c1701d22f6450380df26360eb41c58bfca637124c2488495111a0f5c44752d5a5aa318a597d2d1165d4c660bb810ca62f054c0865315823206f4215865925ff478424e52f580a645da96ac3fd25aa2a8a972c0df075a223a968c491092a493e049852f071144ce07c8c598b1609c246dc61f090523462f8848290a7316461f91330356066424892e5185a4b4452d88db17fa23445ec8361182e03a450380df07ae214a46dd13325ca30b492786510c7e12441c8856f07ae236a468d13325ca30b446883ad182d2346248849507ae2342968c48f0922493c96885f1090605d455152e5977e2a8a62cd2e518b244cc1eb848f0922109c46c52e5884a18fc32685c6a5ab2efc61652d1954644cc2488bbf185a4b441eb88dca5a3493c240810ca49f493c6278467189e123c248846111b1493e627848f0922493c46e845b11c1493e551810d0602493a960c041021d493e0cc81a117222a8c927817f007a2bd413d8b65252f03e4087524f821a2a8a8a6c58b0b4144ce5fc91138926235a62fc6510c7e15c262ccbbb1859304e249849113712fe6328863f0aed2f6e90d85fe97ab08cc0f34a3d947a296a5dfc49309222e4a5ddc589235d2e4e07d83ea971b0cf41f84b7982ee120a51ecb8d09b60d04379867916f1288651e91d714412e3601a8a1c96f3136c2498495259228f48eb910b14412db632c860496cf17b40a782d496c7076c1014b598096079a5aac0e101412cfe63e827f18f12cb628c92dc9653178c2274ab589ae2ad2593c0df014d2c7e03f80a096330b141384aed80fe2bb257dc4f500920d32576c51906ed277e27a89de841f146c1074ae1853207f2562c5e50c492af627b928495570a641374a9b8b6e4a5a548c35b00a60dba53fc07f0a321b241bb4a7b806200b46384a77842e052c1674a7389d200d40f04a23861e0c340bb8a7a942b111c8dc417994fe288c50789d9142a29cc53b8a9b04fe05e45554a77880a0ffc5558a950b8609dc53b4179861e0c340bc8a7b8c3e0c0a511ca2314f5298e27585a09447283c4ec8a2294af276413d8b4e948b13a401a8340944709ec5394a1f8a3614ea50cc4eb25a1283e53189d91592286450f8a23158a2b0455e827d15f6170c573803d07ea0ffc5074a2393b22b2450f8ac114462862514c1730219288e5148a22947f03ec87d4a2987ea0ff457385c315f5287e50c830f061a287c5148a6302e6))) (q (q (ReplayFast.packedGroup 6 0xa143424863961a08040288ae0887b13d427b8a9912e62eec43189e907ea10f254cc4f509ee0fdc54c89e890c713d427b8bbb13d20fcc00388630732288254ccbbf07e12a4e5ab91d7160527a624984951626475c5e449d5892612544f491d713a92a2e249849523ae45145844a6d892612545b891d7160928f651e84f312e629b4545897294db124c24a91d714da2b4a545cab304fe2c0a536c27f16ad28862498495144128f61f880f9142e28f2534c0b9021128f61f88007147a4b0451b4a17807a043a342c493092a1a12279c3f1000e2efc2798ae5143a0e6c1ce8acd07f22bba323c4eb260513ce1f884f30c8e0e7450b8b7704ee0a045b09147171d285e1cd839d17562efc61485c307ea30ea323c00714d229522bfcbbf0b862dd413b828116ba451c5c444f3800e285c2bf83f115161a0426e8493092a0d941b783391522014c26384f30c8e08945368b8104f62d4a323c03d0c8e068407c9133004e021c2e882d49517285c1f880070afe00f42e1810d021e05cc07c8a83950609dc1408b4c95072dac13d8b4a942f0fc45df800700820e6c5258a170b8628bc087827701f228aa532c467135d285e1f98a508aff28f451b43f1800e1a0450b83f114ca13742bf8aa907362a0c536c03506821bcc33c877c941b0a64136477d89ba14322bfc68114ca13740038a1714da2834557857f15160e3c1c98a83153e00d43be457f94ca074c506868109ba29b41f88aaf0afe0ccc5f084b4950f124424a8089071129b628c851b15164b445364a0d950e2832547c49907a52a1e2998a65000e285c34086510c7e123c248849514ea2a0c1cc8a9f071e2a2c21c856f151e26b44e183ad09322a1c1ae8a9894eb13742c0c03525f515fe24984910afe16045498b8d14e92a8e548836494e3492c3a74a69947a0e5c51b4a5b81720432509c2af025a0f76350831a87b7300421c8c3083b30f744914007800e4b441ed81d9071a296c5098ab694b700cc5664a1395be0e343408acd24ca1be434892f701c22aea506cbbb152527f6924919493b7146c4f2489d803e044244ac01f001e043a1edc00725a20f6c92b43dd938e117c4e443db80621a0426e83db0df20d041ee43db8922001c24a85230712007c03b800f07b600c434880a502a6042453843dd800e0e3459b83db80621a0426e8007092212543b086bd0d1e1bdc0ec8523071a0e241a0807716aa2e820ecc00725a2495a003c68103b20f74003803107b622543b086bd0d1e2274600807f0142038460d48d182a6029244ec68109ba00c43b086b90cf222444fe850c912b07641ee800707b600c434084dd167a2d1c3b088918a3201fc46843db872e00c434084dd177e1d8435e86f717f20d041ed486181f204223b0c0310e61001e0ec83dd0ec200cc0038bf9177e0e5c1edcba5166e025c0d58199174203b40708890800f1a04328863f0ae200ac0198bbf10c2001c5f68ba513ee0d7c5e48adb1811001e44a84d70066001c0018005173a10f428c85370eb61bec3a483db06f1225644a81990356025c07684d70056146444e89f506be14dc5e3854989ea152244ec02b15b6224407089db06be2ce2448c49309222272430cc01177228344488c1a8ec31d844308af8940f0d8c1d1486183b20f741cb8861159a2efc1fe8ae491b70eb498f4861957607643b08af90d02281c46d88611809236e46d8a07872e2b3246dc07f0d02136c4308c1f06820384928486189b61a34430476187ba1d8456c4895967a025c0d58493033212445f480ed01c222723b0c533177e1d82449c3ad0eb61bec57647618d02135c328863f15be15bc89d889511261d6c3b086fb0dee2bb41a083ad159a0d7c56948d1891e124435e86bb0d1e1d7c052853b02a62342467c039236a043a44ec89d07ae225a44ac07f09ae44ec919913c9127135c247849313de27dc4fa807f0a3244ec3ad87610df61a3c5768379163e0f241eb89bc91232efc6188493092a0d7c1b18bdf188a2cbc1d6840f119d223e0bb848f0922236a430c48f0922186c2418153014a01fc56c468589ee13d433bcab323ae2b4a18fc1c30cba0c7c8ad91d087bb2a2c1ee8a8f075a2a3c04b8651035618fc0cc8495112629c22a4cbe10eb90f7654581d90d022a1c2a4867715060f741cb8aa887bb125424991d714d20d7c4e9804700564c7454981d500fe0ccc1f884d70a324b8c33983dd0e9115265438549150619de340803309b60fc4943454986be274c04b8651035618fc0cc8491072e2a3c074856f01be22720ecc5490d0a2a7c5458aaf03b2101454143f18926125427b84f514d2475c54341d9955e1a040ec8401153107660ec8a9308722a3c04b81ab0332124424a835d06c62a1c4e980e925c9076619b807f0666124c24883f114ea46bc1f581d9098603c400c836322ee274c5438a8f00560eb402486770dfa2bea342c549012e06ac24781990922125444a8685177e281c52d835d06c603a44308c09179227dc1d680df1122116c44748618a9222543428a0714b60fec60f8097035606641ae836317ca03a44308a1294b72efc52d83f3080230d252dcc4b07f63092503cbbf17da0fec60249fd8926125427b84f51622475c5e149e18d361c9c20a443d8926125427b84f51616475c5cb443b887a10ec31b49758926125458a91d7179d25ce2498495163a) (ReplayFast.packedGroup 6 0x2d6436186d69743053c0a383ee973b00b457080492295280e50186b6972f2e4429d45378a3614dc5c8c75b0ec61b1c35f911103c12d6627d8b5896bb04045ae46d18da21ae40f04b8f836a0bac3a94b3f8062061497b46ab838a03b20c3c0310146061658781e082c704ec355927e82c32cfc649413382c206140b1412f8266061c0974b898316057222fc65908bd2e0e8eb9171048d26b64a488f1135a253a5c0c45709052dee04983a292530aac4944b79917224fc156892e96ef06ec90a4b75a26e0a925b9c8b9085a25425b8c4750c452dae0a782d696cb01740fd4b6193220f244cf49718232045c4b84b5d858e09c25abc99b08c2268a5aac91f0d4a27225a9c0e11a3113c62e184f0969b014402782a49697345406e8c9a84f33c3c13c8eac83cf1b0c0f34b478d8a1c0c8834b3783862cda59ec675069d12868f084a0882b450420a4b39a3a2456c3774b378cba489c3774065a3460192597c1cb22bd029e27b8b168147029c00180a2964f03141234b1d848215b258dc4f70a1a1d443ab910d0dee44641a043c3a2e20f0a58bc4db250d2c5695792609627159495541f583be07d23bfc4cf0efd2abe2d78aae8ed706fc3b54b1189c644ea586c03115692c2e0198340961300ac5934b0589ae1432581c1b725352bee32c91ac8d3306fc34c46a588da49aa22fc2e30d490f6e22f83da95f300c40f04af589ae2da2575c4d722752b9618592ea887f118c21f41f1824207c2570c02d0e6129ee01a8a7a85830b9416040d985ee036256fc47725212b660da922495a706dc9114acd88ee47d236bc1d70dad1bbe32e86ee958f031c8c44479892211e2561c191033a03b255fc4f509ee3d32409cabf1586204c16e87c895870b7c17587b4957f201441182e50f712aee26d874e956f01f428d820c956705dc0884aaf89a2133c091802706b21082554c45b248d2a7e1bf80cb07812a662db92749527071c94e4a8b84222d9a543c087010618b2541c39b01d529c60a2845294db0e241cf4a5f8336064c0be4a518a4e0e22525c057035907c60f882a2876b02fc2ac83b49493292452580df01c634da525cc7301c232b2524cfdb19aa03746b94a439bd609ec6cb476b84a20c648b5876a947b13dc0f34a379c9a09fc6f34a2f9bc609fc71a4a219bde09fc73449f78b1e09c24fac495018e06b24f7c1bb02591e8e0ed83390a0a45923d0c7a10f46134a4f4c1b5037e06ec42449d5885a11a472c49ad87ae118c728497584b60a22448c2fd2301158e2b184d2911f11c41bd9269095206440ca84550c8a446a3b7c65d0edd18fe32f85c689e70734076443d838e0ca21edc13b036e057a1ecc3db0c7e0f640038a5087b318fc5dd857f111e0f6431f843d081e001c2798a5518be0e2c5218a49165e444a447c3f312ea18fe21e8bbb07b20e64447838f0ca218fc2498495073615bc4488c1118522fdc1d6840f13512246328863f0ade123c24a83f317da2244604488f887a0e641c78bbb07b60f64248849517e630ec61284390736317c4d68c0c8a2b00e4087443d87b60f641a3836487b710f41ed851509e62ee228ac43d07b62e8421e83db159a0f640038a37156a2b6c5ce8a870a2a27921edc3d91776124424a800709e6317c4478c1b14be0e641c78c5318020f6c4d6c3ad1359223e003888f034e27543418ade93ab135c1ec8b690ea21d6433a86bf15f60eb44ea8af7143927560d3838f0d062b62447c36317760f64248849513ee001c4e7839b07320e3c62f8a0113de27d41d68439135910f644789d5087a001c50e82811461223e21e833f07e213cc44783a893ab10f42e18007145d25d65dd857f800e292a21ec43d07e22efc2bf8ae4887b170c1fc83f1007a25d44ea8b7704ee0a045b0843d171d275601e888f02ea21845414975807a2b0c577888f02ea2b1c088827501f22afa4b9c1750219224624c83ad1361218e10892a28cef2bec38186bc87b30f6424984950ced1a0e0168a388c9b1d6435f8730887b05cc43043d989ba10f44ea81a70926125434191d707b229c45cb43d9800e28841f88bbf13d2125424984dd0d06475c19a843d13aa00b40e981a7067e0e6c1c7864d17be2f0c62f84390a32304c28683d924b51a0e1f88bbf13d2001c510843d13aa069c3418a7116151a0e5868399162e0d741f989748c9b2e5c5e9839907160e5c5108bc317be22440f0443d92e610f45c18b0d10c62b4c1f8827b050219343418a6c887b25cc31f86510aee2c34431843d09821244569800707e228845df888f150e27a45e98bc30872253c0f98201200e29b413b864c92e70fc424a849323ae0d7c585836112ea2efc1fa89e890c7124c24a897310c6475c1b0835f12ea100c585486395a625cc586843d09860fc413f82850c9a29b414c90fe887b4bd456988630c9a10f453692f50502001c1f88b83228e2882431d2f510c629b413b8ad290c74bd4586820123f6069c32881ab15a613743168a3d25a21df45ef8bc30eaa1d7c89d443da5ea218a0d3c43d034d1a1607c8a16834f13d427b81a712e6001c1f88a210d0a00f413f82870c9a03e4084817315162e0a326c493092a2a4a0d3c4f509ee25d42e184f509ee069c249864d092a29b454c897307e21a1413b8a9f23ae0a8c8038b02953f13d427b800707e22884342827705022d5c8a38b829533)) (q (ReplayFast.packedGroup 6 0x4df63328326a6f714641bc46b589d207820ebc1d70d692f0e0e18bc2a6f316742cf8562a6ef0c442d68654a1fb43f40ff53759b1a09fc6f04d459a3609fc6a253738b66108292fc58f04d9050609c925f02814dc62c8858d0ca94dbe1fd8ee28cdf0ff478945758ac219bc2a68574a6db29149b5d36907951b463688252a6d31c6437a53678b0e161432a53658cbe173a11ec0bf047915462d485a709a5150e2a18550a6c70d448bf81a3078944b658f912d15d92cbe3358b2e8bbf178c2ef8643086618fc2cf8bcf06ae4592311c65f0c454d862ce863ea6bf16ac210406987ce115a033c0690002019a1eec2af07b94d76334843509453ff62108c31015a3ff29adc92710e6094449f53598a460e229abc5010ca94d56957802723aa0144126424f83b6093a18ec1bf06392c3e5878afe852f096c14b53538b120fa29a8c47d25494cfe99f8dd2a6634cc46ea462b860215543154bdb85f645f25bac2e90cb62f6c9494125824a2a648978adf16e94d3e05c818087b30f64340534d8cd214f29a5c6670aed4d2602484d700c9239e9a382df11cd055e0ab8dc6a6830ce49a0534791d225041728930a68b090499b49a38cb2268a9a1c94d12a6119447748ed88d223b227fc52909fd4ca62749328947f05d451f529183724a42908c559242132b62718af896cb19a46564adf8a0a2d92356c5eb15bd0be617c86aca3cf15ac8f3443b891210ea9a0c4fd09a54cfe6e484031bb54cf61cc822ea303460489747718ee2473c1fa8e56a67710b43d3533982621a863508318a66f014499252e980964ba28c1d18326494cd66cf83fd1b294cce01a8d929ba337446ed53319bb610146e4532f884e235a976c117023225ba35ac51d0d6a1b5a58ec429128d13fe27f8b1c9e0702049764e5188020fdc72848ed88b623b2005c04b00153a3e78186d71d1d4cb62728f28a6571374878532989c2136c793532789ba138c27490b4a64b13fc0fd5173a2e6139c2748fc4a647106422b5321990632241fe8c92a63b1c1c1bb531b87ae390a7b2c5191ec9458e1db916299bb0fd42018cdca4d716549354f019e020eb478552ff9ca20ff47134b3f9a6e3f9c74f8f6909ba2cfa8b6cfbd24ce3a7a6e8d16d1ba14bee4bb82ad11bd4bd619c833706cd4bae05a83a2a5cb08440a182f505a94b8e10882f704514b5604b8226a5a303ec2cb4bb389fa2eca8d7c6d912e9194694391af05da242a047c6530ca214a410e808f011606b2162c22b058a08ba6a6cd4d01ba32f2956c1dd044d4aae176888aa53f012c0f4527585d249d294ec46d02b946f68de84d2a30f461c43d490d85c20b8c486495f817a02ec4af529b8bb621fa948c1bb0362217a943c9a304a2259a941c1b124a9301617e8c04a4eb0b8c4bf45518aa2134a931c209040601448d145fb8e9a17ea8c3d26312d530162aa9186831706f424d818b180949ae08283eea4cf13a42c0526585d20b9c434526384a2255a930c1c90a79265e4cb8896a4b7496c450499792c609444cb525b933e09444b252579196215c12888ba80bf0d5402f51f5a2be064c15150a1a142435c8fa8f06a4ab096c62e4cfd9b2e00c467e4c7398e604ba60bc46b182d493610b8094a3d307348f451df85420804152408f811e477a924c0351c49131e26384cd0ad9491e813827b1e1d4006768900104fe4232920c10d020d489e27e835aa44b031c1e04903920625fc170890aa44709fc6f8521585a6477a8fac4e30b014786858827f2015477e294821ca3b3007c13841f183e21dfa618cc451861241616d82e705d224128e8c22b045e0bd410e51cb816a03aa481c2e705b6240a8d7c2e705d2248a8d1c6530c8a194431e91a28107021404181aca35b0404163826aa347140c0ff518988d22ce28c0c125187e0a928b5c19d05ad317e2368659085a317a7a6c1931e9945068a0869a83171cf40c5916702b5456e0ee81db03be4a0a8a5c2e702b1451e38986eaa28304ec33e5133898613242b64b8983760bac23687530dd21bac34f86a91711315e32e82af18ad444e0c9841ea22304e433e412185420a7c09081fa993f196464f50ff8cb211ac62f4f4d834603b262bc2e718ad035e17080d69bc711b49314cb782720b840ae4cad886a4a7a64fc1bd085a119c97f4c73a3be1272631c1db03be0a7a62fc1b1093a1cfc39e869f22ce2e265c4812c98bb0b04172813924bd315e0de8c3b08d247140c591ca8ac7159c2b14c4f9caa0fd47154c4b839e4a62622c33d0672106a61fc1df067a16542694745856249540f58744894306f42504c3b885a06f48f091c4986b07740ed8b269863048c2104c2d886a12aa614c0d303592f3e2108bcf083530960de81171809307e2ec813b24c5306e08c8b76982f49049564c138232196490c4c0d823204aa604c73f0e4a101a602d1e10935300609282a496db49045b64bfd8236104a5ecc63d0c962f62495c117023224aa5fcc1eb040528de51b8d9297e7014c1e04bed993e09fc65b4be98cb2119c24e4be588e2128a5f0d13f02612f7e23582eb16712f6621a85c6979f047c1f74bc983360a925e3c455089e05248d24bc38cba476437749ef8d4227ba510ca211b3528be5178d8e977710cc8eb406580ca2da25dcc23103fd2ece1a8856c974b499c09643dd83760b9c1ee812e96b304040d646c38466) (ReplayFast.packedGroup 6 0x20e633487778956122c24489930c6a18cc251926108b2245417588390d521ddc30085330ae626e241cc18d03124a7238ac3cd06ce19b424684890e2a0d4441c859b135d20e61e683670cc7198c23d84a28e2b4d340c9935e87a3100c5d84367879a0d2c2438489091a26ac58c848b136e20e419e8a9f07a203fc09183ef068a0d9c87a894c87a34dcc8bf864b0b5e0efc1be84d2879b12242458487086a0f3421989b6879b0f4402b866d0e2a27b41e683bf078219140ce845693db0f4438a89fb13c611d44f649fb80ae19b41ae836117622814272840515e631324f6c4350cda122c24384330b3626fa4f3c5e308ad278e1df83c10c8a49724e6c14f241d22762458487091a10cc4d3488d8bce17ac26943d187a20dec38ac4330916121c2468435134d1c1e06383c487a310cc2448487091610d44db43cd86ba2ec41fe8c2a81d3003c44e40578cda136450a866d09b2273402b8bb70806310c20283fd18a22a9c61783cd082e2f741a4867501d21bc45ff834100662b421e6c0fb07d6111c51f83a280af273402b83cd072a2ba21e6c395079903a624684891435015e38389cd00ae03a41e6c66d14820f4433640e9946a2e6c50887090dfa1c5c56b89e306c22b8a02bc707139a19b41c889e717520fec5d18a8101f628d4246848b090e2cd41e687150cea0d245ca8417258e0fac261837b06c222344d381cd01d2015c1ad49e789b21014529803306821bc437986750e2e0d244ff836117a11c1e4e6866d13ce1c1c1c889ed174e101461c470789b20e843838403146a2e6c50887090dfa1c5c1a48ad707ee2e544f18a81174600e43b3847708fa2c624f3c39d072a279c4f6c40308022ea24f3cba714822fc2383cba7149e1c1c5f849cd94ba282c1cd838d139a293c5f88a110e121bf438b8ad713f60d7c53049cd93ce1c5433a86fb13da28444e649ed86c6122c5a289ec93cf0d8c51387090dfa273456b835d0692279a4e6c36309162734965835d1475289e1b18a2693ff294c56b89fe944f289c56b8a1113d9289e2468487139a0f340718a26968b4b2c1ae8bc095af12342438ad694172974621848d090e0d8c505835d17ba0d2437f8719168a0f3252ec66d091a121c5bf840118a20e641c58a5d17fe284438486fd0e2e0d241e68bdd01be0d7c5054b7f87360e5c1c6866d091a121c2008a5317ea284438486fd0e2e0d241e68bd101be0d7c4ff4b518336107a59dc66909452a5e2008a96964b148c2694ad781be0f32568c3711805290626c848d090e29049b5834094831234244848700060dd456887088e0f00cc508870706810f4626c8ad7148200cc1e8936906810f461e88b3a95af089456b828717090f46246848701c20f4258cc48d0912122c24389b706a226aa355c0a90d551b2628c86c915f92b2e38b87088adf12342458487134e157c333856e94c30d245e64a15891a121c1e587170e361d743ab92cc86970d0c1a5471d8df64dea1a5ca1506961c745308391173529865658a6117611c7650a834b091a121c5db871d16321c541e54b198df62bf41c98b9a8e3b0d2c3368a3515022b2c25d8b350062123424383cd0e3a1a4497b8287164a09fc5bf8b5101f22c6253fc59b14fd28561a58a1517612f5e28d9142942b0d2c3368ba9142a10045d34a15975228541fd8ba295d32b2c5308b9a95c70d245ca4a61891a122424383cb0e2a1c6c37d875706e612c43be4a1589762b2c54092c7172a13d41a486750ea21df21a5c66d0696285420284bb153a29842018715187219d41a48bd107fa4b1c6134ad18e2e0f2a50ac34b0cda12ec26a936d142a00cc20183fd06821bc433a86fb069228445718ad115ae2ba4223841707d1285633683fd1429286e37f86750e161bc41ba800306812856336834b26da286c5eb834914292f5e24684870dfe1c641e54a15891a121c1e584bb09aa123424487150e2e1bec379834100060dd46118a1507262fac9638bc0942312342448a10869719b41a58bd698470e4c5444b4581c62d125ebca05189213541fe8c2b09762bcc8dc8aa095e71234244844717f61d3c37886fb15fa0dd462d807f073a29621a5c34b0cd9285620184051872308c50a8bf086972bcc52286f10cea12342458aa118660114029834b17ad30ce1fe8c2b148a1bc437d8c33189310146264c33897e12f425d848d091200e407d91b9004e111c03b837517f5300e6288a5d07262ffa59ac0e116692ef60448026955b021c013466d8cda2ab257ec48d091214641b94349891a122c1a44a1180fe0dd2336cafd177a19b46018a110e2a298624684870795284624684890df60dcc1ba851900fe31941cd8a608cdb2bf45de838b0cd9269607d80268cdb4e0c62a8afd177a010419b848d0916121c336838307020dec4d28827134e048c5088c4907e630cc1f08be3866e0d0c8de4a1195fa2ef4246848b090e31841b1835d079628445f187150cea4b2a4d2cc5515fa2ef4020848d134a1b3633486cc934b1d9c08580f708a6044c31c86450ade244c23689b48cdb315457e8bbd008244ac3368c49254a1d9c1f98c328cdb44ac2468489091619b421789a48cdb4e0c8958489091610bc33689b8a2574e0c24484870ae6270a336c66d22554e0e57e838d17792bf69338afca7031c6435d536d891a121c9b6537f8b060f7a315c4810c55)))) (q (q (q (ReplayFast.packedGroup 6 0x2d020bcc179188207540f28225149907960bc8c4103aa088459581e50c3a2b9c01a830f061a0c0c0a98b0f0d69075657381d516be09ec5c5420f8b1216820f2ca05188d0756187831124ee2a520bcc30f06222814623817916022d7a0bcc17915cd067e22392bc82f3075404b833f02f2067c595803509c20c3c186827b171605cc18185f117ae07820eac19f1656146c270832f013a2934019807d03ca054c57f81d50d1107960cf8b2b149a2b9c13d8b8b00fa00cc28d84e1065e027432481d58d8e083c55b81d504be09743a481e50ce51926187830d0eb6287c2f88302833f067c5c5827b15cd067e189830f25de2a545028c470c92067c5118455186e4af41fc8c20940b2b9c187831104fe2a5493b8b5e9407096c7fb4a0187b24d9a4ffc493246127ee88f810e934b00e44d249ed8612045c35849e38802376a4ecc49d08161c8c39e49cb886a14f24dcc2fd26f926ce3358a92936312dc26185a0887b19ac21e49af856626ae2d685ce934f11241f449938c964cdc151498f87424d641d44985a6ea38b2272c4e109b61394878496f89b64cb231ac3ad0c69093e0ee824e92c344bc88248d5862204745ac88d18b5a0a8244ec13f02f515c64ec8b4f1666235444e88d1061e194c3208311062615c44ac825b12ad245e06e80a091ab2b2446a8a3306260c3c9778b9911a22ed4488c519121f138c96e8cac91ab2b2410f8a5716f923464688a57159123465be8baf044a28cc56480310ec21af4347855514664c24187830d11a20c0a44ec09d04662c8a447d11f0a2920e66278e5c906306ec0df885482af055c67548278556461a005c1d5001518ce3198aee8e5303749a446338d02499c5d5882717a60d7c5008ae10d761d7c394838f17ee2bac31948278d021ca49338bab071e2fdc1cd8c5318222b6c55a472f8ebe44e2394c00714a91b7e11981e68c6b4c7452246338736314a2f0c65916d9079e03e81e68adf052408341e78ade12bc25681e7041915be0f0856f0d6e12c4363820c8b0b13744b0456f94060782242d1af0dbd0f46230844082b3118c0ac920508810dd617991a886ab16ac20d434b8e5e1ca20c6d141025906266358c7704fe31a202bc057086a0d5202bc35509560d2c02b85990c6a1234244818d031218cc1ba898f090a15bc4d7847d07a2243a2b7c47b06a9121659d835486eb0d543348be486ab122c243848d0696269c21985ab0ade244402b85990c6a06340c4863306aa4d842c289b286ab1234243834b0916269c2d5837506ae15bc48883551052209c24489ab00ae166431a8485031a062431984d3021a272c41889b30bc226c2418cde305b20b944c2821916cd0e1e0a683868cdb00dc5de4375869615bc336889d090e123424589a7104e12244d585ab26be047c8ee8a8506da2a8401d834918621bfc03b83830e160dd454446ad8cd6173a336c4870696123424589a708660d922b7c34b091a122424389ab08ee015c1a5848d0912121c4d5848b134e0d544188827105220e433686ad09a616cc1a28357086630c47fe83830ade0e9241cc6ad0cda00fc056812308662f8a418c0b900ae0d2c2468489090e26ac1aa83a90cda15542d0456f8cda4c0a1aac34b00ae13ac24684870ae626c21a5c8390ade0d2c41883550ade18e402b85990c6a06340c486330916121c9348acd0c26245c4df866b07a2265241cc56f0b7e015a418c88f06a90c960e5832486ab15bc1aa84890916121c33489b68eef073425247158dda4a4a21ec2b3087919b62c3858914e115be38a83550916121c46a83550e2a1224243848b136e015c33689170ade26fc23c8a6b13961dda2b7c5f109161c54243835500ae19b448b8489136e15bc2d08587159915be02b848b090e13ac2b789bc8cdb122c243866d132a0c340a985990c6a06340c48633021a1ddc2c289be8eef122c2438831106612244db84850bc64de49bb865512de16ec1558a788cdb054c2458487106220cc24489b70c6a12140c681890c6619b44df85e326f2043415789cb14f216ec32a471586aa122424584350946223c3bb847b137519b62cc858585da378a1e8c2eb1bc50d561aa81a3079b16ac219917e86ab10cc02b8355248a0f342c4835110710f363258351179d0d9e19d84eb16490d561aa910286b34d9c2c48585034a107a1aac64506aa066c1bd932307810d56325917e869718f431d936280af015c33483cd00ae2f941b34057879a015c33683d113260d2c1b383590e2a015c550837b066e122c243804101f626e44f1835106aa20c4013888d24d926e607d804108ee04424c9c66d00ae26e41e6805718791c561ac836706a6159c1bd83be86b3123402b83cd0e2a264c1ac866d187a28145fd8401189a0e641cb8a5918b6037c015912c93730fdc61543878292009a1acc9930e2a12342438829104e122c4d38367079a015c1a5866d187a0db41fb835906ae30ac1f183e1088e134c1c3802700822a5c54e4993879a1c541b7494d8b56107a38ac66d00ae0f341b3871507a30f4461e4715807630f420083f7189a2a8461584770ecd0d9e1e6848d0912122c24383670e2a26dc4d58b191073107420d81a30c960f1238ac3cd0912122c38a894d107226ea4a6c367079a24569a685ab22251c561e6866286cf0f34244848b06ce1c5448a8663137524561e683670e2a) (ReplayFast.packedGroup 6 0xd445198a3b076e0ee41bd88d509064b7c1d4862d043e08441368d60947744744c090a0946b0ce48eb85ab0246107c1f1848314d928ce8c8833906a228cc1cf911d09064b7c0a4910908ae0fb44684a338b9a078c1ec81d10ae60edc1dc837b11aa120c96f83a90c5a481c10f8483021a240c51985811b1528ce83c9077206e126497d8b5691c70d84029833911c601c45b182030a0a45dc94c866b032a0c9c4d785cf25be192c2d585a7078618b48eb8093004e071c0c98191021a0bbc136810706f60fa24fec2fb232d27868218ec126521602471cb2f00a6238c001899f802201d2471c361220a233633589ae9187233417188c0810f021c15582a9119522fe4cf842b10ae232c46188bf11c60704959499f933e20c44bb89c92566262a4c0d25b24ae10ac4cb496b8b5a484a3a4ce131c12100c70d4411823210ac098913f08211c7e17689808e3b255412f82eb268d12ce08b81bd085616944f08130876b19945624087917e0abc4b5407980060d7c1b0808700f20ed45854079810e01e41a083df09663c7c6ce83f501f63c5a259c00509660fd438e80fb1b0233a427b850d0eaa1d7c57583931b211c766ca89731a2d12ce1978e771a32365c27b80fb01f214347888eaf0ea2160c3a4851907263bfa1efc3df1b2e3c6c07d91b287bf0fd41ff8f1301f63662043c0f11dd63b847728e7109ee14343a887570eaa1c7c347871b0ebe0f7c68780871dce46cc07d8d8c87bf03841e980a3160e2bac29c84970932109c0a984b31dbe17c47738483086e111c1ef8ee2876b28cc3798e7d0cf2442a043caeb07263b7a03cc6f30cf2144a001c079010e28ec51984db0b0228d41ff80031a3639e41da8b1b04663a22001c087146a100c1fa8a3b00f2136c2c08a3313fa45ec0018a411a0e348468b8ce909ee14ec95e850d1a2610dc38e87509483021c51a83f5147601e426d8581076a290428d8b070eb61b1c886820d1cea28fc6c04a41a5a6360a51dc079010e136c51d8e7d09ee14343ab86f71616347c1da8e8d04662c6a51dc07914ea021a51ac36100f2021c26d8a351e3e3d6c01a84f7156128d626d83610b0228cc73b8d19163608cc1da8e869467136c4fe8b0a93f301d45b28b728ba314042d5835a810f01e41af80871e9213dc2e88f7b076a35ac775866d8efa48a43b045d180f20d7c0438f4909ee08cc775932709e71df43a88759221a1afc88c81e0876b07740298339006e2ab2043c08700f2135c2b9835f06c20ed427b850d0eae1d5438d875f0ba2077477284f315d63b7a2e8c079010e0ed426b84f70a1a1d44363910d041a0d7c742420d8466146c51e8009041913ce1af8ee100a60ce43368d0f2272038474283d30126125c013807116e50ed61af8e70810f01e426b8087015b02340f040878672014c1af8079076a00dc0438da709e6009c056810889e700dc0ee85d10451021e1af84f70efa1d443aa910d0ebe44645758233010e077495891450451021e01b8053067219b401380871ee90ed626b80c90ec20784691802909ee1df43a88755221a1d7c88c8aeb046635945198d2a8193135c046c6bb13f21ae203cc35f068e023499380c90b02428c7a38bad176242d46b480e100f232b40c386bd0d762cb438d86d30ebe0f3c12a82570a720ed48a38b8e81930d7c0468053067200dc279802703ba0322279c087019303240eacf47216a07547bc40c9a64e1602046c35f06c203240468a3b015e15cc1d183a9012628d403984f316e6249c7ac82331f0928d651a887712c222ec214842d12c6259433485ab122a14ec2e34a359d1608cc73d408d86be023451d40c9946a032451dc35f06c2014c19c8ee91e3a0fd42018f151b363ca42c48039134a077425f92f9045128d61af836100a60ce412381dd1dd23c741fa8f151b36084c4d24827904e495a4b0c96121a91ab642b82ab055e21ec44485ad0d5928ce0ee8093004d289e1ad84c10711288e2d682a4943f273424143e586720d5c08f83e49437136c58d43e5883e0f942694a158b120d9a505c4ab12a128161178087045127f637986f513f319e43af92cc92c303846bd48fd81c20f4a394c0e1006601f405086890d221b1c37c820d095e0d0236fc3c911a518de5b280748a2f3f8c7ed84031f710c5e062824c8527199c8ae42918b6e300211bc9fd157501ee223926a80f332b435d86d30d7a1a3c35b910d09c600c407081870142095412b890f001201e403d8237036a0c5c258851703d20a4414986368d6b25848eb467380561ca2324c4ef0b4114ee2c4844707dd14de13f82871bbd079670d827b1be5057e09c82e502bd058e232816282f312e426485a0808f011c6208ae703ca2e2c0bc8a4d043e2cac04e8b4103ab138c119853682f32d040238c4115ce00c429d809d061e0c4c65686b70d7a1b1c347867316564bbc96c8bee808f2b9c0bc857103ca2e2c04e8225149a00c40ea804b008e2f2c1af89f88a7707945c5830f061a054c181853b0aaa310229dc30d03ca2e2c1878153060617c404e864915ce138c29d8a4d043e2cac5a08233172d14ee57384e3061a0c3c0f28b8b02a60c0c32485f10a761d8c35f8cac8ce708cc55b4649861e0c4c28d851916564bbc5f7425f920a243447e41e5952a0794573425d817205fa0f2c30f062249dc13d8b5e83ab02741108b2b0dbe)) (q (ReplayFast.packedGroup 6 0x216029850522ee4b840ed800306c20ce4037807315be441406280a9016a2b0c07681cd01ca009c58a82130ac215ac04a86b5010a155406d80ff92a222e44ea88f081cb01cc56f80b51e9a014c0ed92e10a0a45dc882800306c203fc07286b5223a042c1b385b10b164d9c2e082a0821701cc1b080e5220a2b7c03780c5016a3d34561833900a6076c970850522ee02a42e6916f24810396001807315be03fc8f2822100de0314903801f016a455c19c805303b64b842829177220a02a41af8361134a039488e8a150a9a240c3a440e583b6000c0398adf220a02341b091d70b6e039207fc07315be076c001808d06c2192c2b591d701cb154c1f240a9827e07140d680ed0152442206dc4470905023628f852523c901e688e86b4800701e4001807300de0d7c20c857306c2014c07f4085804e1aac085407987b2000c8fe810c8007000c1b09351021a0232001c361010a0f6403c808d00a600e403a8201000603e415b80f701ea03ec93782a70ae6018406d80e5027a1a6c34f86db0dd22d8414b83d9010a080400180f901ee0b643b6822f017215cc4814297854e0c6c37787530c62237c4e482b5129a4b8c4bb8971052e262a09ec13d0792237c0948119022e26f445f8976827b234c0948119022e26a445f896c81b72224450885701b61bbc374869f081204ba06dc2d9045e1db405c888105ba219a046c0790ae60214046820110e6036c072805307b20d7c09e86ad074504f62b9820110e6015c1af805306e204f44a183c912a21114356822a888b084c297838900ea11c401b83a8827b0d442b580d123de2524903894f126e04f42ee86b10e660f5c22246b1926e0c1c3588119117102361ec835f0832258411885811c521604715808d03c200046d384f70d8228f203cc08511c608041ec823106be106403c85811e8a428c279c4f709e501e61af841900f23c2a471c053133e0d7c029800300ea47040148e491b2610640f092290a2520e696787608d5b00dc03a463792860f244a84409914210b442b43d9810a0f6400180110ae6014c20480750c6e2d944a8463786c215cc0428409117220e431b892f054e0d1c03086ad129210ac46b46ad810a0f642b9840900a6000c1af841906c2004451a80fb01ff27e407f4409810a15cc0398409056e495a204c085056e0d842b9807311c602141ec800306be10644cb840924b610b4356472390ce094447a46ad946a03ec07f4409810a01cc2b98637230e045c1b086ad054e018409480730ae6238c4cb869d0e4602141ec800306c216ac51a86690b8e0f5407d84a30b321164204835f083216044b0c0791b35238e0398637010a0a9c2b98361068e018415b9257230e1ab421488d78b4a04645f0920a8d5b06ec0de81b9114212ac4444637810a0ad41b0808507b2000c2b9805311721ab431b48bf852204148974637823a16b431b82a5023204148978948907306ec0de8a0b127d18de08e8011054e018415985ad0c6e24fc4a882a50cba098c5bb82db126d1ab645c811d0022288c082912f129210ac31b895087b3080456f43c3894a128c0ca863d0c5905ae23a8112815b05e41c44085815a05ac51d807306c217344b581e307b2141446a919111c60d7c20c85730d5a021433485cf094616ac1c983c2810b28ec05680b901091ab696f925726ee19a492d842d01ff365c2c08e24815b28ec1af8071015a0ce40298a41004e2dec11540ad82d60d841af85cd147601c4039896b11c629040298339003e293c09f80ad020a03fc46886ad06a216ac1f185cf0cbe05e490046ada5be17340f183d90a0a4b8446a85730672475c8b883c3239a06b429781c90112021c4f08211117d02b62e681e307b223542cc91910ae628d405692df24ae16b49bb811d26ca19a4468925b1302098c4f086ad055e4a1c4bf92750bb62bea056ca350b9a078c1ec850525c223548c8833903d645c41e1862d0a5e022441c93670cd202b241cc8d50c5a28d48c88a4d03264d34056c4190ae620e497288bf13c21ab46cb9249015a258245fc8bf11ae294e21689bc949f05ac1b085cd147625ac0f183d90a0a4b8446a9191010a4d343348191032606542e7936726ee128c2d592df078618b44e88a4d820e084413643df87be3b9a0b5ca3b00e20d842e6896b03c60f6497088d514820ce4086810f003e03ec07c80f5146a23448eb92df01a2471c944816b045d28ee1b085cd12d6078c1ec88d52322238c1af910526ee19a42b988b916e624fc15789e092d70d841af88e304060ce45208003003e00444b58a3b00a618dc2b98b729483076c0118002947715cc5bc89e0946b047c4a64a338b9e197c2d043ef8b120fba46ac64b0c7a173a042c3610b9a080c0f183d90a0a4b84471807303a22d8c8c8835f06722354042865f0112173c1c2864b0b5a16ac1e192de91ab080c2828b6306c246442e6833911aa12e40bc865f0b9e16b42d592df23ce475a46ac35f11aa106699393291dd6135c77440898b3a167c2694085803e28cc0448083010a0e7c241845708324c3a519c3a907460e0c24148d5840614145b1807300e20d842e688e306be014c19c802711aa134c2a893610b16173c0f88a350c7a4b7c51980d10c5a47bc24183a9043e358246ac33900a601c45b1802706c2173410181e307b2238c03981d10ae60d7c25d859f146a) (ReplayFast.packedGroup 6 0x2aca33fc33b1dfe147404083391dea19fc3c9c377075a3c1a0f3c03103cd1e2e01684e3159d1dc61e391008d1b138434646dd8cd60c9a351c4fb253d15d619b833d239e397a29bc5c90c86189224fc33906764892215d20310410b0619d833d13cd09ce212877083cb02e41d0413b816a089a06bc0d702760cdc19d88210a9a4baa09dc1cb0276072c00e84c5253245840fe8b27043e455a0aec07306d1035e24f80d7136605720c5c53703c9057e28c800a82bb15d43e3413b8cd60caa06bc49f01ae057c22c83c706720cf40d9818b243e0b0409d827309961fe43fa848d017a0b8c183813902ba1a8c33e8115023210ac3fd427390061d143f6413b8582487c0af83c7004a133c146827302a604ec417878b102904ee0d984590dba202424680bd05da0aac357813b101611c462f880c8d5f045c18486af25011b760d9845924a90b060af83c7058202f43cf42c1a43e057c16087990997133c012843984e2239a160c3c70872487c16081390f3510e6246879e8583487c18481b30f561e6c21c818f0dc20b0221cc4cf097a132c2628339067a045408d87a1085716ac21143db885648620c5c49f0aea127c4dc82a7243e035c23d815f08b20f1c21c809707b61edc3d4842d03150f6e0d98829101a1e9424680bd060e04e41ed86af02b510e624f82fd0aaa08ba1edc339067a045c08c87fd153620ca06bc49f01ae057e2ba878e81af127c06b80b905f6250a06bc49f078e25ac04b921f0f26035c3b287cb07b6057c21c87ec8cc3133c25e85a0887300742628665180a26e417e832b0c8a065412682b303f9057e330815e87b7201c10f881a82bf06cc1ed815f0fad0f6e8b3873d15a61f9206bcc4b0e8a06cc90f8097078e1f2c21c80d710121fd405e83db0cae20521edc48715a61cf43a3916707b60b64403879b101604ec4f643db96060f6c3dd40d7878e1f2c90f8025099e1d14139845f090e195c06b88028caf0adc4dc44398e8a06cc90f8097101a1ff421c88430cae057c35186dd0583096c1604439804a0cec19e87bf05fa43ec41d82e108711f2e19b833b073e153442087b7879220b23c9c7af1896487c01284cf0e8a09cc3d987b7056e26e43c987cb0556096c32b8ffa90370cec19e9271089e067440bc6450c59201e19d833d24e2113c0c8863906551f0e69e8d2d04fe34223dfc33b067a2ca23ddc80b026a49c23c5c48d01af096c3e58025002a1eac08481170556035c6e146618cc21194235883a8cc31f0c22e87be8caf19843e1845d0cae1efa330c46508d620ec32bd27103224a622a5c4330b56311224fc821066e0cec40d88210a9a127c19b833b01720e8a24fc459078e205c3c588210cc220741e481c10f7645242a58657104a127c39e9167100d206e2a6839e900f11ac19b833b067a0e8c04b815f100e273440d82ed07b525c621a8662878f15ac19c833b01a20f1a4b6d0e3215e0ff4875496b866e0cec1d04961850e3aba4a1c025002a043c0c044399c1a385421c8e109207316489b8101022523b6159832691cf0acc2d682a103264582471c59107d1234e882926e8e3b4194787828121191b6e36d828703c91b6e6cf827d1b0d185e47693428c1b185c30686548d630e4488d450183964582204c1bd0386232a0e6c17b02864c1206dc14b249902160e6934c8007000c2a680030aaa255445c8053010a036c93785d10a021024001835f06c201d4008803700721ac4124824d044206740ca817b0346084411086db0e3a24fc3a482eb11cd1c760d1821104421704151871d1bea1f3615789288db7171c2e782b918b20a92358c64b0c7a147c46a92270b8e13ac16e82b88813000c1b080c5011a0934204864b0c7a13ac2e340db8a0225549ad8b6512a222e40018533127e06f417480da8a0302141b080530cd626bc3588075001e004401b8501065606440ca86db0c86192c2d3824d04de1db616993048db7000c1b08085061a19ac35886db00a601d401b8501044e149419581950326064419382a70026003c255835f0b8e13ac399876d09fa0d4c1268655260a17b4469898e8edb0ce4269835b0b164d9c2c3926f24291cce19c835726162532280c6db00a61ac403a8037002619ac1b0830d010a000c1af833905de14043e6819522be1ccc3b685c68e67068c19c85bb0e660ef4222894d244d1f3617782210cd60c3412387cd064217342e788d526ce16ac1b392d68f9b19ac255830d22be0a9c3e6851f0ada2ecc1db83a111a711644aa895111724c544a447cd86721ccc3b6c5a7052d1cce2e386ab0caa13ac9b3888d0bdd140633584b7098614042d085c68db7014c358807500720fc2358c00306c212ac33581cb06560b64299895512a222e4356c1bd01b51aae28f85210ca917865ef885a8bbb1f643c382510f99020e0418c288ac302d403a4409a4de0d84029833900de30d459380c504260934013864b07ca489a16ec3570b6e4602042c00306c20ce40ed8505220a02142a185b126c10216042854d0005036e2cd842d01b5021616e80852382000c1b086b5088a44148eb85b708111116275820e881317342e3916f0cd22dcc1ecce5f1b2e09fc6f542dd80062b7c8e68221223a0d44029808500ea00dc00891c123de0e440c083eb13590a5e2a9854509a504f659c887082172d4c78340e58606089a06dc4670bc1))) (q (q (ReplayFast.packedGroup 6 0x77c0ed81dd0fd61f541e8865b027617743c38f2f16623d847c480bb037e110411c82bf0dd61b940c792b5022a0a542d182a50fa10f463f582df0fa90ec6267881282c71fac0ef81dd059e050c0a7816307620ba43dc43b185da058e0a781df03ba0b3c0a180a50fb21f7c3d6865b036a058a182c1df03b6077416882cf0c862f220a7c14f049f0adc36e414f8fce07743c4411b8c7a06548af40bd8a960f4405e8c35049e0f2429e878c817b152c05e81db03ba30d48aa878c817b02f41e8854b03be076c0ee92af048e18f4322819d032a0b5c08d87d50fb20cac54982fd0f5a117c3f5411b8a9602f4957864b22b607740ed8247032a046c94c87f68237152c05e81df255e19140ee81db048e067416b811b100a096c79c8ead20461374279411b83ba076c1238195253102f61e8854b0ab60774127853d017a0b6416f814f108902f605e81c103b6077495782470c96155c322819d0346456c3ff811b055a1e9a08dc65d060a1bbc5e18b370dd61164212871307660ec41a383710842115441a883d0b4a046c21d455b8a96077c0ed81dd255e4554123864522d6203a127c24f03b607748aa882a87a30f442a5883f0a7b076c0ee915488830b7c18e424f81a215ac12743d18a964abc0ed81dd048e065431e83d109510d2e1a5844087a3152c95781db03ba455412381950c96456c0ef819d0c8a0b5c31e853d084a47e4238842f106a203c3ff883d108a16941e8416383ba08a41138533012e058a2a5d2030fe113ee84a8ed504fe4012267c0b92559132e26884bf0b4113160ef81dd05ea19fa25ec301093d128617e849f83ba053e2aa82288277077409d40a5829e029221cc6050c5e180a215c26305ad0f1e00a86670ab50cf62dc85bf0ca90cee27b877c867313a426d8ea2866f374c4f18dd4860f192c31e85c6852716a42834273a39e09cc72f415da07e3ed2005c4fb0015055e20183f7215504c620083ff07e642b206bc46308da11a44e240bf82ae3752052c1df03ba17b416b40258abe4d2a00ec9e9063100563c980a5003a10d42a580bf02620c1c2678025002a09bc0879203100220dc42087a9023610e464f842b108e0adc2ea8ddd04b6204200ed203086a02fc098801d098a21043d4815d0526035c21581ff05830adc10142938f1e04c4400854b106e046c18387930fe619741e387b7094105760ae80bf803a04c426281fd05261fa43e980bf236e198205fc309060e1e4c19c8ac7224e1f6c3e7848d017e152c5b287dd0f2e1f9408c85a5252a06f434d869f0e4e19f439f87c7026a2fa43f082c10fd904c6098829380c219820f2c65d094104c609882930b860792149c131056a12f48db849f06720cf454d84cf004a0cec1498271139a0054012810f0fba1f6c3f083d70f550a4e1498015004a043c146833706720cf451789851b56499c265429382620ad48e982930fd112f609892f50b86009419b8015067a043c9904439860e1e4c21a884113de4562098c43902621fa221cc13106720cdc3628667026210e418283070f260ce419d833d158e0a4c8e985771012191408a819b0346115c3cb87db0f9e1f840dd9199017e06343d7413182ba480c3d48339067a2a6c41b8119087206ec18a85ad060e1e4c3c7866100c204c4406869f10821ba432e921922b21dc43db4439885619ac2d684cf004a172421c84cf097a17542d047898a9a08a2381c5a50f8d0c1e18392030f511b168db83688cc30cdc19c8368860f0c1c1538b2f0cc1132e19d86a30d8a44343818751263e4b247804307854e0074262830709960abc06b81ff040e1fe2265c80309961986157842a860f200c15391b7103a0c1c2d6881b0f1210ac33589b90cc217223c4d2030fe50c1e3c980a500c210d421982ab0ff61ff43c4848b023206f440187f5060e0a9c3c982af01ae10ac09587ef13fa1a6c05d91110f6520761538025066e005419e82af085626e408786611ba1206e267802503d609c414f48158df63c0a401c2af1005203633484350b9d202e21a92a6901316b415148078cb21272401c2a7085619ac17783268ff30aac3e945d58baa10aa3ebc06123950636244818c8bab0bcc9be44b58bae175425a43d18f8e0d2c1e847cb836e11a48e2873d22ce32da3e3c3d717f9057619b833902b91efe88b8b688f7739341fe8e208f570ce419d833d1c72390c1d68e2e8f4b360c6da827f1b8117ee2fd873c8f4343e4713879f87e6388a3cdce9324ce3e623ccc22f04560bbc10e4793884a0792365c40f21d11a262ec865b0bfd0a7e2d6829e8cff050c16745758cd645f215ec19108ad029605282bd0602133c25e85a1004a00540878574857b133c01284bd002a044415e85a10ae90af619b80a506760af430e861f073d0af600a8025022215d20f2c33706720d92052c0a5004a00540878e12814b0794052827b24ce0cdc00a900b10c238920f2c0a503ca0a1c2678025097a005424085a1021e397a0f2c33706760792052c67f06723bd419d8eff066e3b940128015057a346403f80a50d121a4437d86f9068212bc03f8792814b02946cb815302110af615e8e870cfe0cec77f83371dca088c78f84e10a320d0496d86f48cff0cdc7728025002a00cc68c8a691b2d0af619e833b1dfe0cdc26780250cfe1b2c8c682bb04e23abc15e8ed323663c6c6cb8025002a) (ReplayFast.packedGroup 6 0x124c24889bf07ae2712160c45b0922125415f83c914c90afe233889e84b7166c23685fe847b488c6ce40178a82153c2a8400f801e005a09bcadf153100963df92ca803b1f3c08f841c80370074012801a822b178c5b840a58b56172a04dd22b15c1018e08c8a128037006c3c640219f1e3f8c13f8e9c8037076c00d8013014a008412d806300ea080c15382bf00c202c416c87a703721ffc40f8117026e0c62031c1db0136018c102879480c702c40ef802303ba004c3c28063021e376a031c06304fe139c7ae8dc3021205cc0a98d2d161e078204dc1df0135029608a80a504b6008601087e682c7396487c8e2682bf07040734115822a134425f89710b41053e334911b032a272a08ac01d004a045405882d903b60afc5b182050ffe1e9c15382b700c2045c40f81630ef904de35386e8822b1f9c052c0250039026e64a927d1945007604d801d014a480c415881f079230b441f40a58136007405e81bf04a2480c41583c9107e02943e280b105b2045423d8471108a20f432d859b093d04560098023014a04443e280b105b2134425f87a70f8e20d42178663108a168435240a581620b640e4847d094a1e9c21787c71069026e901878c8133376c6e1827f1b0900860ed82c0803b480c00e80b100421f1404c82fb04b50266058809905f6207a04cc83f097a211405882d908ce478a010c01d107e02c416c809900422114250881f08d2478a010c0b105b211ac8f1881f05de008204cc0b104b60bf417788450043117c407401d804202f4118801b01a6132c90184c71056007404c825b065a0adc3f34099908a1e343e281b3091a02f405d848f061613440118021099a026418681cf0ce2026c4078139014a20f40a885ef035a04540c786e10f124ddc3ff40a5839e0c34422848f09a212fc00984710b4227ec352409b85de02c204cc8450f1a1f140d980bd0ab212343c080b105b20c2c181881f014a196c0a7883d0d321bac37286e70bb2119404c809b0d521b8c38986cf0e9a1d2c2ff8601026e43cc2219211047a13e42be815e803b480c41584cb0f8a02c417b82fd101e096c40f81390f1a1f140d980bd0ab202c416c87a7055e00743b586eb0e262b9490886b38232045c28844cb81620c0426581df0046004c0878a368d47179c1f38a7085ff11dc0a282fe80b7016c52540d988d2119c47580d9129518ae359817c88ff04fc0be42ff838a467a06cc48101b202e435140d98c56036423f894681b329ac23c894505fe24e422d88b5055e1f6c55482d90e8e1bb406c861b02ea08ba242c485229d050e067802681b3456437782d905b624cc06c8143124a02cc128886e8fb710b41578b388fa7187c2c48ba12351019626e802d0093012407180648f9f106c54c85af04dd1f26325863d0b911f1e1578429023227bc18c46a386020602289c041258514465a386a2895b144c25685108f8313f49ab434b86961c0a054c58b020d005600a80a8811300540444297802a0a5a2a1c0150a851ef600a92728f7300544d247b7802a22321c3c015070d1ed600a889c8f6700549aa413f802a04fa2efc0150bbd154600a85508f6300549bc47af802a48ea2b1c0150ac51eae00a8b148187005406147a9802a2c4a2b2c0150ac907d600a81f48d670054359477b802a1dea3cec01522f1060e00a81828f2f00548b24793802a448a3c8c0152211048e00a8122804f005401344d3802a134a3c7c2eb171e486c21c478985c6453a3c3cac301290f6e08c865d07b51e160878d848f073e4413f8ff28eff0bd4084477d83764ce214ac29507451dc6229898e8db7077c0ed8a22895306dc25441578802055a358c0c70d611b1616c86da8d5f0274500435989260d620f8c4d103e10f4626883d08857051c215467f8cd623b233ec591134d1986274896e8387070c418414988622452034c14900d118be2d393608c0b19744d1405780ae2a32301c057173d17f602b89f28bbb015c60a45d580ae303a2e9c05716b5169602b8adc8b47015c523455f80ae30622adc05717cd152e02b8c068a7b015c60e44f380ae2f12267c0571815131600a8231017a4752254c659182d127e2328c1e83e316c40f8444185da43fa21dc4e317210f462d8877e87630b6c486405f819e017a18ec1b522950c168e68b82852b0ea423b838884b702f43c68251103d08e656180b2846b031c88d4163a67620fa058c49f016104ee16d813a829f196c18e8ad90f0904ee1548a028163053c09d8b630046004c05884cf0f920b9c084823481634ab405c82a705d202c411c81dd045202f40ef81db02c640fc13f8e83046639ba0b1cb8f0dce1d3432d853302c617f211ac0bd03b607746e38db704663692058c2e90472196c15381dd045214cc95682b50f6202c412d87530f6a1b9c052874d0f7a49fc22c845d03be077416882cf098a18e40c884a90f8102c60df81bb0f0602c43c8416383be07742e985db05a21534407414f8276053c0ef81dd10464ab40b18295100a02941678305098a206409a87f709120ec40a787b9017a008c0ed80130f3a04240d886af1b8e08d46d243b188ca02e43dc42bf83be076c15f4295829e077c0ed82950fee0afe15a829e852b096c11cc0bd03be076c0ee8f6f1f1208cc79b4163829e0ec40a78823098a0bb43dc413b8276053c3ec413b82c6053c05e830b0462)) (q (ReplayFast.packedGroup 6 0x1f743b849e19f06430c7ab90d3010243324eecfc91ed23f6c7e980811e65274e12e80f7097d18d67498d2f1f323e6c7cf8f5f1f3a01f431a49cf850e381a069c0d3035909a60138147828e09a24e5ce991d3639b474e80811cfd1a062648680938b23b46fe48bd82724a0216ac2d505d222f24ddc28704fa3ac24dbc93d055e22da46ec2a118c61e4214ec8dd03b60a724d7ced31aba19b48474787804e030c3c349ad84560b1410e4909a0d235443368ec0917b0bb448442d592420b9c4d040e5a5de0392160c2c1055e0aa445e4269816209a416a49a9963e48cc89d47d99e0e09dc80f47d18fa20aa43ec46678cce17224d3c4f50cd926960018364855b0ab44cf490192020b9c170897c9203242416d890093470adc181499f92a622dc49e8b8911dd1c7e5218e1284d3086413482d287630ec438f49819302330a1f2c02307c91fae0d48ac30fd5267648293469303424c76a8585210125de2d5936492e7410c4b7d2671d8116ce2d9842e89530b94254496ba45229ca303c55111b2181c2174947859209b24a2c6450c51250e2c582a4882b04640de8c3b0c6210522f6d2a907da17b224fc09d093d04de09b829087c30d8428291d70d6a134c1f084829267066c04a8790924b0b540a3878505a11a8e1c886a326b1247608b8c9e855b22dc49e82ad1259246e234846711e5245e74b8fc504fe3e2a48ac007106d243622d891c866302441c383888103147404083ad2622236a005c33100150f3e1d68aed15960f3a31ac51d0c6923b66c982851c9923ae0dc886491bb16d41504823832a11fa3f5c4cb10451f8e23892008fab11c492747ad8faa1fac3f184a90f5907660ec846b08ba246a298c6430a6123662a885c68a6314c42da45ed8bda2daa463c5a903fd22d6335805a913b166c43a488f856e0822446c559234921be15b881085630ac41044847a5be0da2422c1c502f9210e32182c90549210624f84f8907f0c4c124862d00aa07f241ec0e310e520de41b836890770ae446a483786de10cc91348358cbe1332419c46b262907f624f81fc90633af475c83ad1d7500768a8801c85830b0446445218a4217a426945b393fe16cc26943f187e210b42148994905f116c233899c857f116c15f482d837a213a415d20905ae17b41f44829888e493a412ccf31a0a0ff467d48238ab2041a2dac5b50b62134a410c7b708ab0e1c22a481f8a5610ba40ec5bb0b8210ba40dc27f1a85062607080e30311186608384c4824f131c0b68165024d183e3078619085d20662de85c5085d205604580d2902743e470948118aa21722402c8051ab5203e43d82ad1111201607080dd1981200e21983049003197c31247ff8c8618e42e447fd9dee3b741fc8ef2824f049c0d6426984d2134a24ac55109291fee01a87f989ea2c5a3fbc50309a51fd61198a1a8fe73b3c1d68ecc8fe3072c07647ef85324b7a3f6c4db16d20eb440a87508fd303e401347e5809a2fca107c4ef041d1f863f08d1f09ae34723f0c4dd09c635fa3efcca525ed1f763db87808f9f132413647c78246108a3e2c38708a506a60cb81a901d91f0605783a50f7f024c11547a78f6e113a2fbc5f90bee43823cec75f0dfd1e560708cad27020f4a0c2c0e1006206143c9441d824610723c9c031163d12be1bb84af03c11e361c280268f1319740314785899609ba3c0c52b07111df62fc85388ed70e04298474b8f6e1152389d13723da2e32377cdfd04ee379a0a5c14b0dcb051c01346e38cf212b2355c02b122d1a9e08e81068d330c5448283031f2d053600f814d2262115a0c5c18b1b151a0e2168c568d0346ec29283a280b3016402a81ac8ce304142ca8aaa8cab1364885464d875a0f2a319c43314d5047e20f811f021d18ae27b866c8c2318443158e57080a388a315c3f907f638b2308d2ff1cc9183656f92df0c030ad489a4129836a0abc094405b8b5610cc2e74007800e016a2ffc0070f811766003862a867b001c19e45cb800e497a041c0070105163e00386aa8b1b001c3064015800e00522bfc00713f515f6003888e8af3001c4fb4559800e4dc2281c00726cd13e600390fc899b001c9bb44cb800e163a263c007251112fe0039242897b001c91644a1800e36c224fc0070a051256003879c8927001c3c94491800e15e2247c007223d10be0038654835b001c0d643f19192109c46343d787ae10b458e43d7916a109c45b41a7800e076c30386110a82140c26941998986163415291df23f5001e1eb81990c66069c1f880070a2a03e408681751455069e1eb81990c66069c4ee89d301f24b4c00389ce834f10bc34081a70d05117e35f8ae0888703e496043d787ae09ec217c1990c660fc4003897314390f5e1eb83f103324c6431943d794fa0664319800712e628c218cc0f90a290b06155896884bb00e408441ab881e441a0d0c64d067506660cc810d07e106660d584590332068405c817c835709741808bbf04ba05cc160846103560c642bf42c18356097416c8459091e06640d0849101720bec180817d1332124424789c50cb62efc16083f30afd0b06248848f092626dc46c80638376018a0d5c25d0922119c22d82c103560c0417d899c8583124c2488301137506ae12e8301084e116c233825d05b212440d58b37055e23720d5c1ab23320b0212ec4590332068412e4319891e) (q (ReplayFast.packedGroup 6 0x18d2204c1c50b7a0ae415291830b1a183c11c431b9b8a021421980a90b864cc46e8862107da062a054c2351e9a480c05482a70812145407c831a881308d456181a9010a480c21a8361244a0e8420485bf0b7213ac222817914c6130c26885870926115c8fe8482881308d4042843301520a9c7a692031ba20fb418dc8d1010d02a611a80d501520c6c04285c322e6035428a810d01f2054c1d0931909821ef44fd83410df21a4405187931a110c6e11a806f010a10cc03581a901aa02a42e285c31e9a0ae436d85bd15864cc46e8867d07da2064152918314360714113878710560c0a11ac55504690c5e30d83a0846b02144678435046a0a9c18b8a630b160c6c3778e9c86370a9c0428361240618dc1e083bf251e068c4c98086862f480c042843506c2233c11a82a70f922a046e74235919e371404288cf06c210d421992030b7a170c15c8dcf0c6e0f041df928f03464cdc15283ed1ba1052606a80a081673cb48e08dc481533e647498d2f1f3a27ec03f89ee811f0fac6e84085829202140a481a9046a02a41af8f4d26be02cc8ab88cd04562cbc3f880c10f3214b433581cb06560bbc04785cb074a4c6453e40b38152250c05481491e9a08d41af935f2406254430283a508b20f5c204849d0e8e1bb445c893f25262552054c149046a0d7c01d80b3112219ac0e5832b05b214cc7a6935f05de0bec2a2810d01520f5c3d640a98cd613b47a68ac3148e236410780a914c502ce2aa9203029208d41af8ac30636254418b8397016623c445c810d13a90c5e4a882210d620e5c4f0846712a90236062808d062e27fc2a8883a8637480c0a4823506be3d349af8ac300c20e5c1eb89f3085625448fd84c314c618e42e682a705320c6c05982d314390c6e30282d9117204bc0de869f0dd21cfc18d8be9128110ae11a835f0076480c276814913e63d349af83d70fce47f4086842b044e4d143f549f3a3620ae42618a630b991fae02887ab044e084c7a689f30fd6099c1e885c107b110ae062805104420c0c31689f70f0e191421549438cbe08bc4a183a50c3e17341838a88943701449a281fc9287182c31c41fd899a07f246dd1fd117f0844181433b87ae3f6c7e98f331fce3a7c7e488db222e0cea41dc307128620ea11ac9a504691ac67a683e1a6be0f5a11ac3e1046a3ef469b8f331fce00cc053423586ca0e8c1d08149158608d435891f30c8a0c1c30d8a19170108d60a4805307c201bc11a88bf14622a423d7c2210f5e476498248bf87423d344a68a190b9a0c1c2e383170cd60ae436d88bf024a286c3c342358c9608d42e849efa4a229123c9c7931a7a0a1c69f44c19d363e3413f8fd687c30d940a481db03520144037910515be031400a8f4d223a141455185ad083e0e8c1d084c1143218fc2a983e08f6743b413f90288293480c4f68149153a00ec52584ab143e27bc546883b13ce1eca525ca9d007601d43f281490006006c90188cf149618dc7224a9d934a052254bd11d0c6d0af6549915f057a120a54ad21f226529f61eb83d8942b0f041df928f032a068c04746c58cd616b436241498036052401d8075142a12ac9a68669032e2a34277866302f216842a8858b0a062d3441d49ef8cd227ba50ac149007601d43f2835f0036480c50a8a4b94960f5a0a4c149074514b629685291039279e1628c58829f27cc56f414986ca29f4255805300ea00e499f934d0cd2064c2518a190c3605240a785bb0572298c261858b1522279c1524a8d97b219a42e686391513133415c4a7d94fa0d92542cdcb1b9a236c6d04a81877e18da53eca61240618dc53cc35114db0f5c8b64a65a40618da530cfb914bb499c74e44c1898202348fd4a4d806a29322a1c62f0a85234e469928e93e708544f949fb806a27ea52cc04f00a220245bc4681898212e4340478d8faa08aa353c29d0d4e1e3252bcfa91a5e3e647d38f9b006645ec27084f5249529567d48d2f1f4e3e6c5868e9294a7294c99788de94a710a45294a4f806633a2526c03119e5292e2d5935f18623d3400746398c8618e42e347b38f664d6a523c0c30fe1290669b8fe91fce3f245868e9e947b192c32285970ac520a61d1882907511ece4f6800f00ea1ecc3258b4c94770fe4872418789ba061a0a7c66900a623542e784a30ba20e440a74a3186ae0f5a515d35b0aca287a511ce511c35287e00789ed0f664d6a50ec9510c0a23c44ce8469246e2ce445946078cbe181a50dc217004d285631b8fda942700c46754a0b87ae2cfa489c91310ce0f2448f4a0391e225544a884a9126d18de31b8872940325244aa8951182622e24ffc565049927ee0198d088893113422483a093f3462c24f4909a0d2413427a890893ef4ae402881f9018a092a4f9c1f709a527be1cb84a293db00448da49d395be141418249479c2e09ec6f747bd9d2e3eb413d8f8a897f274c0b284be8d8b0acc8fa41d9892e07620c5c6c50315069e2a781a684b70bb412d47b5837a49622cac0b10f6906662ca81988f534abc3de477b8e661ea22f3c7330ef5164e2c9894680d3179c0344733986a006a2dbc07100da01cc00d8026893f078c24f418d83620632208c73326bd0cce0dd8a1285cb06f420842dd85ba2a620ebc33303ad05661708158824b16dc092414185ca05023d7c1df0f5d279e88e8ade85e30bc450f49e38722) (ReplayFast.packedGroup 6 0xc3404292030cd630b4031807d084a10cc21587f101820c347a68ac3039627d41c491570656053417d810d045614cc1c888910bda0bfc501407d810a00543358063039601f40019157065605340ac836480fb018c00a87f101820c347a68ac3039627d4042866b22ae0acc195814d015210ac1c4843306c6170c06a822b22e60e442f6927b0132145408680fb02a61f0c48b803316161be4348809f00fa3d9c7b583fb1ed902a6060806b010a480c0548159871a08aa0a6c2ef25dd02a67a68ac313ea0d942e885c7024a0e240a48647075202a4223894c829344cc28141258a4e207a031c01505660c34042800f13da018c2e18363086610ac467814911a60dec1f581250f31023e186878504d62a541374063802a30b40318003001e0acc042814911a60df43cc838d06c9018e4f68015010a29940a685c306c60d84219806306f6023a0a6c01505662994469800f010a05641af814c82b329942808364829b00ec03a804d078a149c1c687988293005409bc08514ca1d943ea83910455030e0b285d8811b031c3f8406393da0c3401c825d00ea071c02684bf078a18f48ed401585720c440429203011a1f9c061806b00de2d9403180c7002a03964a888b911e21a0c49f406396ca01bc0358f4d1586480c3f3800305720c44153808500c2039421285c306c610cc031801f01820e0c049851507d603b400a81af024a0ea4116845909060b649518137126223a449d8159127104de59c8950824b0e44308406385720c44215843306c610945b2806f00d601841c48027024a04343dc8477052a11e411c853305b2254445c86ad0c0a2504031894a824b170c2e2842505720a9c17f844904c604941d4811508b2267c4ce8b39127d04962aa8a1c81cb2a641b2838d045e0f5c16c8951127e22e44a4865d1835030e001800f26b64a3c268408d857216b4042844b1e9a01ac03786db011a47cc1bf80270186170c1b183610e0e4a3c0869337054a04146e840c388963d3404683cd010a2d942808522811b112c15c8085011a170c1b184330186007c1c18515011d030e1b185c30b8a3d3436d806f00d6035401384c1018608d408640c3829a4cc2046c44b16ca0ae47a680d5010a030c2e0808d003e0e0c0498b3f07ae0fbc4a6408d9e9a1b6c5b2806f00d6021401384c101ca148c7a686db00de01ac013808509820394561831106be475c54880a925420ea407c808c81cb0f8c4a640c38572112c7a686db16ca01bc03580d506220214183852b004e030c049801523ca09745058093070a01dc36d80d526be25341ab8125026e0d7c0cc8c3f0576052426a829701c914ae15c844b1e9a2d94042852b0a460d7c8eb8a912542041407c82728a574d7c4a6835f01f64cfa225c2b9010a480c00789ed09a20dec22585c306c610cc467808e88970ae40429203001e13441bd837d13da16b4188852b269a2a3433484a30cc6064c0ca839107160d941db881d0a06112a295c0850572480c00784d10a022a64291c365071a0f5c520450186be29e2268c637086a19a42518471098111262e285ad054a041c223844907ce0ea424f829689831e0452884cc889717bc4f382a5240e2b7a215c5270a56206211ac15301f245cc3e180a30d221be45858916829b111c6e841499b9200cc67540e581ca0d046998fc31ec6146c3ef40e58df21bd4348875f014234ec89c8d26811b1b6c2d683110a460e442758411108a0524152808d0b160d9c9a085ff0c0e1ebc0728843044d052628291d706ce0edc28140a986ca289c551844b0bfd0216042843524060214054814906c610941d188910a6619ac2ba8bdb03f1052604283630292053405482a7065a0e8c1d088cf11da186c50c8a630cd6161c15e414d829202141b1842b010a10d40a489ed010a0d8c05483a30742233c33585c3056615540a68a36829302141b183a3010a10d49018085015205242998003084a18dc1e083bf032a18f41958a9305fa07e61778a02829302141b18149015207e41538b2f0469099e6c282851bb508d605481f9054e02141b0811b065a299208dc3c102360efa0fcc08506c607e40a4cfdf1a6a3ee47e884db00660d0403f86f90d2205244678dce83f302141b183a304ce02a40e59157010a0d841b1866b0a020cac0fc8221046a4c641d042359396372411a8a4484cf02141b0836304ce3e9c7498d2f1f3a3e6c7cc84dd16160eb4059c6f10cea4c7c0594267810a10d413342f993960bc69338dc884cf02141b18361240618dc3f283bf251e01d499b88cf0052170c8b98dc9068208d63788675150905368a882f104d502a60428363074608d40428433086a480c212806101520e8422c8951117206f424d82af0e7e24e434f8c0c815314cc11a8085086610d4153920301521f9c17c8f4d00d601bc1d08459010e2024468855507da053400f826304ce0a5c0fb895111724c1416c87db062f1ab44a04235846a02141b18316885741048308a751d79102613e82871d590c6e51b87bb07da390a18bc085086a480c2128061074211642aa8951117218140de8c72829b0c4401380c3029a005424142f9952e4d6a054c0a9046b281c04240a9810a0d8c054865f046a0a9c18b87c90ffe20d42a0854f0fa2204211ac0a9046a0c6c04283611e9a06a40358515021a007c07c81c505f203b406284092602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a6207851082b34cd46c6415187ee365209dcf7d213e3d2c040909c826f478477241259a8209fc6b640ffa17209fc80840ed81b6009a072d0a704fe402206cd0b304fe4032062cdb71b4a382c0408e0c811f150c27e860680eb100c1fb907480df15ac9134063a23a2a8a027c17102d206b2026c38708ad011636f8856802b005405a80d9002a00dc03089ed00ea0114029804d01ca0d8c21a84332406013c3358a9304ba19ac54986c500c626e44788949117225444978955055620ca031c66b0d8a0c3421282a70b86018c51b808f0f0a0f043228393180a2802031c063011e0fb41e083930c21018e4c28a21145e4b2431b875107564b9a027c015006e27b453480e500c6036400a803700ea013c40480c506c60662031c0e5086610d41b180d9002a00dc03a85bd009e0ae415283ed0b86480c6e880630c6e01ba072c015006e01d4072866b152644a400a80e50cd62a4c90184ab01da0e6407f40e581b2005401b8075009e039446a805326be480c50f80ed07320e3c59d833a81db005401b807500a60d92072c2b9002a00dc03a805306ca013c9af804d13da003c06c83110b5a0a9405c838f07360e643898b3b03a206b40728229059a31640a88639089d03961638b5d0c5e0c0a06cc015006e01442b0407980f22b7a06ac64b0a61031600a803700ea014402689ed24064d6c1238211043e09ac497893f027624da061ce4d1c1e0a1c6c940b3914a27241e489b4815b048c20f83610845023633489aa811322bc15488b2810b193c32085c880fb08ac45f822e80d7182c2d04015810a02243df808d0112021403e806b06c6480c00a806b011a3d34042838b0eee0d7c03083e121a622e449f895126be036415783da811b0224035808524060d8c117838b119e023425582fb01fd023603588cf068602141c5836313da003c00d808d007600549018a1f145618f455784a307ae391203ed15700f9023603580151a6a02247f08e9d06be3f7c26e8fc709ea48ac656408980d60e34042406b80d6005400180891dc23c2c68a8ef109b600cc9834089a4ce428c84c89a71acd01de13f902280df10cc467831a80d7298400ac06b002a021403b806f015a0054035806f03523d34046406f80d60d7c00a80852406003c037832d0c6e0e34947807c80ef01ac0428077011247a41c6878d06c61dda044c0771e9a01ac1b1806b06be00549af83d7121101de03b8015240621cc07088cf19dd01de04480771e9a06a40358015010a0234056d157064a05340ac408da406098c0288363068623542e6919103fa197c2d084c30b1623448d8408980d60d7c00a8085071a295203bc06b00760d7c00a8085240601d41b1804d071a2954037832d0c6e23541e2406f80d6005401d807524062962035c06b00de0054597406f80de01ac03b800f000600541968425010a480c31b928f137227f403e85330cd607e4193406f802a01ac0378077011a0d84044928f001e021403e89ed001e006c1c880ad0cd60c9c1338d850c8e09dc2c58dc2815b0c3412e81c70186465a044c08d075602ca037c01500d62cbc09b406b80ee109400a80852406018405681a915863d34044800300d647a44fa928f0e0e07144a888f1132622e4062860500de0f744948440818b1554115822f05ee4bba037c60507ba2502035d2030fce02b47a68ac300ee0054042806b00de03141d4822b045e14bc049924f10524c6401384750ade236c4d640c5886a0e440e5884501c9030698c822e811302b40448077002a03540d48f4d158627d40e291e9010a0d84219928f0e0e043429385670f92264c3e8837b26a60284063408980ee02b406a80c11e9a005490182630752022428a810d2632007c07c84811d5205e414a408983b6480c21a806f1e9a06a400a808504ce16fc2dc81a7024a03140768087038a07dc150808901420e0c6c281f505020c0c6e340c19e9a2b0c0d48015010a480c219839104c603040e5c515021a007c07d86a304721dc432387fe8183076c901839100de01ac99884eb0182072c00f808703ee0f441b341cb8e660314013838301260fac8f28b270aca092c2c586a681ab02b406a8077002a02147cc833913f60d0437c8691039608b41b08a56845b024c0ee8f991b8a0e447d2806b0f720fe47d041cb845a34ba056c9ed015a480c03185150331069e8fd84b70986127c30485a0818f372493391a681834ae48fd84c3034e298a059cf991a5e3e9c7cd803309b602cc1a040ad80ee480c21a8636813f46ec1154077934a01dc2558015013e19ac8af8193079a29b204fc077002a2cbc04f40a18112120a03bc9a5039601dc7a691e9018e47ac5364077934a072c7a68ac301aa0054042920300d601bc5b280c100ee0ea41b285cd0ba24d9405086b504c5028629d8447003e02b203bcf991f5201dc4fd868c80ef3e6469780331f46028c05092f702a601dc7af81dd249e20a41d4802708ea28d41f8810d020e0b1434c40c1839601ac7a68015010a480c06083650b9a17449b2823523ae098e4048086846b11144a640c19f4603047cc422da5ee3d7a060c3910181072e901809f00c6233c0ccc2f11b0903061ff8fa4813f003c042920306ca014c00180750072027c31b83a90cc61f8c0bc933e8153099c6e2409f87222cec31b407d845614bc3cc406380064a3c9ad4015802a) (ReplayFast.packedGroup 6 0x110626588e0882b183c45c8441082a2702307c8fb115a247449143838706219445184cb8b36183a1c1c6350706110420a8898870721641c184ca8c6b2174434891d109118661e489868c1f0bb470d45fb8b7a17ea303c8e511e6229c48e88ee8bf70dbc2e180c2898b131412345ef84821eaa0ebce491c4236ec6d48dcf1c6e13dc26d823303ad16f6045852793660432230c8a308c2226a27ccfdd1aea037466b44cb909a48344284495a2e20932226c1c908fa466a18fc65106210b76086818a85a319a446c408b86de10d404542cf9f763f141fd8fbe843700bc63c408ba396022a04dc1dd03de090424a408b813614941118221054e1554045821b06de10941b484fd019a15b49ad8adf076e0e842f78459070a0c7c49f421b8116026c11081dd048215ac102863706de20dc2e1800d059e030a045c36906de026c0ee82d101164bc497785530b8a16f440c91530a420d4c927408b85a20da41b7809b044608840ee85c5019a4d6c56f821b0c6e0d4c88d8297033a022c25e9304819b033410242d186de0da404d822304420c4c16e85530722132c2e1881905a249bc126924f1d86113429342d1857217142e181dd22de053c2ac82d089970c4c1b7820503de46ec2e285590996170c16842dd8136155416e822307424474108831306de10941b48221054e13e412686370866206410d9171231611dc4ce83eb064913e61b48bbb06dd0b7688e836906de2eec10242d1834e055a069c2b905ba0f5a04dc0d30172026a167c2b90b7a15d205ac29925f9026e06982250aaa0e7405a84f906de026c12f82cf0b860b4204dc20506de170c2f7810d013513e61b784f906d2033456f42cf807a43ec43080f7059d17b633b8ae081a703ac06984178b860dba1f0c3c1077e033c99240d386de034c1f0809b040a0da42fd80cd856a4b7a04dd35b239a0da427c809b048e092420b80cd244d13e61b4850509f50f86069822705b20dbc2128533054e04340b2816d060217b410285fb24b6495c1f084f90d5a02ca2fdc1ef09f517b69ad85fb096e13ee401836887c3496c92b8b370d5a17b21bdd1ab1726130c3a540d386de034c04c83691ba2105c1f640d3844e0dbc0868177112a05940b6837b040a078c04e805907420f8427c80d3108d13e610281e3013a0da41a984f887c3154c0f1809d003647340f7829713c6171441b855886f7089c1b7810d05ea22540bb92bb0b8a0dec89b80f907c2112427d836886f70dbc086822702ee00841d0860706f618da303c4331726055c93389168bf70da421985fa8bff499c7db429b9d4e499c7e240d380b20a6c06945fb93a6179c261830485a3097c1688610854b0ae44e982a484373ee47ef8cab04363cc22f7cfb3194e3eb410d8f2e8bdb4a1c44541fb83fe0ad40fd45e1848e06740d186188bb306740ca817a8ba30dac0ff44f9840a0ad427c4579a2da15e41ff83f31f75121643c887f1146226c2cd84848b8f171c04c45c983de07b414b92090f55171e92b925b085a0f622d9c2490bce091c3258645098a03e4968459181ae071448f458d898a18b22bccea124ce3efa2bac895021e1e4407c82a48763230c16d82e91189097e12f8905076111968448cc11da2161483f414388d611944e140cb8196050a02ac0550789148e06188530359069e29192670ae9058e0b181a68ac346cc78d41ad88124002091c16f02ce06b204dcdab088e4c840ac84f70ac2026a04ac095024515d67658fff04fe41f22b7c5e311c5158633084e709ba42da2a7cedb24ce41f2280c9f903f5055e2a785010ac104c609881568ac34dbc776454f9e4a19bc7734449a26229c2098c1310a9e1014224454f826228ec8584543905e0b6c4c4417182e20ba416d898c8a5718ec29542d196ce49ac168415792da055c85983f521cd0b4616882cf0b222e822a0c461138514ee0a284508a63248423089188a5f17942e5452b8c86192c2d94527821a184227dc3a1076e263a23cc47909f5148e13d82870a23499c8094501880a0fe478c44d5994209f464b44d1a4d62a2c89b44a9895212fe6c592671c1112a613d92671bc100ce0198d1488131024923447993763c9413d902e88af115c23c827d12c111e6815827b1e41115e848900304fe3b4a225c6430c96193c2d9444987f642a2047c3650b1e171c2758411011e26c455144479cd2394c1fe8e2888471edc22b441f88da23ba1f7c0dd19b10fae40283e381c2038c63743e181f215e21eec43506dd0f6e49682ab116d0f3681b8f3d197640f475a84f715c248a48ca4385927a0ba44a94383a47a2fa21b3c6590bf6201a16fc87510da0b7c435435790e2216c43a84a910d50cee4368b3710e10c9643688710bc221d209ec13d10d90c6e390878a86234994955885e85ff068c49942f18c86141a166c93105c62502151c1b310a90a560e081b71091099e05b804284c714643c5425da28607820fec1fd1ff107e67908f1b07f63c420fbcfab03ee07e47da424b98da35347cf42398b6a0a8a11bcd930932366203cc07906d908d613b810f01f2407a116c2872071086e27b823681131f3404441fda0ca09fc75e41f9850a3a520fbcfab1f2d07d613791511469072e2b183be838f0b44169821b0dc9071606b84671219058e87c879f02c506a67128e4f07f239620d3c81320ed05c64be82e31341)) (q (ReplayFast.packedGroup 6 0xd741028435023e0ad40c3928f23460efa08fc425054e05fc15a8433223a047c0c480b3057e121442b9315112d047e0e4811f049b3c3c8608cd90b0a437a08fc59b07f613e408f41c999a63c1485e858521a1047e15f8883113221f41a5889e811701bc020810f0032055c2768513044215141c6801b023e0724100835f060e18e42a8829301150726066836c823f44742d9820103de0db4269811f06b505fe26592570d5a496a0abc06f0082144c94b824d0a8a1554037839b071a0e5c27680410036043408781531d8603dc0bf81c902ae0d8c1ae83c1030f06a4059859b030d055e0868041021e03dc7618895053608140ab93050c720b4a14dc20106da1414269811f23ae447488d93050c8a051a126c5450aaa01bc1cd838d072e13b4289824c84e707b42f7424d84e60814020801b054e04341b18ec326a2055c0cc807482af1dec0ab824c84e7078c04e8201044e010400d833f054e0434087853b1d86123c0d781c904e610941ae83c1056a01d410882cf02e2181414d89d908ce116c2a142cf87d6260415fc2bf08c10a6e09f840884e708041b6850509a6047c8eb911d0199047e2d7811e84d332bc75085851f95075e3d581fe830f32cc7f98d3d1d4e037c0c341a99fc63f741fd8fd8832f03ec20e40e5860e0a4a062c25f04220c7a045c1a9052d01be0458015056e01bc2e1827280df022c00a806f01160394062855300e615541538bd9056a01d49988a5b00da1914039801b112a16dc3dc815701ee158c3b8413b84024cda037c0c50aa60394045807300de15541538391073a0054100806d00e22f6415a80750536298409d8269027d04ee110931905f1031603780c50b860d92062c13b011600541008175003e01c4036855301ca01cc00d85650ad615a428f86450c9601bc2aa81a9018a0e541988a5107ce278a062c3a10446089405c920904be031470741578c8a192c0d4413b80de0d9421a806f06ca170c037808b002a08042a980e500e6006c2b28391073a15ec2b585690a3e19143258555056a06a409d413f8b3602ca09dc13f0442075c05981570b3630fc09d8a2f0f4a288493387ed1b2104fe0c5915102ad03960458015056e04fc0458273002a01c403682010a8a154c039801b00de155415384350b860ad4149829701ca065c1678221049201d4998419784460e540cb42cf87420b3c2e284bd044e4bbc04992f124de1f7440c40e5811601cc00d806f04e600541008293052e0ad42e185c5086a04fc038806d0aa615541538391073a0b4424180e50442065e124807505f10396072859500ea065c2ac8dd085a3170c00d82a70f6e01a440c87ab00ea15b2167c19d078a0cc20abc82502b236ac3158446827f022c00a82b7011609cc00a807100da08042a2855300e6006c0378555054e154421a85c3056a0a4c08692972586225414b80b9027e165c29082d1059e4a3c03a815685a301cc1c89319077e06b4059859b24ea153a167c3a10ee20bc44f1427380de0d920d4c0390a2a4b0c07c8596833316d42ba415782ae499c16740e58492093411185d880df022c1b0806e81b703947704075a4b6495c265891d230d01be045807300ea147c325808b002a08042a9806f17660f940ba406f803601d427e82970aa6022c00a80710a3e014c1a3806f244e0edc1de82730b120b9400d82970b12022c00a851f0ca60adc06d80b9073a04340d4857881b7022c00a82b5056e155403082a707420b4406d93510331036e1d0801b052e16242c580a1269a06440c981070b6e47c406d822104be12a46c542e5870e108a168c10d0a2a03d40914273860e01d20bac0710b6e084c2624075811601cc03a408f8c6e298203ac01b00ea17042dd8175269a2cec0c98195032e0e4488d808e82eb05d42aa807504e6022c00a85c1056a0adc1a38061054e298c1ac819985a206620bac17526a204320bac08b002a0ad403a90070aaa09cc2dd85c100e20adc0ba42d1a4ae461c92d84b3132d05d6222808b0036014c1a38061054e298c0868895023e161c281813f02ea15c4023857907ea0b92139c08b002a15142dd84eb00e208044d8849480eb022c00a82b5056e080400d85550aa615141688075082a09cc8a885c6882b09241268211044249e420a4075803618e4045801500e20adc10080530aaa01d408692c3112a145409f813101f205d203ac55300361514168855124de09243d48211092a088407c80fb146a130c22b8523034e0fc403a80b305d23b6a0bad31902ea1db22decee5201609ec83b44958f520f9424a457d9f82499c75142e5a4ae496c172899684d315ac058826882f715f40bd41a9a4ae265c21481a884d319142b3822704d20f0450a8147019515b604e857116862ae45a4896b0ca901ce039801489974a1c45244418bce4824262441584be1d22201c0e301c231a49338c7080eb01d420183f7050e3b8a1f1d2ef142904b6201812c876f0edc2b6426981624bbc049826887bb337c1fe8cda81170f7404543839c5a04b69338d9e8117022c09682fd05f60bbc299838306de10945014383856e022a096d1cb025a02e41ce808b06de19fc2e1810d03164544308412d8aaa022c15385bd0bf60da41b78347084a19fc33582b70b8610cc549832b035e0e0c20a860708824bb4096869b0e4e132c17683e31b8d132e4bc920d137d) (ReplayFast.packedGroup 6 0x26c40c18397068a170c2c3858b0f4e2cec06282b7044e034c946841b028a043c44a810d028e4c3411c81af14a6023c0b882d5029f18144ec414594a6290c04740d38b82170c0f182010d5e0db412080cc817f4d3c05f825f038a3ec2062c54d00de001c00d83970b860e3427589b1041e1e9c53185c1068a05e41cd8227018a053c06981990571034e00384eb0a9a006c037839b072e170c2e08a63071a26c410787a7044e03140a78b3b02f24d3c00a82a701a605120a7cb3b02f2006c4d9832b021a064c14a861706b103160f1826909fe1aba061c855110e2dd4451408586ae26740428fb0811f26bc84784f71e81022e27c822d0351021666180dd1abd001e2aa854d000e01bc02f84ed07360e344d991850cd604341cb832b044e0654292801b11b20d741e0827d0185001e2aa808b0b9a04340428015086a001c00d83670dba1ffc2a2855301722044047838d258247dc07c815703ed023e0fb935b1d5203b40629221226e03e42248403057d02162e680b50b9a225408687c90ffe001c00d80b907423b0c10481d9044e01b403887b9078a1f149274007811604342e6817b002a059c042839706d205bc003843308ee2e4c1c8839d0dba22540478089049622740be408f844e173400a83690866006c2a9854510221ffc2a8880b06ce1b740a7808f098609941ad911d2609023e00d829710a60194910808e829f165c0a7829e82f717343e48085021a0e441ce816f02ce082410181d9044e01b41df817b047e20521b3c5470a7e1544333435987ae39621a9d021210e09ec784434b81ae071219dc8ef085a229a156c91b05590a861c8842309050a0e76a900504ee40ea0a8ca630b160a7c044839702a212a46c44151821a233c0b7816705420da2062c0c502a20a0c1408f24864b241c170897a86230b542a042f982e210b41d842f392e6400c13b8ed285e3158493385bc85cb0bfc40442df88ce150216ac45b08ce271a169c2d30792203c42b42d3930622141b3410387da040a067c0cf247d0b4617983b4859f01cc8e542c983be1fa2163d2030fcd0a863298914853719ac437429588661042081c103105509f648986a5016507160e2853084df216c43889d5109508e6761857f0301066e17f8238811f4d6c04740958336068c04a4247821a022a122c24b062237d2116c0e301c231d20ecc3610411073617f82a0831306f414a410184de09b4080919c830f09f47484121898616c4090417d9d92499c82441519daa0a1484a40ab81560732045c1510116362c1418d9e82a337d44e78d88827f18ec22540ed81da1c7414182851da103b638e822d1d790316755903a816b0d8c104408b85020a1470d408184de051c136407582a2367a032c3530ace0efa02fc0c500de15541c68075044208940458397068a04fc03280ed02fa0bd40408637003609a419b8a5f06c60d7402f8823078102060c28099016a37346d08dcb010236ca0c2c35f019905f60768065011601d42aa806f071a0e5c181830f23da026416482c702fa185c6ea417d83a20cdc15a83630b8a210410240ed80ca022c03a82210aaa01bc1c68397027e08948e680ed05ea18dc8e68099226e054c15a91ad02fa06541238201030d03b6045807500ca08842aa806f071a0e5c04c834509da0c0c12284410572006c0e880ec80cb14cc045807504421554037838d05b20e5c09f8345044a05fc11891cd0166061417a8065226e1e9451084ad0b361d443ac86c70d7e3a3c36b876119ed01962aa806f068a14cc045807504420e3416c8397027e06140bf91cd09da006c2a28551044a14ec0c4863705b205fc8e680b3056a46b40be81950c5a091c183820106ba019415f80e301c2319a032c59b00c9062611091cd003618dc11085e103de03b414b8195102e165a0c2c075044214cc16c817f239a01bc1cb838d0116006c27683030c6e07440768440827f391c09f82f5146e44dc0a1ce4d07f6390a09fc30323da1644723407580ea0316168935c80eb01bc04582d1269e15541c68075066e0d8c1ae8dc70312097c16a91ed03b101d6037839b044e022c168934f0aaa0e34062807506c60d7423282cf23da386c50a813e80eb1554037839b044e022c168934f018a151400d84ed028601d446c4143a6b60a6c268818a80eb1554037839b044e022c168934f018a0e3415382b500ea488488e80c3031602cc0c2927b0286244a168c39700dd0a6e5118e128527058441e8a36848b0a6413285e681db1554110822503de07b414b847f06061724904824501d909a688e8adf07c1061676a8d5f212a420c27381848393364c0188cf8835332bc06f8d3880cb33948638f2500ca43ba0c4c2691fd5055e23c81ad03120afa0a2ca490649022e045801500de010427685450aaa0e341cd839700360a9c08685510d9a051416c816505ea0ae4289810f08a215d400c8079084a0d742e28501223a06a431b81c905260cea0a2c06f09da0e5c045839b071a155408686cd002a006c0ab835d08660a6c5c9814506f50a6e76183c10a760a6c0d4c63703510a6e113935b059e084431b81c905be0a4e27c83fb07de35da0abc06f09da022c1c685450082006c2a880150572144c03c8574823f4824181408b80de010494b806f0a26055c16c855507360e3402083970a660434087815305ea14ec00c808b06c6))) (q (q (ReplayFast.packedGroup 6 0x13419f800b041202d4945806d00e217348c888d5072e16649a58b3b071a11541df805f02ae18b40d1935f052e162c03480b305be10e43ba872514a6102a034ca530fb2242202fc0070086013400580b5071a006c2e6820900e201b4101822504420482005c04d09da010c003822504420b64299801b054e0adc2a6838d00be16642e0820f0b86151432389b10af6161c0348397068a113c8e684a3011e0c141b6820102ea03c400580b305be278421c83f10ef2070c37692b68017294c86a8d731f023c1c85f90cb1ea21374018807f0a3a002a047c095052901a602182b7000e01342a6805f0b86083c2e0838d04420b64299818506aa0db41008397094605fc52989dc809b010c003822504420b6400d854d0a8a154c0378551041220340368071011e47340ab84d300d201341c883310122166422285870b16463c3e289e3112a028417d80bf0aba499c6e48cf301c2222442b82bf0fb602b2050c06f017e244c2ae80d724ce389a048d1cd10221ffc3e4906f0ee216341f3838880d3473446a836515460f942c6404d800e08941d084590a8a154c00d854d00de010c047815709a62fe411091cd04620824038806d0aa2203416c8533084a01a42cc93190b7e28642c3858b009a0af405082f5017e02cc21c87790dda05bc6e28e030156137452686d103864ada034c2250742116411091cd0a9a01bc10185530a8a14cc00d829b0f9217242c68069090605dc4e280b30b3605bc0be408f8086001c2a6806f041201c40368203044a088400d80c50152023c2e683650986162496f912f07a22a4404891f0815315342a980c50086001c037820303c60274104807100da006c2a28551101a0b6429980a90b7e191c4d8814903fe0dfc1e840a98036154414d817f01521e6c44a929711ba021a062c007044a0e84021854d00de0824038806d0036154c2a28551101a080c11082d90a664c6406281218c8e26c42c5815103fd031600d829b02fe02a2061c9e9115502fe3778d92815b030c94d88a281573adc74087291a15023e06282968113499c6fb4079a1b23c1c142905c80870054021405b9236107c4a94043811e001c2a682250442006c02182fb060215142a986cd0156016c1b788d5041e0e341cb834500f209240cd935b011202fc125887080b7010c366800706020bec047854d044a0b64299805a8157010c366800706020bec047854d044a0b6429985cd00b71094055805b136d02ae125887510e2119c09e405b91720abc18b40438aaa023c00382250036016c18185450aa6154440680430b9a0dbc1078397255204340564043811e006c2a985450aa2203402d8007044a0884219810d0156092c04489b71236022c1c8839706d2010c4e982e48157216c425886d0d0621c202dc08f000e0894299801b05de0cb4335915f00b606442a28553102226c422283d714c60a841ab858b0496022c473891b07b5023e2a68085000e023c1c68015044a088400d80ab05f6017c15c85c30b76083c897834506da191c17f858b054902ae2a68085000e023c1c684ed002a089400d8397021a02ac10785c11362170c3d384a3015b09bc30b808a8157001c042854d011e04341cb854509da005411285330036017c17783230eca0acc46c842506ae022c055927b0c2d02ae1498098811f0bf430e805e810b153403740078aaa001a031c49f03fd001e042808f0a9a001c2758599003602ac1898bf90dba018c19f838d041e02d40ab82090406464446a911d00da01c402681d7072e051c59d8a630736162c113823f015a123c0d78121050635840a7c311016504860b882d502e20be40a740ad8302097c0908e0e80c7021404786dd003602ac5fc83130a9a001c27581570412080c03680710a8a0a5c2a885890b0e162c40681c702f6089c1098241015a0cf4031818314a60bca0c1c2f905e105ee05c810d04be021c6fa416f85a60b02055c0ab010a023c003801b0412080c038816f03e60a5c44a81f082df08240368203136207fa05fcfa51f4612647cf40ab810a023c2a6800709d614cc00d80ab071a083c0bc8a631362060c1cd8397269e1b742c3858b0f4e2034113820902ce16dc53b825f02fe02fa055c085011e153400384eb0a66006c0bc8a631362060c36e858b101a05bc104820300e2174414e81f1032602bc53b80ab04be05fc6e3416f810a001c0bc801b09d6060c4d88a630a9a023c2df820904060764036807103c607fc04e81f1153e124a0a8c5ad0399048614180d71225018e1c88062810b0484047854d000e13ac00d801502f2111453189b103061b742c58085071a0e5c1cd83450f4e4474113821311ba02241258151021a1b3415f863720bd05469a78244810b001c53185870242162c3b4854d002a023c042810d0172089c1b7810d0d9a298c2c585870dba0054189842508660cf42b58241053e18dc04483cd11720b341c2892b03c90216042801506dd021600a800704ce26c40908085044613ea042c08f000e04841898a630b0e0cf42b58435084a162c3b486dd02f2006c27581830a66089c109824111ba05449a7808482cf007c0a3821c8243023c2a6800714c61b742c5812126b602247cb8e9304f63e1a0abc1ef0405021600a82ad010905161fa8d94818b080c2828364811f153400384eb0b32006c037833f071a083c1cd817914c6) (ReplayFast.packedGroup 6 0x123496285dd0bda17f203dc53d0352157c188854b0b4a0c3c03d855a861f1234187407b84fe01ea188c3fd0c060c442ad83fb07161752188c3fd0c06123457687090dfa0fdc26785dd06ba0d24279430f89be29fa186c38d1422156a0d4c30d035101ee03d85d2814b10c433480a4861b14f41ce839b0c0610142ea430585c222f2001d2350a0e000a180c3011ca2099a180ce5904ce0fec72742ff8532164a14bc10d0361000e00182968497000c12542fb800615fa0ecc00303b105be001816e82af000c0ab41238006048a17cc0031119013e001804e85e7000c21541278006049a178c00310310b96001881c80b3000c02c42df80060cf216ac0030b95020e0018082859b000c26342bf80061242124c003091d0916001842e847309dc6f7423384ee378210ec28504cd083617081b0820304048e441e584b2239a0d8c1b11c2d078e06f81e5227906c66c581b119022b840d881e31c3232046c582078d7219e40f3cb0509621e2a0d8cd8b036238240f18e191c1e081c1c583991c1a33c4588875b0df60d7c0f38aec840f383c70a81b11c120d8c709849906be382c0f18e191b162c3457a8cf10eae0e3c38d864d1c19059e363910d041902c605884d3043a17a40b341e7875a382a0d4c1a9000d078e25f800700e62a0a0d8d2671b15069614082751b0d0686108844081d713dc11c40c383da131204ec4e309ba3fc2042c02d0341011e0d892910185000e9018085000602740f181a50c9e0c4c18680eb040a4a3403983630842495c0238429132d03ae901808506260c34167935a810b29bc55c809d1686296c3158a2480df03ac0e340038492091416a82bf06260c3c00192ef013a13dc2b884db00de142c3ac87550d7e1d7c53982cc80df0214189830f00064bbc11783a726322a92025c0850455000e00182a705a9000e001806f1641000e04e81e3046601bc1018207145a2b0400181e700962dba037c06f0ca619042bb42d5813a078c0e18207813a078c189830d040e480c8b4935a85a7021411742cda2762b52124c24915710afe2b8926715e10af63048613093d0ab61dd83a48197032c1e042a58b161922151c57310e50a861ae84f2853f18644c54135826a467214ec4f516d228e43a8800116790a6e8df863e852f134c3cb858f0c5106f6270913a836f119c0de419b856a0052047c33f0335010e0478497008502460db809081370c4c04d40cd819a082214ac30f1249089e66e83dc81d708bc0758226811b19a42e7808d118d06f60de842d100d06d60208766836306c40d981b5109d09f66cc8d9f07f63652075c07301d5088e00a91ca81d7088c07541bb81d20b22094c1bb05ce1a84094426f84de3c2c26d8ee084df137427490a284cf0e0c0f4c26f1a0a39a40f48c931b3e13741af80731c6a001c735827d04cd0a4e3a88675221d09f62a48aea84df07a4649827d1c820d7c0398e35000e09bc735427d871a09f4735428380e6001a13ece6903d2324c6cf8b0d06be38d20f4cddb1cd207a4682839b1cd6367c57086bb0ebe2bac13341e99cd2025c13e8e6b00c207a213ec6731c6a135c06e802b13523904726838b06ba399472f84990f2a367a137c5191cd239344498b0684d31374890890e84cf0e3c720426584ee075a12ec0af0591095646888268497190c325833c8493499c2b842458ae2025c9338a0e847b4bcc10e42398d822af2116c2cf000d089600e83ec8443374c1ff8dd4828b05146cb40f788b21a244a7400b81ee002a109c0f90efe49da0f8c42d0f950766295841a83af3acc0f880350062404c6a381d7073640d20ebc1f11d6640cc26e81d71e7613dc28687550ebe3acc0188d47006a404c8198aeb03b107c60eb8f3b206613dc51c8eb283af3acc81984dd0426088481a81f11f2a409c07081d6844307c47598f95206608841129019204e038455a8d4715b60762112c221204e07c47ca80e306be32e2110c5111d65084e2c0901283e33acc2888eb3206607c465c81f795c207ce37186b883e307c41b182010b9907c690181f1197201cc43941f19d663e548198ae1173a1aec80c86d315be08c412a41e981d6001a0f2c0090ee507661c7901a83af0e6c6a341cd940a16da073c0e702be023a0e3c007045d0716271825c8387080c00a41c180624afc57c4145828a36320d7c11705561ed20d4d1ff002a03aa009c0130046043a0cdca4d149d06662d587c6832718f44a24185840200520c1c473094d015696f805503fd02560ce809483030bec117416f8cbe05bc297880080cf12b43ab86870e36019c21683d282ff1c6c1e9417d89fa458a0a1c1431c8d047e10f811e82f7137c26b8ff282eb13dc0f441718a363d920b7c63d0c8a18920b2ca330b99055e27785c10a5a1fda0a8c3f71991052611e8e6a80bb076c02e8026828f13948ba413d89aa09ec1438cb88263336464d827f196904864a38d9a80df01bc115410981ae3c9c26f8f2881af137426c84d71e550316878827f206102b65f68ce681573be4864827f202d02a679190ef04fe40b2050c2c50f9e26b2021c1c30085023e0e1808f0372221a04ac1a3020e032a048c1b10545023e0e18043119101c6961813080d30ce474b84dd1f81007654c801c80bf09ec6e1404d96c22222021c1c11059002e0b28108800f15540218007044a088416c85330036)) (q (ReplayFast.packedGroup 6 0x1ea2017c02f006a32520c3c187207d030e2719138801b0034061408f811e0b720eec035047904a6157812882af07740ab40bf854e02fa149c03d252d06ee894803d03750a0e51c8b69075a0a4a0a8cccb02a233320a0c46d028100f6116803d008207a611781c7a6320ea207cc34306c9034613281fc806700cc01a80311acd00ce0198ee0819729c489487c480ab489400d80ca8053005c0148073003603441b18361251e015496185c3021a001c44a84f106920bcc8e8405580e6001c02a801701a204341b18029021e03e41d481771d51015600b80d1021a0d840398029021e27b40e380f501f22344947921d136201540e141c7802e00a408780f501f22344947926281a301cc00b80d10b9a0614086889524de001c0e3822b23a20bd4161835f0d01034600b8029021e043444a81e900e6001c8e881c701a20b320f4c01702f3043490e8178839312dc26185a902c9005e87b808f05ba005c1b18cfc804736640188cfe802f43dc141808f05ba109400b90f70b9a13bc0118d9b06be363c27a81c900e6006c0008d9d05f2135c56d85890a120f1c3a88675069e10340f48271871636420f4d35d14a5008e00b80890062023c16e90f700020d7c67a8d0109ea137428787510cea0d3c206840f19f60fb413b8cec802f023c16e90f70002005c01181e906be33f417c803119f6340467a87e1081e09c217cc0011b3636546ce8d8f081e135c138c4f526260d3a0f4c28321ed008e04782dd06c643da00bd0f7002e023c1b182dc802f43dc04782dd06be023c16e90f7060e09c431c80230b56005a011c08f05ba43dc18382710c72008c00bc2450cd2005c87b808f05ba0c1c138819b22a2480c00081c900e607a41d583bf071a28bc51084f5069a035c9894023a1ee01cc87b808f05ba0c1c00b863b05f2072401185a707d209c49018639068623641c080d5178e11c40f4c0b30b3607a200bd0f7011e0b7418382710c7e16ac317865f05f20fa4011865f002e0452138c2e50b76083c1af85e304e215ba183c08f05ba43dc18384ef041e16240398971017a072400d856319fa480c31b82b7008a10b492d8a131b090b765268d8c82df05bc16e4349877e032c07c8a3c83830a0c0e0433d8dc61d720e0c22f14b606c2041c58b01061682010c0211b9d06d690e810c833f06141b740219d3a00847ed81b51f72145c1ff83f51fba3f640cf8021036a145c7ed8fb907ea3f641ff8a191fb906d60108fdb067a3f8c20083f71fba3f641c58fd11d3a3f7c26e8a3f036a34d40a981c0867b0d247ec833d041d0d260108fdf1d3a13747ed83f31fba0e641c58d351fa24c5c0e0433da43a06d20cfc19f1fa23f8428c92bd086e291437886fb06f201fc51f8d348043373c0108e9d067a0d247cf433d9d3a170c7f1833d00823ee42028fdd26320a1c7d74349850a18cc7f1433da58600866e7833d1fc63f641a4833d088600821a4c3fd1f710cf62e18dcf1d3a3e7c52e8fb9008209dc94b8f8e848f1204310861b048d0ce6086808886633a9413f8f9286570c5c37f418f831e25bc821839b0655063e760818f208629d4834418fa0d6063c65f906906560e3c829851913ca0d7c826432b9f46354482e80e120d2063c65f822d06be41ac8268af5079e1d5c3aa90530d1e1c6c3af838b01460f4c29c846b20cd063e834822d20d601841b78ec110722b846a886bb0ebe2bac0c74045808a237a10dc03504350c8e143826684cb0a1413242c3a51e0f8a151c5f3210d09a66bb803121be1cc435c867904d243820c7c38f20a504e609c818f0dc20b0a044c0891bee0a8c6e24089867e02246c443178a321c64385875f07960dcc22e853485470a8c63f8dfd1c060d7c1b180731bf237fc18b80071c090c5e57a89eb0eae37ec38d838b071e3804677849911f90a8e18b8dfd01c601843eb820905450c5e701839b071a33bc6fd807f0d561b8c34543138b36099a188c4290e0504462dd81110b3a167c2b24187850e061a187d0db0bea437215ec2bd13610c362618587094207fa089c453022626c43db42a18082162c43084810c9109c61aa8589179d08861108dc8847b00b464141df8e0a1bfc35f870b095d072e2cf859d0aca20d20d4d26b0fa504762d682b502c9020e167861d0106187c2c581df05ee09c41368903003e06a41d240d586fa072a041c2f7243a162c13882fd043e09b408e801916ba077c11e84ef071e25c406a81110ac602f40e88082847b162c138801f0c3e240c13681df073e06a630a860b099a1ec426040bd846202f42b24063840608240288062804b00945d2418f804a063a088c6150c160912078cd85006a372202fcdc700be361203dc7b105c9015e11f823c804b015c52d802524ce1692012c0570b460094301835f06ba17f42ee84cf01e217542d2810d02a601ec22f873681e30e5c1c5855f0ab62bf438786bf15c21692012c4f30916180c2ee83490e021bfc33d87350e160c34508855f0ab6135c1c585d501e2054c03d84cf06c600942fe40f18082122424581b510c204442a585d301e24dfa03dc07b0912121c23783f30be2083c2a5407b80f614f42d181a90542152c51f805685430ff41cc8602835317540d4855f0a7a17cc26f807b0b461014301838f0d92156a03dc53d0352157c03d85d50b4a015c20084cf080a180c15083110a96) (ReplayFast.packedGroup 6 0x16842c5827b204901e60298013032101de2fb830e8027014c009807700f208b40c280851e0e335486b90d501a3135c065c20715ed02162e1810d02e60d742218185049a0d741168131022e032c7788f0b010a3c32065c27f2046409480a80858ce6008203cc053002601e422180d1008213bc041824b0b7e0434960800b112a2e1c0b6921d01ea237418685a080f3014c009807700f213bc041901f00ee063c13b8f0680f3014c009807900ef010403b80850a2610940868b87021e0b340658505146a45c40fd40cb884a0db2042c22d00ee10940ed808506da46442898041021a4c640bc92c1019622540b983a5059a0ee41c44085884a173203bc22d0a26061421281db00824644086810f2632032c0b982cd074a073c115401380a6071403b80131eaa144c1fb8f4e80ef144c042807707ee3c1203bc077010a004c11680d70082008427b850b14721d440008031221a05d45ea828d04fe084c7b9821f1a8502161168013145209a203bc01321be3c2c14980768027010494b8513010a004c7858e731d5a3c1414781691de20d7c64d822d01d6044e26b8f0c810b144c020929703ca004c042835f04a21374885875104ee19d480e81ab2029021612880850445004e28984ef00821094005810d26324b04009889502e6044c166921d0b42161c0be822d05ca0e941dd8a5083cb144c27780411ea608b40059319021a05e49608013112a044c05c82cd1a4a0e94018838914720ee455f41c580a601040e281e503fa3cfc739929704ee3ce20fec1fd03ca01041b182351d7a3c2c64d929709ee3ab41479285221a1d44582822d1e1908d60f28041046a418494b825184ee408a11ac1fd06c607940209297010a32f4111c277196907f60f28041031e08d478341e5845a079486a8f511e0e435c27b8021160a059c3ac8f810d7e087c6568d7283cb043405c822d0b8609a20e2c0530a26110c98c81c51e0a0fec78441cfa49e0ee417a82c2838b144c0e2827f203907161fd827f204105f60c7905b07e6417a06dc03d0591014e90180531ace428c77081f30ec1014e06d8231214608b4852805300f63b840be82011e8a13dc58287510eb2443435f91190e6105f60be821f20e63b8406d82112146008411690a509ae08c4663802d15ee1b4435c86790a1a0c542589275038905f606d822d214a08c47bb8ee10876030a06dce21045a036c1179073017200f4770827b10c2402206dcee1045a073c0f283a3045605f497782c50596402413b80db05ca41020f2c22d214a01ec0e7805303ca08043f7841701b5079610f8f77214600840b38f4480a73b8403d81cf20820824029803704ee388412e9008839b08b40e641cfa1323b84851826f16d21d6471086bf0ec2296c6b341a184be068418f412d825a36320ccc03d021a043c94b921d01ea132c0cc8997023207f464f86cd24b50666086921d099600f408780f5039e225494b801b129a0664218860d24b60a448c38827123905ae0b584cb243a09e40f2846926ba496a0f2c16b099615547318e61067a14e20b5d35d24b610b40f28467036e05ac72c874703721bb494983d5255210cc8e14047808e10d492d404787aa109492b81e5008e132a0fec2a704a9011e90e804704f20f5421292570d0611a40fe849d093618c444480e30866265c08c8413227e04aa0fed21d04f211a41ea925726b61cfc39e869f0e4a459c0d78407060a461c2cc81b90bca0bdc15a865f03f90796233859b181206da0e7c03d258506e6128897e836709dc6f84191845a4cf20c6ca5b00dd06260c488ab055222a20c4c2af055623e20c0c5ad23bd001e16780070301060e15b88b4822f35dc40d8d14812302440c488ea81ef197c29b40a5822e009203dc8b900f603dc49781170556327c4a88669014a0b6417682e911e2476c49f40a580f622e407b892f022e0aac64f8951014a24fc0d988f108fa029449f807b117203dc49781170556327c3b28950814b01ec45c80f7125e045c1558c9f12a20c5432d813306660ae4478842501124a9422c8177014903de45c807b032206e449f813311e2063421a80f682670abc2cd92930dd21b6414586e70e9a1bac354865b08da1e3c0f2813281ef063433488b900f606e449f92930dce1d340c8859b254a060c07b41b9831a073c8b04191831a01ec17682e311e2113449b418d80f622e44a881b70e8e1bb4949893f02d624dc177818d05da10f4478418d917201ec0db87470dda4a4c49f816b126e0bbc21e829682d7166c2ed82e315f5029603d88b9044621cc0dc87530dd61d0c0db89510dce1d34374872b207611cc4a786890b320294188894880f7255490e88b911e201ec49f868312e2254203dc95505fa01ec0c8921d11e206cc5b988b9044621cc14b82e1126e218c8d48927061602ec33f892f22a2045c155818d02d6253a03dc955243a23c40d9895108d22dcc33288b904460b1c19482a705660a5c49782e1184a24dc31b85550bca01ec16841e584b6175c48741b3a30a22e421a82fd05de24dc4aa81cf044621cc0d984a508b24a0c62e81e5125d09e6391890a84a32564128888084d309a4787424789c64caa113c433225d07f631282470c4d03460fe80d104f1003e4f6800f0076014401341678a362c1c0b3875a82a3089c0a84197803e065a11ec22902e608aa01ac02703da)))) (q (q (q (ReplayFast.packedGroup 6 0x2042ce859f0036480c05e81b30aae187c22c859902ea0b9c026802509361cfc34f8725035e101c4ae83d509361cec388810d0176029409781d113220ecc917834706e22a6c4e691c2814b02ec24d87410d2e1cec367823b02be082c96a40258b3e167400d81b32406487422c8557017a06240b4817505ce0134048861f12be06f4480895b004a039c34986950d9e459c11d815b041604d2012d21d08b2006c2cf859d036602f49018081031205a40ba82e712020134086815508ea06a401282c1014a089c4ca40a588ea4c6c4cc4025817a256c18581b312be024419c80a5004a170c4b48119023a44bc49c41758426247c12681a3121505a60c4859d0b3e006c90180bd0366116490e8101033a05d41098169049a068e157876e833b0b9c0bc4189a406487445682e72406232c080c6570259020623d818905ce020490188cb03120b9c04083f1084a48742ce859f0036187c2168901127a047408081f50a521f4c0ed81d883134874901847b115a10b448f4081884a16742cf801b0c9648740b282b701020cec30f91848103187c8c282e100361094466859d0b3e192c0b282b7010207d40c487d316a20dd20c4c8b1085a24d2040c01b084a16742cf864b02ca0adc1eb401b8c3e1824172937d0b3e182432f82450b560b7c17284cd0c3e487404082db05ce006c47f88f705520672040c60905ca0b7c90e865f099a167c30f801b048a16a42ce80810b560624192419d831e109c23d89008313043419c8275031237ac17084291181006e2668245052a08640f240118022006a06ac4b901a9003600c800c8163007c05840d589920352087c03d021d063604b8eca820f07bc136818d0ef6086c0ce81a3020e0fa42f5876a84b7499c714406b8b0e01aa12ac22d00f9094e46a85cf107e08540f2421b847e1dea001c1930005077610d81dd1b19094613d8de083432da46c7412f859e04ba0ccc2cf033105ae167816a832f0b3c0d04091859e024200dc01b032d00d600d8034801f0b3c00d800e81ab006c06a4111803604420e5c01b0395000e00d80028297006c0a5424d859e09e20a7c2cf029d039e16780e683b3006c0ec409580360252026c2cf0099092e00d8454848f0b3c2654045859e011209fc01b027d08d6167831e8447006c211421780361072109c2cf1225083600d8820840f0b3c31b41ff80361ee20fec01b0f6d07a600d85de83cb006c2a841db80364d020e8c2cf230d0716167899683870b3c92b41bd859e496a0dcc01b186106ce00d8562834b0b3c0e84191859e215a013c01b004d063600d84d283030b3c44b417d859e22820bcc2cf111105d6167885e82e70b3c4334169859e21920acc2cf10f5053616788a482830b3c43b401b859e006a09cc2d918bd04c670281b31b3904be13c820d037104b6901807a825706340d8411b8852464a052c3090149045e7f88ff30be63faa089cea31cda029c74b4097822648e41cc80971da603ec7688ed5022e12641e987170eba0e3c5758ece822f070464c8ed101c63a5204bc1c11932025c6868ed107360e641c78ed91daa0d7407d84d71d9e3b343f981158656277a04bc097022708b476c4097812e48e207dc1c101f608b484b40fb81f614cc6628ed70f1608bc28c838f210903ee76b926720f5036e26e8112816708b41d4408389de020a039c4f509ee3d0a023c1b1034a0222021c061000a0084039811506c900a67e6931f1e6900169018069000a499c7788f0b09ea2c5c0198a5b1b2500161b4801500da01cc00d8365086a10cc034822d0832001494780430386499c54f85b70052366c06d87b901ea3c540c083fd07f207fc79482bd1e4500a61d584ad0ea21d5c3aa86750dee1d7c1a0910f0052363c77d80fb037a1ff41c98eee8087018421282a70336170c15b91870086495c4cb80470332235c0ac87fb088d00161b2836900d2499c002822d1b36296c0f44005802a01cc21a9267045a1064030832f095a1d5c3aa86f70ebe0d045858117000a363c77d8d11037a285c77780fb07261ff2002c001000a12b43aa875f0eb21b543a886750cf210d4022822d09ea443c1a783af0232045418a89fd0cd60c9c32b825704a60434489809105b20bbc059830b1b3a0a7c25a91390271045e00a8061056e045608a804c80d3045c7e080691f6e13d428787590d7e372474b8a5b15f234ca08bd20306d201cc00a8365086a014c1168117023610d4039804d045a018408ac045084a0abc097869d0d3e459c37492930166197c90e891306720c7434185c3022a270a08dc045056e27f4335832705de195c489810d01220b640598e291c5638742cd89e50bae146c57d81411315045e1b2843506d20054039822d00c210cc212928f025a18f408b82b713fa0c9c08d814d021a36e47148e2b13b6387208bc04324ae496c4cb81190256066408b8e291c5627ac70e412da51e0d9421a8369002a01cc0308433084a0f141df819506e24a64021925724b6265c08c812b022f495c34d869f0e5a1cfc0db84cb243a09e4086843f0d0605ac23a899a81d7139c12340a1814208ac10b89f080eb01d46cb40d7825a365a042c30304be06c203cc40104cd01de03c8053002608b404280d70bf201dc27785f10b42162c1a940d7845a02140e08cc121120344768407780ee0a8c8464085a1163c3403b84ef0be2) (ReplayFast.packedGroup 6 0x3a8474d83ad02290466018808b19d608b401484e306ba0084018808b07320e3c6e68dd71baa372c1d683170eaa2da206fc08b18f500c6116807b01be32540188c7a81bf08b403d802102da027c6848ea701be166c0da811882db01ec6758d85005205ae41c8dd68147480c0514025a40600920b4d20303310596901819682c7480c4de404da40601320afd203048d0116901804482bb480c109415ba406081a043d203010d05669018a5282ab480c0e24153a406070a0a7d203037905369018b548283480c0c8413fa406257209ed203117504ee90189c28273480c4b14135a4060602097d20302f904a69018178823b480c0ac4119a406053208bd2030281044690189588213480c4b24107a40623d2080d20312ad02ce90189668117022c08640b18bfe3a62045c22d017208bc0b680b9045a08ac116808b02ee08ba045d203243a26c411680b309de01040ab85a105f60ab4121913280f703dc058807b1d46027c6eb407b81ee01ec64a809f18f501ee07b8021045a00a403d838f02f60d74080808b1d32027c6e541019d36027c6e6408b8a32277c3ce853480f703dc1cc838f004208b4014817b022e022c1ae807b0b3646847eb81151fdd02c61b180f680ab015406a928f00ca02c207bc39914b60cda076c83919d5022e65985f3195d01ee7e785f31f95012671f8daf1c661b0c6df4023a40608d40d8401189c614cc1cf80110046433c89d875b0ec61bec35f81e10e1a0eb41af90c4804714cc1cf801119c2138c57b80e30d761b4c3af8257071e480c05c913b227214e40b98f7f05d6087c841401181da0044011838f0092333c13190ba8093161455a8adb19a1008e0458023173a2c3463a4023907235ba008d203007603b4008807b045a01b401180ed017204340244023907208ac6b78d7d156a2b6c0118d711a8a024c16440ed89c603b41af883918ea07cc57b40118022138c41c835f01ee032c63a40f7802203b61af84e301724b3c57b810d19190046901803506da01ec116883900921f042db8011021a4a9405c8a531af1012641c8e3119fe27ac1c78e3a806b480c03d85c3016900ae1b1802b006a3c92015c599193a08b408480490056366452d8d1a80930d747848f2300923bda073cc8d1cc216141ae8e30813f027c1b18a5b06c208b401492671a663f045868fb6813f08b452d8030813b061c0ae807f84f6075a018c0310b320a1c03f87c31a62110c98c8d33080a34e203fc03104fe00a403f844310723e4203fc031050e166401484e3004232b435e868f0dee01fc5848b0b02a606ec48b407f995204ac2029319195d00c60148031006a20e47f94031a40634f42e1820900f500a60148ea51bb20274658803900623fd42e18fa904ee4a5c7c94031813a32c46ec803901cd00a604e8cb11fd203b47e1802906be3f32014c09d19623fa40768fc3068e027c7fa8ea501ee0e2c1cc80211faa34ec1d6803100fe0a147d4818503be00a207bcfe9013e3fd42008fec813f3fa407b8fe5013e0fcc7f6409f81ee3f9404e8cb101da3f0c6ec835f1f9a3a940e9838b07320a847ea8d3b1f2600c403f80f3013e3cd40c282771f5103de0768fc30a263762076c09d1962376496283f51fc902760768d3b1d4a02747f88ae10d7a1a3c0f1802081db296c6ec40e7a52e0cc2063c1fd08a60e2c11140bd827a04aa05dcea51d2a17d47534037800600da052c8392135028e1048206813f0cd497481aa810300248228eb7045a411c41c8d4901720ce2030c13f0371002600d806106c6020400d801500360184004809f0146415c41c8d4b00da480c1af803b0b9a000c46a919107320efc12590551676053a051c01b00c20e3c04f818f071601b405184ad10721d546a9875f018634a404983f3011207fc6a740a39aaa41b424c87951f4d027e0048ebb1d8a12b43aa875f0eae1c6c347838f1a1614e49018e9301c201bc1e980a302720642004c519013e3b1426b835f06e220c475c84f513ae1424384875106ee19d40048738813f0244271913b09c61d6c3b186fb0d7e0784386835f075a413a048c33d15d502061b1818f20c23af426b808900260d7c825829d081a103c0768a6b20b5018600d822d20e2018482c8ec706be414427a866d071e355a030c22d20e2418c0968ec709ba4a2c82884f50505010e00185cc806f08b414d400fa43a000c007822d025a0ad40b7400f800608b407b40038006003c01ac5c300370824096400f825a167c0078003040a1e8c1b6400f8006003c09680cd06d9003e00d8003045a197c314859f0396044410482528007000c00782df06c6006c90e81e906c215bc0868005018d003e00d859f0b3a06cc116920300060d8c2e185b9101a0d84021822d05fa064a001c00311aa006c001859d0b3e480c05e921d021a003c01a8025044100d62ce859f017a04ec90e810d240606cc030801b06be25c40128021008a084c0268da11b961acc094402582d6070a007c2b70029000e116801b0b3a167c32f802505ca182c01a835f0006080400740358cbe00940cd82e50bca0b5490e810d0c16006c0f4856f02c61e845214025802a006c116859d0b3e059491a85ad12ee464490e865f004a00dc0318203150e00d408682f7020d009600d859d0b3e0724116809f0749006e00d861f243a0a5a00dc47b020205a40c4921d0122)) (q (ReplayFast.packedGroup 6 0x260348039002e0704116806f073204b4051833f001208041b1835f003a025426e808100e2023e9ae815880e336b40388e588103397472a8e631c9638cc24c840f26ba058a038d10b242e1df2034c25b14ea0004116801701460134034812d039a04141008049083238946d3910b0eaa1d7c5758e1f07261e82034c22d24ce38aa024c22d002e08ba01cc3190057005c19181c0802f00ac19f822d002e00bc1af80130072022c0409319021a0bd411e92a5058601a201cc017145200ac01d801700720994026800b263206141af8513005e08b41158343074a043428a82cd039e0394063403980764a5a00bc02b011e0d8c00b8399012a00e472d8e6107e6394a01cc02b011e025401c8083002e01c41af838f07320d8c01d822d025a080410f87c1009202442f08217004a12ac0ac40958006083a048cdad02ce36f2038c35f071e08b40148dd7043e05c44f28dca802f00ac1b1822d06be01c400b8e5b1a02399c72489110f2a38f424c838b1cc1005e1168091107233d400b8ab48123340c4d38e32811f00e4116808f144202640a4812d0402099c13f8da3107233b410f81670f49023e01c802b00020d7c0478095044a0c02047c12d0402099c2cd808f0a721d8c3ae86bf0cf232b42568d00811f08b46818daf0c56399a038c22d005203b46eb4039805608b419f808104ee00e404f813110720244676838f1bc900e6015833f0102020c10e402b8002023c01c802b01164c64038402ba4ce02c40268277045a4044052821f1ee2146c015900e814b02c411680a6811f08b4052808f24ce38ac71480b30eb21d5410f86bf0ebe1cc406192b0811f08b40528419011e078435c867924ce02ce20c8e29025a442c1008da6814b02c493380a481630c64933822d1c56138c0588e29095a087c3aa872f1b7102c61168e2b19e6138c57c86b90cf2299c71440a7810209dc8088d411072403a052c2330101028e14081b0813f08e4701408984a206c2042d21f00cb019409f8085025a093c032813e810b0bbc0514065827a0194059897102121a0c0424065822e06fc096813d014a041c03282d905ea044415792930dd21a7c36c859b02360a244ba813904b218040804065814e029408380650b36027c9a84065827a17c418a8065055e022402a8f96814f04f408481b70e2a1d1a052c2eb026604f2051c13d014604b432b80b281470444616812d0212196415b89fd03e2041a04fc5c3005e099a030c35106ca035407c834500c102561cc8364810b4874083407b8172059203bc095078901ce07581e080cb02cc174813e805f149c017812d00020822017c12d056a0004116806508662e1c0868055017200bc093822e80d327f401340658002006c000802080ab05a40a94053864606c2026c035003501160008045045a035c1af8d9700f2366c6cc8d9d1b1e27ac1384045843a00d600080890102063c1fa92c51d7e499c040403382960b5a013c045055e0132002c14105560472000c36306c2009c9338001000a3612000ca5b0001009e1b1836100d10006000802701020d8c11683a906c200cc01a80051d2d00d620c80350d7219e45b480a51ac500d60f08af90502023c98c8d58806700147e04027845a0d8c1d4836124ce009c0028ea2804f499c060808f0ff200c477d4001802a0d8c100800100a6499c0138f0b1ce600cc0534001840208b41b0836300aa000401480b10afa2bd44f287590eaa146c35f875f006a14e407885c3013e02ec10f8e7e80030d8c1b08055040208b40008a5b00ca087c0398eeb1ce23ba40b38e8480e7366c0398e8d0fea39f2039cd8302ce3602032cd9b00ca10646ce80731b320e4c0188d8f15b63642039c1b10efa1d7433c81a080cb10647758e711dba3ba40c689e5221614643aa8edf0ebe0e4c3be8ee6800308b420c926714b6000410f81b10b860c8a000c1d500e6019451c875100024ac48868bd51b4d015611683a9000a0152032c0730a190156100822d005202c42be8af50eb20b4c35f9319011e00d620c81e10225009e6c9822d1e1a009c029807706be0e3c7858ef11dfa036c2a49124804f08b401a80271e1500d652d933280570cf4583402781b63c3458b84b106821bd43af8b06801b04b400885c306c60814008800d073202e40868a370ce2050a008c0b502590036006839b086a08a41c7803f06c60d0c1ae80550146016c21a80b9007e00341a1838f073608a41ae805502ba0134173812a801b0e3c013802b223a056c013803f07320e3c10f83630056447405c815d0686081400681ef041a00442348463027500461cd838f006a01ec0158399004e0d8c88e80a3111e013415382d9084a2ce4008812f01c6338a015c38f006a01ec013836301720b64212812d04120814153802b02ba223c0a79189009900ae03280cf03f5009e1b183990eca25c40134011871e0e64008802a805f08f411f8204804f04b4102801b004202e405780b701be07b4013810d0b86021421a9253042210cc5dd810306d20e641c7834304fa00bc07340df82be04342e1831280b70adc096402f80b60d2c10281ef03da0832010c021022a3a5c0178ea301be3a5a08ac02124ce027c6e440df845a00a4018d17b0dc61bca010c0310042022c116802902d6022c6c2402186ba008401880df045a00a408c8d091d463a641cc838f09ae) (ReplayFast.packedGroup 5 0x28240a84013845a001c005808b028e00b40f086bd0dee1d3c014800b043e022c003822d00260e4c18d4013803a00bc09b8917028e00b40f086bd0e3603640208a8f0025010607180128073499c00e80fe8053002c003802f011600f4004802925860542014c22d000e002c045814724ce002453d81e10d7a1a3c01481e3002500a600e81248017001c00b825a800f005c116801d00120cfc014802f011602b401680730d7a1c6c01c8049000e0e6400980a901c62a3a003c02900820024102822d009e0ac4190800b00b2001c177822b01d2015c15f404f845a005c014808b009e0074062404f805200bc045851300820024102804f2632005c0248039045a002400e80a90c72188c066835502be02ac0aa85f30d95012600e87b2807300743c14029802e08b40298e6709c600a457b86bb071e1d7c89d8e3c805308b400b8e671a02014c2718cad0d7a1a3c0f18e48802f005c004888e802f08b400e8017005200e404581a680730074044805514e603240244029802e00740048029001a00e4045809d017a115c1cc8ae1035a11e435e80e3093205fa01cc017045a015401c804880ab09ec0d84049803a37c201cc0d1009100a603780178012005c1b7803914b600e40208009040a00a4027c22d045608fc13982cd049201f44b881a4805308b401c808b00aa007401488390f8500e600b807f00720e6404a800903ee013c03883f3191900e603f8009040a08b4115803903de09040ab4039801243dc39886b90cf21aec3af86b701de01fc04a820509ba08b4040808300d201c489d858301e6321c97782bb04c20a3496f8b690071020e00490f70e621ae433c808300120332041c585045a079c7194081801243dc3988081259e01a2040c00921ee1cc435c8679003a079c6f8407f89ba08b400e80090292032c0b0401780fe00bc2e1801680ff00bc116800d0b8600740a4826704fe20e4676407180123222034c0091921014e0048c8e809f00246454049803a0024095827b18f900e60048c8480570074143807e803b04b401c801d00921a140158052809308b41178039803a002410482050ce201240418039001a0e6418040498886007201cc039001208241028671053208b4050822b058a085411f8a0d04d612ec07e809b1346013c180403980120824102829905fe08b4050822b04820bc2015c4ef001e453200ec293003a00241b7401d802e170c004801a802f499c1168e2924ce00240ee814703c24b3c71540098012296c02440098092002400b802b00021c7c00e81c1012a0e6413d8ded07e637a200ec0170952002618c801700d20d8c1af801d00de0e64004808f1cb5))) (q (q (ReplayFast.packedGroup 4 0x34c2d0402580ce062a010c00d01ee0a9402f400985b2002421284330002008421a800d0052050409481350f1204ba004c12d056a08b4004835f007601b40058003012a13bc8a6835500d600b401280b9043e00cc181402580060094366815900710096032806900de10a401c400b80ea45441ec8a21029228bc03c89eb01020e2c0054009825a0814004800309de168401280b9007e0db4057811f00b9009600184ef0b4204b4102822d01a608aa004c02d001202e410f8399004a00dc048803901060532004c12d040a00b400480678ce201d2004c3d91442058403e80dd00ce0022047c203025900a604780e301c200a2012c2310049008e118802280cb09540324007800e025a04cc00701ad01d6003807480c708c4031408d84620232048c3c300c9023e0038b4a8113001c0fc4083800e08da040c0071b2101fe003814480fb001c6744073800e0f7a038c007021501be118815480d308c40a940598462053a02bc74500c9015600391b280a7001c6c6404f800e3602024c23f00c901060038d9c8073001c6cb402d800e3612015c0071b0500a60038c68803b001c6cd40178c5a0192009c1eb00c9002e0038d988013364c003c12d0012082400b8007003a048407d808b0055001e1168007001600bc0458029005a004c01c402d8012) (ReplayFast.packedGroup 3 0x3c00680b900a6010400e804f0062059c88a802b043e008a007c0090b86001c116804b07520e8c049807f0b1220a403089d0801b001c00485c3033d00260038009000207741168053008200c400e40098132001e003802f007a002402185cd09de4b042d0801f00320f44005c087009900260038513005e08b4045810f021a28d405c93510a2600bc117931902b20222003c009000e0042004c0070b9a13bc04a88d5008604b48a685a10b4e2034026928b041202fc01d8077004d001e09682b5045a0024007822f000e003401f8025030a0d7c010800b09de01ea012c22d001208bc006800f045204b4102802509de)) (q (ReplayFast.packedGroup 2 0x1c2004c01b000f016c001c003005e00242e680431362023c003836b007a4a5c08780f511a22ee408692c3045a08f40248055024601ca004c003000e043405c822d038e0b4a001c003011e00b40968209000201440048069011a00e421680588013000c096808f0026002a001c02d000e08b420c80090006) (q (ReplayFast.packedGroup 1 0x1c00180090002001400a866b119a46440314005800e002402280350002000c042832d002a015c580802d008e001494c818311aa065400b821f02b2) (ReplayFast.packedGroup 0 0x189b3021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28371 : (runProg 6 (evenMask 217) (s28371,get4 s28371 0) p28371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h42 h56 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4460 u56 56),(R Z7581 u104 104),(R u1 Z3 1)⟩,⟨Z1004,Z6016,Z1004,Z1004⟩,⟨(R u42 Z2148 42),Z6624,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3201,(R Z7114 u10 10),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z213 1),(R Z4846 u56 56),Z7701,(R u1 Z213 1)⟩,⟨(R u26 Z1299 26),(R Z6131 u10 10),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u102 Z2394 102),(R Z6737 u10 10),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3351,(R Z7190 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z449 65),Z5134,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1546 86),Z6242,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2634 113),(R (R Z6898 u10 10) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3647,(R (R Z7269 u82 82) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z722,Z5662,Z722,Z722⟩,⟨(R u102 Z1905 102),Z6496,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2921 49),(R (R Z7037 u10 10) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z3963 u56 56),(R Z7469 u104 104),(R Z3963 u56 56),(R Z3963 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4544 u56 56),(R Z7614 u104 104),(R u65 Z29 65)⟩,⟨(R u86 Z1111 86),Z6040,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2240,Z6654,Z2240,Z2240⟩,⟨Z3223,(R (R Z7130 u10 10) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4898 u56 56),(R Z7749 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1390,(R (R Z6159 u10 10) u116 116),Z1390,Z1390⟩,⟨Z2479,(R Z6763 u82 82),Z2479,Z2479⟩,⟨Z3437,(R (R Z7211 u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z555 79),Z5189,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1644,Z6302,Z1644,Z1644⟩,⟨(R u113 Z2731 113),(R Z6916 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3703,(R Z7286 u82 82),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z750 79),Z5749,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6544 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7054 u10 10) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨(R Z4098 u76 76),(R Z7506 u88 88),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4712 u56 56),(R Z7645 u104 104),(R u65 Z70 65)⟩,⟨Z1168,Z6071,Z1168,Z1168⟩,⟨Z2318,Z6682,Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R Z7151 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4991 u76 76),(R Z7781 u104 104),(R u79 Z328 79)⟩,⟨Z1470,(R Z6186 u82 82),Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6832 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R Z7233 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z646 79),(R Z5267 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6382 u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2787 102),Z6961,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3761,Z7348,Z3761,Z3761⟩⟩,⟨⟨(R u15 Z767 15),(R Z5861 u56 56),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),Z6571,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3110 124),(R Z7081 u10 10),(R u124 Z3110 124),(R u124 Z3110 124)⟩,⟨Z4174,(R (R Z7528 u88 88) u116 116),Z4174,Z4174⟩⟩⟩,⟨⟨⟨Z141,Z4762,(R (R Z7670 u104 104) u116 116),Z141⟩,⟨Z1261,Z6099,Z1261,Z1261⟩,⟨(R u42 Z2354 42),(R Z6707 u116 116),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3292 127),(R (R Z7167 u10 10) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z369,(R Z5053 u76 76),(R Z7832 u104 104),Z369⟩,⟨(R u26 Z1506 26),(R Z6210 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2547 49),(R Z6878 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3595,(R (R Z7250 u82 82) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z696 u10 10),(R Z5485 u56 56),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u100 Z1853 100),Z6436,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2841 127),Z6991,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3816,(R Z7400 u88 88),Z3816,Z3816⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5984,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2121,Z6598,Z2121,Z2121⟩,⟨(R u127 Z3152 127),(R Z7097 u10 10),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4236 u20 20),(R (R Z7550 u88 88) u104 104),(R Z4236 u20 20),(R Z4236 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4484,(R Z7590 u104 104),(R u1 Z8 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6022,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u42 (R Z2161 u10 10) 42),(R Z6632 u104 104),(R u42 (R Z2161 u10 10) 42),(R u42 (R Z2161 u10 10) 42)⟩,⟨Z3209,(R Z7118 u10 10),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z227 65),(R Z4856 u56 56),(R (R Z7715 u104 104) u116 116),(R u65 Z227 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z6139 u10 10),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6742 u10 10),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,(R Z7198 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5144,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6252,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2668 u36 36) u56 56) u60 60),(R (R Z6903 u82 82) u88 88),(R (R (R Z2668 u36 36) u56 56) u60 60),(R (R (R Z2668 u36 36) u56 56) u60 60)⟩,⟨Z3663,(R (R Z7274 u82 82) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z730 15),Z5701,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,Z6512,Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R (R Z7041 u10 10) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4000,(R Z7490 u88 88),Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z35,Z4636,(R Z7624 u116 116),Z35⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6050,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u42 Z2246 42),Z6660,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3227,(R (R Z7134 u10 10) u116 116),Z3227,Z3227⟩⟩,⟨⟨Z275,(R Z4908 u76 76),Z7754,Z275⟩,⟨(R u26 Z1395 26),(R Z6164 u10 10),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2504 u104 104),(R Z6796 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3456,(R Z7215 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z586 u10 10),(R Z5236 u20 20),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1655,(R Z6322 u104 104),Z1655,Z1655⟩,⟨(R u113 Z2739 113),Z6934,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,(R (R Z7291 u82 82) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z754 79),(R Z5825 u56 56),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6555,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7061 u10 10) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,⟨(R (R Z4112 u56 56) u76 76),(R Z7510 u88 88),(R (R Z4112 u56 56) u76 76),(R (R Z4112 u56 56) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4733 u76 76),Z7651,(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),(R Z6076 u104 104),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2327,Z6687,Z2327,Z2327⟩,⟨(R u127 Z3256 127),(R (R (R Z7155 u10 10) u104 104) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5008 u76 76),(R Z7795 u116 116),(R u79 Z340 79)⟩,⟨Z1480,(R Z6194 u82 82),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6842,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,(R Z7237 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5300 u20 20) u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),(R Z6398 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u102 Z2793 102),Z6972,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3765,Z7360,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z788 79),(R Z5870 u56 56),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2039,Z6580,Z2039,Z2039⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R Z7085 u10 10) u88 88),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,⟨Z4186,(R Z7534 u88 88),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4767,(R Z7679 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨Z1280,(R Z6108 u10 10),Z1280,Z1280⟩,⟨(R u42 Z2361 42),(R Z6714 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7171 u10 10) u116 116),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z5062 u20 20),(R Z7841 u116 116),(R Z401 u104 104)⟩,⟨(R u26 Z1513 26),(R Z6215 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2551 49),(R (R Z6884 u10 10) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3616,(R (R Z7254 u82 82) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z707,Z5604,Z707,Z707⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6450,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u127 Z2850 127),(R Z6998 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3854,(R Z7406 u88 88),Z3854,Z3854⟩⟩,⟨⟨(R Z941 u20 20),Z5996,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2130 u106 106),(R Z6604 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7101 u10 10),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R (R Z4244 u20 20) u56 56),(R Z7559 u88 88),(R (R Z4244 u20 20) u56 56),(R (R Z4244 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4504 u56 56),Z7595,(R u65 Z21 65)⟩,⟨(R u86 Z1051 86),Z6027,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2211,(R Z6640 u104 104),Z2211,Z2211⟩,⟨Z3214,(R Z7122 u10 10),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z238 65),Z4879,Z7726,(R u65 Z238 65)⟩,⟨Z1349,(R Z6146 u10 10),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6746 u10 10),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,(R (R Z7202 u82 82) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5168,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6264,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R (R Z2672 u20 20) u36 36) u56 56) u60 60),(R Z6908 u82 82),(R (R (R (R Z2672 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2672 u20 20) u36 36) u56 56) u60 60)⟩,⟨Z3680,(R Z7278 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z742 79),(R Z5729 u56 56),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1958 102),(R Z6524 u116 116),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2955 113),(R (R Z7045 u10 10) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4050 u76 76),(R (R Z7498 u88 88) u116 116),(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4678,(R Z7630 u116 116),(R u1 Z41 1)⟩,⟨Z1129,Z6060,Z1129,Z1129⟩,⟨(R u124 Z2274 124),Z6668,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3233 63),(R Z7141 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4925 u20 20) u76 76),Z7762,(R u86 Z287 86)⟩,⟨Z1425,(R Z6170 u82 82),Z1425,Z1425⟩,⟨(R u49 Z2514 49),(R Z6804 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,(R Z7223 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z590,(R Z5247 u20 20),Z590,Z590⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6359 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,(R Z6948 u88 88),Z2750,Z2750⟩,⟨Z3739,(R (R Z7313 u88 88) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z759 15),(R Z5832 u56 56),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,(R Z6559 u116 116),Z2001,Z2001⟩,⟨(R u127 Z3057 127),(R Z7067 u10 10),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4138,(R Z7518 u88 88),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4745 u76 76),Z7658,(R u65 Z117 65)⟩,⟨Z1190,Z6084,Z1190,Z1190⟩,⟨Z2343,Z6695,Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R Z7159 u10 10),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5031 u76 76),(R (R Z7820 u104 104) u116 116),(R u79 Z346 79)⟩,⟨Z1495,(R Z6199 u82 82),Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6859,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3546,(R (R Z7241 u82 82) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z669,(R (R Z5307 u20 20) u56 56),Z669,Z669⟩,⟨(R u100 Z1796 100),Z6411,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u86 Z2797 86),Z6977,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3793,(R Z7378 u104 104),Z3793,Z3793⟩⟩,⟨⟨(R Z810 u76 76),(R Z5958 u10 10),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6587,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u124 (R Z3123 u116 116) 124),(R (R Z7089 u10 10) u88 88),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩,⟨(R Z4202 u20 20),(R (R Z7539 u88 88) u104 104),(R Z4202 u20 20),(R Z4202 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4780 u20 20),(R Z7685 u116 116),(R u100 Z183 100)⟩,⟨(R Z1286 u90 90),(R (R Z6116 u10 10) u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2376 102),Z6721,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3300 127),(R Z7178 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z406,(R (R Z5070 u20 20) u56 56),(R Z7852 u116 116),Z406⟩,⟨Z1529,(R (R Z6222 u82 82) u116 116),Z1529,Z1529⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6890 u10 10),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3632,(R (R Z7258 u82 82) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z713,(R Z5640 u56 56),Z713,Z713⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,⟨(R (R Z2907 u88 88) u116 116),Z7012,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3874,Z7413,Z3874,Z3874⟩⟩,⟨⟨Z951,(R Z6002 u104 104),Z951,Z951⟩,⟨Z2135,Z6611,Z2135,Z2135⟩,⟨Z3177,(R Z7105 u10 10),Z3177,Z3177⟩,⟨(R Z4358 u56 56),(R (R Z7564 u88 88) u116 116),(R Z4358 u56 56),(R Z4358 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4534,Z7604,(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),(R Z6034 u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2230,(R Z6647 u104 104),Z2230,Z2230⟩,⟨Z3218,(R Z7126 u10 10),Z3218,Z3218⟩⟩,⟨⟨Z249,Z4893,(R Z7734 u104 104),Z249⟩,⟨Z1369,(R Z6152 u10 10),Z1369,Z1369⟩,⟨Z2465,(R Z6753 u82 82),Z2465,Z2465⟩,⟨Z3397,(R (R Z7206 u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z519 15),Z5183,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1627,(R Z6282 u116 116),Z1627,Z1627⟩,⟨(R u49 Z2706 49),(R Z6912 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3691,(R Z7282 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z746 79),Z5743,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1968 102),Z6538,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2965,(R (R Z7049 u10 10) u82 82),Z2965,Z2965⟩,⟨(R Z4072 u76 76),(R Z7502 u88 88),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4694,(R Z7636 u104 104),(R u65 Z63 65)⟩,⟨Z1142,Z6066,Z1142,Z1142⟩,⟨Z2300,Z6675,Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7146 u10 10),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R (R Z4934 u20 20) u56 56) u76 76),Z7768,(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6178 u82 82) u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),Z6817,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7229 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z621 15),(R Z5262 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6368 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6955 u88 88),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3756,(R Z7325 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z763 15),(R Z5854 u56 56),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2016,Z6564,Z2016,Z2016⟩,⟨(R u124 Z3100 124),(R Z7072 u10 10),(R u124 Z3100 124),(R u124 Z3100 124)⟩,⟨Z4146,(R (R Z7524 u88 88) u104 104),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4750 u76 76),Z7665,(R u65 Z128 65)⟩,⟨Z1235,(R Z6091 u116 116),Z1235,Z1235⟩,⟨Z2348,(R Z6702 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z7163 u10 10),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z359,(R Z5047 u76 76),(R Z7826 u104 104),Z359⟩,⟨Z1500,(R Z6204 u82 82),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R Z6868 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3566,(R Z7246 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R Z692 u10 10),(R Z5451 u56 56),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u100 Z1800 100),Z6418,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2826 63),Z6982,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3800,(R Z7389 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5974 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2086 42),(R Z6592 u116 116),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3127 63),(R (R Z7093 u10 10) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4210 u20 20),(R (R Z7546 u88 88) u104 104),(R Z4210 u20 20),(R Z4210 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4834,Z7693,(R u1 Z195 1)⟩,⟨(R u26 Z1292 26),(R Z6123 u10 10),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2384,(R (R Z6731 u10 10) u82 82),Z2384,Z2384⟩,⟨Z3320,(R Z7184 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),Z5116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,(R Z6228 u82 82),Z1536,Z1536⟩,⟨(R u49 Z2609 49),(R (R Z6894 u10 10) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3641,(R (R Z7262 u82 82) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z717,Z5649,Z717,Z717⟩,⟨(R Z1896 u38 38),(R Z6482 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7027,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3879,(R Z7450 u116 116),Z3879,Z3879⟩⟩,⟨⟨Z964,Z6010,Z964,Z964⟩,⟨(R u42 Z2141 42),(R Z6618 u116 116),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3197,(R Z7109 u10 10),Z3197,Z3197⟩,⟨Z4440,(R Z7571 u104 104),Z4440,Z4440⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4468,Z7583,(R u1 Z4 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6018 u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u42 Z2150 42),Z6627,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3202,(R (R Z7115 u10 10) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z221 65),Z4848,Z7708,(R u65 Z221 65)⟩,⟨(R u26 Z1301 26),(R Z6132 u10 10),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2397 u106 106),(R Z6738 u10 10),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3352,(R Z7191 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z450 65),(R Z5135 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1549 u90 90),Z6244,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2635 113),(R Z6899 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3649,(R Z7271 u82 82),Z3649,Z3649⟩⟩,⟨⟨Z723,Z5682,Z723,Z723⟩,⟨(R u102 Z1906 102),Z6500,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),(R (R Z7038 u10 10) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3974 u76 76),Z7479,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4550,(R (R Z7615 u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u86 Z1112 86),Z6042,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2241,Z6655,Z2241,Z2241⟩,⟨Z3224,(R Z7131 u10 10),Z3224,Z3224⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4900,(R (R Z7751 u104 104) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1392,(R (R Z6160 u10 10) u116 116),Z1392,Z1392⟩,⟨(R Z2501 u104 104),(R Z6793 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3451,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z556 79),(R Z5191 u56 56),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1645,Z6310,Z1645,Z1645⟩,⟨(R u113 Z2732 113),Z6922,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3708,(R (R Z7287 u82 82) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z751 79),(R Z5751 u56 56),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6547,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z3018,(R Z7055 u10 10),Z3018,Z3018⟩,⟨(R Z4100 u76 76),(R Z7507 u88 88),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4720,Z7647,(R Z87 u82 82)⟩,⟨Z1171,Z6072,Z1171,Z1171⟩,⟨Z2319,Z6683,Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R (R Z7152 u10 10) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4999 u56 56) u76 76),Z7787,(R u79 Z331 79)⟩,⟨Z1471,(R Z6188 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6835,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,(R Z7234 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5289 u20 20) u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z6390 u88 88) u116 116),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u86 Z2788 86),(R Z6964 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3762,Z7353,Z3762,Z3762⟩⟩,⟨⟨(R u15 Z768 15),(R Z5863 u56 56),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2027 u104 104),Z6572,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3113 124),(R (R Z7082 u10 10) u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩,⟨Z4176,(R Z7529 u88 88),Z4176,Z4176⟩⟩⟩,⟨⟨⟨Z152,Z4763,(R Z7671 u104 104),Z152⟩,⟨Z1273,(R (R Z6102 u10 10) u82 82),Z1273,Z1273⟩,⟨(R u42 Z2355 42),(R Z6708 u116 116),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3293 127),(R Z7168 u10 10),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z372,(R (R Z5055 u56 56) u76 76),Z7833,Z372⟩,⟨(R u26 Z1507 26),(R Z6211 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2548 49),Z6879,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3613,(R Z7251 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z697 u10 10),(R Z5496 u56 56),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1859 100),(R Z6438 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2846 127),Z6992,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3817,(R Z7401 u88 88),Z3817,Z3817⟩⟩,⟨⟨Z917,Z5991,Z917,Z917⟩,⟨Z2122,Z6599,Z2122,Z2122⟩,⟨(R u127 Z3153 127),(R Z7098 u10 10),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4238 u20 20),(R (R Z7551 u88 88) u104 104),(R Z4238 u20 20),(R Z4238 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4496,Z7592,(R u1 Z18 1)⟩,⟨Z1023,Z6023,Z1023,Z1023⟩,⟨(R u42 (R Z2162 u10 10) 42),(R Z6635 u104 104),(R u42 (R Z2162 u10 10) 42),(R u42 (R Z2162 u10 10) 42)⟩,⟨Z3210,(R Z7119 u10 10),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z232 65),Z4858,(R Z7716 u104 104),(R u65 Z232 65)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R Z6140 u10 10),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6743 u10 10),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3373,(R (R Z7199 u82 82) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5145 u56 56),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6256,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2669 u20 20) u56 56) u60 60),(R Z6905 u82 82),(R (R (R Z2669 u20 20) u56 56) u60 60),(R (R (R Z2669 u20 20) u56 56) u60 60)⟩,⟨Z3665,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z731 15),(R Z5702 u56 56),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1955 102),Z6514,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2947 113),(R (R Z7042 u10 10) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4008,(R Z7491 u88 88),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4638 u56 56),Z7626,(R u1 Z36 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6052,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2249,(R Z6663 u116 116),Z2249,Z2249⟩,⟨Z3228,(R Z7135 u10 10),Z3228,Z3228⟩⟩,⟨⟨(R u86 Z281 86),(R Z4910 u76 76),Z7755,(R u86 Z281 86)⟩,⟨(R u26 Z1397 26),(R Z6166 u10 10),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2505 u104 104),(R (R Z6799 u88 88) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3458,(R Z7216 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z587 u10 10),(R Z5241 u20 20),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R Z1656 u88 88),Z6330,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2743 113),Z6936,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,(R Z7292 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z755 79),Z5828,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z6556,Z1977,Z1977⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7062 u10 10),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨(R Z4120 u76 76),(R Z7511 u88 88),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4734 u20 20) u76 76),(R Z7653 u104 104),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),Z6080,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2329,Z6688,Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R (R Z7156 u10 10) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5009 u56 56) u76 76),(R Z7798 u104 104),(R u79 Z341 79)⟩,⟨Z1482,(R Z6195 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6843,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R Z7238 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z658 79),(R Z5302 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),Z6404,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2794 86),Z6974,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3767,Z7361,Z3767,Z3767⟩⟩,⟨⟨(R u79 Z792 79),(R Z5883 u10 10),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6582,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u124 Z3120 124),(R (R Z7086 u10 10) u88 88),(R u124 Z3120 124),(R u124 Z3120 124)⟩,⟨Z4188,(R Z7535 u88 88),Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4772 u20 20),Z7680,(R u100 Z174 100)⟩,⟨(R Z1282 u90 90),(R Z6110 u10 10),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2364,Z6718,Z2364,Z2364⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7172 u10 10),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5067 u20 20),Z7845,(R (R Z402 u88 88) u104 104)⟩,⟨Z1516,(R Z6216 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2572 113),(R (R Z6887 u10 10) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3618,(R Z7255 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z708,(R Z5605 u56 56),Z708,Z708⟩,⟨(R (R u100 Z1868 100) u116 116),Z6452,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u127 Z2852 127),Z6999,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3861,(R Z7407 u88 88),Z3861,Z3861⟩⟩,⟨⟨Z948,Z5998,Z948,Z948⟩,⟨(R Z2131 u106 106),Z6607,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3164 127),(R Z7102 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4250 u20 20),(R (R Z7561 u88 88) u116 116),(R Z4250 u20 20),(R Z4250 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4510,Z7596,(R u65 Z22 65)⟩,⟨(R u86 Z1052 86),Z6028,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2212,(R (R Z6642 u104 104) u116 116),Z2212,Z2212⟩,⟨Z3215,(R Z7123 u10 10),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z239 65),(R Z4880 u56 56),(R Z7727 u116 116),(R u65 Z239 65)⟩,⟨Z1350,(R Z6148 u10 10),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6747 u10 10),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,(R (R Z7203 u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5169 u56 56),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6272,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R (R Z2673 u20 20) u36 36) u56 56) u60 60),(R Z6909 u82 82),(R (R (R (R Z2673 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2673 u20 20) u36 36) u56 56) u60 60)⟩,⟨Z3686,(R Z7279 u82 82),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z743 79),Z5738,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1959 102),Z6534,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2956 113),(R (R (R Z7046 u10 10) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4052 u76 76),(R Z7499 u88 88),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4680,(R Z7631 u116 116),(R u1 Z42 1)⟩,⟨Z1130,Z6062,Z1130,Z1130⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6671,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u63 Z3235 63),(R Z7143 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4926 u20 20) u76 76),Z7765,(R u102 Z288 102)⟩,⟨(R u124 Z1427 124),(R Z6172 u82 82),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2518 49),(R Z6805 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R Z7226 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z591 u10 10),(R Z5252 u20 20),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,(R Z6949 u88 88),Z2753,Z2753⟩,⟨Z3741,(R Z7315 u88 88),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z760 15),Z5834,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R Z6560 u116 116),Z2002,Z2002⟩,⟨(R u127 Z3061 127),(R (R Z7068 u10 10) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4140,(R (R Z7519 u88 88) u116 116),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4746 u76 76),Z7662,(R u65 Z118 65)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),Z6087,(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨Z2344,Z6696,Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R (R Z7160 u10 10) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z349,(R (R Z5033 u56 56) u76 76),(R Z7823 u104 104),Z349⟩,⟨Z1496,(R Z6200 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z6863 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3547,(R Z7243 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z671,(R Z5309 u20 20),Z671,Z671⟩,⟨(R u100 Z1797 100),Z6412,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6978,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3794,(R (R Z7380 u104 104) u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5960 u10 10),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6588,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨Z3124,(R (R Z7090 u10 10) u88 88),Z3124,Z3124⟩,⟨(R Z4204 u20 20),(R Z7541 u88 88),(R Z4204 u20 20),(R Z4204 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4781 u20 20) u56 56),(R Z7690 u104 104),(R u100 Z186 100)⟩,⟨Z1287,(R Z6118 u10 10),Z1287,Z1287⟩,⟨Z2378,Z6726,Z2378,Z2378⟩,⟨Z3317,(R (R Z7181 u82 82) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z426 1),(R Z5072 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1530,(R (R Z6223 u82 82) u116 116),Z1530,Z1530⟩,⟨Z2594,(R Z6891 u10 10),Z2594,Z2594⟩,⟨Z3633,(R Z7259 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z714,Z5643,Z714,Z714⟩,⟨(R Z1892 u38 38),(R Z6468 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7017 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3875,(R Z7416 u104 104),Z3875,Z3875⟩⟩,⟨⟨Z952,(R Z6003 u104 104),Z952,Z952⟩,⟨(R u42 Z2137 42),Z6612,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3194,(R Z7106 u10 10),Z3194,Z3194⟩,⟨(R Z4360 u56 56),(R (R Z7565 u88 88) u116 116),(R Z4360 u56 56),(R Z4360 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4536,Z7611,(R u65 Z26 65)⟩,⟨Z1063,(R Z6035 u82 82),Z1063,Z1063⟩,⟨Z2236,(R Z6648 u104 104),Z2236,Z2236⟩,⟨Z3220,(R Z7127 u10 10),Z3220,Z3220⟩⟩,⟨⟨Z258,Z4894,Z7739,Z258⟩,⟨Z1375,(R Z6154 u10 10),Z1375,Z1375⟩,⟨Z2476,(R (R Z6757 u82 82) u104 104),Z2476,Z2476⟩,⟨Z3432,(R (R Z7207 u82 82) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z531 15),(R Z5184 u56 56),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R Z6284 u116 116),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6913 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3694,(R Z7283 u82 82),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z747 79),(R Z5744 u56 56),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1969 102),Z6539,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R (R (R Z7050 u10 10) u82 82) u116 116),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,⟨(R Z4076 u76 76),(R Z7503 u88 88),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4696,Z7639,(R u65 Z65 65)⟩,⟨Z1153,Z6067,Z1153,Z1153⟩,⟨Z2303,Z6676,Z2303,Z2303⟩,⟨(R u127 Z3249 127),(R Z7148 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4963 u56 56) u76 76),Z7772,(R u15 Z308 15)⟩,⟨Z1447,(R (R Z6180 u82 82) u88 88),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6818,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R Z7230 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z622 15),(R Z5263 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6371 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6957 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3758,Z7331,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z764 15),Z5856,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2019,Z6566,Z2019,Z2019⟩,⟨(R u124 Z3101 124),(R (R Z7075 u10 10) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩,⟨Z4148,(R Z7525 u88 88),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4751 u20 20),(R Z7667 u104 104),(R u65 Z129 65)⟩,⟨(R u26 Z1236 26),(R Z6092 u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u42 Z2349 42),(R Z6703 u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3268 63),(R (R Z7164 u10 10) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z363,(R (R Z5048 u56 56) u76 76),(R Z7828 u104 104),Z363⟩,⟨(R u26 Z1501 26),(R (R Z6206 u82 82) u104 104),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2544 49),Z6869,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3572,(R Z7247 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R Z693 u10 10),Z5460,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1817,(R Z6423 u104 104),Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z6985 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3810,Z7390,Z3810,Z3810⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5976 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2089 42),Z6594,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3128 63),(R (R Z7094 u10 10) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4224 u20 20),(R (R Z7547 u88 88) u104 104),(R Z4224 u20 20),(R Z4224 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4835 u56 56),(R Z7694 u116 116),(R u1 Z199 1)⟩,⟨(R u26 Z1293 26),(R Z6126 u10 10),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u102 Z2388 102),(R (R Z6734 u10 10) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3324,(R (R Z7185 u82 82) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z441 65),(R Z5124 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1540 86),(R Z6230 u82 82),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2610 49),(R Z6895 u10 10),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R Z7263 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z718,Z5657,Z718,Z718⟩,⟨(R u102 Z1899 102),(R Z6484 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,(R Z7028 u116 116),Z2912,Z2912⟩,⟨Z3880,Z7451,Z3880,Z3880⟩⟩,⟨⟨Z966,Z6011,Z966,Z966⟩,⟨(R u42 Z2142 42),(R Z6619 u116 116),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3198,(R Z7110 u10 10),Z3198,Z3198⟩,⟨Z4448,Z7574,Z4448,Z4448⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4470,Z7584,(R u1 Z6 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z6019 u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u42 Z2153 42),Z6628,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3203,(R Z7116 u10 10),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z225 65),Z4851,(R Z7709 u116 116),(R u65 Z225 65)⟩,⟨(R u26 Z1303 26),(R Z6135 u10 10),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2401,(R Z6739 u10 10),Z2401,Z2401⟩,⟨Z3353,(R Z7192 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z452 65),Z5137,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6248,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6900 u10 10),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3651,(R (R Z7272 u82 82) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z726 15),Z5683,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1907 102),Z6503,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2940 113),(R (R (R Z7039 u10 10) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3978,(R Z7480 u116 116),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4552,(R Z7616 u104 104),(R u65 Z32 65)⟩,⟨(R u86 Z1122 86),(R Z6046 u88 88),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2242,Z6656,Z2242,Z2242⟩,⟨Z3225,(R Z7132 u10 10),Z3225,Z3225⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4902 u56 56),(R Z7752 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1393,(R Z6162 u10 10),Z1393,Z1393⟩,⟨(R Z2502 u104 104),(R Z6794 u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3452,(R (R Z7213 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z557 79),(R Z5216 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1653 u88 88),Z6311,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2733 113),(R Z6925 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3710,(R Z7289 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z752 79),Z5823,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6548,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z3037 63),(R Z7057 u10 10),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4108 u76 76),(R Z7508 u88 88),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4726 u56 56),(R Z7649 u116 116),Z88⟩,⟨Z1174,(R Z6074 u104 104),Z1174,Z1174⟩,⟨Z2321,Z6684,Z2321,Z2321⟩,⟨(R u127 Z3254 127),(R (R Z7153 u10 10) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z5001 u76 76),(R Z7791 u116 116),(R u79 Z334 79)⟩,⟨Z1478,(R Z6190 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R Z6836 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,(R (R Z7235 u82 82) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z648 79),(R Z5298 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6395 u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6967,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3763,(R Z7355 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z786 79),Z5865,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2028 u104 104),(R Z6575 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3116 124),(R (R Z7083 u10 10) u88 88),(R u124 Z3116 124),(R u124 Z3116 124)⟩,⟨(R Z4178 u56 56),(R Z7530 u88 88),(R Z4178 u56 56),(R Z4178 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4764,(R Z7672 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨Z1274,(R (R Z6104 u10 10) u82 82),Z1274,Z1274⟩,⟨Z2358,Z6711,Z2358,Z2358⟩,⟨(R u127 Z3294 127),(R Z7169 u10 10),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z373,(R Z5060 u20 20),Z7836,Z373⟩,⟨Z1510,(R Z6212 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6880,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,(R Z7252 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z703,(R Z5503 u56 56),Z703,Z703⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6440 u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),Z6993,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3823,(R Z7403 u88 88),Z3823,Z3823⟩⟩,⟨⟨Z936,Z5994,Z936,Z936⟩,⟨Z2125,Z6600,Z2125,Z2125⟩,⟨(R u127 Z3154 127),(R Z7099 u10 10),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4240 u20 20),(R Z7555 u88 88),(R Z4240 u20 20),(R Z4240 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4500,Z7593,(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),Z6024,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R Z6636 u104 104),Z2189,Z2189⟩,⟨Z3211,(R Z7120 u10 10),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z233 65),Z4877,(R Z7717 u104 104),(R u65 Z233 65)⟩,⟨Z1341,(R (R Z6143 u10 10) u104 104),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6744 u10 10),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,(R Z7200 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z5147,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6260,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z6906 u82 82),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨Z3668,(R (R Z7276 u82 82) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z734 15),Z5704,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1956 102),Z6518,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2952 113),(R (R Z7043 u10 10) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4038 u56 56),(R Z7493 u88 88),(R Z4038 u56 56),(R Z4038 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4640 u56 56),(R Z7627 u116 116),(R u1 Z38 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6054,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u42 Z2255 42),(R Z6664 u116 116),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3229,(R Z7136 u10 10),Z3229,Z3229⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4918 u56 56) u76 76),Z7758,(R u102 Z282 102)⟩,⟨Z1400,(R Z6167 u10 10),Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R Z6801 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R (R Z7220 u82 82) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z588 u10 10),(R Z5243 u20 20),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1657 u88 88),(R Z6338 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2744 113),(R Z6946 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3733,(R Z7308 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z757 79),(R Z5829 u56 56),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,(R Z6557 u116 116),Z1978,Z1978⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7063 u10 10),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨(R Z4122 u20 20),(R Z7512 u88 88),(R Z4122 u20 20),(R Z4122 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4738 u76 76),Z7655,(R u65 Z115 65)⟩,⟨(R Z1180 u88 88),Z6082,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,(R Z6691 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3258 127),(R (R Z7157 u10 10) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5011 u76 76),Z7808,(R u79 Z343 79)⟩,⟨Z1490,(R Z6196 u82 82),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6847,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3525,(R Z7239 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z659 79),(R Z5303 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),Z6408,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6975 u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3773,(R Z7363 u104 104),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z793 79),Z5955,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6583,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R (R Z7087 u10 10) u88 88),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩,⟨(R Z4194 u20 20),(R Z7537 u88 88),(R Z4194 u20 20),(R Z4194 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4773 u20 20),(R Z7682 u116 116),(R u100 Z177 100)⟩,⟨(R Z1283 u90 90),(R Z6112 u10 10),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u42 Z2367 42),Z6719,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3298 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5068 u20 20),(R Z7847 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1519 26),(R Z6218 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2573 113),(R Z6888 u10 10),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3619,(R Z7256 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z709,(R Z5629 u56 56),Z709,Z709⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6454,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2855,Z7000,Z2855,Z2855⟩,⟨Z3866,(R Z7410 u88 88),Z3866,Z3866⟩⟩,⟨⟨Z949,Z5999,Z949,Z949⟩,⟨(R Z2133 u106 106),Z6608,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3166 127),(R Z7103 u10 10),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4252 u20 20),(R Z7562 u88 88),(R Z4252 u20 20),(R Z4252 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4512,(R Z7598 u104 104),(R u65 Z23 65)⟩,⟨(R u86 Z1053 86),(R Z6030 u10 10),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2214,(R (R Z6643 u104 104) u116 116),Z2214,Z2214⟩,⟨Z3216,(R Z7124 u10 10),Z3216,Z3216⟩⟩,⟨⟨Z244,Z4890,Z7729,Z244⟩,⟨Z1357,(R Z6150 u10 10),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6750 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3393,(R (R Z7204 u82 82) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z512,Z5178,Z512,Z512⟩,⟨Z1606,Z6276,Z1606,Z1606⟩,⟨Z2700,(R (R Z6910 u82 82) u104 104),Z2700,Z2700⟩,⟨Z3689,(R (R Z7280 u82 82) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z744 79),Z5739,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),Z6535,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2958 113),(R (R Z7047 u10 10) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R (R Z4054 u20 20) u76 76),(R Z7500 u88 88),(R (R Z4054 u20 20) u76 76),(R (R Z4054 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4682 u56 56),Z7632,(R u1 Z45 1)⟩,⟨Z1135,Z6063,Z1135,Z1135⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6672,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u63 Z3239 63),(R Z7144 u10 10),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4931 u20 20) u76 76),(R Z7766 u116 116),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u124 Z1429 124),(R Z6174 u82 82),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u49 Z2524 49),(R Z6811 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7227 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z618,(R Z5254 u20 20),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6363 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6952 u88 88) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3746,(R Z7318 u88 88),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z761 15),(R Z5836 u56 56),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2003,Z6562,Z2003,Z2003⟩,⟨(R u127 Z3062 127),(R Z7069 u10 10),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4142,(R Z7521 u88 88),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4747 u76 76),Z7663,(R u65 Z126 65)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z6088,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨Z2345,Z6699,Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z7161 u10 10),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z353,(R Z5043 u76 76),(R (R Z7824 u104 104) u116 116),Z353⟩,⟨Z1497,(R Z6202 u82 82),Z1497,Z1497⟩,⟨Z2541,(R Z6864 u104 104),Z2541,Z2541⟩,⟨Z3551,(R Z7244 u82 82),Z3551,Z3551⟩⟩,⟨⟨Z679,(R (R Z5311 u20 20) u56 56),Z679,Z679⟩,⟨(R u100 Z1798 100),Z6414,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6979 u116 116),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3795,(R Z7382 u104 104),Z3795,Z3795⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5968,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z6590 u116 116),Z2083,Z2083⟩,⟨(R u63 Z3125 63),(R (R Z7091 u10 10) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R Z4206 u20 20),(R Z7544 u88 88),(R Z4206 u20 20),(R Z4206 u20 20)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4783 u20 20),Z7691,(R Z188 u76 76)⟩,⟨(R u26 Z1289 26),(R Z6120 u10 10),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u102 Z2382 102),Z6727,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3318,(R Z7182 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),(R Z5099 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1534 86),(R (R Z6224 u82 82) u116 116),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2597 49),(R Z6892 u10 10),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,(R Z7260 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z715,Z5646,Z715,Z715⟩,⟨(R Z1893 u38 38),Z6472,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7018 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3876,Z7445,Z3876,Z3876⟩⟩,⟨⟨Z960,(R Z6004 u104 104),Z960,Z960⟩,⟨(R u42 Z2138 42),Z6615,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3195,(R Z7107 u10 10),Z3195,Z3195⟩,⟨Z4424,(R Z7566 u88 88),Z4424,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4540,(R Z7612 u104 104),(R u65 Z27 65)⟩,⟨Z1075,(R Z6036 u82 82),Z1075,Z1075⟩,⟨Z2237,(R Z6651 u104 104),Z2237,Z2237⟩,⟨Z3221,(R Z7128 u10 10),Z3221,Z3221⟩⟩,⟨⟨(R Z268 u22 22),(R Z4895 u56 56),Z7740,(R Z268 u22 22)⟩,⟨Z1388,(R Z6155 u10 10),Z1388,Z1388⟩,⟨Z2477,(R Z6760 u82 82),Z2477,Z2477⟩,⟨Z3433,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z550 79),Z5186,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1630,Z6292,Z1630,Z1630⟩,⟨(R u49 Z2719 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3696,(R (R Z7284 u82 82) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z748 79),Z5746,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1970 102),Z6540,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 Z2992 124),(R (R Z7051 u10 10) u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨(R Z4078 u76 76),(R Z7504 u88 88),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4698 u56 56),(R Z7640 u116 116),(R u65 Z66 65)⟩,⟨Z1154,Z6068,Z1154,Z1154⟩,⟨Z2304,(R Z6679 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3250 127),(R (R Z7149 u10 10) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4987 u76 76),(R Z7776 u104 104),(R u15 Z309 15)⟩,⟨Z1452,(R Z6182 u82 82),Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z6822 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R (R Z7231 u82 82) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z634 15),(R Z5264 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6372 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6958 u88 88),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3759,Z7332,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z765 15),(R Z5857 u56 56),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2022,Z6567,Z2022,Z2022⟩,⟨(R u124 Z3107 124),(R Z7077 u10 10),(R u124 Z3107 124),(R u124 Z3107 124)⟩,⟨Z4170,(R Z7526 u88 88),Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4755,(R Z7668 u104 104),(R u65 Z130 65)⟩,⟨(R u26 Z1241 26),Z6095,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2351,(R Z6704 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R Z7165 u10 10),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z365,(R Z5050 u76 76),(R Z7829 u104 104),Z365⟩,⟨Z1503,(R (R Z6207 u82 82) u104 104),Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z6873,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3589,(R Z7248 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R Z694 u10 10),(R Z5461 u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u100 Z1846 100),Z6428,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2837 127),Z6987,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3811,(R Z7398 u88 88),Z3811,Z3811⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5980,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2102,Z6595,Z2102,Z2102⟩,⟨(R u63 Z3140 63),(R Z7095 u10 10),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4232 u20 20),(R (R Z7548 u88 88) u104 104),(R Z4232 u20 20),(R Z4232 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4837,Z7696,(R u1 Z200 1)⟩,⟨(R u26 Z1295 26),(R Z6128 u10 10),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u102 Z2389 102),(R Z6735 u10 10),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3325,(R Z7186 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z446 65),Z5127,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1541 86),(R Z6231 u82 82),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2632 113),(R Z6896 u10 10),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,(R (R Z7265 u82 82) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z719,Z5659,Z719,Z719⟩,⟨(R u102 Z1900 102),Z6494,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2914 49),Z7033,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3881,Z7452,Z3881,Z3881⟩⟩,⟨⟨Z967,Z6012,Z967,Z967⟩,⟨(R u42 Z2144 42),(R Z6620 u116 116),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3199,(R (R Z7111 u10 10) u104 104),Z3199,Z3199⟩,⟨Z4456,Z7577,Z4456,Z4456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4472,Z7587,(R u1 Z7 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6020 u116 116),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u42 (R Z2159 u10 10) 42),(R Z6631 u104 104),(R u42 (R Z2159 u10 10) 42),(R u42 (R Z2159 u10 10) 42)⟩,⟨Z3208,(R Z7117 u10 10),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z226 65),Z4855,(R Z7714 u104 104),(R u65 Z226 65)⟩,⟨(R u26 Z1306 26),(R Z6136 u10 10),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6740 u10 10),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3357,(R Z7197 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z455,Z5142,Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6250,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6901 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3661,(R (R Z7273 u82 82) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z727 15),(R Z5684 u56 56),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1917,Z6510,Z1917,Z1917⟩,⟨(R u113 Z2943 113),(R (R Z7040 u10 10) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z3982 u20 20),(R Z7489 u88 88),(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4634,(R Z7617 u104 104),(R u65 Z34 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z6047 u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u42 Z2243 42),Z6659,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3226,(R Z7133 u10 10),Z3226,Z3226⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4904 u20 20) u76 76),(R Z7753 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1394,(R Z6163 u10 10),Z1394,Z1394⟩,⟨Z2503,(R Z6795 u88 88),Z2503,Z2503⟩,⟨Z3454,(R (R Z7214 u82 82) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5219 u20 20) u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1654 u88 88),Z6314,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2738 113),(R Z6932 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R (R Z7290 u82 82) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z753 79),Z5824,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1975 102),Z6551,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7058 u10 10),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨(R (R Z4110 u56 56) u76 76),(R (R Z7509 u88 88) u116 116),(R (R Z4110 u56 56) u76 76),(R (R Z4110 u56 56) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4728 u56 56),Z7650,(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),(R Z6075 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,Z6686,Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R (R Z7154 u10 10) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5006 u76 76),Z7793,(R u79 Z335 79)⟩,⟨Z1479,(R Z6192 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2533 113),(R Z6841 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R Z7236 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z656 79),(R Z5299 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,(R Z6396 u88 88),Z1765,Z1765⟩,⟨(R u86 Z2792 86),Z6970,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3764,(R Z7359 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z787 79),(R Z5867 u56 56),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,(R Z6576 u104 104),Z2029,Z2029⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z7084 u10 10) u88 88),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩,⟨(R Z4180 u56 56),(R (R Z7532 u88 88) u104 104),(R Z4180 u56 56),(R Z4180 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4765 u56 56),Z7678,(R (R Z166 u20 20) u36 36)⟩,⟨Z1277,(R Z6106 u10 10),Z1277,Z1277⟩,⟨(R u42 Z2360 42),(R Z6713 u10 10),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7170 u10 10) u116 116),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z377,(R Z5061 u20 20),Z7839,Z377⟩,⟨(R u26 Z1512 26),(R Z6214 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2550 49),(R Z6882 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3615,(R Z7253 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z704,(R Z5507 u56 56),Z704,Z704⟩,⟨(R (R u100 Z1866 100) u104 104),Z6442,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6994 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3830,(R Z7405 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R Z940 u20 20),Z5995,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2128,(R Z6603 u104 104),Z2128,Z2128⟩,⟨(R u127 Z3162 127),(R (R Z7100 u10 10) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R (R Z4242 u20 20) u56 56),(R (R Z7558 u88 88) u116 116),(R (R Z4242 u20 20) u56 56),(R (R Z4242 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4502 u56 56),(R Z7594 u116 116),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),Z6026,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2191,(R Z6639 u104 104),Z2191,Z2191⟩,⟨Z3212,(R (R Z7121 u10 10) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z237 65),Z4878,(R Z7724 u116 116),(R u65 Z237 65)⟩,⟨Z1343,(R (R Z6144 u10 10) u104 104),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6745 u10 10) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,(R Z7201 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z5167,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6262,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),(R Z6907 u82 82),(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3670,(R (R Z7277 u82 82) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z741 15),Z5727,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1957 102),Z6520,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2953 113),(R (R Z7044 u10 10) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4040 u56 56),(R (R Z7494 u88 88) u104 104),(R Z4040 u56 56),(R Z4040 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4648,Z7629,(R u1 Z39 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6056,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u100 Z2273 100),Z6667,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3232 63),(R Z7139 u10 10),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4924 u20 20) u76 76),Z7759,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1406 26),(R Z6168 u10 10),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2510 49),(R Z6802 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,(R Z7222 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R Z589 u10 10),(R (R Z5244 u20 20) u56 56),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6340 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6947 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3735,(R Z7309 u88 88),Z3735,Z3735⟩⟩,⟨⟨Z758,Z5831,Z758,Z758⟩,⟨Z1984,(R Z6558 u116 116),Z1984,Z1984⟩,⟨(R u127 Z3056 127),(R Z7066 u10 10),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4124 u20 20),(R (R Z7515 u88 88) u104 104),(R Z4124 u20 20),(R Z4124 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4740 u76 76),(R Z7657 u116 116),(R u65 Z116 65)⟩,⟨Z1181,Z6083,Z1181,Z1181⟩,⟨Z2342,(R Z6692 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R Z7158 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5030 u76 76),(R Z7812 u116 116),(R u79 Z344 79)⟩,⟨Z1494,(R Z6198 u82 82),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6852,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,(R Z7240 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5304 u20 20) u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),Z6410,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2796 102),Z6976,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3774,(R Z7377 u104 104),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z794 79),Z5956,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6584,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R (R Z7088 u10 10) u88 88) u104 104),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩,⟨(R Z4196 u20 20),(R Z7538 u88 88),(R Z4196 u20 20),(R Z4196 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4778 u20 20),Z7684,(R u100 Z180 100)⟩,⟨(R Z1285 u90 90),(R (R Z6114 u10 10) u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2372 u38 38),Z6720,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3299 127),(R Z7177 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5069 u20 20),(R Z7850 u116 116),(R (R Z405 u88 88) u104 104)⟩,⟨(R u86 Z1528 86),(R Z6220 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2575 113),(R Z6889 u10 10),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,(R Z7257 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z710,Z5639,Z710,Z710⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6458,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7005,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3868,Z7412,Z3868,Z3868⟩⟩,⟨⟨Z950,Z6000,Z950,Z950⟩,⟨(R Z2134 u106 106),Z6610,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3175,(R (R Z7104 u10 10) u116 116),Z3175,Z3175⟩,⟨Z4320,(R Z7563 u88 88),Z4320,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4524,(R Z7602 u116 116),(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),(R Z6032 u10 10),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2217,(R (R Z6644 u104 104) u116 116),Z2217,Z2217⟩,⟨Z3217,(R (R Z7125 u10 10) u116 116),Z3217,Z3217⟩⟩,⟨⟨Z247,(R Z4891 u56 56),(R Z7730 u116 116),Z247⟩,⟨Z1364,(R Z6151 u10 10),Z1364,Z1364⟩,⟨Z2454,(R Z6751 u82 82),Z2454,Z2454⟩,⟨Z3395,(R (R Z7205 u82 82) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z518 15),Z5179,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1624,Z6280,Z1624,Z1624⟩,⟨(R u49 Z2705 49),(R Z6911 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3690,(R Z7281 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z745 79),(R Z5740 u56 56),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1967 102),Z6536,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2961,(R (R Z7048 u10 10) u82 82),Z2961,Z2961⟩,⟨(R (R Z4056 u20 20) u76 76),(R Z7501 u88 88),(R (R Z4056 u20 20) u76 76),(R (R Z4056 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4684 u56 56),Z7633,(R u65 Z62 65)⟩,⟨Z1136,Z6064,Z1136,Z1136⟩,⟨Z2295,Z6674,Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R (R Z7145 u10 10) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4933 u20 20) u76 76),(R Z7767 u116 116),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u124 Z1438 124),(R Z6176 u82 82),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u113 Z2525 113),(R Z6815 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z7228 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5255 u20 20) u56 56),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6364 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6954 u88 88),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3749,Z7321,Z3749,Z3749⟩⟩,⟨⟨(R u15 Z762 15),Z5853,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,Z6563,Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z7071 u10 10),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4144,(R Z7522 u88 88),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4748 u56 56) u76 76),(R Z7664 u116 116),(R u65 Z127 65)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R Z6090 u116 116),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨Z2347,Z6700,Z2347,Z2347⟩,⟨Z3264,(R Z7162 u10 10),Z3264,Z3264⟩⟩,⟨⟨Z356,(R (R Z5044 u56 56) u76 76),(R Z7825 u104 104),Z356⟩,⟨Z1499,(R Z6203 u82 82),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z6865 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R (R Z7245 u82 82) u116 116),Z3553,Z3553⟩⟩,⟨⟨Z691,(R Z5440 u56 56),Z691,Z691⟩,⟨(R u100 Z1799 100),Z6416,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2806,Z6980,Z2806,Z2806⟩,⟨Z3799,Z7388,Z3799,Z3799⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5970,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2084 42),(R Z6591 u116 116),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3126 63),(R (R (R Z7092 u10 10) u88 88) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z4208 u20 20),(R Z7545 u88 88),(R Z4208 u20 20),(R Z4208 u20 20)⟩⟩⟩,⟨⟨⟨Z194,(R Z4810 u56 56),Z7692,Z194⟩,⟨(R u26 Z1290 26),(R Z6122 u10 10),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u102 Z2383 102),Z6730,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3319,(R Z7183 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z437 65),Z5115,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1535 86),(R Z6226 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),(R Z6893 u10 10),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3639,(R Z7261 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z716,(R Z5647 u56 56),Z716,Z716⟩,⟨(R Z1894 u38 38),Z6480,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7021 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3878,(R Z7446 u104 104),Z3878,Z3878⟩⟩,⟨⟨Z961,Z6008,Z961,Z961⟩,⟨(R u42 Z2139 42),Z6616,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3196,(R Z7108 u10 10),Z3196,Z3196⟩,⟨Z4426,Z7567,Z4426,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4542 u56 56),(R Z7613 u104 104),(R u65 Z28 65)⟩,⟨(R u86 Z1110 86),Z6038,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2238,(R Z6652 u104 104),Z2238,Z2238⟩,⟨Z3222,(R Z7129 u10 10),Z3222,Z3222⟩⟩,⟨⟨(R Z269 u38 38),Z4897,Z7747,(R Z269 u38 38)⟩,⟨Z1389,(R Z6156 u10 10),Z1389,Z1389⟩,⟨Z2478,(R (R Z6761 u82 82) u116 116),Z2478,Z2478⟩,⟨Z3434,(R (R Z7210 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z551 79),(R Z5187 u56 56),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1631,Z6298,Z1631,Z1631⟩,⟨(R u113 Z2727 113),(R Z6915 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3697,(R Z7285 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z749 79),(R Z5747 u56 56),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6543 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u124 Z3002 124),(R (R Z7052 u10 10) u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩,⟨(R Z4092 u76 76),(R (R Z7505 u88 88) u104 104),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4710 u56 56),Z7642,(R u65 Z68 65)⟩,⟨Z1167,Z6070,Z1167,Z1167⟩,⟨Z2317,(R Z6680 u116 116),Z2317,Z2317⟩,⟨(R u127 Z3251 127),(R Z7150 u10 10),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4988 u56 56) u76 76),(R Z7777 u104 104),(R u15 Z320 15)⟩,⟨Z1464,(R Z6184 u82 82),Z1464,Z1464⟩,⟨(R u113 Z2529 113),Z6824,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z7232 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5265 u20 20) u56 56),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R (R Z6374 u88 88) u104 104),Z1712,Z1712⟩,⟨(R u86 Z2783 86),Z6960,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3760,(R Z7336 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z766 15),Z5859,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2024 u104 104),Z6570,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z3109 124),(R Z7080 u10 10),(R u124 Z3109 124),(R u124 Z3109 124)⟩,⟨Z4172,(R Z7527 u88 88),Z4172,Z4172⟩⟩⟩,⟨⟨⟨Z139,Z4757,(R Z7669 u104 104),Z139⟩,⟨(R u26 Z1242 26),Z6096,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2352,(R Z6706 u116 116),Z2352,Z2352⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7166 u10 10),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z366,(R (R Z5051 u56 56) u76 76),(R (R Z7831 u104 104) u116 116),Z366⟩,⟨Z1504,(R (R Z6208 u82 82) u104 104),Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6877,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3593,(R Z7249 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z695,Z5484,Z695,Z695⟩,⟨(R u100 Z1848 100),Z6430,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2840 127),Z6988,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3813,(R Z7399 u88 88),Z3813,Z3813⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5982,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,Z6596,Z2109,Z2109⟩,⟨(R u127 Z3151 127),(R Z7096 u10 10),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4234 u20 20),(R (R (R Z7549 u88 88) u104 104) u116 116),(R Z4234 u20 20),(R Z4234 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4845,(R Z7698 u104 104),(R u1 Z201 1)⟩,⟨(R u26 Z1297 26),(R Z6130 u10 10),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2390,(R Z6736 u10 10),Z2390,Z2390⟩,⟨Z3326,(R (R Z7188 u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z447 65),Z5132,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1542,Z6234,Z1542,Z1542⟩,⟨(R u113 Z2633 113),(R Z6897 u10 10),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3645,(R Z7267 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z721,(R Z5660 u56 56),Z721,Z721⟩,⟨(R u102 Z1901 102),Z6495,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2920 49),(R Z7034 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3885,Z7464,Z3885,Z3885⟩⟩,⟨⟨Z969,Z6015,Z969,Z969⟩,⟨(R u42 Z2147 42),Z6623,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3200,(R Z7113 u10 10),Z3200,Z3200⟩,⟨(R Z4458 u56 56),Z7578,(R Z4458 u56 56),(R Z4458 u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28371 ok28371)
