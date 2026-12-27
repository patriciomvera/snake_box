import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s26735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966985687092) (lf 57349) (lf 57349)) (node (lf 1360121175480811534) (lf 131953475846196) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 135804116164807) (lf 990885382885965866) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653533) (lf 1062930883168370708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1171471) (lf 123158389325908) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 105561170018368) (lf 12953526453) (lf 12953526453)) (node (lf 138553297944732) (lf 122609103208522) (lf 138553297944732) (lf 138553297944732)) (node (lf 3277077) (lf 129754720993340) (lf 3277077) (lf 3277077))) (node (node (lf 12416376969) (lf 102265050841116) (lf 12416376969) (lf 12416376969)) (node (lf 1614019) (lf 963883575726997582) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 108864000294982) (lf 15906726059) (lf 15906726059)) (lf 3260747)) (node (node (lf 1237135) (lf 105564659515436) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 14965768204) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 120958627840012) (lf 16309182643) (lf 16309182643)) (lf 3506557))) (node (node (node (lf 1335435) (lf 10939727926) (lf 1335435) (lf 1335435)) (node (lf 16174817455) (lf 7379562422871689527354) (lf 16174817455) (lf 16174817455)) (node (lf 66526963769429) (lf 122608835559494) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105567) (lf 120958628446300) (lf 2105567) (lf 2105567))) (node (node (lf 7600842263877932630150) (lf 131952335061104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998078634) (lf 123158724870216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450662432) (lf 1098999263142862940) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326245) (lf 1062970470687408220) (lf 3326245) (lf 3326245))) (node (node (lf 10537361555) (lf 900805695434719260) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 138546787582036) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 945863683014803524) (lf 139104127590573) (lf 139104127590573)) (lf 3178841)) (node (node (lf 1319057) (lf 11543412780) (lf 1319057) (lf 1319057)) (node (lf 16175079569) (lf 122606687780884) (lf 16175079569) (lf 16175079569)) (node (lf 1135041812513980596) (lf 120952453791756) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1080953530431176720))) (node (node (node (lf 1105927) (lf 1080969474624847936) (lf 1105927) (lf 1105927)) (node (lf 102816485367955) (lf 12483231802) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003542139083) (lf 14965997628) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067521) (lf 9002812842170206535722) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161191059) (lf 105562780467216) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311925) (lf 8855419050058031251528) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925315) (lf 801722106659618836) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 134148203937852) (lf 3375413) (lf 3375413))) (node (node (lf 51131384569877) (lf 963856090218020892) (lf 51131384569877) (lf 51131384569877)) (node (lf 7896134315035445444742) (lf 9127583804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943823) (lf 1098999264485212252) (lf 16040943823) (lf 16040943823)) (lf 3473761)) (node (node (lf 32438747504683) (lf 1080958476622889004) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 1004423673115541524) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131097) (lf 828755799856988180) (lf 8121131097) (lf 8121131097)) (lf 107212853379100))) (node (node (node (lf 13490069641) (lf 15033720928) (lf 13490069641) (lf 13490069641)) (node (lf 64325524299797) (lf 8043681241621995257920) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605909) (lf 1004423676336767044) (lf 68725718605909) (lf 68725718605909)) (node (lf 3219847) (lf 945857088763609138) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 7379472334386467536924) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 16107044948) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 129753513263212) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 1098987168514900038) (lf 3522881) (lf 3522881))) (node (node (lf 778273) (lf 810742496564248620) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 120955406639196) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2105585) (lf 11140792332) (lf 2105585) (lf 2105585)) (lf 3506545)) (node (node (lf 8633913991695749628042) (lf 8855274923874838855732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 122608835412038) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 990873288056471572) (lf 16846119099) (lf 16846119099)) (lf 13087637548)))) (node (node (node (node (lf 155659) (lf 107214463991860) (lf 155659) (lf 155659)) (node (lf 11745452175) (lf 963869282075836468) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553951430) (lf 122607895986226) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606975708) (lf 801734203300790314) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5301739535) (lf 1008923975214694486) (lf 5301739535) (lf 5301739535)) (node (lf 33539064422427) (lf 963875881427320896) (lf 33539064422427) (lf 33539064422427)) (node (lf 778327) (lf 1099000918181838922) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 107764488273988) (lf 3375389) (lf 3375389))) (node (node (lf 12416458889) (lf 837755300651417628) (lf 12416458889) (lf 12416458889)) (node (lf 1613893) (lf 8265123242996786741326) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 120958628200540) (lf 16846250155) (lf 16846250155)) (lf 3440975)) (node (node (lf 1826959) (lf 8855301941074556616748) (lf 1826959) (lf 1826959)) (node (lf 13893165199) (lf 122608834625548) (lf 13893165199) (lf 13893165199)) (node (lf 68727329415221) (lf 115454224334860) (lf 68727329415221) (lf 68727329415221)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 927848738104918074) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174653585) (lf 8265006138411358617658) (lf 16174653585) (lf 16174653585)) (node (lf 12691792317210438565960) (lf 12819300440) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056415) (lf 115459861659708) (lf 2056415) (lf 2056415))) (node (node (lf 149535729000462) (lf 138549404860536) (lf 149535729000462) (lf 149535729000462)) (node (lf 35738222026805) (lf 963880277192114248) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 11141185548) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 945863679390810172) (lf 3309867) (lf 3309867))) (node (node (lf 12550627475) (lf 119857237147676) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 1008926171352268890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135039063399415980) (lf 108860778676294) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3293529)) (node (node (lf 15101075617) (lf 131952938975276) (lf 15101075617) (lf 15101075617)) (node (lf 131956429406352) (lf 122605479100436) (lf 131956429406352) (lf 131956429406352)) (node (lf 138554908639412) (lf 1098999263142838284) (lf 138554908639412) (lf 138554908639412)) (lf 774708756574732316))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (node (lf 1089970077883973778) (lf 1008908577555513402) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 120410684874907) (lf 129757338239036) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969249) (lf 101166478983210) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161240211) (lf 7896107262643771342864) (lf 14161240211) (lf 14161240211)) (node (lf 33538661785629) (lf 1080973869785677896) (lf 33538661785629) (lf 33538661785629)) (node (lf 1597603) (lf 891794099207192596) (lf 1597603) (lf 1597603)) (node (lf 3522871) (lf 8707755023276515573828) (lf 3522871) (lf 3522871))) (node (node (lf 121506572230805) (lf 1008892086491807772) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 122608700948548) (lf 1646665) (lf 1646665)) (node (lf 16040714415) (lf 101165002031116) (lf 16040714415) (lf 16040714415)) (lf 3260771)) (node (node (lf 10994736881380184383498) (lf 105564793733166) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089988771729391762) (lf 1099000914557960212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615731) (lf 801722103438393364) (lf 8389615731) (lf 8389615731)) (lf 1080953531236483100))) (node (node (node (lf 5033271307) (lf 1335416) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025331) (lf 9298059838636526469184) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555767837) (lf 909835982755938374) (lf 53332555767837) (lf 53332555767837)) (node (lf 3318163) (lf 990889780730888242) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 9297933718055750565916) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702560) (lf 123159664394326) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8121098313) (lf 909820592344612906) (lf 8121098313) (lf 8121098313)) (node (lf 3227973) (lf 1062964968028831826) (lf 3227973) (lf 3227973))) (node (node (lf 188431) (lf 9297969755648862617644) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 134153237495924) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 101166478606348) (lf 7852679219) (lf 7852679219)) (lf 3277173)) (node (node (lf 7315234859) (lf 9298023803242437673012) (lf 7315234859) (lf 7315234859)) (node (lf 64327403610181) (lf 14966636632) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329366077) (lf 7748515297854340235284) (lf 68727329366077) (lf 68727329366077)) (lf 963864889196724268)))) (node (node (node (node (lf 1204357) (lf 1080962874132160564) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 8265105214304626065460) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 1004418177570586674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 1098971778707783722) (lf 1056879) (lf 1056879))) (node (node (lf 9731956871) (lf 1008926176385433690) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550665770) (lf 9298167925027583557696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 1098993765584724050) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 108863999901766) (lf 3522845) (lf 3522845))) (node (node (lf 101165137297544) (lf 864776895999770652) (lf 101165137297544) (lf 101165137297544)) (node (lf 11953868501719538221060) (lf 117655797940308) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68726792478765) (lf 108860778528828) (lf 68726792478765) (lf 68726792478765)) (lf 3227987)) (node (node (lf 6509830173) (lf 7600959372857044434988) (lf 6509830173) (lf 6509830173)) (node (lf 16174932169) (lf 6376062988) (lf 16174932169) (lf 16174932169)) (node (lf 68727329169461) (lf 134148203708428) (lf 68727329169461) (lf 68727329169461)) (lf 1335363))) (node (node (node (lf 4630618117) (lf 1080966176089964602) (lf 4630618117) (lf 4630618117)) (node (lf 131953073684624) (lf 109963645616186) (lf 131953073684624) (lf 131953073684624)) (node (lf 1794139) (lf 134152767570015) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 134151559610428) (lf 2023615) (lf 2023615))) (node (node (lf 1319057) (lf 8264843985735028801552) (lf 1319057) (lf 1319057)) (node (lf 33539064504365) (lf 109959216529480) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990885) (lf 107761266884620) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 1098986069003108412) (lf 3359023) (lf 3359023))) (node (node (lf 14698373275) (lf 138548935098396) (lf 14698373275) (lf 14698373275)) (node (lf 127007486189767) (lf 81372988039188) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 1062960571861532746) (lf 7584211023) (lf 7584211023)) (lf 3539291)) (node (node (lf 434221) (lf 963864884029325356) (lf 434221) (lf 434221)) (node (lf 50033618231379) (lf 1004411578487455764) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 91269397708820) (lf 8121147447) (lf 8121147447)) (lf 878300893853155356))) (node (node (node (lf 13355835527) (lf 109964249989192) (lf 13355835527) (lf 13355835527)) (node (lf 4094074931) (lf 1008908579166224442) (lf 4094074931) (lf 4094074931)) (node (lf 8191345281055680184474) (lf 1004411581708681284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050849) (lf 1062942977796046890) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182836931262867980292) (lf 131951059927056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 95507501207548606221221916) (lf 119860592590926) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16443547845) (lf 1062930885047582740) (lf 16443547845) (lf 16443547845)) (node (lf 3244349) (lf 8707809066472044118084) (lf 3244349) (lf 3244349))) (node (node (lf 990879889489084564) (lf 1134992876326813724) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5973286981) (lf 111063493312586) (lf 5973286981) (lf 5973286981)) (node (lf 8657969261) (lf 1098959680723648524) (lf 8657969261) (lf 8657969261)) (lf 3211625)) (node (node (lf 102815948431499) (lf 11677630510) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933972369477) (lf 122607493234738) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599027) (lf 101165002588180) (lf 16980599027) (lf 16980599027)) (lf 1135014318951071772))) (node (node (node (lf 11476885643) (lf 1008919579315667022) (lf 11476885643) (lf 11476885643)) (node (lf 134152768102578) (lf 123158187999296) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839366271999406669852) (lf 108858027212870) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326221) (lf 990889780731117618) (lf 3326221) (lf 3326221))) (node (node (lf 10256777044238822162438) (lf 783712105122873372) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441222253865320480) (lf 123159932829786) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1621361844068073544) (lf 101167016247346) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3162439) (lf 1098999263142838360) (lf 3162439) (lf 3162439))) (node (node (lf 1319063) (lf 102266124582956) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 122605478772748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 990885382684229644) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 4094009357) (lf 8265042163909842763828) (lf 4094009357) (lf 4094009357)) (node (lf 51132995510293) (lf 134155385225332) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658419772) (lf 9002893894868871446548) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1008900885470511148)))) (node (node (node (node (lf 1204359) (lf 105564055535670) (lf 1204359) (lf 1204359)) (node (lf 12953444525) (lf 1080969471201902646) (lf 12953444525) (lf 12953444525)) (node (lf 53332287348809) (lf 12348809276) (lf 53332287348809) (lf 53332287348809)) (node (lf 115457138689183988937637950) (lf 1098976176754294834) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892706443) (lf 123156242038880) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109995) (lf 113263120072776) (lf 138001260109995) (lf 138001260109995)) (node (lf 70925010313249) (lf 129749620613208) (lf 70925010313249) (lf 70925010313249)) (node (lf 3195173) (lf 1098993770148298834) (lf 3195173) (lf 3195173))) (node (node (lf 3959660571) (lf 9298023790048298139676) (lf 3959660571) (lf 3959660571)) (node (lf 109964384813188) (lf 1080987063388209236) (lf 109964384813188) (lf 109964384813188)) (node (lf 1639378441399517228) (lf 120955406614588) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359063)) (node (node (lf 1319069) (lf 8265042159511796252716) (lf 1319069) (lf 1319069)) (node (lf 16174932113) (lf 129749620613132) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250435636) (lf 1098986069003108364) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 837759150552727568))) (node (node (node (lf 10000343173) (lf 1135014320964337722) (lf 10000343173) (lf 10000343173)) (node (lf 32439284441139) (lf 12482936890) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825607806998102042) (lf 122608834625596) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105473) (lf 115459861708882) (lf 2105473) (lf 2105473))) (node (node (lf 5570453523) (lf 98965710602256) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860077) (lf 8855401035659521736776) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 120955406614540) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 115454627168316) (lf 3522863) (lf 3522863))) (node (node (lf 18143888187405) (lf 1008892084881096732) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007083520135) (lf 12819300488) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449731119) (lf 120955406614616) (lf 7449731119) (lf 7449731119)) (lf 3318163)) (node (node (lf 126455515504802) (lf 8265105209906579554348) (lf 126455515504802) (lf 126455515504802)) (node (lf 102157552558725185994768402) (lf 1004418175557320724) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 91269397938196) (lf 16577880279) (lf 16577880279)) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 1597524) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852171315) (lf 1135009369001230394) (lf 7852171315) (lf 7852171315)) (node (lf 1810525) (lf 1004418178778546244) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 1062942977796276266) (lf 17248821441) (lf 17248821441))) (node (node (lf 83418980840616371454885892) (lf 1008885487811330064) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516155) (lf 138552290541646) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 12349390984) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 1098986069003272260) (lf 3408193) (lf 3408193))) (node (node (lf 270363) (lf 6862999537914772619308) (lf 270363) (lf 270363)) (node (lf 13490495625) (lf 122609640472658) (lf 13490495625) (lf 13490495625)) (node (lf 1974511) (lf 11140562956) (lf 1974511) (lf 1974511)) (lf 3342701)) (node (node (lf 6862972516324592599178) (lf 8265069182209072152622) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045651) (lf 107764958675012) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 882786895388966932) (lf 16846315739) (lf 16846315739)) (lf 837764099630121004))) (node (node (node (lf 24740957921293) (lf 117658683621460) (lf 24740957921293) (lf 24740957921293)) (node (lf 1396149973036711958) (lf 927847081992372288) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 139103053766813) (lf 1098987168514957382) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490065) (lf 107764488110140) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 8855247889082935050268) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 15033368672) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 97865662398514) (lf 7181262891) (lf 7181262891)) (lf 3342663)) (node (node (lf 1269911) (lf 8855274919476792344620) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 122607492284428) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 12348522508) (lf 16577880275) (lf 16577880275)) (lf 3219847)) (node (node (lf 11068532865973856059404) (lf 12080283700) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761367) (lf 882798991828877354) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 8117513229723985657876) (lf 139105067245789) (lf 139105067245789)) (lf 1135001675037114412))))) (node (node (node (node (node (lf 155653) (lf 837768497676632116) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 12080578612) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 1004423674591936554) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 1098959680724205588) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1140973579) (lf 10939727956) (lf 1140973579) (lf 1140973579)) (node (lf 12886417588) (lf 1135012667535818816) (lf 12886417588) (lf 12886417588)) (node (lf 138553499295900) (lf 990902975072010314) (lf 138553499295900) (lf 138553499295900)) (node (lf 3293461) (lf 134152767569980) (lf 3293461) (lf 3293461))) (node (node (lf 10805747849) (lf 837755298235498524) (lf 10805747849) (lf 10805747849)) (node (lf 1630403) (lf 1008919572671791182) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 111063023550538) (lf 16040943819) (lf 16040943819)) (lf 3293515)) (node (node (lf 1564823) (lf 864785692092792876) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 107758515421196) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 129754720993292) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325))) (node (node (node (lf 1597579) (lf 864793393975787578) (lf 1597579) (lf 1597579)) (node (lf 16174669969) (lf 105565599039546) (lf 16174669969) (lf 16174669969)) (node (lf 66526426865737) (lf 122609103994954) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105535) (lf 129754721468524) (lf 2105535) (lf 2105535))) (node (node (lf 1187857) (lf 131954482544752) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078618) (lf 131954818023496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821469) (lf 1099000919389798492) (lf 17248821469) (lf 17248821469)) (node (lf 3162411) (lf 1098999267706437724) (lf 3162411) (lf 3162411))) (node (node (lf 10537361547) (lf 113260167282716) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 8265123247394833252438) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135039063399416036) (lf 107761267048516) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211609)) (node (node (lf 1581217) (lf 117659287601196) (lf 1581217) (lf 1581217)) (node (lf 131956429406408) (lf 765693306889125908) (lf 131956429406408) (lf 131956429406408)) (node (lf 138554908754100) (lf 129749620555788) (lf 138554908754100) (lf 138554908754100)) (lf 1080971122617221136))) (node (node (node (lf 4764852231) (lf 1080971125838446656) (lf 4764852231) (lf 4764852231)) (node (lf 133603213615283) (lf 138550948364346) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733373595) (lf 120952655151164) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 101166478753834) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013723795) (lf 8265006115321614434320) (lf 12013723795) (lf 12013723795)) (node (lf 35738221912093) (lf 981894677983346760) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925283) (lf 101165002981396) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 1098999263142838332) (lf 3359031) (lf 3359031))) (node (node (lf 51131384569869) (lf 8265123215508996046876) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 14966390844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943791) (lf 1099008060578234476) (lf 16040943791) (lf 16040943791)) (lf 3490145)) (node (node (lf 32438747488267) (lf 1135001672419835948) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953375891) (lf 1062930883168428052) (lf 120410953375891) (lf 120410953375891)) (node (lf 8658034777) (lf 765693304540315668) (lf 8658034777) (lf 8658034777)) (lf 981874339434151964))) (node (node (node (lf 900799099506311300) (lf 15033983072) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7852171285) (lf 8265042170506912530496) (lf 7852171285) (lf 7852171285)) (node (lf 51133398294557) (lf 1062957271447494724) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227907) (lf 101167015854130) (lf 3227907) (lf 3227907))) (node (node (lf 12147990677) (lf 94568469331996) (lf 12147990677) (lf 12147990677)) (node (lf 1564847) (lf 983124) (lf 1564847) (lf 1564847)) (node (lf 1108016365720617126) (lf 134151559774324) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 990902974870650954) (lf 3547567) (lf 3547567))) (node (node (lf 221207) (lf 8043591158634331406380) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 122610311561308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 120957419880460) (lf 1990771) (lf 1990771)) (lf 3539313)) (node (node (lf 1417261) (lf 9297996781644673400884) (lf 1417261) (lf 1417261)) (node (lf 51133264076869) (lf 115461540069458) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298289549712696230074) (lf 1062930883168141332) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927836092177694764)))) (node (node (node (node (lf 9518817189505810874372) (lf 981891933230809140) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 16040452267) (lf 1008905279020630068) (lf 16040452267) (lf 16040452267)) (node (lf 999917328870719638) (lf 122607492366386) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606910172) (lf 93469628923946) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3154239495) (lf 1008923977362178134) (lf 3154239495) (lf 3154239495)) (node (lf 67624059232299) (lf 8265123235300205346880) (lf 67624059232299) (lf 67624059232299)) (node (lf 778319) (lf 115455096979538) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 990899682509815876) (lf 3391773) (lf 3391773))) (node (node (lf 828750302433935496) (lf 9297996768450533867548) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1459212463588810818) (lf 981902372551442516) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 15772246187) (lf 129754721222764) (lf 15772246187) (lf 15772246187)) (lf 3457359)) (node (node (lf 8191210140627507527822) (lf 864785694508711980) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714383) (lf 111057050353676) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867093) (lf 5906071564) (lf 68727597867093) (lf 68727597867093)) (lf 3473791))) (node (node (node (lf 1089541) (lf 102265520816186) (lf 1089541) (lf 1089541)) (node (lf 16174817425) (lf 8855301948771138011194) (lf 16174817425) (lf 16174817425)) (node (lf 12691900403601495457864) (lf 14966784088) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056383) (lf 11140792380) (lf 2056383) (lf 2056383))) (node (node (lf 149535729000460) (lf 138551552344184) (lf 149535729000460) (lf 149535729000460)) (node (lf 35738222026797) (lf 981894675970031688) (lf 35738222026797) (lf 35738222026797)) (node (lf 1594336947366314050) (lf 93467615510540) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 3326251) (lf 107758045659196) (lf 3326251) (lf 3326251))) (node (node (lf 14698111123) (lf 123155772080156) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 9298167939321234718810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135037413930598572) (lf 990900778800218182) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359067)) (node (node (lf 1368227) (lf 11543707692) (lf 1368227) (lf 1368227)) (node (lf 1080987069697294480) (lf 882786897200971796) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023543) (lf 1099008059235991564) (lf 2023543) (lf 2023543)) (lf 878296495806578716))) (node (node (node (lf 11208302727) (lf 963880284506996808) (lf 11208302727) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 102262635135034) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855771) (lf 134148203995196) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969217) (lf 1062950678538584106) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161436819) (lf 900799098364952592) (lf 14161436819) (lf 14161436819)) (node (lf 68723570810925) (lf 1135017065582624840) (lf 68723570810925) (lf 68723570810925)) (node (lf 8929278100447367282850) (lf 945837294735736852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 909834882774548548) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682645) (lf 9298167905236374257692) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166964805) (lf 108864470057030) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855513644349823500462) (lf 81367887151116) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923)) (node (node (lf 102816082665643) (lf 864786791604420654) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970752647314) (lf 105014770319402) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 9002812830075578630164) (lf 8389615707) (lf 8389615707)) (lf 1080971123422527516))) (node (node (node (lf 5033517067) (lf 1597560) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 113262583201856) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057693) (lf 1004413780866187334) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 1098976173398392882) (lf 3178765) (lf 3178765))) (node (node (lf 3691175955) (lf 7084333436405832597532) (lf 3691175955) (lf 3691175955)) (node (lf 1441222253865320508) (lf 131955757547606) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 991345) (lf 990885385637429290) (lf 991345) (lf 991345)) (node (lf 3260741) (lf 1098993765584666706) (lf 3260741) (lf 3260741))) (node (node (lf 778255) (lf 94563637575724) (lf 778255) (lf 778255)) (node (lf 120410416439435) (lf 134149546344543) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 93462515236876) (lf 7986896947) (lf 7986896947)) (lf 3309941)) (node (node (lf 33538124898317) (lf 109963242962996) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972254741) (lf 129755191230572) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329235005) (lf 882786896731209748) (lf 68727329235005) (lf 68727329235005)) (lf 963877534184423468)))) (node (node (node (node (lf 1335429) (lf 1135006073083625524) (lf 1335429) (lf 1335429)) (node (lf 131403384971407) (lf 8855446060660679245876) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348821) (lf 97862910935090) (lf 53332287348821) (lf 53332287348821)) (node (lf 1056863) (lf 97867675435058) (lf 1056863) (lf 1056863))) (node (node (lf 11745239183) (lf 1080983770423492698) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665754) (lf 1080969471739166784) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 111063023157322) (lf 3359007) (lf 3359007))) (node (node (lf 101165808402568) (lf 8265006121918684200988) (lf 101165808402568) (lf 101165808402568)) (node (lf 1459212463387459588) (lf 1135024762163740756) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68727060930605) (lf 111059801817148) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 4362346513) (lf 900814489111822380) (lf 4362346513) (lf 4362346513)) (node (lf 13893181585) (lf 14965997580) (lf 13893181585) (lf 13893181585)) (node (lf 13724936103172250681428) (lf 891820483057057804) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 734172510832263184))) (node (node (node (lf 172037) (lf 1080971125435793466) (lf 172037) (lf 172037)) (node (lf 131954281660560) (lf 900822185693216826) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 134155385372788) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 945863685028069444) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 6641602564839673528336) (lf 1204243) (lf 1204243)) (node (lf 33539064504349) (lf 1135017065582329928) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 108860778528780) (lf 1876163) (lf 1876163)) (node (lf 3440943) (lf 108857557303356) (lf 3440943) (lf 3440943))) (node (node (lf 8043618171440365453450) (lf 7896134290838605381660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113812943986823) (lf 14966636680) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 115457848442962) (lf 7584210991) (lf 7584210991)) (lf 3244381)) (node (node (lf 434181) (lf 1008900880974118956) (lf 434181) (lf 434181)) (node (lf 63228026216531) (lf 909808494965243924) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 882796796362391572) (lf 7986896951) (lf 7986896951)) (lf 89620667088924))) (node (node (node (lf 11208417415) (lf 13825761358) (lf 11208417415) (lf 11208417415)) (node (lf 33538661834773) (lf 9298167921729048674362) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 909834883244310596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050817) (lf 882798991359115306) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182981046450943836164) (lf 9664659472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 95509714830349899919687724) (lf 123159127523406) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 134156258156740) (lf 1098959682066612244) (lf 134156258156740) (lf 134156258156740)) (node (lf 3277117) (lf 9002956971651933814852) (lf 3277117) (lf 3277117))) (node (node (lf 120957017759898) (lf 6641611587432091074604) (lf 120957017759898) (lf 120957017759898)) (node (lf 13490512069) (lf 111059801989194) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 93469628776460) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178861)) (node (node (lf 129205167038635) (lf 123156980039726) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327403610195) (lf 12819300518) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599019) (lf 990893083024130068) (lf 16980599019) (lf 16980599019)) (lf 810742501865848876))) (node (node (node (lf 13624369291) (lf 1080977171206242382) (lf 13624369291) (lf 13624369291)) (node (lf 134152566751380) (lf 131954281152576) (lf 134152566751380) (lf 134152566751380)) (node (lf 105181121531399715726983196) (lf 990900776048754758) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3375377) (lf 1098976173398622258) (lf 3375377) (lf 3375377))) (node (node (lf 1237139) (lf 6862999529118679597084) (lf 1237139) (lf 1237139)) (node (lf 12953526433) (lf 14630715482) (lf 12953526433) (lf 12953526433)) (node (lf 1925227) (lf 97865662169138) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 1099008059235991640) (lf 3211591) (lf 3211591))) (node (node (lf 1319055) (lf 837764094328520748) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 12819152908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 1062942977795899404) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 7315365933) (lf 8855337974269622157364) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045589) (lf 1004400584847409194) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658288700) (lf 891794095985967124) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1080971124496269356)))) (node (node (node (node (lf 1335431) (lf 1335350) (lf 1335431) (lf 1335431)) (node (lf 11745468561) (lf 109956800512054) (lf 11745468561) (lf 11745468561)) (node (lf 66526963769431) (lf 14966784060) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 12349390908) (lf 2105595) (lf 2105595))) (node (node (lf 11745222791) (lf 123158389522528) (lf 11745222791) (lf 11745222791)) (node (lf 138001260109979) (lf 13422461000) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695256) (lf 134148203937855) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3227941) (lf 120958627840088) (lf 3227941) (lf 3227941))) (node (node (lf 6107144219) (lf 109961632350236) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 123153356161108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1639378441600868396) (lf 129751499767868) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408215)) (node (node (lf 10805813393) (lf 8855337969871575646252) (lf 10805813393) (lf 10805813393)) (node (lf 16175079625) (lf 134148203995148) (lf 16175079625) (lf 16175079625)) (node (lf 139104664576181) (lf 108857557303308) (lf 139104664576181) (lf 139104664576181)) (lf 864780748316999696))) (node (node (node (lf 13221568645) (lf 12886237248) (lf 13221568645) (lf 13221568645)) (node (lf 32439284424723) (lf 117660227125306) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 111057050353724) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 129753513033816) (lf 8658067577) (lf 8658067577))) (node (node (lf 10134659219) (lf 810727103401459728) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 963880279473832008) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 129751499767820) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 1098993765584617532) (lf 3162419) (lf 3162419))) (node (node (lf 33537319477261) (lf 1080949679992766492) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023109831) (lf 14966784136) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 129751499767896) (lf 16175194347) (lf 16175194347)) (lf 3375457)) (node (node (lf 1035923583015338118) (lf 963864886311043116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438002440724053245970) (lf 81370236518420) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 990883187419480084) (lf 16577781975) (lf 16577781975)) (lf 13087506460))) (node (node (node (lf 9731907719) (lf 14362894422) (lf 9731907719) (lf 9731907719)) (node (lf 64324987412501) (lf 109964048269376) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817045) (lf 107758515585092) (lf 53332555817045) (lf 53332555817045)) (node (lf 1157563658807279808) (lf 8707854088174666743850) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10182981059645553156100) (lf 79172890951696) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516151) (lf 14362001492) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 11141185596) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 9003002007648207601732) (lf 3440961) (lf 3440961))) (node (node (lf 270359) (lf 7084360466799689891884) (lf 270359) (lf 270359)) (node (lf 110514207752328) (lf 12818907224) (lf 110514207752328) (lf 110514207752328)) (node (lf 17248952557) (lf 107763280150540) (lf 17248952557) (lf 17248952557)) (lf 3285391)) (node (node (lf 8633913991695816810658) (lf 7084387492795500675124) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995624981) (lf 107763280371780) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 891794094777925652) (lf 16846315707) (lf 16846315707)) (lf 864785697394393132))) (node (node (node (lf 80999653353768227677749252) (lf 119857706909780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1396180759832092722) (lf 963875879145603136) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 139103322218653) (lf 945866978798223434) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522833) (lf 115461069619260) (lf 3522833) (lf 3522833))) (node (node (lf 14429642887) (lf 9297969746852769595420) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1098976174741028914) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 1269903) (lf 837764096744439852) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 12348809228) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 107764488110092) (lf 16577880243) (lf 16577880243)) (lf 3375485)) (node (node (lf 15906218155) (lf 117659824472116) (lf 15906218155) (lf 15906218155)) (node (lf 48934106587207) (lf 1004410480452206634) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067180253) (lf 8707809040083765051412) (lf 139105067180253) (lf 139105067180253)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 90119) (lf 878304193998700596) (lf 90119) (lf 90119)) (node (lf 1360147564766552078) (lf 138550545711156) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 135804116164759) (lf 1062972119015325738) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131228) (lf 9003001981259928535060) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1140973575) (lf 13087211604) (lf 1140973575) (lf 1140973575)) (node (lf 1531963) (lf 8265105220901695832128) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1004423676739420234) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 891820490707484740) (lf 3326229) (lf 3326229))) (node (node (lf 12416458901) (lf 8264979100320919928860) (lf 12416458901) (lf 12416458901)) (node (lf 1663171) (lf 113257751412814) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 115461070061650) (lf 16040943787) (lf 16040943787)) (lf 3342667)) (node (node (lf 1826967) (lf 8043645201829859950636) (lf 1826967) (lf 1826967)) (node (lf 13893197967) (lf 122608700391436) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 134152767569932) (lf 2007157) (lf 2007157)) (lf 3359103))) (node (node (node (lf 1335443) (lf 12483584058) (lf 1335443) (lf 1335443)) (node (lf 12953428113) (lf 864793388674187322) (lf 12953428113) (lf 12953428113)) (node (lf 66526963769417) (lf 122609640865874) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056439) (lf 107763280150588) (lf 2056439) (lf 2056439))) (node (node (lf 149534722342924) (lf 1135039058432458864) (lf 149534722342924) (lf 149534722342924)) (node (lf 1126004372998013082) (lf 13422755912) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101304993) (lf 1099008059235991647) (lf 15101304993) (lf 15101304993)) (node (lf 3244331) (lf 1099008063799459948) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 10469670940) (lf 12550643867) (lf 12550643867)) (node (lf 47834057990151) (lf 1008923972329013334) (lf 47834057990151) (lf 47834057990151)) (node (lf 9298240007368016167084) (lf 1098986070345678916) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227993)) (node (node (lf 1843361) (lf 119858310889516) (lf 1843361) (lf 1843361)) (node (lf 123159128375440) (lf 1004396185324437524) (lf 123159128375440) (lf 123159128375440)) (node (lf 134706416615604) (lf 134148203937804) (lf 134706416615604) (lf 134706416615604)) (lf 89619862323216))) (node (node (node (lf 4764917767) (lf 105564055994432) (lf 4764917767) (lf 4764917767)) (node (lf 837768498751226002) (lf 7896134307331279798330) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 138003542139035) (lf 122610311200828) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034785) (lf 882806693443436586) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161207443) (lf 109960827043856) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311917) (lf 8855446071655795523656) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990851) (lf 81372987752468) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 1099008059235991612) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466154191170060422) (lf 107764958429252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 91269397381132) (lf 16040911055) (lf 16040911055)) (lf 3514795)) (node (node (lf 58827831894059) (lf 810743596075876398) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 1062972117538930708) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515480) (lf 9002776801278559600660) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1008895937198424092))) (node (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (node (lf 11363716799950764785684) (lf 8855337980866691924032) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 68725718605853) (lf 1098986069003329604) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 1098979476094484530) (lf 3285391) (lf 3285391))) (node (node (lf 12147925125) (lf 8855211860285916020764) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 16912449620) (lf 1581121) (lf 1581121)) (node (lf 925799) (lf 101166479376426) (lf 925799) (lf 925799)) (node (lf 3178821) (lf 1098989367538155594) (lf 3178821) (lf 3178821))) (node (node (lf 221199) (lf 8264952087519248678956) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 129751499767903) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255348851) (lf 129753513033740) (lf 8255348851) (lf 8255348851)) (lf 3178869)) (node (node (lf 4094009387) (lf 105565196386356) (lf 4094009387) (lf 4094009387)) (node (lf 64327672078421) (lf 122609640718418) (lf 64327672078421) (lf 64327672078421)) (node (lf 2072701) (lf 1098959680723976212) (lf 2072701) (lf 2072701)) (lf 927848737165393964)))) (node (node (node (node (lf 1106053) (lf 1008905283517022260) (lf 1106053) (lf 1106053)) (node (lf 11745419407) (lf 1080962874132299828) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951382) (lf 1004410480989077554) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1139548161054703836) (lf 882798996593606698) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5301985295) (lf 117660831383638) (lf 5301985295) (lf 5301985295)) (node (lf 32439015923739) (lf 8855446067257749012544) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 122609640079442) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 1062957276547874884) (lf 3473693) (lf 3473693))) (node (node (lf 87970997764232) (lf 7379562406379015110684) (lf 87970997764232) (lf 87970997764232)) (node (lf 11953868501719538221060) (lf 1008923970718318676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9224444023324234301610) (lf 134152767733876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127)) (node (node (lf 2214830097) (lf 9298023798844391161900) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 115455096930316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 120952453562380) (lf 68727597867061) (lf 68727597867061)) (lf 3506559))) (node (node (node (lf 1409392645) (lf 981886984287633466) (lf 1409392645) (lf 1409392645)) (node (lf 105564794618000) (lf 864793391090106426) (lf 105564794618000) (lf 105564794618000)) (node (lf 12691900407449987498056) (lf 122610311954524) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023663) (lf 120957419880508) (lf 2023663) (lf 2023663))) (node (node (lf 1187983) (lf 7084252365015470014480) (lf 1187983) (lf 1187983)) (node (lf 35738222026781) (lf 1008916274136907848) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 12349145100) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 990899676335603772) (lf 3375405) (lf 3375405))) (node (node (lf 12550627467) (lf 131951865233436) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 9127583756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399366828) (lf 1062958372838277190) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3391835)) (node (node (lf 1400995) (lf 138550008840236) (lf 1400995) (lf 1400995)) (node (lf 131956429357200) (lf 1004410478975811604) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121147507) (lf 801732003069575188) (lf 8121147507) (lf 8121147507)) (lf 878297595318222876))) (node (node (node (lf 13355786375) (lf 1008916280780783688) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376418857106) (lf 1135009369000935482) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407790235) (lf 134155384815676) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657838145) (lf 93464394432554) (lf 8657838145) (lf 8657838145))) (node (node (lf 1220629) (lf 9664364560) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 13825114190) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 81372987981844) (lf 16443613413) (lf 16443613413)) (node (lf 3440955) (lf 945863679793578052) (lf 3440955) (lf 3440955))) (node (node (lf 87971467575444) (lf 1080949680529866780) (lf 87971467575444) (lf 87971467575444)) (node (lf 4899528773) (lf 108860778733638) (lf 4899528773) (lf 4899528773)) (node (lf 1974385) (lf 882786895388639244) (lf 1974385) (lf 1974385)) (lf 3342691)) (node (node (lf 96218878664843) (lf 109962840309806) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 105015307190322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 101165002358804) (lf 8389615675) (lf 8389615675)) (lf 89620667629596))) (node (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 12885590080) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718556701) (lf 945864779774967878) (lf 68725718556701) (lf 68725718556701)) (node (lf 3244301) (lf 882803389405626418) (lf 3244301) (lf 3244301))) (node (node (lf 3691175943) (lf 95667980976156) (lf 3691175943) (lf 3691175943)) (node (lf 11806492703664705601568) (lf 14362280022) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 925769) (lf 1062942979675488298) (lf 925769) (lf 925769)) (node (lf 3293509) (lf 9003002015344788996178) (lf 3293509) (lf 3293509))) (node (node (lf 86441664369572614215221262) (lf 7084387488397454164012) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 134155384979572) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332403) (lf 882798990016725004) (lf 8255332403) (lf 8255332403)) (lf 3252619)) (node (node (lf 59927477723179) (lf 900818887158333492) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610133) (lf 134153237741684) (lf 64327403610133) (lf 64327403610133)) (node (lf 68726792364093) (lf 8117450179329202356244) (lf 68726792364093) (lf 68726792364093)) (lf 981879287706239020)))) (node (node (node (node (lf 1597573) (lf 1135014320561684532) (lf 1597573) (lf 1597573)) (node (lf 131403384938639) (lf 9298239976024551850036) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106603593) (lf 122607492595762) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007735) (lf 882803394640117810) (lf 1007735) (lf 1007735))) (node (node (lf 13892722831) (lf 1080987066810892384) (lf 13892722831) (lf 13892722831)) (node (lf 94905178124558541550600218) (lf 9298239982621621616704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 120952655151192) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 115461069668434) (lf 3490079) (lf 3490079))) (node (node (lf 101165808386184) (lf 8855301932278463594524) (lf 101165808386184) (lf 101165808386184)) (node (lf 125907571875973) (lf 1008926169741606996) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314407980) (lf 115457848393788) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342675)) (node (node (lf 6509830161) (lf 7896107278036934131756) (lf 6509830161) (lf 6509830161)) (node (lf 16175079631) (lf 120952655151116) (lf 16175079631) (lf 16175079631)) (node (lf 13724918087124272185396) (lf 945863679390810124) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 878287698908119056))) (node (node (node (lf 4630683653) (lf 102265521111098) (lf 4630683653) (lf 4630683653)) (node (lf 131954281644176) (lf 900822188109135930) (lf 131954281644176) (lf 131954281644176)) (node (lf 104576584825608357357961242) (lf 107758515421244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 107763280314436) (lf 1958079) (lf 1958079))) (node (node (lf 3422724115) (lf 94567664025616) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860085) (lf 8043744296414825070664) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876131) (lf 111059801817100) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 111056580591676) (lf 3457327) (lf 3457327))) (node (node (lf 1286173) (lf 963856087936303132) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 105014770073642) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960495) (lf 990907375869984850) (lf 7449960495) (lf 7449960495)) (lf 3277149)) (node (node (lf 160532187676676) (lf 94566053740588) (lf 160532187676676) (lf 160532187676676)) (node (lf 50033618214931) (lf 1004413777510744084) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798647) (lf 909818394126663700) (lf 7986798647) (lf 7986798647)) (lf 837759151358033948))) (node (node (node (lf 13355901063) (lf 13826023502) (lf 13355901063) (lf 13355901063)) (node (lf 64325524299827) (lf 1080966173204283450) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 1004413780731969604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 8707746001783609655338) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182981059645553156114) (lf 138548129792016) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 95509714816837451367415836) (lf 131955220676686) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 93469629546538) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 990899676335767620) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408724) (lf 7379481350381815316524) (lf 120956816408724) (lf 120956816408724)) (node (lf 110514274869385) (lf 122609103601738) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194349) (lf 97867675353100) (lf 16175194349) (lf 16175194349)) (lf 3244397)) (node (node (lf 129204227498123) (lf 131953073193006) (lf 129204227498123) (lf 129204227498123)) (node (lf 48933972369429) (lf 14966784166) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980599003) (lf 1062950677062189076) (lf 16980599003) (lf 16980599003)) (lf 878300894926897196))) (node (node (node (lf 13624500363) (lf 1080977173353726030) (lf 13624500363) (lf 13624500363)) (node (lf 134152768102548) (lf 12885884992) (lf 134152768102548) (lf 134152768102548)) (node (lf 139103322218715) (lf 1004423676470984774) (lf 139103322218715) (lf 139103322218715)) (node (lf 3408145) (lf 9003001997752602951730) (lf 3408145) (lf 3408145))) (node (node (lf 1237127) (lf 7084360458003596869660) (lf 1237127) (lf 1237127)) (node (lf 17248559289) (lf 138553095848026) (lf 17248559289) (lf 17248559289)) (node (lf 7315742795) (lf 882803392626851890) (lf 7315742795) (lf 7315742795)) (lf 3227975)) (node (node (lf 1564833) (lf 8043618180232095678508) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 14966636556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 97860561813516) (lf 16443662547) (lf 16443662547)) (lf 3539321)) (node (node (lf 7315234829) (lf 9298059832039456702516) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 93464864194602) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672121417788) (lf 9002902902068126203924) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 94568939716652)))) (node (node (node (node (lf 1597575) (lf 1597494) (lf 1597575) (lf 1597575)) (node (lf 16174669997) (lf 983094) (lf 16174669997) (lf 16174669997)) (node (lf 66526426882121) (lf 107764488331332) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105591) (lf 107764488912964) (lf 2105591) (lf 2105591))) (node (node (lf 13892706439) (lf 1135030262339436640) (lf 13892706439) (lf 13892706439)) (node (lf 138001260044443) (lf 117661166649416) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 134148203995224) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260709) (lf 129754720993368) (lf 3260709) (lf 3260709))) (node (node (lf 3959644179) (lf 8265042150715703230492) (lf 3959644179) (lf 3959644179)) (node (lf 1026930679425286276) (lf 1135030259721961556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127639725) (lf 134149546344508) (lf 139104127639725) (lf 139104127639725)) (lf 3424599)) (node (node (lf 12953329821) (lf 900814491527741484) (lf 12953329821) (lf 12953329821)) (node (lf 15101141137) (lf 134155384815628) (lf 15101141137) (lf 15101141137)) (node (lf 139104664461493) (lf 115454627168268) (lf 139104664461493) (lf 139104664461493)) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (node (lf 11289920813158069854226) (lf 123157785346106) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 138003542139091) (lf 122609103093820) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 134151559610456) (lf 8658067569) (lf 8658067569))) (node (node (lf 10403094675) (lf 963849490866290704) (lf 10403094675) (lf 10403094675)) (node (lf 35738221977645) (lf 9298122893429356281928) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892515) (lf 134149546344460) (lf 1892515) (lf 1892515)) (node (lf 3227955) (lf 120952453791804) (lf 3227955) (lf 3227955))) (node (node (lf 33537050976269) (lf 85769960718364) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 9127321660) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 134149546344536) (lf 16175194319) (lf 16175194319)) (lf 3408225)) (node (node (lf 126455045701766) (lf 1008900882584829996) (lf 126455045701766) (lf 126455045701766)) (node (lf 102158438020455122562727954) (lf 122605479329812) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 135805928259798) (lf 1062940781457539092) (lf 135805928259798) (lf 135805928259798)) (lf 927848736091652124))) (node (node (node (lf 13490004103) (lf 14631067738) (lf 13490004103) (lf 13490004103)) (node (lf 4094074901) (lf 900825484228100160) (lf 4094074901) (lf 4094074901)) (node (lf 68725987057755) (lf 122608700555332) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 9003001993354556440618) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 6641602571436743295004) (lf 10537312403) (lf 10537312403)) (node (lf 516143) (lf 14630469716) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 11141185624) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 9003074065242245660740) (lf 3473729) (lf 3473729))) (node (node (lf 270351) (lf 7379508371979579588652) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 9127583832) (lf 1663051) (lf 1663051)) (node (lf 17248952557) (lf 111061815083020) (lf 17248952557) (lf 17248952557)) (lf 3375473)) (node (node (lf 8633859947400709554314) (lf 102266661453876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158341) (lf 122608701194308) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 909808493555843092) (lf 16846250203) (lf 16846250203)) (lf 900814488306475052))) (node (node (node (lf 9887652990688889487364) (lf 123156241842260) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 1008911876090396736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138553499295962) (lf 1004418179181199434) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178773) (lf 12348751932) (lf 3178773) (lf 3178773))) (node (node (lf 10134659209) (lf 7084387479601361141788) (lf 10134659209) (lf 10134659209)) (node (lf 614467) (lf 16107110512) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 12349145148) (lf 16846266603) (lf 16846266603)) (lf 3195211)) (node (node (lf 1564827) (lf 9297996777246626889772) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 14966784012) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 115461069619212) (lf 16846315731) (lf 16846315731)) (lf 3391869)) (node (node (lf 15839109290) (lf 119858847760436) (lf 15839109290) (lf 15839109290)) (node (lf 103367511432038939215151126) (lf 891806191083634730) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719085) (lf 9002956945263654748180) (lf 141304224719085) (lf 141304224719085)) (lf 11678277678))))) (node (node (node (node (node (lf 155655) (lf 13087703092) (lf 155655) (lf 155655)) (node (lf 11745452199) (lf 927840484922605620) (lf 11745452199) (lf 11745452199)) (node (lf 135804116066455) (lf 1099000916034355242) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975724) (lf 9003074038853966594068) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3154255887) (lf 138551552344148) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 8855401031261475225664) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1098989367538212938) (lf 778331) (lf 778331)) (node (lf 3326231) (lf 945863686236028996) (lf 3326231) (lf 3326231))) (node (node (lf 12416360585) (lf 8855274910680699322396) (lf 12416360585) (lf 12416360585)) (node (lf 1728707) (lf 9298122896727891165262) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 12349145176) (lf 16846250187) (lf 16846250187)) (lf 3359055)) (node (node (lf 1564815) (lf 8265006130714777223212) (lf 1564815) (lf 1564815)) (node (lf 16040714439) (lf 108858027065356) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867123) (lf 107756703416332) (lf 68727597867123) (lf 68727597867123)) (lf 3383707))) (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (node (lf 16174817453) (lf 8043645209526441345082) (lf 16174817453) (lf 16174817453)) (node (lf 103972048137830297584173128) (lf 12348751935) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056431) (lf 108862791794748) (lf 2056431) (lf 2056431))) (node (node (lf 1224996691971784716) (lf 1135039060579942512) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9224227823600260169882) (lf 138551887888456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 81372987424780) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260715) (lf 891820483057057852) (lf 3260715) (lf 3260715))) (node (node (lf 14698127515) (lf 117658213859356) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 1080981566367072342) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1080994218402152620) (lf 945864782526431302) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3277145)) (node (node (lf 15100813457) (lf 123156845821996) (lf 15100813457) (lf 15100813457)) (node (lf 131955221397648) (lf 122607895740436) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135041812513980596) (lf 1062970465587003404) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 107212048367632))) (node (node (node (lf 9597689991) (lf 1135012670153392192) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376486105250) (lf 963872580610719802) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 138003407855819) (lf 129749620613180) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034753) (lf 909828291207708714) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013756563) (lf 900799095949033488) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 1008916275747618888) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 882786899952435220) (lf 1990819) (lf 1990819)) (node (lf 3473719) (lf 891820484265033796) (lf 3473719) (lf 3473719))) (node (node (lf 85837127663781805736280076) (lf 8855446047466539712540) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 107761267105860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 765693303332175884) (lf 16040911023) (lf 16040911023)) (lf 3162467)) (node (node (lf 10994736874783114616842) (lf 102266258800686) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 981902380672499858) (lf 1098983322371915796) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056315) (lf 801722101559345172) (lf 2056315) (lf 2056315)) (lf 1008913529384468508))) (node (node (node (lf 2885787659) (lf 16107724912) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740181) (lf 900825486644019264) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057749) (lf 1099000917779185732) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 97862440943666) (lf 3293443) (lf 3293443))) (node (node (lf 810733704834072708) (lf 774704905868115996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 70922862567457) (lf 119861129461846) (lf 70922862567457) (lf 70922862567457)) (node (lf 991335) (lf 93467615658026) (lf 991335) (lf 991335)) (node (lf 3195205) (lf 990907372917162066) (lf 3195205) (lf 3195205))) (node (node (lf 778267) (lf 8855247897879028072492) (lf 778267) (lf 778267)) (node (lf 99740291233317385788735498) (lf 129757338468460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 134151559610380) (lf 7852679251) (lf 7852679251)) (lf 3195253)) (node (node (lf 3020251149) (lf 864790090139303988) (lf 3020251149) (lf 3020251149)) (node (lf 51133264076821) (lf 12819152984) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329366109) (lf 7305793440084505690132) (lf 68727329366109) (lf 68727329366109)) (lf 107213927120940)))) (node (node (node (node (lf 1138821) (lf 1080962877555081268) (lf 1138821) (lf 1138821)) (node (lf 16040452263) (lf 1135006070466052148) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 1004413779524010034) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609204256988) (lf 909820594357878826) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 9731956875) (lf 1008926174237950042) (lf 9731956875) (lf 9731956875)) (node (lf 67623924949035) (lf 1008911877701107776) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 1004423677276291154) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 1098986073566904388) (lf 3490077) (lf 3490077))) (node (node (lf 101165808402580) (lf 105563585773596) (lf 101165808402580) (lf 101165808402580)) (node (lf 1459205866317692932) (lf 1080981565829988436) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1941613) (lf 107761266884668) (lf 1941613) (lf 1941613)) (lf 3162451)) (node (node (lf 4362346525) (lf 109962706092076) (lf 4362346525) (lf 4362346525)) (node (lf 15101190345) (lf 122609640030220) (lf 15101190345) (lf 15101190345)) (node (lf 66528305913909) (lf 129749620326412) (lf 66528305913909) (lf 66528305913909)) (lf 3539327))) (node (node (node (lf 106501) (lf 1008908582051905594) (lf 106501) (lf 106501)) (node (lf 131954281660588) (lf 9298023806540972556346) (lf 131954281660588) (lf 131954281660588)) (node (lf 12691900407449987481672) (lf 129757338861676) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2023647) (lf 129753513033788) (lf 2023647) (lf 2023647))) (node (node (lf 1187977) (lf 85771570872336) (lf 1187977) (lf 1187977)) (node (lf 68723839311931) (lf 1080973869248577608) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 9127297036) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 1062957271447273532) (lf 3457325) (lf 3457325))) (node (node (lf 14698111115) (lf 10469965852) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 105013293678612) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 1098987169857306694) (lf 1957999) (lf 1957999)) (lf 3490139)) (node (node (lf 1466531) (lf 8043708252224643252268) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 891794096455729172) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 101166211039252) (lf 8121147479) (lf 8121147479)) (lf 810737553593761820))) (node (node (node (lf 11208351879) (lf 1080973872671359048) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 8855446063959214129210) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 891820484734795844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050865) (lf 990885382684377130) (lf 17249050865) (lf 17249050865))) (node (node (lf 46732801187861) (lf 123154966773776) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570745373) (lf 117661569302606) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676933) (lf 990873291009523732) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 8117513256112264724548) (lf 3522875) (lf 3522875))) (node (node (lf 990879889489084564) (lf 9298239962830412316700) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5973286983) (lf 122608835166278) (lf 5973286983) (lf 5973286983)) (node (lf 7584211053) (lf 81369766199308) (lf 7584211053) (lf 7584211053)) (lf 3178857)) (node (node (lf 129204361732267) (lf 113261375242286) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133264076883) (lf 97867675721778) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255135803) (lf 882806691967041556) (lf 8255135803) (lf 8255135803)) (lf 1134996726765027356))) (node (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 101167217918100) (lf 117660629778496) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839492374438441861204) (lf 1004418178912763974) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3293453) (lf 9002893911361545863218) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 8264925057125391384604) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 138552827412566) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 991305) (lf 1098971776694517802) (lf 991305) (lf 991305)) (node (lf 3342661) (lf 9003074072938827055186) (lf 3342661) (lf 3342661))) (node (node (lf 1319067) (lf 7379535393577343860780) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 81370235961356) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 93464394285068) (lf 7718199347) (lf 7718199347)) (lf 3375481)) (node (node (lf 59926403964941) (lf 7896107282434980642868) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 134151559610463) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658419804) (lf 8707745989688981749780) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 981891932693938220)))) (node (node (node (node (lf 1138823) (lf 102265520603190) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 900825483422728246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882133) (lf 1004423675128807474) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007711) (lf 909824992404389938) (lf 1007711) (lf 1007711))) (node (node (lf 11745222795) (lf 1080987068958376032) (lf 11745222795) (lf 11745222795)) (node (lf 102816351084699) (lf 1135012667536113728) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800609) (lf 122610311200856) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178789) (lf 990907379091210322) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 864776898415689756) (lf 1269787) (lf 1269787)) (node (lf 125357748953282) (lf 119854821228628) (lf 125357748953282) (lf 125357748953282)) (node (lf 1639371844329750572) (lf 9127526460) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3424597)) (node (node (lf 6510092321) (lf 8043681230626878980140) (lf 6510092321) (lf 6510092321)) (node (lf 15101190289) (lf 122610311200780) (lf 15101190289) (lf 15101190289)) (node (lf 13724936101522781667380) (lf 107758045659148) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 810737552788455440))) (node (node (node (lf 565253) (lf 1135009371618508858) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 113262180548666) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 122608700391484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 1098986072358944836) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570207763) (lf 8264916043329066860560) (lf 5570207763) (lf 5570207763)) (node (lf 33539064438813) (lf 8265105225299742343240) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 9127526412) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 1098989367538040892) (lf 3506479) (lf 3506479))) (node (node (lf 15944730714125) (lf 981870486714220572) (lf 15944730714125) (lf 15944730714125)) (node (lf 118210990497927) (lf 105015306944562) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927727) (lf 1098993766927073362) (lf 7449927727) (lf 7449927727)) (lf 3342685)) (node (node (lf 95668720124038) (lf 1135001672419541036) (lf 95668720124038) (lf 95668720124038)) (node (lf 102158438020456222141603906) (lf 945837291984273428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 945847191145693204) (lf 7986667575) (lf 7986667575)) (lf 864780749122306076))) (node (node (node (lf 13356032135) (lf 1335380) (lf 13356032135) (lf 13356032135)) (node (lf 3557187605) (lf 9298239979323086733370) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956382669815962) (lf 945863680263340100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 990885382684606506) (lf 17248952513) (lf 17248952513))) (node (node (lf 10182981059645083369476) (lf 963849490866536464) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 532543) (lf 13825409102) (lf 532543) (lf 532543)) (node (lf 843847) (lf 97867676057650) (lf 843847) (lf 843847)) (node (lf 3375425) (lf 1062957271447437380) (lf 3375425) (lf 3375425))) (node (node (lf 120957017759892) (lf 95669054717996) (lf 120957017759892) (lf 120957017759892)) (node (lf 13490512009) (lf 115457848500306) (lf 13490512009) (lf 13490512009)) (node (lf 16175194349) (lf 12349390860) (lf 16175194349) (lf 16175194349)) (lf 3309933)) (node (node (lf 102816082649227) (lf 11677925422) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 12819152956) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 1098979474081218580) (lf 16980598971) (lf 16980598971)) (lf 94568939175980))) (node (node (node (lf 909820593553129611) (lf 1135020368882270286) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 65424633258007) (lf 138551351017536) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709890977949) (lf 1062958370959122502) (lf 123709890977949) (lf 123709890977949)) (node (lf 3457297) (lf 9003074055346641010738) (lf 3457297) (lf 3457297))) (node (node (lf 1761431) (lf 98966515908636) (lf 1761431) (lf 1761431)) (node (lf 1153027620231119008) (lf 131956428636256) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 891810591881609266) (lf 7315742763) (lf 7315742763)) (lf 3260743)) (node (node (lf 1826977) (lf 8264979109117012951084) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 93464864047116) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1098976173398310924) (lf 16443662515) (lf 16443662515)) (lf 3187075)) (node (node (lf 59927477723149) (lf 113261777895476) (lf 59927477723149) (lf 59927477723149)) (node (lf 102762089264516544363790356) (lf 122606955495466) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139105067245805) (lf 945837291514511380) (lf 139105067245805) (lf 139105067245805)) (lf 107213927415852)))) (node (node (node (node (lf 1204363) (lf 131952334995510) (lf 1204363) (lf 1204363)) (node (lf 12953444497) (lf 123151745450038) (lf 12953444497) (lf 12953444497)) (node (lf 53332287332425) (lf 122608701341764) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105583) (lf 12349390936) (lf 2105583) (lf 2105583))) (node (node (lf 13892968591) (lf 1135030264486920288) (lf 13892968591) (lf 13892968591)) (node (lf 855786745484361882) (lf 119860189937736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12987084341976450695200) (lf 134155384815704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309861) (lf 134152767570008) (lf 3309861) (lf 3309861))) (node (node (lf 6107389979) (lf 8855337961075482624028) (lf 6107389979) (lf 6107389979)) (node (lf 125357547602052) (lf 131949449314388) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104396091565) (lf 891820487486259268) (lf 139104396091565) (lf 139104396091565)) (lf 3490135)) (node (node (lf 15100813469) (lf 113261241024556) (lf 15100813469) (lf 15100813469)) (node (lf 16174882961) (lf 105014501736468) (lf 16174882961) (lf 16174882961)) (node (lf 138554908754148) (lf 1098993765584617484) (lf 138554908754148) (lf 138554908754148)) (lf 13087408144))) (node (node (node (lf 107762072748165) (lf 1008911880586788928) (lf 107762072748165) (lf 107762072748165)) (node (lf 11289920815357093109778) (lf 131953878499386) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 121510733439131) (lf 6376063036) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067553) (lf 1098999266498478172) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013707411) (lf 102264245534736) (lf 12013707411) (lf 12013707411)) (node (lf 35738221977629) (lf 8265123239698251857992) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 91269398331412) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 129749620555836) (lf 3277107) (lf 3277107))) (node (node (lf 51129237020685) (lf 1134992876326518812) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489772093634) (lf 12818907196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194287) (lf 1062970467466182748) (lf 16175194287) (lf 16175194287)) (lf 3440993)) (node (node (lf 1400875) (lf 9298167914032467279916) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 990873288258060308) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147481) (lf 1098969578476568596) (lf 8121147481) (lf 8121147481)) (lf 89620667334684))) (node (node (node (lf 13490004101) (lf 14631329882) (lf 13490004101) (lf 13490004101)) (node (lf 7852236853) (lf 7896107289032050409536) (lf 7852236853) (lf 7852236853)) (node (lf 53332555816989) (lf 990899676537126980) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 101167015624754) (lf 3187075) (lf 3187075))) (node (node (lf 12147925139) (lf 7084324429206577840156) (lf 12147925139) (lf 12147925139)) (node (lf 1581247) (lf 15033172052) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 120957420240988) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 945864779305205830) (lf 3506497) (lf 3506497))) (node (node (lf 516129) (lf 98967589650476) (lf 516129) (lf 516129)) (node (lf 58829979639883) (lf 14966390872) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974509) (lf 115459861659660) (lf 1974509) (lf 1974509)) (lf 3482023)) (node (node (lf 8633913990596238000266) (lf 837768492375031860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734814781461) (lf 108864470302790) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 81369766526996) (lf 16846250171) (lf 16846250171)) (lf 11544059948))) (node (node (node (lf 9887652997285959254020) (lf 123151745450051) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1396180759832092694) (lf 1080969471202066496) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 123160135155868) (lf 111057050468426) (lf 123160135155868) (lf 123160135155868)) (node (lf 3227925) (lf 120958627840060) (lf 3227925) (lf 3227925))) (node (node (lf 12416376981) (lf 7379535384781250838556) (lf 12416376981) (lf 12416376981)) (node (lf 680003) (lf 16912449656) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 107764488667204) (lf 15906726091) (lf 15906726091)) (lf 3244363)) (node (node (lf 1826971) (lf 7379562415175108132908) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 6375833612) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 12348751884) (lf 16846315699) (lf 16846315699)) (lf 3416479)) (node (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 93464864423978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719069) (lf 990873288056700948) (lf 141304224719069) (lf 141304224719069)) (lf 13087653934))))))
set_option maxRecDepth 524288 in
private def p26735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137c26d86369fa7072c1504fd187aa0f7c6914fcf856e0b0c5164a4b927a292c1568a809f9b0c1c06083c89f97175c1514a4194ea24bc1568a4085ef194c17b4f09860e0f22317c6310c5e3c2279ac2df03460bda358cf350d613f260438204854b0b841524fc785c2175c1524fc5824a054a7e1c50b00ea077a7e0c47b07593efe2a3854309950c3617c830c9f7b019c0e44fbb86b60e1c1a34fb9918a246c03c898e8cd73ccc3354fb781ee1032790c2fd09f23c847d74fb580620c4a7d9c16f02f204327d8c2e10ae615dc1504faf80d60722376c7390dd93eb60b7817902253eae05b803304c60f847a58fa99e8a035a341c7390d053e9e0d780f5018606f425c82489f4b1bbc342c6d50d0934d669a83f307b634da69acd3507c235023a1c4b70972178a176c64d055a0b643a187450dbe0bb24c1c4e113053e8e06781449f43108424e4f9f85be19640d482f69f3b194c3054f9b8a660b7404382029f331214324849e9f2f17a428c4f9589ee019c7c081c71e661a5a7c9c303092612441a34f91842e01bc04f83708d7701ac0e341158eee1aea088c11102e204527c7c0cb079909f616d827c9cc70b5c73141bb8356015c10781ba9f1b1b5c7c5c7870d613e2639e868b8efe1a2a7c3c1a31f0b03dc0894f838ba617442654f7b835606ea4c1c1ab13053dce283837106da00842ec84ca9edb0b7c17b4f6782ca029a7b1c53304093d6624281971cc6127c7a7c6df1e931d143a14e63832e0bc229dc2e10bbe14ec31b4c29891e0b842f08636863700f418d47138b02032c12441578ae216920aac15502de055a37dc1a102251a8e12f81f303690c6618c8d068cd304d421885e5090119963aa869a8cbf1bc4372431986323a746bf86fb1d3e19942678e891ec6398c37686690d3e3dcc00b8c291d263d9c372865f0d46019400b84b5095a079c27c81c70e26387a614cc29185601d4039806f1c92079c7a58f511ba1398e17c8f5f061d0c6628786650df6134c1ac83188e2707fc0dd46659c3e1bec74f8f6d096a12cc7bd8f4f1d1200ec0148e631e92374401984cf1d3a12bc2568f59037639240ff84f703d206d434b869d0cbe199435181c700d61c4c7494e638ace15a474a80cb1cc51c4e38983729e933db425a84ad185230ac70f81bb041a3d227c0c02f03ea06d27bfc4f50a2d3dee25a84b304c609646e88e63007202fc0144f4f806e0be47b686fb1d3e3dec01c8d7f1ba23d3c37686690d3e3d2c0f38f669ef700dc7b686fb1d3e12d425980291ef61bb4334869f1ece00dc73e8f7d84be07940da4f7b85f23d3c1898dd107ba030474a4f7989ee07bc28b4f778bd2146a7bac199021d3dce26780371d113dc618785191edf1ba43aac76d0ea93db60258e1e9ed7097c7b4c5e90b2d3d9605783a68df7134474482f9006e1bec7b2869f0cd21bb41874f659eca13447448037096a12b46148c2b1ed206d470f8d07009606ec1068f491ba2097473e4f5b9eb61a8a7a4c4b5096600e47a44f69899a3d5e7ab8e9c8df7134474482f9099a3a7425984ad06920d347488d07009a0d0c1bb83811d261bec7b3ce491eb312d42568f588df713d403581e90df53d962688e89006e0be47b2830f1ec70d247b14f65899a3a747ab8065002e12d425686e50cbe1a8c70f81bb040e07fc7968e489e9300a408180ba8e271c4c1f983e11d3610ec74a47138e261da47a485970bce3a6a7b1c017001e341c7b0c0af00c53d7e0188d7e8df70d9437d865f0ea613b428b4f5d8df63d6e3bb86e49eb3387c10381ba9eaf07d46bf43198046003c18c4f55802e003c0314f538df61ddc34b4f51820603f40c54f4f806a0fd41894f4d87c202dc06c4f4b84c606d27a4c43108763a5417f8567016e0ef27a3c0d91e8b1a74340c75b0d013d0e37d87770cd53d062ea84529e770c1479d4f3f820a03fc0c54f3d89ea146279dc50b00ea0dc279cc5df054102ee05e80bb03153cde24985490719183e18083188c1b183430d860e9e2306bc1358f109e6b1e1c3ae4f298eee1bea378c65f0de1095600182551e513cce3bb86a29e63007c073431f899e0c7a797c6f30df93cb627b81c69e5703dc0c547518cca1c4a195c4d70655198633087509e530a1c2b4823e8d7f199435f46f38cc21bca793c6ff0eda1c42792c30106393c8e180831e9e430d94381c7030d513c7e28c86fb0eee1d4a78ec30109a20c7a78dc0bf01cd1c0e33487028d7b1af4352c76d0d493c6606080e69e2f02ac78ac7410cef1d7c33b452d81f203ec01445298a5a12bc2944a2781ea03cc01449878baa049c2294985810e02a24c1c057037925de36587870ef50bbe16b82ee92eb01b410481e08b53099c05f82488b4716a425885a291b7236c15e82a912ea25dc22d897291b7236c4c182b1130a116c4c349839452116c51348db93060ac451248d791b6236420d88d69e273c4c1e783e31d0d3c4e74483d71d293c4605f857704913c3e0b8817902a53c36091812706e53c2e31186211e1305240a5818a9e0f05cc0bd81529e0b097c7514d29869a0d446944d759aea09646c84f038c46186c0e882a49e030ec442d4eff8c46186c09282a29d6f0c1c1828eb71d763b0c77ec43310bd3bee77d825f04a2399277dce5f04b23a0a77cc04f00a6062a77bc3d107c637e277ac033005e329a176c19705d9) (q (ReplayFast.packedGroup 6 0x411e09885e108a94116316840ea087063c820c64b05dd40fe33c86dea07b19341774f899f323e240a3503b8baa11523b1c6e10ec540b67fd84a0a01701240315009865a3fee7a487609fe71c1c3394fdf8a7208127eec6770d193f4e3a886ea9f9306040894fa18bea3e563b4873c9f233e647b9cf1501511a1e37686868093011c024818a8017002c3434f679ece051a78bcf171f3119ee05385530cf61d8a7b8c32f081d3d6604480a89e97032c2c0824a9e4304344c5c00d0032039a4c2c1af1fb9085617182148f1f0be47b8478d83563fca3c5c5af20111e260d58fde8f0f0c147c84785a026262a3bfc6451f411df616b8f588ef30b848164777891e402a21ac48708691dce0358f208edb06ac7fd475f85ba3f223a2c2e31fa51ce60fa8f948d7713e435d432b85f60caa397c0331e951b8e1828f7285e30b5c178420385ba080a1b3c2fd06cd127e0c98984865b121424f432785f60c9a16dc2fb065909fe16d827e840b0b74102420185ba08021b2c2fd06c909ee16d827a84f30b6c13c429185b20a42175c2d705d50ba616b82e8861f0be4187430b85f20c2a189c2f906250eee17f83ba86530bec19443b785fe0eda1dfc2ff077d0ee617f83b8886f121c21b437d89160df2370c6e30dc11b3e37186ce8d931b8c36446b98dc61ae233dc6e30cf505b63a2816c8d1f1d14347470d8e8a1c3236ac7450e5d19e63a2867881e31b5407846a18daa1a82338c6d50ce1002e39c800a8e531ce4394466f8e7219ba385c75f0e151ad63af86b48d5f1d7c35747178ee61c5a38ec7730e391da63bf877c8e5b1dfc39646958f0e1a52333c7870ccd1cae3c3872a8e331e1c38c47078f0e1c1a365c7870d951b0e3c386c28eb71d6c3b447358eb61cd2393c75b0e4d1b4e3ad86d28e671db439946ff8eda1bfa368c76d0da119b63b6866c8e471de439146938eee1a4a32ec7770cb91c3e3bb870e8c331e2c30c474b8f1e18623a4c7890c311d1e3c686188d2b1e1430c44ab8e9212aa349c74709551a1e3a584aa82db1a540b646678d2605b2078c68701e1002e333800a8cc7198c005465d8cba002a81cc03d1e450a4e16c8292852b0b6414a4439890e10e21fec48907f90ffe24483fe86ff122c1bf436385fa0d8a1b0c2fd06c10ef617f83bc893b121424e449b890a126a77bc3eb1ded0c7e180831ea03f123c80f5015832e4052803c2e1200d0c76180831c9e83123c7a042f785be0bda3a6c48d0e993f660d58fd89f6f12447db4dbb835a36ea7e5c2e11f953f861838fe0a0370a0479a4f99832a3e62731c64d1cc53ebe27c8fae9f1f16047c7431b86020c6a79cc2e11e71261e23c8986842f0b8c10b438d89260e320ecc1ad03b107760d681dc83b706b40ed444f891e113a18bc301062d0dd6182837486df0c141b7436d860a0db22d4c1af0b510f1618383c4854f0b8415342a185c20a8214fc2e1053d06f60d581bc837306ac0dc41df835a077a4bac1ad12e909160d78244849306bc12443cd860e0f321e3c307078d06de0d581b6868b0c0c1a2441189221042207c491081d1036248840c849b06bc1264247835e091a125c1af049507860d681e0868f0c0c1a3434386060d0a19fc303067d0d06181834086e30c141b84373860a0dca1e5c3070795102624884088817124420544a7891a129a22bc48f08ad114e247845288a3123c2284455891e1152786c3051e193fa6181901a9faf0c1c7eb4fc3835a3f0a264c4c91fd11c4e0d78712a06f00f478e5035809e3dea819c98306b506ee27081baa02340446df8e3d07d638da818c03506193e967d2830ca05f12e42d04ff381ee3fcc086471f8e8a1c7a362c7730d8940b60e5829ea05704940a650298b2a409e18686ed0ed5409605a80d6a0470534093847ca0430694089501f825e3d0280ec04b00ae0d6a10ac637042a062a80dc05709c20d1a80cc1af0bae1744126409b8136025c0145017897600747bd5015890a193424e4f03825a3c0a809d01307a60fb41f48de89f9f0ab47e75013a0260f841ee8deaa02737dc1fa8ecc87930c1c1e45011a02238d41fa8db8a0230fb41f48db29f9f11a47e74ff581ee3fd2807c18f055a04640a2500d87c23b3a805c12f011e062a804c645091210d41d8872b0e5a1e1c3bf873b0e363e840ad83fc8d231b8c3484fcf832e3f3a21ac11f0b9e0ec421a50078bae0a82802c421082e2a12250c48509410c7601d831ca007345c65b813d1999400639f87718ee61dc27ffc485032211a424e4ffd9ffa3ffc0a08143194d3ffe667813d19713ff66628caf027e34627fdc20703b5262e6f88ed907aa3b4a188ce051db60f7c77640d785f200d406b8fa506210f262c083c891cf262c48b89090556239a7fcc12302993fde327851f0c0d3fd624885bb066a103a7f9c49113063f642dd840e9fe32f2464983df18cd3fbe6f28ebb07be3ac27f6c1a5021d0f2606583c89fd724bc2348af89f9f1214326849d1e9e0bba6ddc3050a16132a4c5cfcf13160ab44bd4d639b76358c09e8e2c9fd312ec00e81bc9fcf12340d28651094d0a8e17082a2821705bc0bc810a8e9b069425346ab89ee019c25581c70e9a1b543554fe599b632fc09e8ca89fc706640bc81509fc303041e54fdf9faa3f627eec24d0052075c7edc12d05493f6602581bc9faf123c24883c49fab) (ReplayFast.packedGroup 6 0xd1469683fb1a750d9603484f506c92d161308b45027a1dac3418f4ca29b13dc0f78fbca297175c3034cbd997a350c0159147016e45267c0869f0d06036409e8d1ca28f097468e5145849e09227d4cfa91f013eae0fa8faaa28703dc20551418c4a187489fc59d0c0d44f60398075054944ee25784ad07020d0c89cc01706e13c7e01b81b48da301a427a8f1f06c90b560da82d50da21a6a89bc02f196144d60e8812d053d3da605c8251047e3da40da41c980660a1c0e48f330d2e06d286ac26b21a944ae2ba912388763f82890c03706253da608a869697db180c8664be38d3e1a0c06847758dc21dd25ecc64705e125f6163897c96e712bc25f859e944b0aec5124b698cba19f25adc4f70a2d2d461898f6f0a2d2d2e1868fd307752d161f085671ed119963328516967f15d47844b39897e078259bc1db17b20762597cb7322562cbc59c4b35896e148a597cb7317da2d145f182e105c643dc0db81b92252005c25b81e122462da45a58b37166a09b41a68b5b06b62cbc59f83eb050e28ca5a2d0f7168a00dc17c82e105c606dc0dc90f72252448400b84b7166e07842b48b35226a1a5c378869309f22d4289ac2e105c6078459a8f7d167d448e5f6912316e544c613a913104e144ce266859f097e148a898c2e121e702fc12646b1a1e61ac43af512f826a120a812c3f5204944ae8958b39a1ee2ce2896c4bf0b4144ae16f8282a2530b8417181b70032093425c81b8a24f00647bd512580ce01f2891d0f716892d465f182e3036e06e487b8041002e12dc5a58b5106e20d341bb832aa2432f8c17184d509ae3dec0258b4aa23f142c03a81e097db2dcc1718bed095a06e288ec4f70d25446e27c8364a23300447915117896e0dc2885c00d1e452fb65f68b7297af096c2b48bd697db0b8c7918be7801a06da5f1c2e317bf138402b8f7a97b312dc00b8f7a97a700dc0da869f0dda0c4a5e5c69f0cde01fa5cfc0e308fd2dce8858be317962dcc5cf8bd3049e060c3188be7081a44445ec803d206e183c5f683530b820f4c5ef911587f62c42888c03707a20d4485081b4a2172f2c5b98b9f17a6093c88590392221444e26b8326a2172dcc5cf8bcb17a6093c2588fcd221644465ec8037036a1a7c3768be7006e443e1a8830ea217060c318803d0c1e0d4c2074bcd809a0d125b9cbcd17a6093c019910b0d3e1a0c5b980d0a21b01a403f4a4d855a0b1c526510b979600cc5e9824f03692f5e2e083ed0b292f2e5e58bd696e72dcc09e8bd6979b02dc05a8be3179a0b84837c0cb0b0209325f5c4ff0a452f2e0f181f303ca2fac5e582e105c641ba884c577048d278e15689e2a20f019c03f51058cda1a6a881c6030b4523ce47a88f3055e23ea880c1b50b2a1d6c34e50ff89a243f601d8f22a1f715a42ca50f98aea3f820bac18302ea04325e9c2df05062f4a87bc2e321eb012c0db50f38a66154a878c2d90b9a1a52843c57f210d17d62e685f4a1df069407b84a70c3a103a1bec08d06f943b607b810c9f2b18fc7ca408f811e0244014503fa07e0bc2875c1190b9a0a4a874c19f094d439e0ca90a2a1cb06542505071859e0704838505b8576416a6a7c1410286353a871c5af0b894386090814ca1bf0324062818aa1bb0d6485a50db85c204940c550d9824a0a92860c0ef218140f612790c71df51abe28081dc8d5b065c81e41f983820aac0fc86ad0d5e3e2c36e82030c220bba86bc1251f9543562bb85a4a1a711ec0cf8fc4a1a3046c2318fa2a12f1a5484b508b88ce422a7b3c18d0cf21a3c7b35075a0ea3c5405350cf824a427a866c4cd0b41432e0c89074a193172c2fa470b8e161d02863c0bf0489431607b840e9f2b12747ca85f29f4318fc7d050c3860e0c1422850c18b6e09f2833c63d031a144c33dc0790cf51c268338708a17f3fcc05450bd8d22051a82dc1190b9a416c0a345df8ce21bba0e9c5df03a60a9285dc039009200a285ccec11bbe0fd475550b79f2a127285ac03b0c1d42ce26e8344a163049c23b8152a15f04c415150ad83ba42ae25784bf0b4942a60cc8152a14f40fc73150a58d1e1b7a851c089014d4286832830c8af715ec2de509f83963f1a84ec5331ec61ac42a9509b8242048c01450998aea3f3284bc75d0aa542560928fc6a12713442d250918c3a1894305508f8a3242363388758a11741cc7cc50898b7218da1bec53906f9421e2bd8636a10b14e41015083833a3f12840c6df1e92128283fc03100fd41f628481e0a0f7177c15250798baa11d43055077810e14cc33d504f858e413a11ec2bb047941d6235863f065941ce39d8f8b0a661d7a838c1190b9a0a52837c50103b541b62688f249e571244795506b8ed21b62834c0e101ba00a2833c71d07fd40b68168552a0cb1a8437750639e2a1282830cf8b0ce5417e046837ea0bb178422b4f89832201e47cc8f890e82059433b80a68a6f120c22a423d8b9a046416c846b0c7e0644242873b0e7a1b2c3458769052a0a4c0a281470bea17cc03384f70ad202d428b87531e66045434981c7047a16d429b86948e571d8c2a946898e561a2282dc5f50d231a443c150599ade07d472c4fdd828e3f74053505782e60604086505580963dea7d0cfa10659414e2678316a0a340fc177504f8c820bba826c12708a9412e2708344886f172c21b4f8983223e22824cf8b0405))) (q (q (ReplayFast.packedGroup 6 0x165c1e98c808edb30bc0838b668c4304540fa81f1189106262d88694822b0d7c08a81f11836041c5a1411580820d7c8a7848d091e45a463a802f0312459408a86210dde1a847c9825f126d04560c4916518aa31648bb8c0d05fa02e42b782591f261a5c08a8693047e13cc27c828517f607ec3b68bdc83134594314817f209602fc3f5818903f60a9401787ef0d2e1a7c376862118aa319c62c917717f60bf42b384f90d252c5e05783a48fdf3e4c12782448fd715dc1358bec8c43443c310418983121f965ea8107166519760cb864d05e23d3c80a462198ba327c64683dd0625062601780bf209606bc8b28189092205fc24784931fd2188403b8b17183e30946118c2116760be41a680690072012c18780290dca1fbc3f2865d0fd52c5e133862902fe0a948634621840e1abc00b81b68867177c187435fa2c601060bb817f00820d7c5e0814f086512ae248849309ae2e847f48bb088672f242468bbd0b820f946158b1b08be24f21afc04106be18845aa84ab229e123c5da8c6108660f3c58b4c6199260f945714bb5891e327c64683d9176912ae1af80410c422d548a7848d0922123c2558c9f19260f3c63044ab8c52170464683d909552d566448b550b8232025aacc89229e31f41ec8c81229e31f488a8ab1069e2d548b38c6aa22b12441a9911518d519761da83250cb945ee044819520c7418c05451778922124c26b8bdd1fd231427fdc04b040e06da310c35f0082188462a8c6718ba17041f28c2b086634fe8a78c589857123c58b462180820d7c63a86210b8230ac0838b5e98eb30cc5b6c10716d931862198b1508362c2a310c6211912327c1f1914f091e324c5dac433162d18863148621091a123c1f78b17163611743048b20975302fc125493784b2302a1afc041229e323c6518c9707a634fa020c937206e2ed45d48c6100624524647806905fa124424784931ff62b6c56e8acd06260ecc1da835f0dca19743498041064a31d27fdd149191e0f4464b4ba9976a18a47fd917722f62ea28bcc48d091e118c8bc517ba2920f8c646517988d22bc28bbc3d709553fee8a48629091a05dc0bf848f18b210cc2558af108d2054c4944c859ff6154a5dad14918fa321462a83d7175312340bb817f091e2b7456f845f02a6249249bd14902ee05fc2478bc1176a053c5dc8433175224dc1e78bbc97532f040a18ba89f2700bc0da4c7589aa3e4c63a51758aee02fc135824a981f30f41288f11181d451e246817702fe123c81b9146a2e71bfc1b251719eba0c4a8b7c04d1f2545b63148621091a123c303847ca2d70d6408651678922124c8b351698c0611f28b3c04d06aa0d028b2c4cf2071458e246817702fe123c8a351618922123c249836f06da007c25f83cc86eb123c24980750a160dd28afc48d091e11fa8aec48d091e11f2825c491091e412a842c08d2109456e21491598e461b9a8abc18502ee0432331c07d0cda198a8aad06b0be5454e1e89151971e453e248848f228945262ba8fd6a28f053423f514581820f1a825c3071f1d2e265c48fe916e9400624784931ffb13fc1b64fe5809a0d027d5c9ad134e11744d24f4d8ca211ec8744d4380c208d2677c5e102620a92676c057209533ae80085c499d3437c7844cb983ea1cba3b5c1e719d90ef60f88d42877700ec01e83bb077a334a273c00705b50ef61de803b007a32e21dec567077912ae1d7845909cd0ef601d803d198a00ec01e802b04be07c40da869d0eb616542e08ccc877712ac1de83ba8cfb175422744e7889e10cc56e43bd87c2159c05b8315007600ac13184e719de3d3433e86810d061c3c34e876b077a1cbc2cb81e303ce1794295850109fe33ac2198ce899df139c01d803d1ff9139e18a803b007a00ac00784e68cd3140429344e78cd21cbc0f381f103c6098c1f0856705fe33bc7a6867d0d061dac2cb85950bca139c29584f30d2533be0f18fe519ce081c357466984c60f842b380b70cd10eee01d83bb07aa34f21ddc03b095602dc18a83170056004c008800d06020d4c67783bb0d2e34740f88faa99df34bc26b82ff09e612fc2808cef03ce3eac34b8f330d263ef42b78285049a33ea1ddcd3d1a5e0fec1d7870f07762b6c2b184090b76132a7d5c1b504ae33ec67191451ed712e40de4f478abe149a6a1c25d027a3d1c0da4cbd89fe0dc2255c03b0056003c0068cbd095534fe2e08ae29a6317042784cbd84c60f842b380b7197a34c469f8d430cd31a5c34f869d0e1e1a0c3ad83bd1e9a19a42cb4d438e5e078c0f38ced19c2081c0ee84b71ef534c613183e10ace02dc09f8f4d0cfa1a04387869d077a1cbc218843303ce34c46768d3b8a160dca65ec26307c202dc7d444ab8076350c01d80b7005634f41ea914722910c5601d803d09a2133c18a84ab197a0f541f08d3c9a5b07cc6c84cd180d201f265eccd319730f4c6664cb588fa049c2414ca788fa120c38ac12708ad14460cc814c895712ac6688cd3194e159c2888f810d3a1d6c7b58cc48a23097c66244ab895e12b4015800f001a32f42b380b705fe098c6968cbb0a220eec1de83f908620d141b98cb3196a135c27a8433095632e43ad86810b2e3d342f281350901144613187150ea21c3c35087650e5e165c2ca84e70a2212aa696c2630ace34b438787650b2a13bc54d4d2d9f56159c05b83bb07f2) (ReplayFast.packedGroup 6 0x772348c46d0d213e8e08c82b31f453ed6313861f0c0d1d2639687488a8b13ec29345418a8a15021d7c4a1075e1cfa6fdc2430545171631d858b0b8937be6fd83d11bdd237e16688de9f530ff44ca899d082e264a1d7c771075e16148714f8f881a102407d83429ed30c1c1818408875f16dc07786270c5a1c7436283ae9ec73d8c4de841913753d8e212841d13710ff61fe841d082a26d21fec9b1084626ea1bfc08906fd0ebe1fe90c1075e08dc2c14f2d97ee0cfc1a190ed00322d3c0a480e69e2f049c1e54ea38b1617ca456c191115926b623389ac98df103c63784089be701b40ee49f595962acc2c789f49a532bfc2c78a0499d7115c0bc841086ff03bc1bf46918be61a440a24c898b22280a2fad0b70be90dfe19185b706fd320623c904c98fb19142504c75803e0064050470981de0ff21bfc70906fd31be07c83ca98d737ac1a68df298c300341a14c5588aa113c0958f089893192424d4c4182d20dfa61ec0c7031530e62f685e91d4530de0988129079530166028696985f437c1e54c2b823642f48644c258c4e187c89f4c2380a606f2610c58d19d6128260fcd291a453046697834d1a49303e31d858d0b89301e05f8248980b3ccc35d4c0392c226dc2c689b496d301544c240d996d203624e1c5910b1e270a5fdc19b02992fde026834297e71dbc2e24bf1802e07725f6c01904992fa62b78f6884a700bc7d441c984a60722355c1ef0d5507ae03381ea97cb00c488746b18a661ac23c5c41b0f151e2687b87888f0f0b8c3c344ab88be12aa3bfc4850efd2f8e16e8f62974b07bc5d24be1806e44da5eec2bb21d52f560c7904e97a3067c8584bc5834a3e125dcc2f91f692ed6329901a930f123c4c34bb1806e0c3a5d2c0671e592e8621d8372971302ec0734b858aee09a42d24b758b6209f25b8c1cb19dd1c2e196870b06fd2d9e093845296b301541a04b5589b20d0a5a7c6350c5a124407d840f169701440c54b4384ba09446e44b3b9faa3be40de4b33a10e092a49bc493012a062a132c23904c922f6285807508f20dca2a0c54109951df6326877c8fdf144c31e85528edb0224298837e8c4306a432c84a68b8701cc22183728b7f06747b644e787aa0fb41f5876d18cd12ae08d8191028d09fe1a69030816b02d40c2c4d1206e06140bb90fd021902d605a8041172609fc05a82ff229e01041de83b306ea2de45c79153085715bc05c83fb006e2d2a13fc0b51e220bfa05ac27f016910a61348248816b0f841de83b306ea10a405a8c1488530ef41f083b306ea412c64680b701ae097462042db891a124c58b427f8c4212ac1de83e107660dd401a830d0dd61c9c37786850dca1bc406680af04fe0fec16d84e72292304405ac0b504ae035a16dc18502ee043a13fc3e107661354248848f05b610ac2148007008a010c2e185bf01a6064413f845f15cd09fe248832d0e7e1d04362867704fe02a445e43bd877a1db68a48c58877b1db41f080b700660ef45c2476d8fde0bfa1dec3bd186d139e13484e68c53095c12e8c0a89cf18a40bf85770492091c00c84e68d47097460d462197d206140bb86a30eda2f7449b80cd0c4204323b6c76d126f01045ba476d806e1a8c1d9834f09220f8418686eb0eb61db45f283fb15511db6248848f126d0006000830c8d472dd43518bdd076612442478041005a443c1f086eb0eb61db45f28937860e3e3c8a48bd117ae2fc23b6c3fb15b51a8e5ba818502ee0104066916a8c4300ec1f083b3069e41b45588bf10b822fa2273c1b7040e0a921f0c62109ce1a8c5ee8c6707c231647eb84b91fb22d22351c4e7019a124424783f51fe22fc41e38fd700323daa310c62109ce452462c914907d63232310c4e707be0f5462e44e78c4212c47eb84d109ce133c8b64621a1fa1244247862122320f1a310cb5907aa2d7a273c4e719460f8464744e787e60f6c64943b38eda0ecc255c0cd22ad0ece1d98c390956188425c804109ce097401981f1027a2f8c0da44e78922123c05980b7079a1a8a1d9c3570765135626a84d709ce18868b786208fd700640de476d808212aa351c49109262f947f48c6e8c433f645f044e78922124c5a78fe9166512ae248849317110ed637884e6876712442498fe486eb0d3c1a68c5c864b065478b42ff80822dc20f5c1eb00cb050c03f40418c4201043b68bc48083019402083750c421fac35183250766124c24884ab17722e847f48bb109ee019c01782fe87670dd40fe4325a2c2010217fc2ff0922123c24989a5133e268c1da83250766002a351c06509ee01041ba86210fd600bc246848f09260dbc1b68017096e12bc35190390fde145c2a684ed07520c3c05187e58dde19c489246a380ce1d4c79981c703fe3dec3f2406580820dd431087eb174a301403281fd17ee0dd4471915f0286300a032c135005e0dd4314817f054a2fdc032869f1f021a8c1288c0722ea2fca032c66f091e124c1b7806500fd1fae0fa81e71809188680080408bbf07c412f8f9286bf0c4c2ef807e822b3ca41b240418082123c1af848d022a18843b687eb005e01a427a89370bca14643ab866f00fe04d423f4937a2ba01023f7cb49020e307a3f5c02f0eda1fac3f78c0f1f011fbe8a78c7d0d3e1bb43f7914718a91fbe17f8fb507a232023f5cc89187a453c63e85670bd21a8c12f869d0eb6)) (q (ReplayFast.packedGroup 6 0x293c0c78939123a108c4a444978a5e18b43be8ab9195642f40c88916875f069c112850f0a42392c0af88e1074618b486283831086116466d852f1096307c7928499002640041d78497190a293c0c78946909729946248c8514c5210e313861f0c12223c66f859b18aa3374425854110f222242108fea892f2a3454743af8a5e19746248843152628645438915075e15020afc1a71c9613ec287821b044a189c30f852f0726152c80a8ff522c61264304888f19be057c66d9041092e401457b82d7149e192c0ae818f213a23ba24bc4971ca21d8c537841b08262a0224cc1a10c4e180c8b28fb3021a06040fd8ef282bf069c27d81a104360e4c2a58ff5202a392c28782250c4e187c2978609111e337c13680ad1f6633a4229815f15ee3214545415f97f605740af8499032e0644539909d11d532163b1818f09d62522624c649190a312272cc2ad1479392e10d84da9c8f152426dc4db037132ae32490090aa5293e3b18a4e95172a2c4894bfb9e9e39423b1c76322ed2d3e0718a219f662fea4bfc4f509ee391a47fc97f0efa26620d3c1a71dde33620edcd8303ce392a0d3c1a703b623fc1278eef176a08bc0ff8a2083b7082c313861f03b52886654873919a9076e28281db14423f5a47fc1a71dde3382472c1f51d5d0ff672c81e71b45069e30f84fb07fa45d40d3916d152a15141cb8603095a12cc25a854b04ea082c47f86fa91c30e1c1d143fd8c5a239427d861f22ea069c54a8545231a0e5c23a84ad0962152c5a7820b18de238460f83fd216e07c40f28caa91c345d42a288e5072e12b427d854b0416087c7778f4d0c4e336c80d88e0a2eb23941d18549176a08ba447c6270c3e223a88dc4d9070e152a820c26904da3ecc7e5501ba00e0a941338fb2987b42dc68b4b698ec64102473c4ef09da2c7a472c6270c3e0e741c985450962167454480930162082c30488e5203609c2472c54507262a241058eef043e2da4133900701c6336c473918b09d623925b4c6270a8a16741c98a890162133c1ad8093096612c401f8273187a2da408647638ec645d24c4c06b223523964728988a31f07c40f28d529c9b362c0f38e4ca2bb0a1c5f4501fa03e32f280dd15d212a406a674c6350c6633a28c6c4cf0a89462e65481e719a93bbe26d8eeea1433c7c01b90a0a31302dc1ef80d6a0cb3c7c8328bb0a2c70d6c1c99162a30f136c7bd51478ace165a82cc26d02192ade20b8ab694cb29943be8ac49f1f00940d7900702653bce13982a522b92d3e19f8b551f1e423c21f8b4e9ddf083c0dc4afd89de13b457e4eaf83d232aa3b5c76b197539560f49058910739540f28eae90fb289c0894879910621f420d88789a6f0f441f48d369dbb3bbc76b8edd07a63b42777cef307a20fa47774ef39de60f74774508f96aa3e3c00c83caa05300d41fa9028944309a430345818b02451a486c4f703de019c847807c91c32384486897f056e28828c2c6270c3e182a8c1c45f15b923fe072916a91c3238416182ad12dd238647082ab11fd4016547900514f9460621089249ca32b84234892c9b1f363c0f38e50a2ff0ab41618970a2fb0adc5114979a1be0f1a472c97911ca0aac4834f8f8c5a13647c78c609bf337e41ee8deca063189c3169030a2ef192c1784a4f928e0ab452751758c96154a816d0811cc53d3e324902c951b2a342748a62911f182413681548943065c32684a11e9e1ab2444c4c7078a2264444887d0f8a223c20b846307623b9a4bcc2c3055a25e27ebd0071fae3f2a529c30306020d6a482ca53055e0b1c4824a5394a60ab44a5516f839643628aecc3d04993096126827294b3151c52c859b22b92966313861f0c0e30942cd8fbe92a3254415782c7121125464a882ad14b14466316911898431914610516d8c3e129c23a9168a2d705e40c08077144d45a6281838306d91b3e31a86330a0a078487b806d03151b2616c85b104721d2c36486cf16eb2dd40b1c16305253e562c5842108ce3e528b3c2b51445458e26c854aa003189c30f859b0c12400423f516185660ad448c504d88ee41324ecc089010e2762363c6b50d8d438e80a8a890b491dd63ba90e2a2bf13ec2914e5f9b9a095c72f515d89f6454e29084caa28f032c1e5513f88ea181289bc0e304e9449619e8058a2330e1c862511586660162675c6270c5a33aa887ce91069a3a222fac46b0be930f631a8633018630f287bc0711f752a4632382ee9453244c51482bb152143c61578900a1d7169430250c98aee0922860c6450c8e2a32048c09100b142de1a88d0e9f7714140f04a8b94fa118c5454c6189b20cfa54ac1a7094d2a2625690b694572a5448a82bb145521462cd8ff6909b0aa415f82c11215212e428884d1512106c425485190a2226a544c425109922365448c61083a105c52e488b9f7613641ad4851911a1064428484d9116107442650bd884a106c52f50b7895e152a858c50306e13106006800f01410ffe2d7832318820ffa857c50503b90ebe3228191075d41b6038818a9593187c31690c51592129a630ca67082a2a02544ca8914be108c53d4ac989b2318255cd0c515722c9c20c8ac89573109420d8ab8a09f11744fe41db8a0a076a818c59b0b053cb600d834298c3318479643c18782160a80dccef08fd405625c84bf0a95400612190ae9fe343c436b4fd7825a) (ReplayFast.packedGroup 6 0x1244844506da10e0932817c4b10a453fae2038346815700e47f540a5814a0574055476d811242fc3b642938c2a0a4a531c51314c537ee2ed8dfa9dd312b48174bf1837206dc25b8bf09dc305e40a6411d856a047276bc55f0a513b46093847902a530be04f8fdf185d3b1e0ec806d20d9380600781d89bdf021c299875f20c202a2694c43d078925de4bb8c891a51367e41e883b005135ce320864715fd2a26544915e994713fc1b94c97898612d42954c8f83ca35ca622c1ad03f930b68bb8270982f160487c8270981f0f441f48d9e80f700bc0da910500f517c62f88ec697bb130c25a852297831304259852296ab06b45aa48eba1360532441c8eb11052e5e016813d00fd2dd615d8a2296c70b8413382448e5b00e45c481491ea11b363668e011dae0f7c77446cd9bde0fac1ea8ed08d93394430346c389ee1462360c92515ca11ac56f467fa11a441a1f0c67f172e00bc1f0467f988a07c45cb43e1985a2d8c05a8ca30cfe1b041f082632202170464b46c1820e2f0233fc5690ace305c8258c8e8be33b841ee8ede8523133c5f5426584420e9a08ec2390b62173431d858d0d861b043b7877b04ca303c2f985f100660f9c39686cd17ba0a4c1488167023a13dc0f486c90a9e034c33f87550a2d1cb611c85b10d8a09ea361c6c30d962dd20a8c127033e11dc0a8471b88c210d2344c46321a21a2421a45478e5a1c6a097c2e30a8e18da095c12f025546560378370a32703dc8c8c19902192a462f9906b152146362668522a30f1224493517f826217841515177896a131c2cf517589a20c5a095c12b0051430685e90c0a2db45b41f483e507a6317c21d8c56a2db316c1ee83ef191610ec64a50a5a14a0bba674cce90995458e0c08410a0bb04c482e45d98bb217742655153840e2f7a889c3ef1929406e80d83b6a1d72d741f68b30a1832efc1f68c94a17b0f941f98bbaa13b00c41b18f5d061d423e2ab8636a103122c243806b09f20d9a82fc4b70a4d4146378900518e1410601d835514c93dde0fb8f7686c7122c243836288df121c242846ea07f0f7481f4fd39fa60c3281fc30d1fa60ede24384890ace0eda816c48709120f742b3902d062511be2f3846ea05b3f4c1db501b8e1e1c82804c7270ded0d86245848709ea0d82802c48b0912444a1b1c06906c5400e1868fd3016d400609f8470816f121c24480b707713fae06080288df710fc1e583c70b72431202dc05b0df5036e04680da9a7701d469d49f580ae27d277ccef91ef5366e6cb834d1b3527d62708342915716ec2074887a10e091a442c9f5191227b42c68ab09013202444388ab0b1e2052404cc89110a16344044c898b1632227efc57d0af218da7edc5b90c6e15f4208497795ca27e42c68ae2852b25dc14a4fd78ae615c431b47758326191c3ba82f09e9f06341678079028d17be2e584610bdd19ee0c6867a9e5b064c0544ef383260aac1774eef811a3f7a757c5390ebd395632681972059394628e91529c8f064c7234e4b9d2a3a7c1ee8e8899a333447a183649c8f40fc0544d8f86d60e326b6c35714c933a60108372990b100c02a834498c30cfc6308c8189ba18da5fdc4af097e2fea0a7cfb3029d31562678f249893038406e82e30136062c091906897f7174c8754b558356085a5a2cfc3042d2c9e0c982ee963f038c0aa40db8a720df406d8204961f15d41e24abb897a3cb255cd0510155035629880d4956f188411a4a9396b20432546c57704992a2e25684b70a492a1e7cf8234950b05ec0a84a65809a018a531c18d059e01e46154a55807a183a529c50706d9293e14085be82c71b6c36b86c50d96058c13e4a3f83460bda395c647032e398c212908081b71c3435b40d58c961cac175400381b6000c06a4a2983f619a24a7c2af129d24164828a28946b0fd48504a19805a2d123c5c45b0f1525360e88fda928f190c86048518ba221424a0c53920bd247e2ea8c8091e30b7484e488b94a6222a477c8ef11e22b1c2098aba923b0e1c5aa449d8c8a12723f2c7e5061d24564448d8e91e323bc2108ab691df2ab4558841b155123ae0fa81e91ad923865398a3f055a24b2444c1f31111223e281836c911b26048bf88e2911307d40f48d6a90f301c414b80c70265212e080818a90871e1480983eb07a237f231ac03b063d18ce267831c8933012c8c3415f815e057a1fec03507ea409c2cc415f8ab2057a16bce5507f9069e4728ce082bf069c0af8e4b19b1057e0d3815f04360e5c80a8a89044a189c30f852f0c5a0e7418b8e4b152a2d3c23a908f218a0b5c287860704da410466d849920062234156863309de13b452a4633954613ac51a4499a02a423c54483171236307c319893d082a250216bc2d70932307c44684970c6a2c9c20a8b1e8c6b108c20e8b0e89332a8c24b84eb14cd0b5e24c8c1f111a18cc478894d05ae192c3b1815d213918ce211841d1269126649084eb123d125e0c7876282bf069c10d815f09b633620afc1a702be189c30f86070c16166c0d0821b04da07f45a790411f6643b4056911f19d2115c23f43af826211fa0afc1a7043618d431386330c3e13ec0af83af0726152c7ea8cd8875f057c1d18e4719b1057e0d385210a1e08943168e4b02be07ec66d88e1074643141c1884308b22d3c1d784970932298c542841d151d1266297847f19de)))) (q (q (q (ReplayFast.packedGroup 6 0x1f8411282270f3e219c3d18be2823f047c18389870f76047c8e58459064a21ac41e885910c619140c88fff0e7a1a2c7d18807176a278a08fc2d910d61f5442f84870b9e298c1ff811f10990ec62d787490869047e08f85cf090e0b644358303060e21643cf8463031a1e8c1d8839b10ce1d1c36a816d086a03a4205885a8763216441e8303060e21248df885b07620c8c76f43ff907a0e841ce886710921e9c3a3871f0e1a0ffc41c484d909a1f52531c7d510ab21ac3b0c855072a0e3c43384e910911d1e32187a70ec21d1a3eac85f10c61f5453181191b3e089c3f0901700460a1426081e10ffe07048c78e0a94c7229c41e865c914f116c42c470987621c223eac7d505b221ac3e8885910c6219c3d3885f0f3e121422d85cf114e3e624f1cfcf1b3d229e39d8189831220723e8c83d0fa116fe32b85be91470a7c150816f0c363db244fc5d70c11226e77b8ded07aa3b3a44bc3cf1bd1224e74383e907a23a6211fc56f047d22460cc8877829a05e40874875833240aa04ac09507191e8e04480870f4521c675d83d11d6121367a687ba907b21ac41c841710b120e68df885a9067303c6ca83d31b3120a61ea83eb1d5120560f890a09017063c08d81449013172c32085f2900b088c03147fb82fe18da3fbcda51b2d1af62af8234847f02e4143823f0d7a3eba3f9c125053d1ef61a68eb2877f122424383be89933b341ed8dea803b13241a487bd015e1ef400e801500c51fbe2af85228fcf097c12e8e028b4f278c42644c989921f9c1808eab17621ba43aa83071d72169c76083dd10b1169e26284b30b4e0c1c75c83051d6a179479e8ebf0c063af48e58efc8fcf132440387e704ba097c26484c509661fbc2d28e028fdf009c00a80e68fcf1f9c3de8301060e3b345d886ef0d423c7c12e8e95020e37da3f3c4c9100e1314013825f0fce09245a147e78f7a13142598305020e46fc42c8e9f10b6169c1d8891f10bd1326264824f20c9132618084c91c691f4605787bd899233723d3c5330a621e8e3ff91c110a91d862d585af1ed2216a33ac65f061912ee70183df1dd512ae3128606864b11d48e541198232087c41e4119907a12ec08c832504421eec40384c50966470c23d85a7043206c45e08301060e1fec3f987e709563b7231ecdc723310c9611083248957144c3f04325976a1e7c22c8325033a1314013828101c609bc8e4814c864b47043de87d10f960a04298832504321eaa192c7ef0ec23d247cc8f9f0f8d051e11083a8823320f425d814704321f84110879f00f2063422c91c1060a0c1c08c8875114e022405386750d163d3c896811b1066417444941198f3e01e40c6845923820c9425588771072022408c82b71fb912ae03c818d0c7a144c82d91c710510c96183830520ba1e7c03c818d08b247042558325059e21dc04480a70cee1d047cc868d113d0c963cf91c1064a1a361408f9e895701e40c681b1102a202c31e8513059e30aa192c07908b20c947c48893114e1a342554325912e227c448863d14c5051e41e84bb0f3e11640a387a304420c943f984eb0fed0c960c691c100f20c9443a889721ce19dc3a087d506590c9603c832509d6226a3d1c2191079051e3cf91c104321f8403c8475031a116442f88550236022405386750d16051c1648bb5100d154e2878552897720f425d82210f4e13ac3d144bb907a12ec43847d58faa226c32488a28fab190c32288968bdb338466f85ed19b512ee85190e90432007425d85bf037a055407184c50966167c013880904923bfc77d87d5100a205415c8e30a393049412650e9833a0bda851c22105ea05548e08301060643a4083835b075521c68e4883c8d1b0634346868b0cee1cf486590a310e1473633c80a8a3970c14183867ca393470442a87bb01120884433853104321f84833886f176a06c440351c7811214c48334881a38e11b42358880a38f1f0423387c68b23033c2c88690a38b11dc86151c3a3820ea26cfc027003a008c00a8d9ea38315241818305013e0e32773cee71daa0f7477851bf86060c1c8a14e5b83ca07cc72d51bd8caa43a2861c127218546ee873906121093cde04f8f36a373066486d49e3858e23ca426c8f3109a278a8dbc46d125546d61578f94a367133429351b184be46628d7c6010bf618da7d0c381197937261ca8bf694af11ac0c88fa089f713ec27e8636811b023429c870a9457380c12c8dc8929f28ac4a78907058e295a4a7c2ad129d46b62ba83ca8a1b01b4037850ca3570664624810ea17342e48d58dd907d237928d5c3eb07da3ac204bc2e3012e01cc0c5514b859a28ba747c65322953a1e74383d31d1d46a66f883e51bd936966078d9d07ba3692813c5090545165e8138596a34f29c42108a6c94df29c420d8a6e8e0700d418746bb93121c0c35d43158c1e0c5418b51a58322117c1964c7d832a31f27d2cfa50005468e1c089f4a3430a8c88f519f9fbe0f2a529c06f070a0dba220c44114a544ee89d83811e4a003400791170685094e1318252a33b15d48cdc43b0795371e12c825f04c6371a8ccd19904ae097473551999bca09446e5519788d21df255cc193058601e455c5043855a410a896c1190576051a615c46518554416257912ca16f42dc60f48f391e621348b088fc80cb01a40325101814608ca868c3ef177142fe25f83caa113) (ReplayFast.packedGroup 6 0x69c1428325035e06b414f81250356382c08b81470e921edc3e1864105d61b7c36b86d51f163bbc3cb8773086d1e5e23087be8e930c943a4846d08ca21ea3a4c1ab1c5a0c940d781ad053e049424041a7834e08943a4471f8472384a15ac1ab035a382a0d3c749044e069c45284eb1151069e3e08749044e069c0d781ad0f4e19ec40782b5059a20c43f987c8834f1f043a4871f034e1f1c3d3867b0f2d1f1e31f8147010e06b40fe850f11e11f063a482270cf612d426385a10f7606bc0d58efb020e46c46e38e308f77203c3d8c4eb14051d263a4873f035606b48c7476b8fe61f3a3a4c4c7035e12d40d587f90cf61fd42d087d30b1a38641288e308e3f051c0ff87490f6208c43fc871f192e1daa3a4c7b10e92051c0ff82310f4e1c7e00d80130e3d1d260d581ad231e1ec43a48f9f0f520b3414087d28e931ec432c81af035a1fcc52787488f63089c3d64797835e06b43cb82b5059a1e643f987928f5b12d426181ad0a4607f20d3c89d034e1eb433d880c8f5b06bc0d682b5059a20bc3f987c4834f1cfc3f88227112a13ac44c4147828e069c43047ab843a0ea20a3c7fd028e086c3ef87fd028e024c5aa80af0436088c25a85450ed51e8e0d581ad231519ee0d787a2828f051c33d47a385022ed4616479b8f361e8c3ec82c90f691e8e15882b30f511e6e3e98803056e1eba3a4c7490fa6200c15c88128e931d2415a82cb0fb11d263fc82b1106d19ee41d87fd0f36069c3a481ab035a0ea429f821d042e19ec78384590ef91e6e3cd81470f46210427588448f4f06ac66d47a38f36051c0d687fd043a1f6c3cfc55f1229051e3fe8749034e051a3cdc1a70ffa1d241d486ad0dbe19e40cb87fd035606b429f8217010202a43ce47958112391a3c2c7c5055a20ba3c1c79b0f320ab43c9467b8cf61dec3ed87b7056e208a3bdc77b0f520ab43ec477b85560b0c3da476b835a06223b0c0890be11d1e3ed88470572208a33dc1af035a0a7c150817b0c4e2d52298c1ab1951069e3fe84b5098606ac0d685310446086c29387df015e069a298c7fd0a6219ea384c21d074d19ee00d81ad002619ec402821d0fbe23942af876a8cf71d241d345318f3a1ff43a387610a62190c43445318f721dec43687fd0e92214c2988089035a1c243ef88890cf51c263fe874910a614c40c681ad04321c2441d8825055a2da43bfc50f03f91dee3fe874910a614c42a68089035a17948338bdd0ef51d1e3a4874708f60e6c5ee886508ee131c01283cb002612d4791885710da06b48bb8edd0a261dee0fe87de8e8f1d1c3b0c39b10c91d2604f854916a91d1e42985310916067c3ce81af035606b440d8747042e05ec2538f4d0c4218e430d886d10d220ec15385b103260bc47f888248e8f187c3a6473f835635640d581ad03ce382a38fc39b00c51c7628f81fc8e373b0c12c8e688e1b175430442938cae3db213ec29304f90c9609883248e1306bc0d690068a87150c10b46e18502168a2f8c6471c8d12760c8846b093917be2a490b08b9b081c11744bba0261e1442184ba8b1f05cc54245478076018a262c64122aa0baa260c2c1126112ce235877c893f0fa41e98ece879f0f941f183cf1da5126e231846d08d22caa1ffc2bb13d10de60c8818f031a230a192c1af035a17841534323835a08b4183c55f03f90c1622b84510baa120a181c0150302026404e81130156043a180c32319910a562db8708831323943b54159893e41843af411f8c4e182200ec58f0ee9005600a886b10b2218c18288a7237e216c3e8879f032a1dfc39f886b0b5e0c1442c883d0e3a1c2440e4015a37e21ac3b0801510b23c041824015823e00540ac88271092007486987ba803b0e743cf883d060e007403c8d9c82b30564191885a82b320f418183071dbd047e4378305052a2164435858b0c76056424584c50966167c41e85cb0bde047c1808c9b0ef60de40c44295852a21642308304852b0a5418285cb107a1314259859f10b221ac2c58c9b023e056418083790c76122c2f9877b0d2a46fc43585af10b50c0641e830106060c1c2f8415990b221ac0ac858b10dd056642a886310b221ac41e864510de119c19281590e7a1da42f78304864b0c94182c015060a0c1c413905d10bd0c9641e886b10b2119c0ac873d0ed219142e585f3052b20f40f9801c82b3191424d411f907a0c1477241198bae3fda011c64f0bae008a013c6250c11008e2af8606802b21641ff8023002a21ac41e91c510be20742d885471071005601183ff002a367c157886b064a1f042c584c50966047c2cf883d1d81005634683ff10d60c943e0858b098a12cc08f859f004e0c0400a830701ce1ec415a8fee8047008c192886b07fe1f1c3e086e102321eb46cf858b110218ec2e6870d09821eac15c8f950be6056414a470d864a21ac1ff87c70f821b8408c87ad1b3e07043d584c1844e08943e5908b0f29008e431870d21860ffc26284b3023e167c142886b004e008c260885910be229c2c586e10232078472e824d1cea0a1c75b470d860a0c1c08f847d0e2a186c43583ff10b2218c3708d9f103a047452788068dc317340cb91b48a8f1c242a3871a87ff047c4374325823e0c942e6886e864b047c192886f08da2162192c11f10d621bc42c863b0576162c2f9877b0f063e2c36586e117aa04646cf87ff20e2)) (q (ReplayFast.packedGroup 6 0x6c0358013056a43a42e3800b035e06ac140880f0e3e207a00dc81b002601ac15a8653149e1ec42e3800b035e06ac38f400b8036002c05787a30fbd006e00d800b035a07f428782290146051c33188650a661d8a00dc147001608941148021108205740d681fd0a1e006c32488f08037002c1128013003601aa010c1970042004c0058229035e06b4035900710622254154847b163e203a010c2e702ba06b40fe850f11e2051a00dcf4d107d002e0058021002601ac005864f044e006c0d581ad004a463c26381af096a06ac52787d30472097c2d28e18804b1f5c1588a4f1001008601081468037006c0a3800b004307fc191401b80d6002c0d781ad200e06ac113918f0fb1002e00581af035a01ac803883109d620d2005c06b00260ad43298a4f00d6004c15a90e90f76002c40f81af035608e412e8dad020e335a005c2eb002601ac15a819d1da21eec40d8015028e021c26384bd096a130c6748239003608e40a382dd035e06ac0d68be3179e382470b86b30d6e07140e1828903660bf4362816d04f603b407585b50b66002a00dc147010e056c5f186c704f1004e3dc801b0026008417587a0804307240104013804208a4112808b00d606bc0d690070356004c0fe802508b211d418f860310762194412885d10ae410c15686df1c4a38c434783f5101500960d5807b035602bc298814319bd00863ef806b035e06b48038825028e070429a401b811600940d48f9f05be081405187a700d6022c246814703fe006c01081ad0026018c7f3838f020211d40508f8f0315009610281af035a01ac803828f039200943cf87d8804b0a3c0e48277034e081404581f90236121c0c681af035a01ac803820308621f5c07484c7004a03bc3f4839b07960e5455d840a84ef0a3c0d3808b039201ac14681f904ee1fb20fcc18d028e021c0d68079111207e2146c06b035e06b4803882d04ef157c12a4203828e021c16e866702da1b5c35b8b270c22191c101883503821fd212ac65120f1069e0518277035e06b403590071046051c3ed81c1034d08160518205051a0ab415b82550fb50ad60a381ff04650a360d781ad00d6401c10288230ef609de0518254840b01ac0d781ad200e19ec3cd8227040a0acc3dd42058cf601ac0d781ad200e200c01281ab002620ac07380cf04a236b2045c1af035a01ac803808b04ee081441786a70f89081615a8277051a022c0d781ad00d6401c41887c90566081215ac2b506490bae27587a4856b19240a3853305d6154c13b82e50116143c65586630f72050c83b427790760a3413b808b05d60ad40d781ad00d6401c0a382dd0f0a121432681fd0a1e10dc3da87c9051614cc84b85b10f9910de1568824851b0724175427785d609dc146822710310a361758277011606bc0d6806b200e0a3414786ad0f050a3e0a381ff22010a3604581af035a01ac8038817176a10da13bc7b3035a01ac04581af200e0ab440b408b9036171c175806b028e06bc0d581ad1c2608e404585330a7209dc172871d028e07fc439823311420e4c277884e84ef01ac0e48841040b2ed4407408b835e06ac70982b5051e0a340a382eb10c2154c24282dd01161afc10282770c8a10e4113884484ef1adc35a816d04ee186235fc2eb028e021c33146ad844a20ea331c83b044a1e72045c1af0356384c11d82b5028e070c43082eb0d5a021c04581ab03c6356401787910cc51ab63568f8d0409154e0cb819503221edc11287928873191432488a0864b3114175c7df056a051c0e085c6856b0bac21c82b5044e1f7a15ac2eb035e06b40359007064a154c41787c5056a1a9e1598bb51019154e17581af035a01ac8038147044a1a9c41887990a6619247cd8f8b0eba154c62246a780d606bc0d581ad176a1eec35382391c111a9e41084eb103d10de3d982b310010bae41d82eb035a01ac38e85c7056a0ab417581ad0f921dfc0a385330f8a065c3b142eb887206bc0d6806b200e051c0ff87db0fe208b4117877b0c9a0bac36b8f8b086d171e0d781ad00d6401c4124439835e06b4035900703c610e42e388230ef60ad22e3c1e3064b06bc0d6806b200e0c9415a4439887214d615b82b48873078c0d781ad00d6401c15a82ab0f362ed43db4325976a1e6a0d3c1ad056e35ac03c879c80d701ac39f832500d6078c0d381af035a0b1416787470fe61eda192c06b034e06bc0d68847064a0aac161876b106d0c9639f806a85d31b7c1744255835a09540fe407b815e336a035c1a7028e07fc035807b046607260d6830680f708a43d6406b80d6069c0a381ff045a0e84117406b80d6069c0a381ff03921f6c3fc87d90fe20abc35686d71f1601ec1168eef064910de842832587321f8a0e4c1a7096a130c0d681fd039209560a381ff0abe08ca0e4c2290a4501ee0a381ff045d01ae4368015034e06bc0d6829f024a10dc3cb83250f52045c15085c7050a131c25a84c3097a07f467487b705821ebc0d781ab035a01ec6aa8d531aba1d246ab84f900d61a9c79981c90d7e1a5c6a2826d1ace09547be407b8f6e0b040a387c3035e06ac0d687c7005e1f047078e1700ce3ef429a8be900f610e43af86b90e611f0601781ab035a3ebc03487c11c1a2f2c78f47c79e661a5c7c947c180260c7a3dfc031220d1e5e0d38437058e20ea3a4c1ab035a354c7d78d5c886f) (ReplayFast.packedGroup 6 0x1ff625c8f088ff7065461047f9876a06f207cc71301f11fd61f8872c8fe71cb41fa83108fe342242dd81a68fdb0d441a78d928fd312c429547d5834612421e0c4b70fa90ac615883c08fc70f8478447e18b8235fa3efcb1b164211ac49e47db87ea0fcc76a47d987d60fb41f38eda8faf0bf41a1445582561152283c50705b51f5625f85bc8fa714040d347d1883216a23c2c0550f091f3e1a8834f1d4d1f3674185c11cf91f2e27d86a30a551f2626f81bc8f8f090401447c583323caa3e1ce8304c637323e0c5fd0a751eee1c683a88f73133c29347b7821204040c547b5851a062a3d9c0bf00511ebe0e18f748f5b01dc01447a98562113a3d3c1c108151e9680484268f471c9c2134185830a280a3d0c07300de12323cfc2631d811e7620c82488897112c0ad429d853a077a3cdc29d03c11e4e2ea8132830b1e4c0c2479983e61e5e0f88da28f27109420e8a108f2328ac13182571ce51e267b1899d132a106c4cc412d825a04a40144785880e42ca3c1c07306e51dfe277895c8ef733bc2c0476b81be039403540938342024c0c547638256062a3aec65108ea129a3a4d05902251d1e85a8a55021908de23682368e7f069407b810e8e6301ac10b44c7840e131a029c053009e062a0abc157081d1cb639687311bfa0fbc6f4473187ae0f646f8472d9bf2381238fc07103151c761318a348ae7133486691050ae215cc2d8852489970d5c20740418082132a17ec04105f9169e02085a68b6301042d846cb8082221a04bc041012d13ee02084fa8d8f01048cf46a7808246e2351c041235d005602080148cf701047634663808241b2097c041025d18de020872c8c5301044bc45d980823f6a2cac04116650a2602082888acb01047ef453b80823f5a273c04118c113560208ef889270104805449180822e22246c0411ea110be0208b3a8833010484343fd8082436a1f0c04121bd07e602081f8809301040244215808208521dac0411fa90ece020878886eb010429d42ff80823cfa05dc04101750b6e0208636831701040c5425b824e11e485442378c763a8a0bbc18f055a429480740d783323f8c08740b58082132c1a1404180820d2416d4041808205dc11b80b5191a462431440b58082453c5de81772292412c64f825b182901061d980d707f602d417f804122a102d60bb83b301ae0fec1ba80b504fe1bac3ad83b507c2412c0bb83b3069608dc40a8c4d02ee0ecc13f86eb0eb608dc2e0867a87c305dc1d9827f0dd61c9c37786a1006a0d2c06b83fb016a08dc64985c120520ff42ef85651f0210bc52b8fa4876b2e3c8a4904b173a2f5c5bc40d787c2035c17f8041020e2df206bc17709aa0d2c184823709ce09fc06b83b50dc90dd60bb83090d460f4427391490cc505de0bb83e1091a124c1ac8b1682ef05dc62e42db85b60f820c2c9f1083627ba0bbc1850d46319c2ec83e1046e05dc2468491092617041ba859516362c14477876700c2198446b86a7011210da1dec419162106160c283bc8b2f159c2cb43e196be0f8411b8a030d8e08dc24684910d93108420b8a108d8f08dc2468491091f282c20d8a0887c305dc1f0848d091e2e7c8ab46bf840e07f2351c4e70d46319c5e483d1229e324a351c4e707d20f4c69f8bac893b12e42d2423d847a12721bac34906a20dd211bc0b5046d18a60208b92846f08dc3148c4d04ba2db45e4462984be098c35f4237846e30cc12f8c1a846f08dc6048f110d4508de12882370c521afe0208b808d6b00e407346ada03a06f212dc25b20491a8e3518ba68d4f1354698437586ea12442498c511fca2d22345c0351f4919ee62690fb1815199e49a841b1279198e0208b8e8b8f1074586423988362c820b1c5b70472058c177445f843a274a0bfc45f02fe2bc20bbc1770b8d05fe57d846115bd05de22c817702fe054a22fc66308ce116c57a445d88ba2bec57884651255117622f893108ba24a2331cae508ba2b7222fc45f08d62bd22a0c5411409171e24785c70c7f18fc23491828c7f24a422d89248beb12fc25885268bb3159c2b48c59209630322e3c48d125612348bc8ade8b6b183c18b800d095a0d0a2d9c54909260b8c61745b18aba423a2d3c0710212212a2cbc03707ba165a218ccef049903e621880f90815154e09885e119de0a8c263871320b9150682789fe8a6b01e483a45318d163d3a296c1c30219132e02a8b4a898f01d428581dc8217042c0a644c3813a00a225ec1991dc1127e2ba8439986e3f2a21bc1951f2110c620485b904910c967e1821d223d0c8e2ea860685fb13646404015802a46aa175c0151ca10b9e00a8a588157005405542b5802a1b22158c0150bb104ae00a812a851f0054475428d802a426a144c015189109f600a887c84f300548b54277802a1502047c015011d081600a9068840700547df41f9802a42ea0e4c0151309071600a8f828387005451341c1802a14b2014c0150051069e00a84ca82bb1b6c36b86c50d9609f20adc17d0ff500960c880248237064c17840ef87ca127a076c2e50b4d03ae0448f2c8043069401040e989ba3faa04dc57d1a51016e07a805a81170d4c89d407b817e2d8a035c01503fe051c04d40258c7e17d2010d1191591006e15491608027027488a400b835a006c005879f0025006e009806b035a1c743ef40138016004c0d5807a8027))) (q (q (ReplayFast.packedGroup 6 0x2b410b4b338dd61e8e2e087a28fc31f846c24b2b899a17d42d24b27841642ba204c9830812102c26f8c2296430d2c6804b1b85be0b8c1164b17836e2f7c0dc80fb1155092e1ed824a952f35e40fa8e80917327fc500843711712a0e2418a77a0460552526c39d073608d2521c94f162213ac1174a2d927229f41568a48908f126c2338846944b459c53b491785520b04521422f922e28b415d8a96845b08b4111822e9137082c0fe48979dee226c1f38896903320643ec49ad87c60f9471b44c9935a41942644525897e1492498ca4314ee0ab44984903949a240c5128a82955f2ac42758aae95232a441a24799955a1df452e4431994610c45f547978f2e07d43cc4b11929e13ac4a84a4d949a240a50cc3d307da36da444ce2b1c7a38e471d8db91432358241fc889107d2c3625b8fd90a85130626089e511ee0b1c5024b0584be09447374aff9d622b261f483d31d5113062608a77059a243a260c2bf098108fe7368ecd1d9608fc729491792a2245a55dc9b903692a463a182fc886312c42184a8589fe170a46bc12b08ad1cb612e8f1e87e712fc3f943db8186235a188c3110e5a0fcc1ed47f193e21fc24cdc99d09d6266a531c4bf06d929665d084bf2335112e225886e94af43242bb8849818e030c4248246946b280c27789f389d627ca4c8cafd132128be28183728c9723345708a6d159a192c3ca4a2b89da2ec22f1c6530bc5141e80a853a8a07140c2834a2788760f1a10ad105231904be0978c23042927a631f89ac859f0b3c16189e8942312b459a45d9a08a17624f8c34f06a23a124dcc0371371278e1c0911717ed276e8bf8d3a937f368409e8dfe937b057c8af49bb82be1a8a14bc297167209324dcc02f006635324d9c1250fe526c669d917f223d0f5e1eb8eea927f41943ec40cb835a032c83781d10051240e481893f055e2442292c4b10a4926b68328ed493232a942758aa2930b24b4275892e92fb2b8c4bcc4eb15c125b6256905e92b72bfc53a82c7125d255625f902e928b13ac469490989d6242248aca4111c313ac470490b9352240627589aa91fb23744b482bb12b1227e12f9064803b105c00e430382e60c0a1d9c39b1b910a3e005828e8513066414442bd857a0eca1cfc61d073d1f6e1f687da902b060c40a42e780160b9a121c5db048510a62bb84288537194c44f40e98afe0a6a02ac05501d123ee21d84af06e6007c25883ca91eb137c16d4591859a1642475c0af19b91a2615986888df7032437d414f8332053a474c9a71caa2602012ca0513ba27fc01288f691cb097412f8dd690330f8c40c47d991ca1f648d448e59daa3b641f98dea8b4f01b42d3481987d220623fac00b040a14421edc3db0fea3b4a46fc63b1521213e427818a91af031c0c5424384860a82461c41b15bd171e2e38b1a9153002c04748a581be043a44cc64702ed21f65a18ddf04ae399a191c60d064611fa1ffc3ff13b5006e00d914a845708ac7db47f380e20782188c3110fe640343964831892a20c21dec41f084a0ef2437c3e10d8d20c6360846708d224c23f8c319221e43f4683460b8fe20b6a1d7c9691132256a165c64f0bae0b2c3058269075e3f2a1d9c86f11be2632049cc230342014c0498f7a8743193c305439f8c4a0eca115c6250fe108a6039836e82fb049c0be42238742088c1148831045626021ccc2bb12d9088e1cf88a5106208a4111839910fa395427789bc914f2f7c66e48a5845220c41cf886b90d622944cc84231379229620f842113392286156897c913b2f7c66c487d933225544c8887d1cc5226616388dc912b26fc4db89ad0cb9221e2eb82ca8bc7175416d417d82fa056c09285e290df0b0415f88e890db21b443789bd082e26e2437c86f082626ea436c9b510da26ca440c0e501be00a243ecf8d1ddd21ee7c2878890e706e41dacb2f076921be210886d883626c2435c993136a10944d94375896e12fc2de8374898b172c262486985fa202a433c84502192196005815302aa00e4146486383e207946b842c5857a23d416288fa90bf0aac161890090bb09cc42dc3c909750a6e14d80c7049921666bc81e71c8504a615281290f3a0a8242bce4f03ce363242acd871b22165c6c448539c9a07c40f28d6e909b1334426484f82561e0a31fc63f15e22b7c231892a909b14ec2cf47e9897e1fa2418c55f106117662ec88ab034d212e2dd84e290930b840c5484788b62512422c05501ee0d1a420c1791081210e12785a290830684401483f922a07c464747998f32362a413c4ad0972167a15cc1c3005202ec08742b7856e209c47e82b912311e5e3cb8ebe907b32b40fa8d0a907707c46c1483983e607d46bc4837835a03fc05d803d031601640388028906b11fc1918482906302bc418818883b7076c0fa81e91ad120c6057822303c620c425b81dd002e06dc4174831837220be66d81f319c120b607b85bc905707742578316904f0aac162890a856f0b0c16782b7145d0b2e3278606859314ec20c8272857b0af416482cb123120962bf827090472b7c3be8a6c904300f462a481f88020b6a40ec07103bd206e29d85a490331f647024817881616f240ac0c30f39178e27d85e2902714ec866480f80820d1a406c5651e11202e0208344900f007c05048058a76169425685bc9007014c0db4801a24e09223ffd1930b79) (ReplayFast.packedGroup 6 0xcc6198835a88971894316860a8623099c0ab831088232f7c0dc880309b6137c0bc817b0896104214dc29b0bdf24f4501429b84320bd411282f301f207ec2f78609053617442ea82470c7a1c6c45c8fe1079e25f249dd01d036d20460a9812304090cc619883a88bdf0b7c4aa817d11f218f407f88110016314466d893b0bde054c7838123040a016419e83a89277171c49d48f98b520924079810c917731342c046b19416271450688bb0c921ac2408c9ad19b908f650988f91022285411e89e082fb06e440181b709b6137c25c8fb302fa262a4d6c9ad19bd31666038815021927a62e388ee8bdf337c2f78143181a27a2628c8b90e263372626ccef1e9524ee4f48cda8e3724ec38d47138372200c07483b48863094412f8cfa81f310c407c81090e26180c2fe84a68e2744cc218464b940a23dc15d89dc8863041c07c81fb0c961c4c13980af0d1a04247aa823305c60e9c04f884f07b6328c3ae8430988b18f425d89f88e27192c0838a350c7a1c4c25d897c8c97041c07c81fb00c23114346827302ae12ec1c7864a988b0a0c083810900be0174147810101f2002c0fd82df05ea0864310838f06ae2d0c31e8a03188a148428e84750bb21f7c25d83c5202a2d62622c28f168618f424089f919de42e42758c4496872d0c2fd8c499892091c80a86ca98930a94094817b202a2e4a5a1c955090233bc12349e984be38fc0d98e3706161bbc3388d6703d6384249fc009172d24f62758a009277097c1288e74917322e412f82511ce522e676082591ccd03e605780f890b7189431686310c151e0e27f87829093212412440f981f20d241d645c7877a171a07cc0f9015e0eb2427cb5f13063cda07cc00b06ae02bc07c82330202017c084805d05c60ea44278f3681f3041c07c477b87b23b3207cc28101f1055e3bd906e81f3086487a82f305be02bc1ab800b03c6040402f805d051e0ea407c884f10b61b8488184cd0b4a055c2fb8575091e113c4f4485b80160b7c14781e310b6116423f812b0316020445c484f89fe0e14427485b927e25f207cc2df05ea0bcc147800b01f2148428e85d912fa1e1c88185a5170a15d444b8b428f0f216c31e40f983c644cc541863d01f21e1a3efc4eb14191e1e31e885b0bde312411c82cd1c62358c2c687de8bdf24f4275893a812f13fc3c380970bdd2c4e17e81a684732c4c11c8b1c98931f9c6ef8ec10e3a3aaa622c8f9142a0aec4f04b43968638aa61cc07505320782619ca711cb224aa5e7cbcf0a2d1e4e0dc83b50bae2cbc0dc81b710060ed400b80190f250a76038829c985f3c3c089470b8a721914385485f90be45f44874c2d919e01e44954535832a14d2418c831236e2bea1d2c223074930ae1168559042d0da61b4847e838b071430340b58082062c05a809900513086020818b00da00a260dc1c300b1226652d8aa512362264518401d94b62a6c4628aa5153a00744f5471f80da1c7a60ac3451016005c0994c0f867e0d0425b9138981b32dc1a88cb098172a9454c876114b530264a88d0697e30e140c54895912a26325f4cc391d4a17ac7504be3a2fe11f239dc73b037e412204ec0fb0139209641289a497bb13dc3324bd7999a0fd469e409d813a44925a8c03116a12f5627b8b50979f3dbc1874bcb805202641b58076979301bc0c5494d8c8a45ea3e3c94d0f8e0a825e0cd0719b2076c10e8bdf0fe22c5c5e08b2f1f5a23bc0d28802978333640ed835b177b08745ef4bad924a29b41568a389127224c72546658cca06d25cecd0d04c6330a5acc56507892c867608eab07ba3ae2543c903120a108411749a584e243cc13a4951964233fa364c47f101a0c12247ca030d92123a117c951045d076e5d681db12e3295408841db934a2ef411a81db034a044c5e28a87173a0e5c4b849c189da2702543c1db073a2a1c4d2c1db173a0e6c0d28113072a2f144b8cb590fe2263a344c8b51346238c4d289a112be25c40c68688977b3e7c0ed4bad83b63e7c5264ba7924a01e44664b9f876a1352202c4050fc52e767d68b2f03b6069429b818b01ea2e7441c85290ca2129c2fd87f919b12e762af883897270f6c1244b8f9f3e1af25c4cdc31a9607bc6f1422b8c1608ac2e885d51fc12e0601e849096f3068c17b85289637201416d497f908a0d6a455c03d04f921ee3c2838c8527068c149475981ee22ac0de453782e63f2228ac33700b1076e7d68b1b19b2076c28a822312da024a28ac5370d7a076e683851510d614dc1168cd9040e076a29bc5150346044c1498cd91696308c29b82f7151514de68381db10f5145666c8b1b02223eb428a8093095a40e4819451599b204444c1835b007a14540cc81131e4612b4611451596f208d466c89830abe0e441ad854d0222145425690388a2b2de466c822d040e076c6568d0b0222260c1ad803d1a0e06ac7d68c23037a005c00c8b7d095e12c41b880e710da25fc12787a7081e0f2c31285370bca14543ac86a11f012df681c811096f3341c7c3886d0346044c1498cd9169640cc61184b70f72076a247c48f14052d162a48f37013e2d125b6c0871ee52da68328e8890a71abc4294b638cd2151410b4b5f8a922d5604f82169697081c5f84a9785b60bf42de483b827a000a41cc83910762a5a5a4c17b042d2cee1ed824c966b08d459a822c967333bc86c847e966b)) (q (ReplayFast.packedGroup 6 0x128c1c784a504660b7c11f84771e9a3ff4508895515120d6c0dc8c59108a04340cf8097066625f204bca03012e1f7a11fc08d03f608e412184a5073a08cc16f838f09462d0c1a480f90016078c1ad8bdf047e28444aa8a89108a04344c5819f068e25f419884ff0b863e840378f2a86630cc4199c8b91a6e22e45828afe8663025c4fc423f8a4214742fd911b047e0bf430580551e420d1a121c0f906620234141822504720ea417982df06920d6c5ef838707120e041978243150603fc0a54243811a0a0c112823907520bd417982df01f207ec0f1850f08f242541218b59092e0ccc358863d01fe18ba198c08d05060bd411282f305be08e407c81fb090611fc3c98cef092e14741d483490016078c1ad833122360e04175856512fa0cce04b82b18862336a121c00b03f614842fd84790d4642541c58277092e18a42c1414b829605240c5423f8bf61a8c17e854a811b0a04046422b89d62ac20cfcfe1087a207c1e34097847e34dc158408d8472023404b823303f60e9c1998b5e812f086c04b80f90a1e2d3c57089d114da0f3c492408d811a03e40fd822b066a28441ad8243033e0e3c0718866866b08ac04680f903f63d341ad8243930606ea115c08d01f22d3a046c097047203e40fd808d090233bc481835b1306336a046c239012e023411982e30c0217ec22c80f9001607ec1ad898305fa2d7c0dd82eb094a090c422810d019a05da046c45903f6143c10d839d072611fc67789c50efa29fc48889cb14f219240c888f101b60dec0464177924a2b845368ae31472190c0bb41c188ce0e9a03bc077038106ee49e8232812f0cd404b823901f207ec0dd826701c608ac0fd848119de290c66d422b83f6401c30085fb0a3a1484071800b085e30f423e8467074e057c1158423148108ae5978c1f0456139a23eccdd0846107c5288a8f055a2522217c1fb200e038c0668459113108fe832823e866b025c11c8333965e260c19984a5078628440de81b9009e014c10d820f150a0cd21e1c4a3094a260c597851d0bf611ec3c9842f0436083c10685c3066b0e341d34333965e0eb410d81b91082137c1d683a3016224dc4dd8cb4847f08fc715419b87520ccc1c483810f59025e19a8097047203e40fd849506b6002c19b898301c600fc13984bb051e0a342c083c3033e066c23e4335812e03e47a6835b066a1256071885c866b0cbc5a783a8812f07ec04b81bb84e6055c25d4097847203e40fd81e3012e099c1a4824f00160d6c4aa8481090612941ce838f046606ec7e68fe920ca0ac65f085d883770b8c19b80e501fe1dac3b1409784ce093c11c80f903f6078c29081bb04ce0d24005835b1306039406f80ff020a025c1ce875d0466451439890310405025e300847f0562025c7d08233165e1dda158c24f135a057c5f09065165e20342ec41bb8016147411c86010a42216c1fc834901f2078c1ad833505d60ac423f8495073a08cc17186a3037633745f081b50d3e1ca421690650b8238da23ec47d075202745e545d99c2a3894719915d1c1915fe31f882285a70b4c4a545338afe436206aca0f13ce277c15780d4862325541d38389172508e611c862105062c7c11c862106220a0a06ac9e7141a03545034311847203e400581fb0622099c01f81a50a5a129c086801f1e06194413c824d09622faa188c2390c420c4407c81fb04e6126c0d280e501be129c30f8651120630f429982330e62260c1ad8a9a8a670e74557449b85420a7c30d816f094d125e12286cb048e0f6c1c5901488cf0e5c1ebcb5f04650f3e2998496878f15947e64311847218840fd83cf062222ec077c3c701dd0f3e1e7823903f60694253861b05420f5c52182d287af290c4a543cf9fce08e214dc84f046508e611c829b05050f1e1e783c707de1dea1e3c3cf07ae3b62176c9fd08b627fa11cc97d163e08e414d81fb05a60c44176849b08d2119c423891919de2c42176c2d303f6401c48a42d385a60f8c1f28eb085a73b041f78eaa84730a6c14183c7053603e40fd8b1f1a320b4c133815702ea3ecc176890312720a9448286251f6e08e433382c70bb10bb658f800b03f6148428e8fc71e82292c5168947120a106c2258b0b126a29ec52382ed2349112e07b840d0c3a112a169c0f9078e346458f829b03f60b4c48189390afa0a843128fb71a721df42ecca81083629ea169c27303c603e41e3824f1a322c7c14d800b03f61794290851d200e292c51682d30836176449a8a7b055a291a2ecc0ff0bb2337a49cca7d12720b1c58e49059b4219746ff813d12210f1e07c800b01de24140aa80c1033203840a98127051a3f841e38579218a015c66f490583f603bc2be894b0536078c5058905117623cc076871b07fd24162be8905049e055c543822f1de2162c1694a0b81de252c14d81fb03c617945058a1311761c6c16984211405284e077857d1296093c0ab82d308422902169cda11cae3bc432e8e710bbe0a1c34e86d305a5282e0fd80ef0afa252c14d8c328bb3260c597840f0c3a17622beccef0b0215f2077cee701de3b6c1e88eec92973af476183e91d59250e4ff846911ed15f6150829f0afa30da228c12708a1126e4828cef0936252c230894293c3002c121829f04062d224e2ca7d145a2c6406a8b028e2744a438949ad8466213c1d4493d96be0ea214dc2810535) (ReplayFast.packedGroup 6 0xea42a48b5f1f4e0e7c7b8810f0d4605bc7e38f4b1e823c8c31f8787175a0b82175c1fb0592044413a82eb0c6a11ee0f184df13f2206423d42eb85c618042fd87f90375055e8b28157017a0bac1648955180e3bec501844b89821f32175c5e5069202f4164815703f6002c4c5844b180e0bac77d8ff5091e3f340bb444b897206f40dd41578466459412780bd0592078c0ab8955090626940e58b710afa18fc74b8e9b22223a2a0abc0bd059225f4171916504e202fc80c81fb02ae03bc3008b390cc615241d44431832a22b21b6cf051cfd066e21089f88307002c0cd835a82ef3a7c74485971d2903561ad838f068d02f60bb89551422069405e82df1f3e18840108763099e0d6487685bd086102f60bb81a512aa2844287800b0c12112c30e849700be0db428e838f0c6a0d5c86281830c46039c7e6847d017e02f407787791df603521b6c60904ea002c0bb8a1112aa18242258623092e017c02e80df22ca00a4781836d1fc2120407789030f9a2b8a24bc11122ca09e60d2838f04f1112e3048177034a2554508874d071e112c24b805f0a3b002c3dd8183821e06040c181c317263bec89a851c8f77039c24080bf22fe3bec28ec01b0f9a280a24bc11122ca09e2225c74d071e05dc0d2860912aa284400582752262459407280df090209e402e836d82561234035823284f325fc08941778ca205dc0d48f9f0c4200843b1871d06b214840108f23001a0b7c2fd81fb043243b43fc8497140627e466e841713f505de29086091fce1ef428e8475071e0db42fd84590896002c0fd87bb019a039460b8279204201743e3889302ed1ef61ac8b7c88971f3c28e8651071e3f9c23a836d0c12148400581fb0f763bec8b2898b0f7a02fc11980e705c6017c3ce844b11151f3e28e838f1fce11d41b68609001607ec3dd91650f7a224c4fc47bd81824514073805f17891eee7f6811100be09e23d6c3db04891dae3f3876a89fb182438e821903f6068c329876305be00842f784978c7a18d427e84968e3b0a04304c2c90c1200848b284bd0c6a1c723cfd0530041182614182330042182416481fb099e148c4aa879f20f63ce40bc817b04ce2c3438e479f899e3c8c3bdc011007a3092304c2c90ca2008426790391e4609cc008877b203218223bdc77b0042133c81c82c90bf63c8c01d800d0ca205d43fc8cda8ef7008426790391e4600ec0fd891509fb3ecc7e342c985920eb2170cde104c63b0a164c02105920a441a983a91e6e08ca0c3c29103f613f41a9864902f606040c382a509f641bc40b412989fa0b8409442c9859208ca3bbc421082e2ba23b5c79f1bbd1d8e8b28020859314740fd800b00420ea41a981bb0a923cdc16482830c6a133c8b282731f663f1c8378f411e46003c1b942c9899e459416482828e53012c2a346498c920eb21e7c9831e6e0f3a164cb2f0bf6180435183b50592182c2de471d834a0432358c1a521d9199e2318af48787002c1a983c30751084610881b68c97132478380588c930d4c3dd43fb9c4e0fec714462f8f9e1ef475545d98d9e0e322e3c19d10c9167e17082448b0701341ab891c88f711ec3ec457b89ba15ea2a5cc1b0051137e4a189f88993002c408814e89870f1425d449b92362a6c2318a9e892b2b24438447d9316124440380e6833f15940cf447b9bfe1c74778446782a63f143f94431894613ec291442f996a1fd4241441595c6230c56d408d8bee17f42cd808c87ff05ec0b9814c80df01bc65e43c784be338a076c4090b79006e1e388f301da006a1e7cbdf036e136c027838c878f03b41ff88f287870e34188c099098500963258024845f13ec88d82da823f187c08f41c187b6198a013c61d004d05f631f8cde812f407c7fe402180420ccc04b837b012e05f41a483ad01f3089414140b188461054592409782fa0d240108333099a2e1407c81fb04da055404b8c3d0c42126c0e08a42812f0084136817d01f20a0461e833302aa13340fd80970b3e3ec411784e9129d025e5978333099a002c28e85f70b3617f404b82eb016202b40af82fd0c16307c2e387e3112d05f6010833302fa0c441bdc62105050c4601084cd02fa16942d1851d01f20a0c16f822504321f041d6911b06b505f6010831102f90cce30191328383002c0fd86030bee166c2fe82eb152a0ed40e04311a26608e63018fe682fb008413680f904720a04899800b0bee166c2fe809705d602c41da817d11de337211cc021047244ca11fc897099108e613680f9001617dc2cd85fd05d605d417e835a82fb133400586030b3617f404b89bd07460554175821b0f260cec4254097801607ec2fb859b0bfa06ec046c3b505d500860468331011a08e40be809701f207ec14182df05e6089417a8c3d075a0e9c11f8333070e00845ef83110561008600585210a3a17ec23d84750042112c43482fd02523ecc05e8c148667097c608423f94061f7c21188a7183d05f6199821905ea0bcc16f8097011a03e41bd823f12aa05f447c82b0847f023404b8333044a0dec11c83ad05ea0b7c07c81fb03c60f0c23a8021047e2aba010c8bb0c7a03048a280210d8d0dee4f98a02866b170c5f84333811a0a0a04bc08d012e0cc610c82828487052c086423f848634dc11f42439a4638ac44f8d3c847f2bfc12f8d24812f090c1a4808d047203e40fd81e3073a))))) (q (q (q (ReplayFast.packedGroup 6 0x88c051883f11d632a46708cd510da3fd420386e10bca2432203ccdb107e0714158842f080e1f0a1f9c83f12150ce60d0839321da043482b82a501e612e412487e3093a311203acb3500ea08fe18280ba80c3088c0308990817711fc0be406181f20a041c9839d00c20d24111802103c6068410d80ad001607f479d823f017603fc13680e5031601c4014835b06720cdc1f9433980160d6c49d8cdb09a60ce42bf847f02622eb45208c33084223aa1f9d1451f9a04c41f9423f849e43b40868fb301e608fc1e48b3f04e508fe182847f0c7e08fc411452d801614b22bfc7a901de15fa0e2c00b09a60712364c797107e123c31e84d10b463c8c7e58e008aa711fc24185530fce1ee426785450c0213fc36447e78f2e20fc24781d90c7a003c78e47df90da34e2226cac309d62b020adc38d00e701cc226815a8f3701c40ad85090f351f563f981fc8fa7239c55747b38f66264a3e7cc89138625a20d5c1ab00ae00a23e3c2831306057a3e1ce5b075d1ef6268831a8f7701cc1b8444d889a0dca3d9c4ef1369057e1118bb502be2cd224ec4ad09391d0e0988d3a8bdb085c0af85ed11290ebe50184eb12cd0b161118b2a84f315dc13c42bd857a0b120c2cc1f0e860612162c2c5075d1c7638e8ac68f63266c27789c08f3b462c3c488ea8f0f0acc66d4783888608a23b1c66b131d1d0e3a18d3d04b233e2074c1a10446087c17a80e8813b102404e4743869e33dc12c8d2e81d30f6c0748c488e3b13bc2758ac48e1b002c6fd8fc703a628440d3466b907e2d2c417465b899e28a2315c8f9202a20522c9c5c10b250eee1a78d27077632ca311c62b0c0d0f6e0c583db052d0b3e48b8a24858b0b3c16245af8b5e1fea2c5c58b0ee9167e2cf879c8c1313ec58945f5850208d208ec96b136a26dc4b0811d12e517be4d3899f116a25344d5455d8aba023435e45e381c6120a2aec55d0bc6180c3108281011a13342af82310c1217d42f74609899a12722f7c6ad0a4224f22f1c55f004915762af8557811a14a2173c05d0a59085623588d4837706e426d874311e902f67d98510811b02f40468227004206ec81b84cf04323c8c899800d0076180c0aa8621050244cc30185a5097215d47bd8cdf0c7e3ecc7a041bb811a089c012408d817a06ec2af84cd03f60084119913322ca3c8c01d9057050602341738216837702f42af8608817b157c05e81fb004a44cc51f808d047206ea05ec0bd0aae089c51f82148aaf02f42f1855d0a3e155c59788128bc702f426681fb042a08e42d285fd04660b8c29d820f037502f62af80bc80ef01dc20545c7857628ea2cbd03d02ed02360d5808c852f01c414b457d844626f2108c35713c5013e02782108a0b142c61c42df85be178a109c505042506be0d787b28a4306b43e9451d820e20da27ec61d1009058e1548162856b002c15a44df85be1f52260c177180e3bea03bc179030201da24bc39f028605046a4447b80ce441c33581c688970a340a9440792d223742358964873f373473f813f1af10a4605f8c070a6609120bac1750549009614880250a520bb65da823485d7217c44642c983e221620abcd3b02ad0abe203818a85430ea479b82308523009429485f505420a448b28a3f020e0d6c60389830562257c65481f119b50a8615085ee854b3ecc1ad90ed101d0a8601285f50a5218f414882df034608c413c820917250a46012823484f3092412380c71f8d096e32884750e19084e1098df284971e0c5e48ca2833b0bb44fc418390c6215a012c0250e3a02f2012c0bd226e00920abcffd194615240ce8b54817b009405e8a1112aa060c01086090ec6133c16f852302ae196427d86350ffd08f602e828e830702f45088025030622448b2800b11223e7c13c80fd00ba0a241194183804a02f444880dd01c20664508800b03060b7c10c81b919b201742e380290752026431b4183804a224407081990016060c0a9828d00ba3eb20c1c1fb22ca0374070819904660b8c03586370305067600b81bc833728144f282af13b905de47287c282af067453b40bd804a02f401086090ec6067425e8635021902f60128f4d033202f486782e30bca0d24005825b02ae224407080dd22ca01ac0bb819901ee3e1402e828882ef123c3148176830f017c02e802882af40f444841298c3a216a05ec02521d208ca012c18703f6055c05e8025099e092c4aa852322be0a443b182f50252091c31e8a0313fe066c50181e30f6208f2148c025099e092c8af82911422055c10c80bd06b2192481a8cd88497055c27e8a3e804b092c16489550042061c0fd8157017a143c0d18f6d0c36301c1508efb004a280c0cd89fe804b2ea477d802484970b244aa8021030e07ec0ab82df017a0d240d18f6d0c360a94087818104960baa152c1a305be228c152817b17250bae31e848308f50b260108a3f02ad061e05e82c909fa25540ab8a1105ea0084267852322be1d8c0c38272859309d40ab91650592186c79a42e1913a0d6a164c2e112aa09c413a80bf03f602f400580e50592060e7d68182859309d4072805d05910b865da815685931f1c4d24157817a0b240ab82eb07523bec170865b142209d40fd823316be0b8c2a487eb0f390bae05e82c902ae09d41708a030592112a170c23302ae02f4164811100ba017c290827506920b8c0fd82eb1df6) (q (ReplayFast.packedGroup 6 0x18cc1038e4103fe012c31181e91aee2e9431f86a91e663d84376875300762d6c5158e6e8c4739dc3118e648c7f00bc31f46499eb62e9231fc349174a1aa4376830f06b239ba2a3c3590a8d18ce87a8cfa8c5710ec69d46238c46041c6e58e730c2a35dc735863d027a18ac3198e6e8c570fac3968f450005188e6bb81f11cd5185605786350ab9183603386a50cda1d548a6807f05761b0a302cd2506a234f22fac0350bdb00c46a845cd87020d6a056c0ad0aff154c82943c384063eea056c0ad07861344791803b01790f0e81b80ad9e9a3ed430681fd117a173481c8a55007a12b425790dd06a602b42f183c30bda078410d857e8bdb005c0e68f7b01fe33621e1c00b03a2070a056c03d1e9a25d4056811921ae02fc1e145e38c1a052c78586228b9b0ffc30681fd117a12ac7da8f4d00521444324864f043a1e6a2bfcf370f5512ae30e84aa847b066402f823c8afb00a41d6455380520232261cc6f09851326244848715cd12d604683a6877b43e47f085d10c090b8e874847e8353060443d40ed85e6212204fc47f0866133c01484b50aba06741de855f099a12c42568529075a0e9c0d486210eba157417185290ca6027c2a488490b66311435185e501da041c26487d309a607c4158895e89a720cc3fb44c9987a3ee46ba8854896b00a425a84c18abe2e3c1d644b58abe00a4266802488ff00a435e44338abe10be014823088233c240774407815e076a1dec0290abe08d42af84cf077a157420386210759101e7e0852887e72d7c1d543bd8abe1af487485288177055405d88e2875f0d5c1d643a5894e19541d343a3863a053a1ccc3a507450dc60148234867313fc8d9433790a61e5a182c63500410b16018843320fd0a967898e8b1d2e0f4474d40a59e2a029211fc111034a22aa112c3e1233902c64f488ef077a02c210fc1ad0386077c0ee806b0d4d018e008801900c5028602380a083570cec20741a18abe0eb20cec55f0bea157c0c4c08d0f3d06168b2855c82fb30f40f88c0c81f3157c01040e980a61f2205dc0bb1a9e26fa05dcddf1b1604fc75e40a38c2a1712047c3991319018620084dd0af216f2014cb2f0051016e102810e805302bc03080a314aa00a405180e300c2068405d817d015a023c02d8f85093a0d12047c02901c2037407181a101fe023c0c58123024e06ac87c80290d4e06840c580f90b463d34141821f0cf60b1441f90911f6e03a20bec0bb014606840c4802901ba038407181a101fe023c325849d0372087c14140f984460084855817c817700a405180e300c2068411181850176016c7c283450972130451a40bb80c200a405180e101ba061405681a1044603fc04786a70316048c09384c9035602ec07c821f0c420bd433d819d067a0894077918b0f6508967f090150d8d0676030879c830b028c0d080ad030a06267d681db0436200c66c41858052038c07080dd01fe023c0d0864b0d4e431c03081a104460a0c10f862105ea10440c28a3511de22e20afc4b70371042e86b8be2811f22a40a5406182160684047806120723eb40ed84ad0436135466c4061811e0182085c08f00520684085408f8052028c06e80e101fe038c1ce81a102be0d4c8b29039206e12bc25884b5011e1a9c0c5814b180e049c32583cb081205f440e883f10da1f7c45c819c82fb086c3ea415f8052028c06e80e101fe0e740d0835b017602b4353818b0296048c26481ab066e03e410f80e90cf6462a07cc02901e7038c14140bb8052038c07c40a3944200a2049c0f3114902466f990270cf500a659780af005101d62eb86510c0d00a601481db0052016c10d81b719b101868198cd8805302bc014807503421d1c18b84ad1846414c0308223105e1ec203ac029034201d41408091015a2e02048c07505020e4c1ce80610052068411190ed021a3ecc07980f5043e0bd40db862b01d21b242a987b9058a14a401384fa80eb00a41a9839d00c2088c056828300ea459404885cd07e502460d080ff007a08b481c84b50962062c111851d01222cd4051812b0c5a31ba03ac0ad00520e4c1ce80610342088c8768fb300ea173404984ad096e12e44b68f230fc6003c1b883050c7e11fc0c487de80eb00a405681a100c20e74141822d21da088c051807501d1028e111815f0a52120c335886d0bd901d632d866a80c3089401481a100c205e43a380611f6605ec01481a106a6459481c84ad043606e428e81fc80c30a0c01481a1044602b4795818b01e603d407f821b036e26441ce839300c2134459f8f23001e02ec1828f3b197a07f2030c393073a088c13983c900c2133c0fd857d1e461c34007877b0cc632f44aa8601060a05f2030c3c903fa3cec11f4029815e00a40304071a1de1bec8a1406184462642015c2fd068900a61c9839d00c20684111835b00560a044c180ad045a01d407f818b005214a45b1815f095e01c420381de8053037c0728281045a07fc0a3835b1306028c0388029066e19ac074c86d11d5028e13684d304ce0a04116835b1306278441f87c70bc617b45438cda80eb08b40ff814706b643b40868fb3054a00fc07980f50972136401487e300e900ae1c9839d00c20684111833901fe262c05684910316003c0158283043e0bd481980e901461abc162918b05620eba051d033043e0684051867b080f04c405d40a3a066) (ReplayFast.packedGroup 6 0x67a0a5cb2f029511f6597847c83832cbc0e0422f965e08ba19acb2f06691fde59787f6816b2cbc05a42cf965e0b3a3facb2f0fe921be5978b9e90d32cbc5484867965e2a5a432cb2f145d140e59785028a0f2cbc2834863965e21ba28ecb2f0a39182e597860a85732cbc15c480b965e202a3ebcb2f0fad200e59788028f832cbc3e047c5965e1f12029cb2f00a51f2e59787ca8ae72cbc2b94041965e010217ecb2f05f9169e59785a68b632cbc2d846cb965e1b2a27dcb2f09f51b1e59786c68d472cbc351467b965e19ea331cb2f0cc518de59786368c532cbc3144595965e16522b2cb2f0ac914ee597853a89cf2cbc2734493965e124a248cb2f0921217e5978f2a891b2cbc24643e1965e0f820fccb2f03f10126597804885b72cbc16d418b965e062a42ec20918811266107849890b722bc4978923129a24aa42cc26b1e3520ce1f8883290af2cbc80a856490ab2cbc38f81e090a7003c79842b780723c6a047c2b711c62284047484b8a0200a4046852a831f06340c7866c908f166c2ce81a68f6b2cbc0cc87b4908b25844b2846908b6238c4c3896290830e04607435580760d522ecd11f0bb11aee1f483eb06090a3e0cc828e8c2b07dc7cb42d584ba00cc16a42ff965e0bfa2d0cd110696343a2c4ccc503da43746ec41ed8c2a378c0f681f51a9507b66628db11ff607b46ed834d0d7618546f18037061e1b94832824f097212b426b82f91b8613dc3c785e5223a16242d083048d7733147ec8db083db33146d886151bc613845ef8357086227d48a981ff1bba0ddc6e181ed0d7520de0f48b5a822b045434b483387de0c12418c09f0ffd18566e68cc50c2a1b02417c0291f71207e40f81f103ea3b1240fcd2d1b55077659781dc90372e9c4d0421b84360e9a3dfc1350f7d205e4138430902b17e42ff83b49027194c17982070f250d7e033835e85bf0b7c053481193b63f0a407c1f709ea01a47cb908d172d203604d84ba900f00a453286fb09251f6e3ec87db10320fc477841218242112485f8f0c900b2514468462f815e0d24532862e8fff13fc7a347fb805215723fcc909120d08460578f5504210d5602683551ec107b62878b8903da07dc6a347d191f63c8c007801114b118c61e991468beb128c2ff84828aff15641d644fd8c5a13f203dc07b0fa10f0e005857e835b06b41e140e98c6203a2167c171059d175632885d48a8f02bc2a3443186ae17d20d4c62d035106ae2dd81aa852f02646c740c7818e0a5a0cbc197005210c2325c1990c951476082851c8fef06b461047f589a2206a27ec63109f91016005844a859f0604202419b859e066a2eac5d5227d1fae2e588de83bb1c7c0ee47e78016066422547df807a3c621ecc3d919951f560fd8497813e28a21cfc497073e360409e8dd28f67154c28f89908eb300a40d046c18abe2642342c40d081613741a145ed90621b02069c97503f9002618786ef0d0a0b1400480d2860b334c6df90f50faa37c43ac85ed060a381c6a8830f0dca3ccc3d947599c061f541a88df08bdb1f542f68df08beb0e045fb43058052334c2fa83050eb235441d687590faa37c42fa85291e9a1f7c7dc43058bea0c14046817704ea17d451a47e3815e02323ead0dd19a51f0e79487530f6313b47bf45f599a617d40258dbe8beb17d46fa87d506b217d46fa87c30fa917d6111854d208236fc6f88bbd22a61ec46e28e070bea1f7e1a88e028fab37c41a683211bae36fc02587c90faa1eac080840f1aa237c45d886ef0d42088c2af8e071f02093c00e47d59b7e012c3ac821d036d1f1e04f85268f6313843ac9055040e37146a881e70abe1ec23e1c03b1ec11d663ac87c28f57088487a4759861202bc3ac8e070aba375a3acc7ab1bae0d5c0578349178e01740848e0320ca36fc3ac87c7073621b23e3c24f046208d4106820f05ea106431e47c386b237c23dcc2ad045917d627b8d510bea07bc5e747b3840e07fc5d28dc48f5707cc6f247a989fe10ec5d09169003e0f2c36384b10c02156c5f5471599d61c541c6862522c51e7e7cf83ac8f3b00a41194287850e25623bdd083043207823a3cc2b0469179e5f48e831cfe179c74044b5896a08c21afc03106bd1d0601483a68e7720740a6470d83321c1e7fc81990016144487081871f651b265538a5b058227aa357c00b03f209f2050c0290a6e01b40504291824a0a4414f42af855e0b6a352cd0d04b233c2339ca5710f9106620c88488cb7196c0fa81f31ab1196e71781f11ac918660f8825120c9173e27f87b88aff04b47e34463904e09c21e2c02907960f147f0806321d90bae312861d10e50ab61498230814f24542e782eb055a2904053839b065b13bc52d40a78b9e0bac15680a685d729044708a2305d6290401488bf043a0cb44e34141828219721d8c57f00410b6616c84630761173e30c8029115d0ec62e784870761186648a892f05d6243c10e88ed065b021c2f840a79482029c48a428b8c8a0a2a053cc330c8a088c460865b12620bac28f890f0322288c10e89c9010e029c535839114b60a2e2129062814f021c32281910a72029c0a181fd0e760cb2053c539010e191416c8485014e46ec339867705161c1c3a08619128231f42d58321218a29ba336c0291181196e32d90f1121d196e1638b748c7f0a1488f4633827a238a311ce1919f6))) (q (q (ReplayFast.packedGroup 6 0x2e6c168909c86f710141bd91a317dd101663c8265194a18d4632834d200a1bc4372830b080a321c84e8b9a880b0994652863518ca32741328ca507c60f44202437b84ca32941bd8c8716d602bc0468830880b32443d48ca087774014797908086f70dec5cd43a39ea642021bdc349213a31941a98c79200a1bd437f836285cf121c2428af085cb122c2428ad2858300c4187426596d602bc5b58b9b03ea0b046328c4b04ca1a7c3768bb105a30d4464e42c186b21ca45f742658e5a30c40838304847b0e4c046420580be017410287ae829b049c0cc80f710be0cd41c4871480a3003400b82e6803b00740cc805101c61c1a028c01d03321c1c11e801d00a200a41cd8f4d0aae06640fe80dd01c205340a481630016099410280530b4625dc7184265873600a438f80ff048508f60cc8051005200741cd8f4d0aae07f406e80e1029a05240b18265047a08cc7cf80ff0fee0d6a132c39b0052041c121cf9f0465058e005806b039a058a11ec199003a0144014839b1e9a155c0fe814d0292038479184ad047a12c42578f1d03c604d411982e51f3e03fc6038855050a33844bb862304a20b4465486d30d3a3e0211ec20709a905360708199080a007402e819902a60dec7d64051805200741cd8ab700a2038406e814d029601ac014801d073608c20a6c05101f303fc07e81da81af01440718f4d0b45016e11e919080a31c3400ecf4d033200a402880d7020e007407c805b0502018c1b886550ab2198c1398b73104e0ffc39d8fd90e8d016e07c805101ae041c02d847704863d34014814d0caa156403186c70b2a168c622414d80a2035c00e80f9020e016c23b82431e9a0664014837100c608c432c86e1048a09942d98c4481f3014406b810710e9007606b824301f201440cc80d7020e016c23b82431e9a0b0425f83c516e612ec3e9805101ae041c02d819908ee0b0425f83c5003a07f40e7814d001a04041ca86550d0a1b3a160c19900a207f406b8101020e40ac42a821d1321007606b824301f2016c02880290332124c5328f61008e035c083902b020211dc7a681fd1a760a9400e82c116e61c2442a42c183fa09cc063821d0e8100760cc805101ae0404083802900b640ac5328f61008e124c0fe84771a760a94038804b100e090c7a685a309761d0432a82270ab2106400e863d1406282420e8888854b3cdc2ec40d780a2066406b8181008e043c0708f6081af0664028805b01ae026443b4121869e379a06bc00b001a005c07a814b0f5d016e1218051033200a400584a7237a0e9430f82c100b6003400b804d0f5e43bc09082a50fa5016e028819900520e94160805b01ae026600580e101fa1ed202dc19900160604023809900b50b06028810702a9090e85a80518332014412182c114aa464c7d983a3095a202a160c0511e9a0b0458f83ba8583066402884a70c3600a41d28243070241343108f4d163e2a9c52d86c9153e25dc54d84610989090e0288243029d0a561778c1e84870144877819900520e94253861f0c3646f4310800b01ba0384188838d02422d9c69d8f0f049607f411a412181c2002c06e8311071a06648a28121052e058e0e1818a80a311dc1218477033222642db816300a2049416085a1052a0bbe1a882ee8b43038c0cc8477113216dc0b18051024a0b047a683bb8b461712177c34f1a3d01460b185b700a20b947a680bd01c629541dd88a105dd0eee05e8a5502c616dc23b8f4d0332044c07a84a310d22542177c19b0b410b06307831722ea12b440583ba82c7058c2db805108ee11647a680290e3222141778417157a23244f78ab503260b043f542ef94062b0c4658acb0582064c32082ef20d620220b1c05108ee11647a6802915662aa44638aab0326172c5588163146621d40718885112e27b20b1cf4d156611dc55585cb00a200a446381930c82286c0b189ed0e33038c05e45b7817a16dc02882e50052038c00e45b79e9a066405e80e3029229542db880b1dd217164bb86048b6f02f452a8c1e852b464407a84a308ee3d3443a886880a311dc0cc889d00a2464c44c8295062a34ca14acf4d08ee22743b1805123260a540cc88991f6616dc25d8a6c8b6f209c4058c1e852b297452f8a6914c2285c14a85b70e321dbc2e28a6680a322746838477113e0144450489f94aa22743b18c1f14b51d8e23b80290016090c7cf80bd01fe03740708a550296228418883a7044e157c60f8762913b227444f8f9e9143066400580ff01ba03840a4814b06220d060208340913f11dc1218029001602f407f80dd01c2052c18883a7044e157c3358fa89133451482b86288487066444c805181ee002c0cc919104860374070814900a20c4405a868509723f8244eca6d14ea108c52d489981ee102c20785b9078905d61c7835702e9225e16088de860703dc20583030719225607b81a507020e14038818a87b334d418283d9199d0f5e2af83a703f60f5c446c2270f3d1b3e81589b30d9e12dc28485bd05b5201e59788068f6f2cbc3db488b965e2cea3d4cb2f0f510abe59782ae8d5f2cbc35747a1965e1e8238fcb2f0e3d00ae597802a88332cbc20c4225965e0892048cb2f012121ee5978b1a90e32cbc5c04243965e090a3d6cb2f0f591826597860889ab2cbc26a484d965e21321edcb2f07b5092e597824a83772cbc0dd419f965e) (ReplayFast.packedGroup 6 0x9941ac811506da0dec00183bb07a629541f783e9192a022c1ee8c7287d304541ac83e904c90fd63508cb887df320c5d983e988de101465c43d38fa242d45a943bb86f6000c85a831516ad0dee1dd811506f50eee08a836d18a60ede245848915b62254566437b890a2b7a1b6c11504ca0d6424583650e021cd4237800306da317c243848515ba2b7c23a8ae50bd230d21b6c48b06ca1c0479487530e4e1c1435084f50912121452a81f519723e043688517177616342768426822b000c132836d022a0dec8608a5518bd04561ac800304ca0edc1e9811514aa03041f48c5322460eec513857921890fa624584f506ca3ca43a98615186904561e9811507da2eac85a90ea822b122c62d8a550fa22eec63f811519710f4e1f483f5177603041e980310612122c1f784a3085a1b4463f843b22d21b1a216c5e9187d0fbe2458487090a2bc48b68c7f06ca1c1433886d1221a179489743d383ee30fa1dbc3b707a600c41f4902d19150ede52a8315076e0fb464543d398b60f4c62b43e58912121457443b7862a2eda1b6c26500060f941f790bd14aa316a1acc001193200041ac8c63000609941db836d18ee0f762448485069e17043d29004876f000413283ed14aa2f0a1b6c00106b2318c1aa8b6486b300041b640038002000c1ac8c6306db00c464c836d04c90d6600083dc80070d24132848b09121214001835306b22d7421684730b82109c39087250de23ca4399900506ca11bc1db447388e61bdc24484850b824014213901b18d911ce24484850f4510b61e98b5707ca122c5a68b61200a1f4437a917316a50ede63487d118e5000e1a48265076e00c4001830f06da414437243b784ca0d242448485168e0d5c6278c5b200a17041db43dd86b22d921ddc38122da298c89143b78dee1c9c216435f87460c3a130c48500d20e3c56f406989162b32001c0030692427403482650916121c1f4837b18fe10ec1c08ad080d3099484e80310002122c243830d04c21bac64c8c7f0e6a11bc1c08c9508762b42001c34904ca00c481f836d19150006132800100d2000c1af83b70aba2dea1dbc48b090a0e741c98b0306cf0fa45c8435f86be00041b383b709fe1f1a1dbc48b090a0e441cd8ad286cf0994034800300020d2484e803118760d9c18686ef0d42177a1b3c26500d2000c1f48c7e80d3133c000834906be09941a980690ffe0eda034c353099e0d242458487091212141dd8c71170e01a42e083dd084e1c843918f290ece42041b38bfd0952212c2f2859287bb0fb48b28bae8777401437b86f50de21c9c37f874f21020f7426b83ba87bb2ffc2af84968777133c24484850b82109c27883ed0a9a45943348ba2876f12242428c6918fe170480286f70e4e109c1f691651765000e62d800104ca122c2e08003071e2b5a001c48515f10006262905304ca0004001837b08c22e4424484850b820d44213915906150dee1f491128007121c2428b8318b6317c1f283630e021cd42388143186900061af826520a6131404f800308e614a41db85550f960f740008b831756316c26a837b07a6315c2b28fcd0b7614841dd44d5869e316a1bdc37b07770eec5fc437b805214047dc837b0a5500061ee809f09aa2e441f4834b000242042d08b768003122c24486fd1e521bcc3728001065113561a6909c87bb313c6388b8707d211821dbc35f0a52027c2aa84c50006414c1328567033e0f7462d8c5707a60edc38886ff210216845fc43dd86be14a404f855504ca414c00184c50ace067c3e584dd07ba2e445c68da5076e135438885e50dfe1fa4840852116ed159e5d583dd16dd14a62ad86010a5115562aa854489ab09941f48567076e1c3c3b2859287bb027c23083dd07d2322c5dd855f0a521514300819e898b11cc1328b8b20a6314c0188c7f06db0fa41304003a0a611cc1af82650b2a00b40018c5307ea31fc130c489090a0db2001c26520a60d7c2ca84c509aa165426280030d3a16ca001c595098a1a0461a813d04c2000a2d9c5df186916862af86688b33121c24290008b2b2e0c1fa80350b2a1bac1868351172116562af875b07ea14a42f28b7f04c216642e08b9089ab0fb462d44c587ea1182239c35f106111861b18f5d17710e8e32f900486db0d44599830c86bf00a404681e304ca07ec829835f16ee2e0c5bf855f04be13141d38b910d2e0fa479490a121020d2c5c58381170d0d7e014808d20a60d7c2af802118310d7e132802906be023482985df0d2e1c3c79481fb06da316c23083b70745118679483dd07472ffc64590810f5231fa1b6c02f03f60e8c1e983e906d90e8e2ef86970e1e097c01781fb03c60edc1b6835121410db623087a918ad0d7e046826506be414c0fd836d170600bc230436d83c607ec2af802106da0fbc60c825f17a50db61d18b9486bf02340f1826520a6157c1d3802107020d7c1b68c5f18e611cc850834b192911ce1f48c9486bf0d7c1f283ef18b50d7e2af802103f6078c1af8c1902862e0c5c3825f21420d2c5c8435f88e630d45bf835f17e911ce24384850bd611cc39b86a1098b097c2ef8f1f170510163508736874700bc2308405190630041d18c4288c32fe46298c3507470e8c7be4405a1a20fbc3728bd31e52097c1b18c3a86f7121c2428f4d123e2c52168c55f0fa909965b58265194a0dec643863518ca)) (q (ReplayFast.packedGroup 6 0x450a05ac485154202d4032800315be2be42118bbb027a30fa05cc43d080217d416d40b5816a1214495406f800604fc0378c72816b0b9424282e7024e0f9456f806f06f601940168baf07d631c204bc56105b502561f58c7e80cb000403285751f9a02e405a8097091612145698adf012a411c069903b123e05e40bd814d071a045420082de829b15d47e6862d070e103a08ac17b09161214569838d065e2a8457c8423187d034e05a84850172025c04a9047147a2b7c06680010b0a185c0b381610c262bec08a800100ca15d405a848510c2122c56980c11f9a02e409380d2812b000403285751f9a030405a848b090a2b4c43080b9087e025424180d38f8a0384188409580ca02e421e843f016a1214430848b15a6030400085751f9a025c00186030bfe247c88c82db033e0b3c1c68297012a3c440b981f9185a10e43a489a72156034a032c0b9016a025c0668003000212141f28adf0356053430185f908ae05e4242848b15a6102c57c832f00ca2a820a6c0cd012e02d405c848515be06ac2458ad307ca329c24185dd029906ae82e8485147a00042c2861702ce0584309867d08a22bec08ac359125502e605a8487090a2c5405a8485090e1224591800121f22ca42458b09012e000c8a1832f1e222afc2118c7f1916304c1b18f27017102d62458487016a2b4405a801d034a033400085850c2e122c0b381610c261d744918acd15b2164434882bb13ee28dc135917e816b04541c78097003a0694000875d0422446411e80c10b4603dc0d5800b04da039418180b5067a04aa11ec00b22863edc2d1833d0c4a039446b4211819a00042c2861702ce0584309848921322b6c8c38aef20ba171c3484115871e0e540d280970006000487c84c91f6e18742538333090e2b7454f8af300cb108c0324097854e045404b8381072a0e3c24490ef153a2bac2748aec812f045404b8211019a000411e826d067209545e8917f06be0d8440b8bc486c3033404b8115067209545e8821122fe0d7c15390ee86bf00042c286170916059c0b0861309122c044998b0706b2291219cc48b090e34ec41f81fd135d08f608a82a7047a0002157c01d131508f67f385a2822b121408a848b15a504561c08385005a0c24000811521f21124242848d0b9a0a5455041158702450c1f24097800213fc15784cd012e15d47e690f9088e002c09486092189025e00084ff055e0a9c04b8115072208f419c42af899a17f42ad8522822b0004153809707060abc1f284ff099a04542fb83138016182a04bc4ff099a025c3f742af89fe0004266802d06120e541cb918d0672008400586510bee1f040d383b507ad0a9e000912b054e0e04157831300de31c2189c02d076e0f440378c6c855f12242428ae9054e0e04000912b22850a9e0668211000244ac153914306250a9e18984410f060b9425284a3054e294c8b482ae854f00043c18f3b08820a9c2c286170916059c0b0861308ee11d45668923146e2b641acc2bb0d210c4e2458489159d0846788800080df000c0168031069a0d7a032cc7f07123262016c065005a00041a4917480cb084462f802d0006316c1a78b47189e3074017835918c60c4c037806518a501be27f83810f7601bc3db435986920d641b342118002084463183330422157c6314211805a000c1b08393168e0d2410884d5189d0e4e2a6848b18a60d9427a8f290ea630d40fb851686c300b41b08b4706923d921b3c38918a50d86016800306ce0d8461a438989160d94794875303ea1ec21b3cc5b07020d3c62743618916314c1b287050d4207dc01781b506ce0b34368427f8c06155a016c36118b6000c1b0827f17560e241d183bf07a60e4c1c883dd026a00b4243848515e22bdc23c8afb0aae2b7c63183d50a26315c1b3843b18a50f761b08389000609fc0aa83a287a70b941dfc00304fe0d841c483a30916121c1c7815115a10e8e5d5848b077e0e3c1d18922877f12141d1892a87130e2413f836100062eac48d83a3827a30d21c4c27f090e121400e8abf024e14421bdc3890f890db622c815486c309fc1b0436786c63d0c886436186c2000426890fd1662000c1a9800109a243f45a690050df21a845a081f104ba3e4a1b0d17500010d668d18bda80cb0d8c382867100ca30d2189c1f1186909fe13f8313020e3072189cb4704ff40dc000400380062dbc596810716f502e62b780b9077d045600084cd0abe2faa045c3512005000e0018b95091212145c883e7022a2e0c01a835122b60c32001c0010116000c5c1408b81160fac5c8408b822a2e0c01a8b2d01162e1c132c34d074609fa045cb830b060d5c245848504ca2e640458b8b08620e0426e8b030882128c16d426597222e0c00084850c060d4455684a31099000e87f8b2c8003000c0008115a1ba2cb2000c00300022e0a045d17106c10006132800300022e645bf85e9090e12140458add15ca095456f408b80060d9c132400384ca04540458031205a11840018c7b090a0edc56f4003822a022c132835908c2000c1bd831306da2ecc54d8c7f08c20d2c5a98c6900720eee0578a64862700c418986eb0e6a11bc37786a10bbe310a1bdc26506b204541bd808a86db121c1b6437b80620c4c1fa86ee86db10ec56e408b87760dec1b6811506b2000c13283d314aa022c5df846f0e6e1a842ef85888117) (ReplayFast.packedGroup 6 0x16002807d056e3a247af800503c60e9c12a8e9d00860c3c27a86ef0f1e19c45b48d7f1cfa0b348864043800a0adc74480431ebe0c3c37487550dca0be40f18d07184e3a4c03e83a71e760d5c7248e9109ee1b0c26b85510a9e1a4c0348ad701b620144eb8795043229d203ec38f1321010e7af830f0dd21d540f18aa316b63dfc7248e93071e3cea002cd07075a0a7c74e83af1d22135c18c90fd1d120ea41bb87f103c62da45d886e50dce1ba437886610eaa0cac193800500860ae42758af917621bbc338803703c635fc73e82c500fa050c21b42b991a22bdc27885af0a350ade683831921f90a9e03186b48543157c132905280d316b42e485870c7601a45f9429f811a02bc68342298dc608a41b7888f0a1a062a064c0c91e2d0a3e1228533049109fe32182d8800f093c0034277911609ca135c25d04be0c120f4c1e917b909962a983530b9e095401482a084c341742008c2884ab0e74046855f046a188413f80248377200c09381ba849b021c0548ff306f908f611a81cf0465026604c828e83f319fc5ad40b7816e373c86e8cc2816f02dc6ea823d198502de6a480b7198637340fb8031049a2ec483286e91b5e093c0bb860d1b82081c0fc9054849b0e7c0aa8210847b36bc2af823d048e37046a481e71215091e01482070f7108f63f186c0816f0d446e84027a12202dc01342158bf217fc16d4211930a088c10a8211125e13bc11e891a842b2614497839b09de246a108c985042a249c497841d0836084210ac215044b246c277892e842b089410a423d8722216a112c985047a068c11382251f0908564978215121d08f64c28ff5044e238c1109055047a355c0fa855f1c4508f6113822591c60a040d888f6842b191c01488af03260bc436f8f49042a24ac8c090e4842b00a44578225072a08544914225925a00a4457821512460e3c274891a843f072c11a4215811217c4497421192560e6c48d4209882a1ddc576841315f10816102802903f628fc35e420583f63b5a0d7c029147e08d2095c12b1fa234841f58d328257331c66683d11995005600a8fd902562ed441382748257068c00a810f03021e347ec84b902f208844248219040e04ac24781b110d904ae24e879114060bdc14f87cd15160b5c47e4015809606bc00a82110255005602580391ec2041c07e81a30052002c00a8209040906be02580390346002c225804b036e012c01c81070346002c0d7820d057106be01c801f01ce041c0d78bb508c63f620d7c04b00723d8408380fd034600a40058859017e06bc15b87a10e3e2ed47b58f6d0526187430d8455079611742068183040608c443681ff1de23b8c75e8da11cae30142ef4211809608340db42098e3e0ab4101c08d03f904ae01c800b09be12345da812b090107e640a8ee8815700a400580f71f0a3edc087804d1eaa02aa052c0a518f907b6331827283b33fcc4a041bd86a235ea0d5ccbb03e632ba0b9cb1719b105b6023838c82d7179c4b44167915e08544674161916625944a98195084a2db463e41518b02127a0a6cb45046102ee3cb80ba828f08240ec40198aee00642ce82471e2221d200cd0d507fe12f4353857721aa09340088019051d04fe1c3833e81af17dc2fe80b705b616c406b84cd0a89035e2fb80b70b623d34014808d075902de3018b1f016d02e601482ec816f15c426685a4816b07fc0a38202812b03fc1444001800205b2045c0010e9501a6000869480cb236c42240538b36167413b404983321c7c10f402d80a606f2015c8190fb21f6c4198dfe800f106431e4003834643b2000c02d00ca0254045800100062eec1ef82648007000404a808b000600b4018848b090e12241e8834b00560ee40038675065100ae016809501160d2c00083d1000600c47e94001812a022c000802b009202d4252806900ca00b45db8c8b07d6099204ac02b009202d425284a300ca00b418483810f06110402082fd02ea1f5a045c0010056012405a84a500d20194001802d00622ebc6388c6d07d6022a034c43b14a60892024c02d00ca01a45dd8095009201be1a88a9a80d302d40348395072e01ba034c04900d101be04a80b500560e9c1c090ef016a019424484c902a201bc493409584c20126016809507e2012464a4095809201945dd404980ca02dc016402b80ca00b40158049012a02de1f583e3177d0256001809506c63ca43729121005902560158065005a000c243848519062ecc04a813f08e21cd43759120809331fc015800306c61c0439a8065005a000c64a8bbb07e21662015c065005a000c06b814d177631fc1b187010ea200ac64583df016d00ae00183631e521b9421e843f016a01945dd81510946129401680010e062d741a4834d009231c40158583017105360168003029a0d8c79486e517c9053605a80d708ea01940a88459000600042c28617091605840b58613176602544928acd15ca04f41cb85f3119a47343c041158352043a06bc0d7090e2b7206bc0b50002121c08a80d712510256032802d012a2eca08ac13509020194016811503da000c00085e50c0605345e181f702cd045601681150005059e0328003005a00c42458bb319a22f0a0a6c0650006122c03c814d027a2ecc3688bc2829b122c62386d11875045609e83eb187d02d6245848515a602d41c88af7090a13ac57c40d3865e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c1838018813b006400980658052080a009c01901ba038400e81990052002c032816302f20a3410e809d00ba004c1d4409d80ca0064014801d043a0eb2032c199004e019401280e3003a00a42338153047a049c04e81070a120e840bf819b1a3102760718199004e119c0328029047a14241d09105004a12fc5d481530192049c25780e10fce007477d85411f5a017479280ef104501962808466804f00a400c8027011a00740d0405982c6200a013c0e30506002c06e80e10292066400c81fd004e07540e1818b0622058c05040278052006407180dd0332052407081fd02c608cc012801d12ea18dc17f87c5178202b42d18d070b2e123a012c0e3004e0a0c0124057878e336a013c0dd01c2049401280270032074c071801d0332089c14881d100ae0a64085877a80af002c17f8311020e0a8c47c901505ea167a012c0270032049406e80e1033200947b68f030d5d012601483a8804f006409280dd01c2038c0cc806b22de1de42ed8848804b006401482330abe07f400c812501ba03840cc81d10d5d006606e80e101f2012400c86a700d6061200cc0f9033203740708019031601ac02481848033006407185a30092052401290c71df620e40b540198092009407c80e301ba038400e81990052002c874822d046a01ac14480190c9e062c0a58017024e0ef4013820b0e8e20fc0258cfd00ca3422024c02501e60164024812505c5012607982f5033201647688107004a03e407180dd01c20074005809d0f6a052c2f19185077a009c5fd849d0fea3edc024883f03e2015c3568295132a265c4b78999133a1e2c4c9409d81c6431c0cc8107004a0374070817b00d6200c217854d00da04d441f895f056240dc5f08ce1195207e466a405981e60bd4083802501f2038c06e80e1019a06642d1805902f601ac4018091051e20fc14882b7050e0c12048c17b0426167c048405981e6038c2d182f5004a03e406e801d03320bfc1fe814b024e431c02c8b4b037620fc1078fab056e1b1c38d8ef10812123a02cc2ff024e03e40a580e30b46041c012801d00b220fc7d582b71a81016608380f901c200a400587b500b203cc0cc83fd05fe049c09182f501ba0074024867b164e12fc28482210d8e219c04e809581f60eaa012c02501f2037407085010091009607c80dd01c2002c012847f05ea047406b855f085e01ac04a82ff0296009c08f84fb0e62015c0ad81e0823b009423f817d01c60a4417a80dd051e041c06681990ae60adc08e8305066e08840dd8287856238c41438cd4866f038c2b980f901ba0384217852500d60bfc0a580c922ca03ba012c029004a13020c2c2ad045905f60c2817d004b00a435e80e3005228fc2df8573004906160be8183805206120bec0e118aa11fc10d8433020e03e406e80e1003a088403582ff029605f409381830fa6113422d871c866700742be401381ba0384005831100261ed2193c53f0e610a2e2c08272825f065414540e981d204ba0a1c3d10285062628f818881f703ec28a414782f2200a039c50300e503160628326827f136409f406d80da051a057c0af1ad90b1611182c4834f141c0d3432f9e1e192a195c1e3066d0246048818a82b705ec0ad412f825e21ba194c13d1aad0c9e20187fd19090c1631190c706090c7629a90cb02ca14c439e40db81b63eb2105c20b03be174c16d43198abe0062172c21105ca199c5724085810a391a00cd0d70032221a187c30f21ba0e6c4b8430fa1ba336468381db0412087458b41f19356269c4d1841b19b906ae0d581f503e2346a181c38107321e0c22084a5094601043eb42ed800a0fac05b42e78fda366a125c24b1a7607f2172c46d08ca2b72171ce8f1e223f2a00dc01b039607f216fc6650d990b660578062859f215c1e542c998ea0f82162c53f0a7a31d215dc1e5040a20e20f2c2c91ad207946bc42b99352088c45a42b78f9e300a156c02905590ad679d850b066901be083858921ba38ac71283eb00dd0a7e1398282845f1c7c0fe40618c5a01841c6421b80523e7c14983ac82db01340b641e18052078425a821912da3f620f0c653043612bc27d822f0f92442c0f0422f896a08640ed421b896a086429384cf03c23e7c1d441e18aba0e9a0ded0991a29050e1a5842a820b08640f0820281b7017402f812c813f03fc08281dc806f1ecc2af80370c060b8c04f80291f721f846bc899d12420b0c3cf8a66813f180c2af8407004901a60cb8379122500de01b8349000a01a482989f080d3147c2be85fb0c06180417e82b5094a027c2dc8bcd00d1027e28f86010bf61a8c1178387043501a63c28112806f0d2430085fb0c0600dc7a69053013e1fc42aa82fd0d46076c3f8800506922f345fb8401037a0e5c449881a806f157c1a4857c800b341c70f804b0a8e036c68380051c3e02bc0348231040e39240ff8e9d1d1200dc6bf8ba50d523ccc3768753061e13b441b40db9c3e341c18c80691d12001401b80af0ffe091c35e82311d2639246bf8f9f03fe079c27c847b026a0052034c55f000a3d5c034807d931e13bc4d5406984460e441cd80051eae17ba002cd07015e387c002821d21ea341a021c25d016d00160028349074e0c646838349063a3a241bb81e30fe20e0474980431d3a07ec6bf8e491cfa22344c487730e0a0a1433887bf014d010e3e183651afd) (ReplayFast.packedGroup 6 0x54c6928cc707da348a0aad01102aa13847ec4155a022012c3e484bb005643d47ec820d0972130c21f87b682a71aec5eb414f80621f920a5c34906060a52092c4830249052605e805a824b17b466f411f9dba07d4269411d807a0282081c11d01cd02d617982f50e2502b605385888147028c11b40638072041c0148f61009602b45da823507ae02b4014810700723d840258bb5016a08d41198103092605ec0318fb50e6209c40e581c10ca20eb205ac02900722994056810300c63d84025801310b22ed411a80b50bf208cc3a2811f08ea0eb205ac59d0b362ed4014800b046602d439881fb039e42442718846823f018c2498f550265047684c83c904e1042e285854281ff19543a640ef882203bc060802a81f707b414140f383fa08c2073c0130fbd038e01480f301c606240ce855f1656039c1d3896d0462096c0ab8497109d03ce76b855f0761039e12a80e38abe00a41d682650ff5037602b822c81b3087c5af40d780ae3e7a05dcf6705d1016e02d8a9b09de2b8a048c18d1bdd016e0488a6d01ae016c57280bb012229b401480d90cae089c4d080dd149e06c44fc40dd93422b9456f88cd01ba084206cc9d10052233456f8ae1046241cc01090cb0421016e0488a6d00b6089c4be405b812229b40d1802901b208c402d82f681b3024453680d7844225f205dc39b12f90246571897915c600a4466819317b21b7c33c83910121027e009814e8133017402f8098812323347ac8acc80e3004c8c940578abe000c0098227020e0a0402d805700e2024478887bd107e238c2a680e70b46401c04f878712dd027e41f88e3181a30f4159825119c2335466e897b19ea13dc2118b508123088414081b901ae3ba2038c281044e000c02b883f020e016c32b8071050208840018013131606da038c0e70562156403d40578006004c11381a301fe0a040388221013e19ec25f85090b520a8c0bd84908007000c2af883f0abe068c14080570006089c1108091020206aa048d0ab03b9000e02d82270502039c02b80910176089c038805b0cae068c014887d0ab214ec3708fa90eba03dc00183c514ca102a05dc2210502068c014842914ae0e5463a409180ae0a042d18281044e016c0738057034602443c480bb030219ca05dc22700b602443c4828101ce015c11086570346036413c887c812300a4140822700b6039c02b800300c610a4435887c80af0a04113805b034600a402b80bb02023d5403180908177015c113855f0cd5015e140822700b6088432b81a30176039c31e871300ad02ee140822700e2016c32b81a30052124c0bd8559000e039a038c05b0442089c32b8281034600a4007801101c6041c080809100e202ec1ca85591882001c4af40bb81ce21ac3b54071802210a401481a30502089c02d800f0442003407181070202024424e80bb18820d0c3db80e710fa3ea4038886a817700a41ca886b10fa02ea048c2210cae0cac048855f215a20fa048c55f107e207c5938091000e170450140e78efe280a071c2270abe19ac02d8221001a06dc07180ff044e195c0d180290ab233747d4886b072a0e94620868505fe067c37d40e380b60a0432b8011007e089c07185590b3e1fd431e40e3807e08840078a030abe1dfc415883e8177280c0b0895c80b702ec0c180bb0026088414081a30052016c01e839108f9016e11080bb0502089c02d839b0cae15341c8835b0642004c10880e32156027c41f82b9135626844d3899f12ae021c0ca84690e15038e41a83230bda25dc6a040d98cf60dd40ee40bb80b60e6c11082270346157c02890ed036e19ac0f8405b820e040402d87ab00be040408382270736088414081a3005203642d184830bda039c05d80e31032206c6d48da71b1a07cc15b40e38b463c8c71f84af056e077441f40d980be0404083828101c6039c0d18657044e08841cd805d00be0c8c85581dd107e0f0c06c895f10fa269c21089a081cf0c7c3fd40e38502280c11380e281af088432b81a30f56051c06b879281c706c44d5409780520eb42bf809681c3004c35a40d981b21b2a06ec46b0639036e3f1805d020603f4117888081b3091416287ac81af004c8c840c98a120a7205ec495164102b60098029054d028605f801301cd027600580da812b0b24167408d80261c32042cb5f085d01460058050806713bc0198281003a29d472a8af880670a040468033083e10941408a810efa1164041c01302a900ce00e8af9003a108c53e842300260664014902b049e007409a864711b221fc50f8a490be202141558ef302ca05a4041815d0b1208ec01980d8811b0d2400e886a8043004c386802080b336cc12e8e24804f004c44840258aee222a010c2270665006605e80138052038400c8013044e00940468c550042086a012c029001603740708025062200640098227003a0ea2012c0190026086400c81fd0052002c0708059051a049c0918149004a038c0098027218e0064113801d21ee1fcc83e84bf21563e7404e810705ea0cbc433833d0129027677d85411c41016601280e30026431c00e848d05fe1f1487485a31df6123c68340278032004c06e80e1033207f410c815f13660162009c199004e004c07980a1040e0272050c0290032080c19980f30032004c0138199043a027687a8c2e80270274009801d005202841f982328143)) (q (ReplayFast.packedGroup 6 0x3940dd8f9f003e1e72026c36b1e6e082a020c02b034a03940dd8a550082180c0c940419782086c0d2811301f207f40e6879c8057069401c81bd020e02ac07e8039034a0074015874d0e82013403183bb02f60102026c1071f3d0106240813108860a940ea402b820e187432886590082431452a87f10055010601c80ae805700a403c4017817a0e3c04d81a50eba005c1a28041095a016c4138317094600aa020c017068a12e4256809b034a1d7418d805b104e128c07740178136186c31c801d0422063c0d28079001a005c02680410a5a045c09880cd014e0bc436f868f028a1164420844f14aa4264169805a817b026c32a87411fd200740d28357017a010409880a719b502f605e8353034a1d741a384b900b6209c07740bd8946026e00e81a50eba1d3402d8127025e0d4c0ab82fd104e178404d80bc82af06943a68127025e0d4c1ab805b003a03540ba8347087e3eb409882af04da02f605380bc825f139c2228340824f06943ae8395071e01e457e8028814b0c3c5e0407994ea0cb403c839b014901e63368a7100f2049c1c88a6b14ea19148d3917a814b13ac539407994e219b452d8a75084a04bc052857d010e272403c8211028f000c01340798cda01e410e8980824f29cc2758a74813f15243ce40998026163c04c809e82472d7c3ce410f9c560fac71240618632018207dc5d70e89039e0b88146806f038c01b40c7849e00b200dc01b0579025e27f8228810707bc0fc4061835e0b2a019c80d0055000e0ca80610066004c2888127003a06bc25e83ff033240ac87083990a7a020c22c800311fe20fc33585611f86056c152835500de03ec8d6879903e61b32030c0130a22048c093801d035e065425e83ff033240ac1cc824f0a9a078c0fe821d049641f406389b3012e09cc279806122ea26e416f805a81b306440c68156807f039401f40698386065c0738068818708c40d740bf840a0792016c187017e038c016855f1df628d205fc5a3047206ba016c1af018602fc12484b901c6069401640c3817e09140d7855f04aa08c43ce80d90e8100b67ec8fad005902fe05f80c3021e038c7f68758821f030c05f85530abe038c08781110346350a118c0e31f3d07b610889ab00f204820d7c55f030e15f20c9c55f2265061e2af81ed0aa6157c07181ae83070ca470d40d581aa01041ad40e78326039a005c00b030d00a6014818282c700a40b141598052056200fc029003d036e00580da81b300a406c40f3805203ca04ac0290129069e00581a6845f002c42342238016152a034c02900d104160148104843f00a463a420b8052090a101c02904790536014814c80a7002c02941fb805221720f8c029100904b6005812c83db00a42ab41e780521d1a0f0c02907490776005823e82cf00a40b34077801601da094c00b02510756014829a83a700a434441d180161e9a0e7c0291ea9070e0148378837b00a424941bb801609f20d0c0291881055e01488b6829f00a446241438052233a090c02911a503b601488ca81cf00a445840e1805222d2060c02911a902a663583510241022e06080e080e701cc687804f0542346a027c0731a1e013c52a91750b12022c68e404f80e6343c05490371e3a1624008804f049e095c8648cf2815301cc68783531a220d2465780291a3a06ec0458259049e0682039ccaf19fa336c0718d1b015233f40718d1b009e336c65780290a9a01cc6739153040e344411982eb05e602d40a38cf304b2095c68e85891a2e103c0a181bc8117098c027407383de13dc28781bf0a9a13b4272802900e6053c68780f303fa07fc35582fb0fba0d4c68840738a9e2cf4076856d0aa215ac04586b90ade34540f78157049e095c039858901ce343a076c5630052153428781bf19e633f466d815701e607f4127820d01da08d20a7c2f90d0e0b02039c4ed0a9e0b040a7875f0c91013e67e8cdb01c6346c0ab81c301c6346c0e8802905d632bc7c0869b0eaa3dfc689804f0ac2156416d82eb01c6186c313807303a608b40e781fc83a70bcc401404f81c6013c07941d181c606aa0e7c5051361070e0ff820719ce1ce4657415799fa336c2a6802901c6346c0278157195d06ee0fa802f036a1a6433084d71a2e34742e084f119b633f42a6804f02af143c67380f303fe1ce2027c20705d608cc17982f5009e136c0ab41a18b120474679419f97da06da08cc11910a209da0ced0ed161d066e2af85d70741065602b82828313015c1494185803a2a6c5528a9d03260bc436f86d50abe105c3ba85850baa221c24d8a31086a2a7a0c1caa7154a231454e8a9b082e162a0bfc02901c6157c5bc823482fb016c2348210815300c40d580a902fe339c5a58bbd02f905fe018830909ee30f45e740a9835626a40fe81bf040e275401488d1010e080435b8679015206340ca8211003a2bda0bec5610ab20c2485b8bcf09ea13dc6898ce7064a34ec10382eb185105ae86e862e82c72be40b188ce82d306548538f5882cb1e5c1a8834f05ce07d4764416393b217c20b0c351110505664628a9914b6273429c8158815702ac1cd90dd072a3e7c11187f118162312055c39b034a0e541d98fe509ba02aa0afc00b038505764c7898113561cac4d3415b840e2cda0abc1470f36062a0aaccad03ce3392021c0431cbd007e00f800f0e62073411a415382aa) (ReplayFast.packedGroup 6 0x874013805700f201a404f814302361b5c7c5808e813f004c1b6865c80d3021c10e802700ae01e403482f10dae3e2c72a808f82862be44e98eaf09de2b4c1c88aa08113009c02b8e5500f1021e043855f0f2d021e013805711d20e6c03e407f818203ac56c4027804e0292023cad3028600ee044803a804f009c108818900f2011c10e800d072202ac03f81630efa12cc0b3816915b101fe0c48027008e02ac0068391043a01fc22c819b014e1794108807903c60d242af854d02c600bc234830b0dd21d5428d8e8080ff01e43be8162808f0624006839101560aec054403f807e0c3c04f8391010e00fe04f808f044e0e541c88003007e2a840238078807f027c1c880030702023c113803f072a003403780b101ee103c8a1862522ea1f447fb85ed00fd01be03c82111caa01ba047c09f07220e54047805702b900fe04f8391011e00fc4c7809f072200fc1c0800d05de027c1ca808f015d00fe04f839107020e14006855f043a15840ca803f03fa26c41928505048221cc89e8222815f015c474409f9e76157c0fe809f011e03844cf808900ae01e42f889aa813f009c79d855f042207f404f839b011e0d744d380e1133e03641268f5912ae19dc11086dd1cc601e204fc00d013d02a64d3807901c205a44cf409f83b63cec183408f8abe20fc0478f3b0722027c0f18003105e13bc0f6409f801a0292047cf3b072200340f184c71951021e0068bc080570504250400d828e00ac01c800d0107016c027c2ed005d003602b814704220034027806f80f22be40a1803b0c8e2ae4043845f02b9013e02b8079028e011e027821080772be42f88142801b011c0a3805700f20e5410e800d0076267c07080890be207b201dc147043a19543a6845900ae01e4108818f010600ac01d82c3011e081c037408f8abe058416b400d828e19543a6845900ae01e4108818f01060e540808109005600ec00682e71fca2fdc3eb8685097210f41e24083842220bc4c7814f058602ea023c39500ae05640a38211028e00ac1ca81a10f6e03742ac8655007600e4006855f03fa1e6c31287c90fae01bc173813d015100ae0c48f6100560e64041853d011e0c9469d80470ac20b642cf917e808f3d84023860f00560e641dd8083011e027c24680af0096093c01787f1016e0bb40c1868a811f3d84023804b011d02be01583991ec2011c041804b0f6e015c047809f8e860c92047c55f03fa079a015c08f072a183c01580d7077605640b582e7015204f4108408f8c1e00ac7b0804701561edc32a874d00960eec16c821d064e023c04f91ad015e20bc0ca824f1ab635148c48d5e815f157c0b5816505ce18cc054409f88ea04c45b9881c811f08747b0804701561edc02582d9064e19543a680d70056027c23a8131011e01ba04fcf61008e1edc43c829e810714f40b6407f869e34aa027d19700b5013600b81a50d622a4a020c0c303c611fa01bc13d0d0619bc49f80d0805f00f46bd804d007a00c401b8e8d008200bc04182471c8a013c123807e810700f470e407f806e3a3472284f71af600bc020842f0a9a020c41b81e90ea63ccc7de82b31cf1019e21781890459013e0ff873909ee019c0ff81c71e661d4c354866f00fe1b0c1668e78809b00f4018803703fa3fec70e403780820b446bd8e45005e019c01b8553018e39e47c9869f0cde01fc6bd81af027a00ac05b4037818e35ec0178f930d3e19bc76b80371d1607ac73c4041817e3a340f98e78807b4374018c03119fe00f41508d0a807b00f466c8041040e00c467f8be71e39010628781fd03b500f6656850f107a343401e80b7173a1cbc34b8f3319b201046728739229a07fc1428bdf1a020bec26b911d0ac615a40cf8cf08083143c41e8cd9007a02dc6868cad040e01cc40785e9027a340c31f82d4807b00c467f803d1a1a01040398cad0a1e20f47c9869d0eb633642f48005006233fc31881db1a0a1afc0b981028083093c05086a4806300c4127804120ca33640f18b4b02a900c6018802d1a1500c6184803119b101061a88004806332b401881f519fe13b4832807304be186412e8d0d19e23c4405b40318a1e32b441e8cff006233948a980730082146c7bb85e51a1a30244219064808333fc3ab86ed18122ec2018c0311ef2020c5ea81e90ea604d412780cf1e6602dc5d2898b03fe06da011c01707360074083838f06b60c840118041009a01ca020c2110082013c0fb809f043207c40578ad51bde273a057c76d1eb207644ea409f935213ac0f6404d8f3a293405381cb00c9010609d80728047041c00b835b1306041c00b818719c1007e2e18335232a062a00bc991003e03fc52a805700f20e5432a801d00560104136809b052a30f402680170046029a04dc14f154a1d8454c404d852a30f40a58559014e0984011c023090101060ca801f8056007c52a8bc0803f0104015801f178a295402d85a312ee181454e8aa5082e3a7a020c1a50056044c29b801f0e822f1400e86510eba3f9c52a8491228a003c02081a9009a085410d809e808321941e08372803f03940158bc5034a007429b81131f5a06ec00f8fe70e9a078430d861f0082114c1728d08808318a40628296803f00ac52a8bc1005606940208a55178a007c3ae9145009b224c02d401f8e8200ac0d280e5037600745e28481009a04fc67681a50056))) (q (q (ReplayFast.packedGroup 6 0x20fc25286511e9a01d4303811f00da032443882ff104900460a48075014d003e0198035008e003c134804d01f62ed402b400f801e0134019400f80b600d40198fe7008e003c4dc80e303c6007c12784751e9a179400883f9161e1b340da869b0eaa146427a8bb5014e02b44148eb4802300d40198fe7008e003c4dc80e303fa078c2cd859d049e11d432885e50022169c0d68215009e1b340da869b0eaa146428d84f3025213ac576404f8b3a17e45878313176a01a2008cfe7001e011c23a84a5033a04aa007c033008e00d47f380e303fa166c2ce8475094a3d3486e8f1d22ea003c008838f026606b40fd818b042a013c25b882c809f45d408280a700e5011e7f3804721ba00d40718033094a194413980751f6a415c0e0404780663f9c23a804700b500d6019803504e9011e14584ba806b00cc2cd8fe70bf23e7c252803501260444028805f04de072402b403580663f9c00f84a5008e014c08a821480673f9c0168475094a19447a6804f0066437482b90ed021a3ecc02a85f921563c7401a887b001e3f2c44d81df107e074a02acfe7094a11d431490dd005a19447da80071406016c0d5802909d61afc03740338092013c7f38475094a19440288033093a01540ba805f00ee01c402d40778bf205441e181d7025a450c0e5815f0316084c43d407180663f9c2528651093a05d4016804f08ea3d34038862d00ee1cfc8a1886305060864036883f00ff240403740779e9a3f9c23a804f0066129424e817509fa01c60168215218a14bc58786cd042201c40678589015a07cc10c81d280e3280c01289fd13f609fc4ee40339fce00b423a86510956181c2e8805b097600cc261840309961ac202acfe71f661294876849d01a9013e328804f00aa45d4855849d09a20e3c03840559fce129402790dd021a43b423a90570c52016c07390dd0051013e328802d010e071402780491fce17e4328838f00aa21ea027cfe70ca200b40278087038a007c23a84a50e7e01241c7805f06ae01fc0e885a700ed021e016849d0956021c7fa90c50676011a043c02d0ca21274303803300b5013e7f38475094a415c8768629009e127425d805a809f3f9c252810d01ea43b423a90570c523ecc06a8345052a000c095822a806b060452b4009806a0d24004400580b60014127802f030e0d2441c9064800b013c01c802f000a0f441a480a1011635f473086191cf502160f1803a8007000c55140638006018a03fc003012901c600181a680df000c4d440698006080a030c0030ff1015600190e28093000c4c8404780061d02015c00313a900960018a00803f000c301802b003e009423a8d3b14a6085c0794025800600940238049070a0e042be801f0f6e0d6c3e8914304123372012c055008e180c0128fcb00d2000c0248381003e01bc3158e1f22860822012c00300aa01241c28381003e180c030806900de18ac012817108160824002406f8006048a034c219223e07f2030c055008e427c51f805780061e7202ac00306e2000c02483850702007c01585ff147e0bcc02a84191022021202ac00304d205344089006809b000c05c4047800605bc0bc82b50c0601242e1801f070a042c01fc1fd00cd007e2ff85f9076a00ac29d8215003e3f6403885bc803f17fc2fc83b5003e08bc01f804d005614ec3018215228236ec0fe8046809b000c2528475003e180c0158215228217fc2fc83b5045e1d041b78097001e015478e8fd906b5011e30185ff0bf20ed4015853b003e08548a08dbb107e08bc01f838f22ea3f640a5898e807f000c1b48048803f000c00f857d0bfe00ac85585c30bf20ed429d8603007e019435f8801234100fe2ff85f92156170c01d81a301d100ee0018370803f42ac2ff85f9076a1294611801e8057000c1c1916908ea0122014cce314323372013c385043d00361288622800700ac014803f0076003400b86b1072a009c001805700f2084404d807312b60b1c20e8aee805700ec006803f002e00a40d28fb320ae1ac432a80270056157c0d5800300ae3ea410e81190f2609a466d8fcb014d00fe013803b000600340158057007e0e641e78cdb008e01840534047807e009c01d8399079e000c00681248077009c02b807907360e44023877d08b202640be402b832a009a014c02700ae01e4014839b005639540a1402b804e015c03c802907220e6c044803b15a500a602680cd004e015c03c800d000608440c7802b00d235cc17886db0db21dc43b4806f0d6200a4047804d004e015c03c8003042200ac034818f1ae60bc436d87710db21da4037839500fd01be57c8afb058e028c02d4069804e015c0018069072a01ba034c02700ae003402680cd00f20e64034808700fe023e277812080ff009c02b8079000608440c7804d019a00341cc806905e21b7c33c84ef01d62b5a034c6b10c22191c0908aa515ae2bb41bf8a1c809b009c02b807900d219343238af9072a0e6c00b8ad7001a2a94358804d15da16d41804069804e015c03c855f00d20e6c00e8017001a0844358818f05e21b6c38b807f00b6021c02683090c1e0c5c8ba8315002212c42ea83f7079a11641ec404d873600341ca804d0529021e1cd8017001a1ac4013805700f206140a7407f804e015c03c8069003a08440c782f10dbe19e41ca8087058e01fa043c0690736005c2c44069810e) (ReplayFast.packedGroup 5 0x54788807b041e0f1a00ac01104ba09ac01c8008801f001c00283310005002e00080728013000465f4007800a099c134804700b50016000803080070014001800900ae02d40088007001615dc2d4400b80020f1a004c00300ae02d400280110002001c12e8cbe800f000466d400580060a0402b400380ae0004170821a8003000401d805700060014007801d001200b400d8006800b0014004c24f000600bc0008085004a4192002c1af000a0b640e7800100ae000c004801300c6008c00d8e1a801300440d780030002015c01d80b704ba001e35f8e1a800b0014001c0e3000200ec0fe8003004a093c000805721ba041c4dc80e3010a081c0278abb1b6601346ad80370d3d000e1418001802a06c400080250042000a000c00521ba068c00a82f5000e041c02e805f0186016400b8067007e0004025825d04a236e46d683d1019636da000d0dd0186005408381a305ea001c00b803f0b4e002c02c8101069206cc18686e51e52000412e82511b7a35146d683db043e0ddc1b280271b69000600a81b30692437408381a305ea001c02c830d0dde030c00b803f0b4e002c0598051037e00ac16e80670202017402f81b1049e356471585890012095c09c81371c260f6c06591090102087c1c582990402034c16d86b30d6e15ec2d586c50002389c1fd827b008a03c2028c26b217238c47178d5904a6162200bc0150362086403f4007820e093c24c90f51fb2083424e8006802b0044140868d00a2086c0468017002a0ab2028c0110502030c86e80251c3a013e32d9064809b4374712402189d601f4076802104320894048802a8097043c2c4401783463db4049821b0016036c7818016805700ac27589d68093081c66c40258692012200bc017151a0092023c153002d010e35f8056806709c477d8010803f00cc00f4039841a295a019c1e31695009613780430021008e025803900163d8200fc1e302fe20fa00bc17704ea004650184eb004900160028030801f003c7f380170046004401a801f08ea19447a6804d008e2ed406f80e50066029c02b803b00d6052403286bf06a61472026c85305063a3c01984ab0c0e3edc2e9810503a5008e0078011206e005c083802306b6260c6544047806a01d2008c00f002e00440268047013a3f2a026cf11001d011e00780171f3e3d3400280a719f900460238035001e3f9c7cf865108ea00cc7a68010808f00d400786511e9a40dc86e81dd00ea181c4128852806b00d4007401f801e007c01ac187002d007e7f3800f08ea194400f80339fc243e42e88606803f016c007883f003e40dc41c8017020e0d6c01191531951007e7f3800f03c6)) (q (ReplayFast.packedGroup 3 0x400c828100ae072c0534009801a002c0048251049e07f400180010026005410c800e802b002c0fe807900ae0aa415f81cb00c1003e66b805710263ba40dc400d80060004039825d04a23302004c00304be0032001c0030aee002400740038012000c08e8009002200041358072801f424c00140098006002401d8281007900260048281001208640d18001001e3eb4401400f80023362004c057001e038c0fe81cb20de000413481e304ce3bd412781b50d3e1a0c021800b001232a4014883a801f015c00180830002336402486bf00ca2082003c041003e196a001c003000200140038011001e00ec17982f50016) (ReplayFast.packedGroup 1 0x2038c0018033035e00d40c94001800a0004003807e800300240fe80110016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26735 : (runProg 6 (evenMask 217) (s26735,get4 s26735 0) p26735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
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
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h52 h70 h76 h82 h84 h88 h91 h94 h102 h104 h106 h108 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u52 (R u20 (R u18 Z974 18) 20) 52)
  have u24 := (R u52 (R u20 (R u18 Z983 18) 20) 52)
  have u28 := (R u52 (R u20 (R u18 Z985 18) 20) 52)
  have u4 := (R u52 (R u20 (R u18 Z986 18) 20) 52)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u52 (R u49 (R u18 Z2545 18) 49) 52)
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4370 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1150 u19 19) u24 24),(R (R Z5556 u38 38) u102 102),(R (R Z1150 u19 19) u24 24),(R (R Z1150 u19 19) u24 24)⟩,⟨Z2229,Z6335,Z2229,Z2229⟩,⟨Z3217,(R Z7165 u108 108),Z3217,Z3217⟩⟩,⟨⟨Z300,(R Z4660 u106 106),Z300,Z300⟩,⟨(R u76 Z1432 76),(R (R Z5736 u106 106) u124 124),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6612 u108 108),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3417,(R (R Z7641 u28 28) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5129 u38 38) u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z6820 u4 4) u28 28),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3666⟩,⟨⟨(R u79 Z751 79),(R (R Z5364 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),(R (R Z6060 u70 70) u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),(R (R Z6978 u28 28) u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4462 u91 91) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1217 88),Z5653,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2254,(R Z6460 u28 28),Z2254,Z2254⟩,⟨(R u127 Z3251 127),(R (R Z7339 u19 19) u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z349,(R Z4722 u124 124),Z349,Z349⟩,⟨(R Z1495 u94 94),(R (R Z5757 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2479 u40 40),Z6699,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3496,(R Z7683 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z645 79),(R Z5155 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R (R Z5852 u106 106) u124 124),Z1765,Z1765⟩,⟨Z2797,(R Z6842 u4 4),Z2797,Z2797⟩,Z3725⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2076 104),(R Z6108 u19 19),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3013 u124 124),(R (R Z7027 u70 70) u108 108),(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z4038⟩⟩,⟨⟨⟨Z88,Z4542,Z88,Z88⟩,⟨Z1267,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1267,Z1267⟩,⟨Z2329,(R (R Z6516 u94 94) u108 108),Z2329,Z2329⟩,⟨(R u63 Z3268 63),Z7422,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4850 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1513,Z5780,Z1513,Z1513⟩,⟨(R u113 Z2535 113),(R Z6735 u4 4),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3563,(R (R Z7726 u94 94) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z690,(R Z5181 u124 124),Z690,Z690⟩,⟨Z1813,(R (R Z5987 u4 4) u94 94),Z1813,Z1813⟩,⟨(R u127 Z2846 127),(R Z6880 u4 4),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩,⟨⟨Z1025,(R Z5415 u124 124),Z1025,Z1025⟩,⟨Z2121,Z6156,Z2121,Z2121⟩,⟨(R u52 Z3085 52),(R Z7070 u28 28),(R u52 Z3085 52),(R u52 Z3085 52)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4606 u38 38) u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨Z2354,Z6556,Z2354,Z2354⟩,⟨Z3320,(R Z7572 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z496 76),Z5078,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6777 u4 4) u19 19),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,(R Z7790 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z730 15),(R Z5333 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R Z6015 u4 4),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R (R Z6927 u19 19) u70 70) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3831⟩,⟨⟨Z1075,Z5529,Z1075,Z1075⟩,⟨Z2146,(R Z6260 u19 19),Z2146,Z2146⟩,⟨(R u127 Z3166 127),(R Z7124 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4280 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4396 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1158 88),(R Z5566 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2236 u108 108),(R Z6404 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3226 u94 94),(R Z7294 u19 19),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z309 15),Z4678,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1455,(R Z5741 u124 124),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6628,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3451,(R (R Z7647 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z608 76),(R Z5136 u124 124),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R (R Z6825 u4 4) u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3683⟩,⟨⟨(R u79 Z755 79),Z5370,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2010 104),(R Z6068 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2972,(R (R Z6986 u70 70) u94 94),Z2972,Z2972⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4484,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1224 88),Z5659,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2264 u12 12),(R (R Z6474 u28 28) u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3255 127),(R (R Z7347 u19 19) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4730 u124 124),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1501,(R Z5768 u106 106),Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R (R (R Z6715 u4 4) u19 19) u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3524,(R Z7691 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5160 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,(R Z5864 u124 124),Z1787,Z1787⟩,⟨(R Z2803 u102 102),(R (R Z6851 u4 4) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3730⟩,⟨⟨(R u79 Z794 79),(R (R Z5387 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6128 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7033 u70 70),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4556 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1285 u91 91),(R Z5689 u106 106),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨Z2339,(R Z6528 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3272 63),(R (R Z7429 u28 28) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1517,(R Z5786 u124 124),Z1517,Z1517⟩,⟨(R u113 Z2539 113),(R Z6739 u4 4),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3579,Z7739,Z3579,Z3579⟩⟩,⟨⟨Z704,(R Z5188 u124 124),Z704,Z704⟩,⟨Z1818,(R Z5992 u4 4),Z1818,Z1818⟩,⟨(R u127 Z2852 127),(R (R Z6889 u28 28) u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3771⟩,⟨⟨(R Z1048 u17 17),(R (R Z5455 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2133 u106 106),Z6168,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3125 63),(R Z7102 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1318,Z5716,Z1318,Z1318⟩,⟨Z2361,Z6571,Z2361,Z2361⟩,⟨Z3326,(R Z7584 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z512,Z5087,Z512,Z512⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5803 u38 38) u102 102),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u52 Z2664 52),(R Z6785 u4 4),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3635,(R Z7835 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z735 15),Z5339,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,(R Z6026 u4 4),Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R (R Z6934 u28 28) u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3847⟩,⟨⟨(R u18 Z1083 18),Z5541,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2150,(R (R Z6276 u19 19) u108 108),Z2150,Z2150⟩,⟨Z3195,Z7131,Z3195,Z3195⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4411,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,Z5573,Z1167,Z1167⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R Z7306 u19 19),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4696,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1469,Z5749,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6671,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3458,(R (R Z7655 u28 28) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5141 u106 106),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1736 u50 50),(R (R Z5841 u106 106) u124 124),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2762,(R (R Z6830 u4 4) u94 94),Z2762,Z2762⟩,Z3701⟩,⟨⟨(R u15 Z762 15),Z5374,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2062 104),(R (R Z6083 u70 70) u108 108),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2984,(R (R Z6991 u70 70) u94 94),Z2984,Z2984⟩,(R (R Z3939 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4502,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5663 u38 38) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2295,(R Z6491 u28 28),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R (R Z7352 u19 19) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4764,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1505,(R (R Z5772 u106 106) u124 124),Z1505,Z1505⟩,⟨(R u113 Z2527 113),(R (R Z6721 u4 4) u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,(R Z7696 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5164 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1797,(R Z5959 u4 4),Z1797,Z1797⟩,⟨(R u63 Z2814 63),(R Z6861 u4 4),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3741⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z5397 u106 106),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z2084,Z6136,Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R (R Z7057 u19 19) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4584 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z1293 18),(R Z5703 u124 124),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2343,Z6536,Z2343,Z2343⟩,⟨(R u127 Z3293 127),(R Z7442 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4873 u38 38) u102 102),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1521,(R (R Z5791 u38 38) u102 102),Z1521,Z1521⟩,⟨(R u113 Z2575 113),(R Z6746 u4 4),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3601,Z7757,Z3601,Z3601⟩⟩,⟨⟨(R Z720 u94 94),(R Z5192 u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u52 Z1832 52),(R Z5998 u4 4),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2870 52),(R Z6900 u70 70),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3794⟩,⟨⟨Z1057,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1057,Z1057⟩,⟨Z2138,(R Z6244 u19 19),Z2138,Z2138⟩,⟨(R u127 Z3151 127),(R (R Z7113 u28 28) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4636,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5721 u38 38) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2370 u38 38),(R Z6583 u108 108),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3380,(R Z7623 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z536 u12 12),(R Z5100 u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5807 u38 38) u102 102),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u52 (R Z2668 u50 50) 52),(R (R Z6806 u4 4) u28 28),(R u52 (R Z2668 u50 50) 52),(R u52 (R Z2668 u50 50) 52)⟩,⟨Z3642,(R Z7845 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5354 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R Z6032 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),(R Z6942 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩,⟨⟨(R u18 Z1093 18),Z5547,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2154,(R Z6292 u19 19),Z2154,Z2154⟩,⟨Z3199,Z7136,Z3199,Z3199⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4426 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1210 88),(R Z5605 u91 91),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2247,(R (R Z6451 u28 28) u94 94),Z2247,Z2247⟩,⟨(R u63 Z3247 63),(R Z7331 u19 19),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4714 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1491,(R (R Z5753 u38 38) u102 102),Z1491,Z1491⟩,⟨Z2470,(R Z6683 u108 108),Z2470,Z2470⟩,⟨Z3489,(R Z7677 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z621 15),Z5147,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5847 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2778 u38 38) u50 50),(R (R Z6835 u4 4) u94 94),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,Z3716⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5378,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z2066 104),(R Z6095 u70 70),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2991 u50 50),(R Z7000 u70 70),(R Z2991 u50 50),(R Z2991 u50 50)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4512,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1236,Z1236⟩,⟨Z2321,(R Z6500 u94 94),Z2321,Z2321⟩,⟨Z3264,(R (R Z7383 u19 19) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4817 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1509,Z5776,Z1509,Z1509⟩,⟨(R u113 Z2531 113),(R (R Z6727 u4 4) u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3543,(R (R Z7718 u94 94) u108 108),Z3543,Z3543⟩⟩,⟨⟨Z682,(R Z5174 u106 106),Z682,Z682⟩,⟨Z1801,(R (R Z5982 u4 4) u28 28),Z1801,Z1801⟩,⟨(R u63 Z2826 63),(R (R Z6874 u4 4) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩,⟨⟨(R (R Z965 u84 84) u91 91),Z5404,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2105,Z6148,Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R (R Z7063 u19 19) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4154 u38 38) u102 102)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4596 u38 38) u102 102) u106 106),Z139,Z139⟩,⟨(R u18 Z1297 18),(R Z5707 u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2348,Z6548,Z2348,Z2348⟩,⟨(R u127 Z3300 127),(R Z7481 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z484,(R Z4885 u106 106),Z484,Z484⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5795 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R (R Z6767 u4 4) u19 19) u28 28),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,(R Z7762 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z726 15),Z5328,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1857 104),(R Z6008 u4 4),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R (R Z6921 u19 19) u70 70) u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3817⟩,⟨⟨Z1070,Z5484,Z1070,Z1070⟩,⟨Z2142,(R Z6254 u19 19),Z2142,Z2142⟩,⟨(R u127 Z3162 127),(R Z7118 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4266⟩⟩,⟨⟨⟨Z261,(R Z4650 u106 106),Z261,Z261⟩,⟨(R (R Z1362 u19 19) u28 28),(R Z5725 u106 106),(R (R Z1362 u19 19) u28 28),(R (R Z1362 u19 19) u28 28)⟩,⟨Z2384,Z6599,Z2384,Z2384⟩,⟨Z3397,(R (R Z7633 u28 28) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),Z5112,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6813 u4 4) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩,⟨⟨(R u79 Z747 79),Z5360,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,(R Z6052 u70 70),Z1989,Z1989⟩,⟨(R u113 Z2952 113),(R (R (R Z6971 u28 28) u70 70) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩,⟨⟨(R Z1100 u24 24),(R (R (R Z5552 u38 38) u102 102) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2189,Z6311,Z2189,Z2189⟩,⟨Z3209,Z7159,Z3209,Z3209⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4374,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5557 u38 38) u102 102) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,Z6336,Z2230,Z2230⟩,⟨Z3220,(R Z7166 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4666 u106 106) u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1442 u84 84) u91 91) u124 124),(R Z5737 u106 106),(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R (R Z1442 u84 84) u91 91) u124 124)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6615,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3418,(R (R Z7642 u28 28) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z602 76),(R Z5131 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5819 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z6821 u4 4) u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3668⟩,⟨⟨(R u79 Z752 79),(R Z5366 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),(R Z6063 u70 70),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2961,(R (R Z6980 u28 28) u70 70),Z2961,Z2961⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1218 88),(R (R Z5654 u38 38) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2256,(R Z6464 u28 28),Z2256,Z2256⟩,⟨(R u127 Z3252 127),(R (R Z7341 u19 19) u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z353,(R Z4724 u124 124),Z353,Z353⟩,⟨(R Z1496 u94 94),(R (R Z5758 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u104 Z2494 104),Z6700,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3517,(R Z7684 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5157 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,Z5853,Z1770,Z1770⟩,⟨(R Z2800 u102 102),(R (R Z6843 u4 4) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3726⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5384 u38 38) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6111,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7029 u70 70) u108 108),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4544,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1268,(R (R Z5679 u38 38) u102 102),Z1268,Z1268⟩,⟨Z2330,(R Z6519 u94 94),Z2330,Z2330⟩,⟨(R u63 Z3269 63),(R (R Z7423 u28 28) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4855,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1514,(R Z5781 u124 124),Z1514,Z1514⟩,⟨(R u113 Z2536 113),(R (R Z6736 u4 4) u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3572,(R Z7729 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z691,Z5183,Z691,Z691⟩,⟨Z1814,(R (R Z5988 u4 4) u94 94),Z1814,Z1814⟩,⟨(R u127 Z2847 127),(R Z6883 u4 4),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩,⟨⟨Z1037,(R Z5417 u124 124),Z1037,Z1037⟩,⟨Z2122,Z6163,Z2122,Z2122⟩,⟨(R u52 Z3088 52),(R Z7071 u94 94),(R u52 Z3088 52),(R u52 Z3088 52)⟩,Z4170⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4608 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u18 Z1308 18),Z5713,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2355,Z6563,Z2355,Z2355⟩,⟨Z3321,(R (R Z7573 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5079 u38 38) u102 102),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2645 u116 116),(R (R Z6778 u4 4) u19 19),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3620,(R Z7808 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z731 15),Z5335,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R Z6016 u4 4),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R (R Z6928 u19 19) u70 70),Z2912,Z2912⟩,Z3832⟩,⟨⟨Z1076,Z5531,Z1076,Z1076⟩,⟨Z2147,(R Z6270 u19 19),Z2147,Z2147⟩,⟨Z3175,(R Z7126 u94 94),Z3175,Z3175⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4404,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 Z1159 88),(R Z5568 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2237 u108 108),(R Z6408 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3227 u94 94),(R (R Z7296 u19 19) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z317 15),Z4680,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1456,Z5743,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6655 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,(R Z7648 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z612 76),Z5137,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1733 u38 38) u50 50),(R Z5838 u106 106),(R (R Z1733 u38 38) u50 50),(R (R Z1733 u38 38) u50 50)⟩,⟨(R u113 Z2745 113),(R (R Z6827 u4 4) u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩,⟨⟨(R u79 Z757 79),(R Z5371 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2013 104),(R Z6071 u70 70),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2977,(R (R (R Z6987 u70 70) u94 94) u108 108),Z2977,Z2977⟩,Z3884⟩⟩,⟨⟨⟨Z35,(R Z4486 u106 106),Z35,Z35⟩,⟨(R u88 Z1228 88),Z5660,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2266 u12 12),(R (R Z6476 u28 28) u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3256 127),(R (R (R Z7348 u19 19) u94 94) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4732 u124 124),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1502,(R Z5769 u106 106),Z1502,Z1502⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R Z6716 u4 4) u70 70),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨Z3525,(R (R Z7692 u94 94) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5161 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,Z5865,Z1788,Z1788⟩,⟨(R Z2804 u102 102),(R Z6852 u4 4),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2081 104),Z6131,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3018,(R Z7036 u70 70),Z3018,Z3018⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1286,(R (R Z5691 u106 106) u124 124),Z1286,Z1286⟩,⟨Z2340,(R Z6531 u94 94),Z2340,Z2340⟩,⟨(R u63 Z3273 63),(R Z7432 u28 28),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4866 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1518,(R Z5788 u124 124),Z1518,Z1518⟩,⟨(R u113 Z2540 113),(R Z6742 u4 4),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,(R Z7743 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z710,Z5189,Z710,Z710⟩,⟨Z1820,(R Z5994 u4 4),Z1820,Z1820⟩,⟨Z2855,(R (R Z6890 u70 70) u94 94),Z2855,Z2855⟩,Z3773⟩,⟨⟨Z1051,(R Z5457 u106 106),Z1051,Z1051⟩,⟨(R Z2134 u106 106),(R Z6234 u19 19),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),Z7106,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,(R (R Z5717 u38 38) u102 102),Z1324,Z1324⟩,⟨Z2364,Z6572,Z2364,Z2364⟩,⟨Z3372,(R Z7587 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z524 15),Z5091,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5804 u38 38) u102 102),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u52 (R u20 Z2665 20) 52),(R Z6789 u4 4),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3637,(R Z7836 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5345 u91 91) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1912,(R Z6027 u4 4),Z1912,Z1912⟩,⟨(R u49 Z2927 49),(R (R Z6935 u70 70) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3848⟩,⟨⟨Z1084,(R (R Z5542 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2151,(R Z6286 u19 19),Z2151,Z2151⟩,⟨Z3196,(R Z7132 u108 108),Z3196,Z3196⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1171,Z5581,Z1171,Z1171⟩,⟨Z2243,(R Z6431 u108 108),Z2243,Z2243⟩,⟨(R u63 Z3235 63),(R (R Z7321 u19 19) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4700,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1470,(R Z5750 u124 124),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,(R (R Z7662 u28 28) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z5144,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z5842 u106 106),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2768,(R (R Z6831 u4 4) u94 94),Z2768,Z2768⟩,Z3703⟩,⟨⟨(R u15 Z766 15),(R Z5375 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2063 104),(R (R Z6084 u70 70) u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2986 u50 50),(R Z6992 u70 70),(R Z2986 u50 50),(R Z2986 u50 50)⟩,Z3978⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4504,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5665 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2300,(R Z6492 u28 28),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R Z7356 u19 19),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,Z4785,Z406,Z406⟩,⟨Z1506,(R Z5773 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2528 113),(R (R Z6722 u4 4) u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3539,(R (R Z7700 u94 94) u108 108),Z3539,Z3539⟩⟩,⟨⟨Z669,Z5166,Z669,Z669⟩,⟨Z1798,(R (R Z5968 u4 4) u19 19),Z1798,Z1798⟩,⟨(R u63 Z2815 63),(R (R Z6869 u4 4) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3745⟩,⟨⟨(R u20 (R u18 Z878 18) 20),(R Z5399 u106 106),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z2095,Z6139,Z2095,Z2095⟩,⟨(R u63 Z3031 63),(R Z7058 u19 19),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4138 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4590 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1294,Z5704,Z1294,Z1294⟩,⟨Z2344,Z6539,Z2344,Z2344⟩,⟨(R u127 Z3294 127),(R Z7448 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4874 u38 38) u102 102) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1522,(R (R Z5792 u38 38) u102 102),Z1522,Z1522⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6747 u4 4),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3602,Z7758,Z3602,Z3602⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5313,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 Z1845 104),(R Z5999 u4 4),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6917 u19 19) u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3810⟩,⟨⟨Z1058,(R (R Z5477 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2139,(R (R Z6246 u19 19) u28 28),Z2139,Z2139⟩,⟨(R u127 Z3152 127),(R Z7114 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4638,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5722 u38 38) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2371,Z6587,Z2371,Z2371⟩,⟨Z3392,(R Z7626 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5103,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u88 Z1649 88),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2700,(R (R Z6807 u4 4) u94 94),Z2700,Z2700⟩,⟨Z3644,(R Z7848 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z744 79),(R Z5356 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),(R (R Z6038 u19 19) u70 70),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R Z6944 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩,⟨⟨(R u18 Z1094 18),Z5548,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2155,Z6300,Z2155,Z2155⟩,⟨Z3200,(R Z7140 u108 108),Z3200,Z3200⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4434 u38 38) u91 91) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1211 88),(R (R Z5610 u91 91) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2248,(R (R Z6452 u28 28) u94 94),Z2248,Z2248⟩,⟨(R u127 Z3248 127),(R (R (R Z7332 u19 19) u28 28) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4716 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1492,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1492,Z1492⟩,⟨(R Z2475 u40 40),(R Z6685 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3491,(R (R Z7678 u28 28) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5148 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1761 u102 102),(R (R Z5848 u106 106) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2779 u38 38) u50 50),(R (R Z6837 u4 4) u94 94),(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩,Z3718⟩,⟨⟨(R u79 Z786 79),Z5379,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2073 104),(R Z6099 u70 70),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2998,(R (R Z7004 u70 70) u108 108),Z2998,Z2998⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4518 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1247,(R (R Z5674 u38 38) u102 102),Z1247,Z1247⟩,⟨Z2326,(R Z6503 u94 94),Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R (R Z7390 u19 19) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4819 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,(R Z5777 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R (R Z6729 u4 4) u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3553,(R Z7722 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z685,(R Z5175 u106 106),Z685,Z685⟩,⟨Z1808,(R (R Z5984 u4 4) u28 28),Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R (R Z6876 u4 4) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3758⟩,⟨⟨(R Z966 u84 84),(R Z5406 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2107,(R Z6151 u108 108),Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R Z7064 u19 19),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4600 u38 38) u102 102),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1298,(R (R Z5708 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2349,(R Z6551 u108 108),Z2349,Z2349⟩,⟨(R Z3316 u124 124),Z7484,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4887 u106 106) u124 124),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R (R Z6768 u4 4) u19 19) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z7765,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z727 15),Z5329,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6010 u4 4) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u104 Z2899 104),(R (R Z6922 u19 19) u70 70),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3823⟩,⟨⟨Z1071,Z5521,Z1071,Z1071⟩,⟨Z2143,(R Z6255 u19 19),Z2143,Z2143⟩,⟨(R u127 Z3163 127),(R Z7119 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4270⟩⟩,⟨⟨⟨Z268,(R Z4654 u106 106),Z268,Z268⟩,⟨(R (R Z1363 u19 19) u28 28),(R Z5732 u106 106),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,⟨Z2390,Z6607,Z2390,Z2390⟩,⟨Z3399,(R (R Z7637 u28 28) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z556 79),Z5114,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5813 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6817 u4 4),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩,⟨⟨(R u79 Z748 79),(R Z5361 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,(R (R Z6055 u28 28) u70 70),Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R (R Z6972 u28 28) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩,⟨⟨(R u88 Z1106 88),(R (R Z5553 u38 38) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2191,Z6312,Z2191,Z2191⟩,⟨Z3211,Z7161,Z3211,Z3211⟩,Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4376,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1154 u19 19) u24 24),(R (R Z5558 u38 38) u102 102),(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨Z2231,Z6344,Z2231,Z2231⟩,⟨Z3224,Z7169,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4668 u106 106) u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1447,Z5739,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6616,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7643 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z603 76),Z5134,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5821 u106 106) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z6823 u4 4) u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3670⟩,⟨⟨(R u79 Z753 79),Z5368,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2007 104),(R Z6064 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,(R (R Z6981 u28 28) u70 70),Z2965,Z2965⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4478 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1222 88),(R Z5656 u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2259,(R Z6472 u28 28),Z2259,Z2259⟩,⟨(R u127 Z3253 127),(R (R Z7343 u19 19) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4726,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R Z1497 u94 94),(R (R (R Z5759 u38 38) u102 102) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2495 104),Z6711,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3521,(R Z7687 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1783,(R Z5858 u124 124),Z1783,Z1783⟩,⟨Z2801,(R Z6847 u4 4),Z2801,Z2801⟩,Z3727⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5385 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6112,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7030 u70 70) u108 108),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4546 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1282 u91 91),Z5681,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2331,(R Z6520 u94 94),Z2331,Z2331⟩,⟨(R u63 Z3270 63),(R Z7424 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4859 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1515,Z5783,Z1515,Z1515⟩,⟨(R u113 Z2537 113),(R (R Z6737 u4 4) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,(R Z7732 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z694,Z5186,Z694,Z694⟩,⟨Z1815,(R Z5990 u4 4),Z1815,Z1815⟩,⟨(R u127 Z2849 127),(R (R Z6885 u19 19) u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩,⟨⟨Z1038,(R Z5424 u106 106),Z1038,Z1038⟩,⟨(R Z2130 u106 106),Z6164,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3094 u28 28),Z7081,(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z4174⟩⟩,⟨⟨⟨Z194,(R (R Z4610 u38 38) u102 102),Z194,Z194⟩,⟨(R Z1311 u28 28),Z5714,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2358,Z6567,Z2358,Z2358⟩,⟨Z3324,(R Z7577 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z499 76),Z5085,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1606,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1606,Z1606⟩,⟨(R u52 (R u20 Z2654 20) 52),(R (R Z6781 u4 4) u28 28),(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3632,(R Z7811 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z732 15),Z5336,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),(R Z6023 u4 4),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2917 49),(R (R Z6930 u19 19) u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3842⟩,⟨⟨(R u18 Z1081 18),(R (R Z5533 u38 38) u102 102),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2148,(R Z6272 u19 19),Z2148,Z2148⟩,⟨Z3177,(R Z7127 u94 94),Z3177,Z3177⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4406,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1161 88),(R Z5569 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2238 u108 108),Z6412,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3228 u94 94),(R Z7297 u19 19),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4688 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1464,Z5747,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6656 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3455,(R Z7650 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z5138,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1734 u38 38),(R Z5839 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2750,(R (R Z6828 u4 4) u28 28),Z2750,Z2750⟩,Z3686⟩,⟨⟨(R u15 Z760 15),Z5372,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,(R Z6079 u70 70),Z2029,Z2029⟩,⟨Z2978,(R (R Z6988 u70 70) u94 94),Z2978,Z2978⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4494,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5661 u124 124),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2267 u12 12),(R Z6480 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3257 127),(R (R Z7349 u19 19) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4757,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1503,(R Z5770 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R (R (R Z6719 u4 4) u28 28) u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3527,(R Z7693 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5162 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,(R (R Z5955 u4 4) u70 70),Z1789,Z1789⟩,⟨(R Z2805 u102 102),(R Z6854 u4 4),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5389 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6132,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3019 63),(R Z7055 u19 19),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4576,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1287 u91 91),(R Z5692 u106 106),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2341,(R Z6532 u94 94),Z2341,Z2341⟩,⟨(R u63 Z3274 63),(R (R Z7439 u94 94) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z459,(R (R (R Z4869 u38 38) u102 102) u106 106),Z459,Z459⟩,⟨Z1519,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2572 113),(R (R Z6743 u4 4) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3593,(R Z7754 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5190 u124 124),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u52 Z1821 52),(R Z5995 u4 4),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2859,(R Z6891 u70 70),Z2859,Z2859⟩,Z3774⟩,⟨⟨Z1052,(R (R Z5464 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2135,(R Z6242 u19 19),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R (R Z7107 u28 28) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4182 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4618 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1330,Z1330⟩,⟨Z2367,Z6579,Z2367,Z2367⟩,⟨Z3375,(R Z7592 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z5093 u38 38) u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1629 u28 28),(R (R (R Z5805 u38 38) u102 102) u124 124),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u52 (R u20 Z2666 20) 52),(R Z6791 u4 4),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3639,Z7839,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z741 15),Z5352,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R Z6028 u4 4),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6936 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3854⟩,⟨⟨Z1085,(R Z5544 u106 106),Z1085,Z1085⟩,⟨Z2152,(R Z6290 u19 19),Z2152,Z2152⟩,⟨Z3197,Z7133,Z3197,Z3197⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1174,Z5585,Z1174,Z1174⟩,⟨Z2244,(R Z6432 u108 108),Z2244,Z2244⟩,⟨(R u63 Z3237 63),(R Z7322 u19 19),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4710,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1471,Z5751,Z1471,Z1471⟩,⟨Z2454,(R Z6675 u108 108),Z2454,Z2454⟩,⟨Z3465,(R (R Z7673 u28 28) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z5145,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1754,(R Z5843 u106 106),Z1754,Z1754⟩,⟨(R Z2775 u50 50),(R (R Z6833 u4 4) u94 94),(R Z2775 u50 50),(R Z2775 u50 50)⟩,Z3706⟩,⟨⟨(R u15 Z767 15),Z5376,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2064 104),(R Z6087 u70 70),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2989 u50 50),(R Z6995 u70 70),(R Z2989 u50 50),(R Z2989 u50 50)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4506 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5670 u124 124),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2318,(R Z6495 u94 94),Z2318,Z2318⟩,⟨(R u127 Z3261 127),(R (R Z7357 u19 19) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4790 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,Z5774,Z1507,Z1507⟩,⟨(R u113 Z2529 113),(R (R Z6723 u4 4) u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3540,(R (R Z7707 u94 94) u108 108),Z3540,Z3540⟩⟩,⟨⟨Z671,(R Z5172 u106 106),Z671,Z671⟩,⟨Z1799,(R Z5970 u4 4),Z1799,Z1799⟩,⟨(R u63 Z2821 63),(R Z6870 u4 4),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3746⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u50 50),(R (R Z5401 u106 106) u124 124),(R (R u18 (R Z889 u17 17) 18) u50 50),(R (R u18 (R Z889 u17 17) 18) u50 50)⟩,⟨Z2096,Z6140,Z2096,Z2096⟩,⟨(R u63 Z3036 63),(R Z7060 u19 19),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4592 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1295,(R Z5705 u124 124),Z1295,Z1295⟩,⟨Z2345,Z6540,Z2345,Z2345⟩,⟨(R u127 Z3298 127),Z7451,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4875 u38 38) u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1525,(R (R Z5793 u38 38) u102 102),Z1525,Z1525⟩,⟨Z2594,(R (R Z6764 u4 4) u19 19),Z2594,Z2594⟩,⟨Z3613,(R Z7759 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5317,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1848,(R Z6000 u4 4),Z1848,Z1848⟩,⟨(R u104 Z2888 104),(R (R Z6919 u19 19) u70 70),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3813⟩,⟨⟨Z1059,(R (R Z5478 u38 38) u102 102),Z1059,Z1059⟩,⟨Z2140,(R (R Z6248 u19 19) u28 28),Z2140,Z2140⟩,⟨(R u127 Z3153 127),(R Z7116 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4640,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5723 u38 38) u102 102) u124 124),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2377,Z6588,Z2377,Z2377⟩,⟨Z3393,Z7629,Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5104,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u88 Z1650 88),(R (R Z5810 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2706 49),(R Z6808 u4 4),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3645⟩,⟨⟨(R u79 Z745 79),Z5358,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R (R Z6040 u19 19) u70 70),Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3864⟩,⟨⟨(R u18 Z1095 18),Z5550,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2156,(R Z6307 u94 94),Z2156,Z2156⟩,⟨Z3201,Z7144,Z3201,Z3201⟩,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4436 u38 38) u91 91) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1212 88),(R (R (R (R Z5623 u38 38) u91 91) u102 102) u124 124),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2250,(R Z6455 u28 28),Z2250,Z2250⟩,⟨(R u127 Z3249 127),(R (R Z7333 u19 19) u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4718,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1493,(R (R Z5755 u38 38) u102 102),Z1493,Z1493⟩,⟨Z2477,(R Z6687 u108 108),Z2477,Z2477⟩,⟨Z3493,(R (R Z7680 u28 28) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z630 15),Z5153,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1762 u106 106),(R Z5849 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2788,(R (R Z6838 u4 4) u94 94),Z2788,Z2788⟩,Z3719⟩,⟨⟨(R u79 Z787 79),(R Z5380 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2074 104),(R Z6100 u70 70),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3009,(R (R Z7022 u70 70) u108 108),Z3009,Z3009⟩,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4520 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1259 u17 17),(R (R Z5676 u38 38) u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2327,(R Z6504 u94 94),Z2327,Z2327⟩,⟨(R u63 Z3266 63),(R (R Z7391 u19 19) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4832 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1511,Z5778,Z1511,Z1511⟩,⟨(R u113 Z2533 113),(R (R Z6730 u4 4) u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3557,(R (R Z7723 u94 94) u108 108),Z3557,Z3557⟩⟩,⟨⟨Z688,(R (R Z5176 u106 106) u124 124),Z688,Z688⟩,⟨Z1809,(R (R Z5985 u4 4) u94 94),Z1809,Z1809⟩,⟨(R u127 Z2840 127),(R (R Z6877 u4 4) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5413 u124 124),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2108,(R Z6152 u108 108),Z2108,Z2108⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z7066 u19 19),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,Z4160⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4602 u38 38) u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u18 Z1305 18),(R Z5710 u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2351,(R Z6552 u108 108),Z2351,Z2351⟩,⟨Z3317,Z7485,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z486 76),Z5074,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R (R Z6774 u4 4) u19 19) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,Z7768,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z728 15),Z5330,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R (R Z6011 u4 4) u108 108),Z1871,Z1871⟩,⟨(R u88 Z2900 88),(R (R Z6924 u19 19) u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3826⟩,⟨⟨Z1072,(R (R Z5523 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2144,(R Z6256 u19 19),Z2144,Z2144⟩,⟨(R u127 Z3164 127),(R Z7120 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4275⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4658 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1364 u28 28),(R Z5734 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6608,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3412,(R (R (R Z7638 u28 28) u94 94) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z593 76),Z5127,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R (R (R Z6818 u4 4) u28 28) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3663⟩,⟨⟨(R u79 Z749 79),Z5362,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),(R (R Z6056 u28 28) u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z6976 u28 28) u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩,⟨⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R Z5554 u38 38) u102 102),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨Z2212,Z6315,Z2212,Z2212⟩,⟨Z3214,Z7162,Z3214,Z3214⟩,(R (R Z4334 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4388 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1156 88),(R Z5559 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2235,Z6348,Z2235,Z2235⟩,⟨(R Z3225 u94 94),Z7172,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4672 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,Z5740,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6627,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3430,(R Z7646 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z605 76),Z5135,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5827,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R (R (R Z6824 u4 4) u28 28) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩,⟨⟨(R u79 Z754 79),Z5369,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2009 104),(R Z6067 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2966,(R (R Z6982 u70 70) u94 94),Z2966,Z2966⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4480 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1223 88),Z5658,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2263,(R (R Z6473 u28 28) u108 108),Z2263,Z2263⟩,⟨(R u127 Z3254 127),(R (R Z7344 u19 19) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4728,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1499,(R (R Z5760 u38 38) u102 102),Z1499,Z1499⟩,⟨(R Z2503 u108 108),(R (R Z6713 u4 4) u70 70),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3522,(R Z7688 u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5159 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,(R Z5860 u124 124),Z1786,Z1786⟩,⟨(R Z2802 u102 102),(R Z6850 u4 4),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3729⟩,⟨⟨(R u79 Z793 79),(R (R Z5386 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6124 u28 28),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z3016 u106 106),(R Z7032 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4550,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1283 u91 91),(R Z5687 u106 106),(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨Z2338,(R Z6527 u94 94),Z2338,Z2338⟩,⟨(R u63 Z3271 63),(R Z7426 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4861 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,(R Z5784 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R Z6738 u4 4),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3577,(R Z7736 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z695,Z5187,Z695,Z695⟩,⟨Z1817,(R Z5991 u4 4),Z1817,Z1817⟩,⟨(R u127 Z2850 127),(R Z6886 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩,⟨⟨(R Z1046 u17 17),(R (R Z5445 u38 38) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2131 u106 106),Z6166,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3124,(R Z7096 u94 94),Z3124,Z3124⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4612 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1317,(R Z5715 u124 124),Z1317,Z1317⟩,⟨Z2360,Z6568,Z2360,Z2360⟩,⟨Z3325,(R (R Z7583 u94 94) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z510 u106 106),(R Z5086 u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1622,(R (R Z5802 u38 38) u102 102),Z1622,Z1622⟩,⟨(R u52 (R u20 Z2656 20) 52),(R (R Z6782 u4 4) u94 94),(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3633,(R Z7833 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z734 15),Z5337,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1897,(R Z6024 u4 4),Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R (R Z6931 u19 19) u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3843⟩,⟨⟨(R u18 Z1082 18),(R Z5535 u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2149,(R (R Z6274 u19 19) u108 108),Z2149,Z2149⟩,⟨Z3194,Z7128,Z3194,Z3194⟩,(R Z4288 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4410,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1162 88),(R Z5571 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2240 u108 108),Z6420,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3229 u94 94),(R Z7299 u19 19),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z328 79),Z4694,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1465,(R Z5748 u124 124),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6660,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,(R Z7651 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5139 u38 38) u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5840 u106 106),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2753,(R (R Z6829 u4 4) u94 94),Z2753,Z2753⟩,Z3697⟩,⟨⟨(R u15 Z761 15),(R (R Z5373 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2061 104),(R Z6080 u70 70),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2981,(R (R Z6990 u70 70) u94 94),Z2981,Z2981⟩,Z3886⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4498,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5662,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2268 u12 12),(R Z6488 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3258 127),(R (R Z7351 u19 19) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4759 u38 38) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1504,(R Z5771 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R (R (R Z6720 u4 4) u70 70) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3531,(R Z7695 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,(R Z5958 u4 4),Z1796,Z1796⟩,⟨Z2806,(R Z6855 u4 4),Z2806,Z2806⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5392,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,Z6135,Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R (R Z7056 u19 19) u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4578,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1288,Z5702,Z1288,Z1288⟩,⟨Z2342,Z6535,Z2342,Z2342⟩,⟨(R u127 Z3292 127),(R Z7440 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z478,(R (R Z4872 u38 38) u102 102),Z478,Z478⟩,⟨Z1520,(R (R Z5790 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2573 113),(R Z6744 u4 4),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3596,Z7755,Z3596,Z3596⟩⟩,⟨⟨(R Z719 u70 70),Z5191,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u52 Z1826 52),(R Z5996 u4 4),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2860 52),(R (R Z6896 u70 70) u108 108),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3793⟩,⟨⟨Z1053,(R (R Z5473 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2137,(R Z6243 u19 19),Z2137,Z2137⟩,⟨(R u63 Z3140 63),(R Z7108 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4620 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5719 u38 38) u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2369 u38 38),Z6580,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3378,Z7596,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z531 15),Z5098,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),(R (R Z5806 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u52 (R u20 Z2667 20) 52),(R Z6792 u4 4),(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3641,Z7842,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z742 79),Z5353,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R Z6031 u70 70),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R (R Z6941 u70 70) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩,⟨⟨Z1086,Z5545,Z1086,Z1086⟩,⟨Z2153,(R Z6291 u19 19),Z2153,Z2153⟩,⟨Z3198,Z7135,Z3198,Z3198⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4422 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1181,(R Z5598 u91 91),Z1181,Z1181⟩,⟨Z2245,Z6436,Z2245,Z2245⟩,⟨(R u63 Z3239 63),(R Z7324 u19 19),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4712,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1490,(R Z5752 u124 124),Z1490,Z1490⟩,⟨Z2467,(R Z6676 u108 108),Z2467,Z2467⟩,⟨Z3488,(R Z7674 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z618,(R Z5146 u124 124),Z618,Z618⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5845 u106 106) u124 124),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2776 u38 38) u50 50),(R (R (R Z6834 u4 4) u94 94) u108 108),(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,Z3710⟩,⟨⟨(R u15 Z768 15),Z5377,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2065 104),(R Z6088 u70 70),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2990 u50 50),(R (R Z6996 u70 70) u108 108),(R Z2990 u50 50),(R Z2990 u50 50)⟩,Z3994⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4510,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1235,(R (R Z5672 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2319,(R Z6496 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3263 127),(R Z7361 u19 19),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4795,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1508,Z5775,Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R (R (R Z6726 u4 4) u70 70) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3542,(R Z7711 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z676,(R Z5173 u106 106),Z676,Z676⟩,⟨Z1800,(R Z5978 u4 4),Z1800,Z1800⟩,⟨(R u63 Z2824 63),(R Z6873 u4 4),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3749⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5402 u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2104,Z6147,Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R Z7062 u19 19),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1296 18),Z5706,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2347,Z6547,Z2347,Z2347⟩,⟨(R u127 Z3299 127),(R Z7479 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4883 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R (R Z6766 u4 4) u19 19),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3614,(R Z7761 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5318 u38 38) u102 102),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 Z1851 104),(R Z6007 u4 4),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u88 Z2889 88),(R (R (R Z6920 u19 19) u28 28) u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3816⟩,⟨⟨Z1063,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1063,Z1063⟩,⟨Z2141,(R (R Z6250 u19 19) u94 94),Z2141,Z2141⟩,⟨(R u127 Z3154 127),(R Z7117 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4262 u91 91)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4648,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1357,(R (R Z5724 u38 38) u102 102),Z1357,Z1357⟩,⟨Z2378,Z6595,Z2378,Z2378⟩,⟨Z3395,Z7632,Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5106 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1655 u94 94),(R (R Z5811 u38 38) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2707 49),(R Z6809 u4 4),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩,⟨⟨(R u79 Z746 79),Z5359,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z6043 u70 70),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z6970 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩,⟨⟨Z1096,(R (R Z5551 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2158,(R Z6308 u94 94),Z2158,Z2158⟩,⟨Z3208,(R Z7158 u108 108),Z3208,Z3208⟩,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4458 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1216 88),(R (R Z5634 u91 91) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2253,(R Z6456 u28 28),Z2253,Z2253⟩,⟨(R u127 Z3250 127),(R (R (R Z7338 u19 19) u28 28) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4720,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1494 u94 94),(R (R Z5756 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2478 u40 40),(R Z6688 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3495,(R (R Z7681 u28 28) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z634 15),Z5154,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5850 u106 106) u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2794,(R Z6839 u4 4),Z2794,Z2794⟩,Z3722⟩,⟨⟨(R u79 Z788 79),(R (R Z5382 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2075 104),(R Z6106 u19 19),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7026 u70 70),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4538,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1260 u17 17),(R (R Z5677 u38 38) u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2328,(R (R Z6515 u94 94) u108 108),Z2328,Z2328⟩,⟨(R u63 Z3267 63),(R Z7394 u19 19),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4840 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1512,Z5779,Z1512,Z1512⟩,⟨(R u113 Z2534 113),(R (R Z6732 u4 4) u19 19),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3559,(R (R Z7725 u94 94) u108 108),Z3559,Z3559⟩⟩,⟨⟨Z689,(R Z5177 u106 106),Z689,Z689⟩,⟨Z1812,(R (R Z5986 u4 4) u94 94),Z1812,Z1812⟩,⟨(R u127 Z2841 127),(R Z6879 u4 4),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩,⟨⟨Z1023,Z5414,Z1023,Z1023⟩,⟨Z2109,Z6155,Z2109,Z2109⟩,⟨(R u52 Z3079 52),(R Z7067 u19 19),(R u52 Z3079 52),(R u52 Z3079 52)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4604 u38 38) u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u18 Z1306 18),Z5711,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2352,Z6555,Z2352,Z2352⟩,⟨Z3318,(R (R Z7567 u28 28) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z488 76),Z5077,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6775 u4 4) u19 19),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R Z7782 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5331 u38 38) u102 102),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1885,(R (R Z6012 u4 4) u108 108),Z1885,Z1885⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6926 u19 19) u70 70),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3830⟩,⟨⟨Z1074,(R Z5525 u106 106),Z1074,Z1074⟩,⟨Z2145,(R Z6258 u19 19),Z2145,Z2145⟩,⟨(R u127 Z3165 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4659 u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1366 u19 19) u28 28),(R Z5735 u106 106),(R (R Z1366 u19 19) u28 28),(R (R Z1366 u19 19) u28 28)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6611 u108 108),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3415,(R (R Z7639 u28 28) u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z594 76),Z5128,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R (R Z6819 u4 4) u28 28),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3665⟩,⟨⟨(R u79 Z750 79),Z5363,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R (R Z6059 u70 70) u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),(R (R (R Z6977 u28 28) u70 70) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩,⟨⟨Z1129,(R (R Z5555 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2214,(R Z6331 u108 108),Z2214,Z2214⟩,⟨Z3215,(R Z7163 u108 108),Z3215,Z3215⟩,(R (R Z4336 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26735 ok26735)
