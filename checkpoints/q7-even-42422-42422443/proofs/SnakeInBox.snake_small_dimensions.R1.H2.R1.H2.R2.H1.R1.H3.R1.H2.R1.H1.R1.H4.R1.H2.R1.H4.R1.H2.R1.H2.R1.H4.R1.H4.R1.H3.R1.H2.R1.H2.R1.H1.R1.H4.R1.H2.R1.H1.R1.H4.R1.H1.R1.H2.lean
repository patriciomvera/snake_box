import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s36432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 118760812511306) (lf 57349)) (node (lf 15369347237) (lf 138546787188752) (lf 15369347237) (lf 15369347237)) (node (lf 14832722061) (lf 9150593986731289870426) (lf 14832722061) (lf 14832722061)) (node (lf 7449927759) (lf 7748371182666264117268) (lf 7449927759) (lf 7449927759))) (node (node (lf 1188989885118226438) (lf 1134996726765027356) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 59927477723149) (lf 1008892084881096732) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089990970752647314) (lf 1004411580903374904) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 7748479277853414228004) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 963872585778118714) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 9150666019036560490540) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 6272631650169745866760) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 7453367404769078444074) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 1135039058432458864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 981886979388637242) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 118756383326216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 8117540271112959230008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 3473791) (lf 14496399448) (lf 1597575)) (node (lf 11208532105) (lf 1117010363385823248) (lf 11208532105) (lf 11208532105)) (node (lf 100949364644899552838074382) (lf 860285394758287372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194321) (lf 7231970434992514236436) (lf 16175194321) (lf 16175194321))) (node (node (lf 13624369291) (lf 1080958479508570156) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 7895990184446622285868) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587159) (lf 12617244732) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304224522429) (lf 891802893421166628) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159239) (lf 123158389325896) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 1008901980485648430) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 7674611221371986198536) (lf 68725987057749) (lf 68725987057749)) (node (lf 3375377) (lf 7969822200036403380274) (lf 3375377) (lf 3375377))) (node (node (lf 8117288054694580748428) (lf 783720896249823248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 119852807913544) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 108864268189756) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 113262784528400) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 7600833263271384809500) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412361) (lf 860280998322323492) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 115458653700116) (lf 7986667575) (lf 7986667575))) (node (node (lf 11611119757) (lf 1008901984982138926) (lf 11611119757) (lf 11611119757)) (node (lf 3691405331) (lf 9297996777246626889772) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 14966980688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105591) (lf 990882085223497764) (lf 2105591) (lf 2105591))) (node (node (lf 14563942537) (lf 1135020366734786638) (lf 14563942537) (lf 14563942537)) (node (lf 7010609527555859234970) (lf 9150548926545760272430) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 828737105475076104) (lf 778331) (lf 778331)) (node (lf 3326245) (lf 8117540267814424346674) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 95663149137936) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 963883575726997582) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 7969822179145682452492) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 108864805060676) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 783715955829489692) (lf 4765048839) (lf 4765048839)) (node (lf 7315234859) (lf 9150368772665060474908) (lf 7315234859) (lf 7315234859)) (node (lf 16174948559) (lf 860290894329774122) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259286072) (lf 765702103854563364) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 2214731789) (lf 963877534855512118) (lf 2214731789) (lf 2214731789)) (node (lf 4094107685) (lf 981879282807242796) (lf 4094107685) (lf 4094107685)) (node (lf 16711885015) (lf 6789032397843495747592) (lf 16711885015) (lf 16711885015)) (node (lf 8658067569) (lf 114360350015526) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 1080981571400237142) (lf 14698127515) (lf 14698127515)) (node (lf 1024061) (lf 8265069186607118663734) (lf 1024061) (lf 1024061)) (node (lf 141302345474265) (lf 107761266884616) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506487) (lf 8117450199120411656248) (lf 3506487) (lf 3506487))) (node (node (lf 270353) (lf 1135007169977434128) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 1008926169741606996) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 108861046964236) (lf 7181262891) (lf 7181262891)) (node (lf 3473761) (lf 7969930297422576746566) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 90119) (lf 3187075) (lf 8117513262709334491216) (lf 90119)) (node (lf 10846928735012479320070) (lf 1008919572671741968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832672909) (lf 9298276037806919712880) (lf 14832672909) (lf 14832672909)) (node (lf 16175194319) (lf 90169885884436) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 819749701120606252) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 8265123215508996046876) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369429) (lf 12348809272) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315707) (lf 103365099356196) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 1008913531397734458) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 7896026214343152943150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 7305649318299359805448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 107763548586026) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 783712100156669968) (lf 103914386186381) (lf 103914386186381)) (node (lf 466977) (lf 1135009369000935482) (lf 466977) (lf 466977)) (node (lf 1876163) (lf 6051198665889813790732) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 12348915768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 107212852920336) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 1117012562409111568) (lf 1368201) (lf 1368201)) (node (lf 131405666967751) (lf 1004418175020449804) (lf 131405666967751) (lf 131405666967751)) (node (lf 7718199347) (lf 7969876226739257507860) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 1135001675037114412) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 9150368781461153497132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 122608700719172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609606779068) (lf 8117477209723059650596) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12416376981) (lf 138551552344136) (lf 12416376981) (lf 12416376981)) (node (lf 11584825526706189451290) (lf 927837186387722286) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12839366271999406669852) (lf 6936777487219280986120) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3391773) (lf 7674692309255023198258) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615890572) (lf 927836086473162768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940565910645915652) (lf 138546787287112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876165) (lf 6936723446222775697420) (lf 1876165) (lf 1876165)) (node (lf 3457359) (lf 936852083834486844) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 117660831105040) (lf 11074084997) (lf 11074084997)) (node (lf 129205167055019) (lf 8264916049926136627228) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412305) (lf 105014367191076) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130743) (lf 120956211920916) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 1080971124630487086) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 1008900880974020652) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106603593) (lf 14966997074) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 6936804525309719674918) (lf 2056439) (lf 2056439))) (node (node (lf 972865490509791368) (lf 119857706909780) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227823600260169882) (lf 9298140893534214635566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 7674692286165279014920) (lf 1827035) (lf 1827035)) (node (lf 3162411) (lf 7231970454783723536440) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 1080959575597105168) (lf 1269903) (lf 1269903)) (node (lf 44535120453701) (lf 1135020364117213262) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081639) (lf 7231970430594467725324) (lf 16712081639) (lf 16712081639)) (node (lf 3490135) (lf 7969930296323065118788) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355786375) (lf 89620667236380) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 8855256896282189807644) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 12819185706) (lf 1728595) (lf 1728595)) (node (lf 17249018073) (lf 7231952429390097743908) (lf 17249018073) (lf 17249018073))) (node (node (lf 5570207763) (lf 1080963977066709046) (lf 5570207763) (lf 5570207763)) (node (lf 11363464596172407341076) (lf 1135001672419541036) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 51133398278219) (lf 7453115184498247565320) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 11140956198) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 14698111115) (lf 14698111115)) (node (lf 8389107757) (lf 1080963973643927606) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441441) (lf 108860778528776) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440955) (lf 7748524324844804292664) (lf 3440955) (lf 3440955))) (node (node (lf 15100813469) (lf 963872580610506768) (lf 15100813469) (lf 15100813469)) (node (lf 14698537163) (lf 1080987063388209236) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 8117504218126684389388) (lf 16846250155) (lf 16846250155)) (node (lf 3162467) (lf 7969939304621831503942) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 118761215164496) (lf 1106053)) (node (lf 12282355879) (lf 117653516222480) (lf 12282355879) (lf 12282355879)) (node (lf 120959836651660) (lf 860290892048072712) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040911055) (lf 97866467393556) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 927836092177694764) (lf 5033517067) (lf 5033517067)) (node (lf 103365704237196) (lf 9150666010240467468316) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133264076869) (lf 1004413780195098684) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298289549712696230074) (lf 7748515306650433257508) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659591) (lf 1135009371618508858) (lf 5838659591) (lf 5838659591)) (node (lf 466999) (lf 9297978763947629002798) (lf 466999) (lf 466999)) (node (lf 9224371956382669815962) (lf 8117306057544056471560) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 945849387484594218) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 927827290380009488) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 9298167921729048674362) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 666609717912698892) (lf 1892547) (lf 1892547)) (node (lf 3375433) (lf 7748515319844572790844) (lf 3375433) (lf 3375433)))) (node (node (node (lf 872488965) (lf 107214061027344) (lf 872488965) (lf 872488965)) (node (lf 1515657) (lf 1135030259721961488) (lf 1515657) (lf 1515657)) (node (lf 113813078204559) (lf 860288693830090772) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 891794097328144404) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997285959254020) (lf 837765199141748782) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583686673) (lf 819749695819005996) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415315) (lf 13289119814) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 936838889694953508) (lf 1056887) (lf 1056887))) (node (node (lf 14564139159) (lf 963883583041880142) (lf 14564139159) (lf 14564139159)) (node (lf 103916399648939) (lf 963865983540953134) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 97865662087176) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 7748515314347014651954) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 1008900880973791248) (lf 778273) (lf 778273)) (node (lf 56630151028807) (lf 1117010363385823304) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927751) (lf 6936741460621285212172) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 972880880853516348) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 123158389325840) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810658) (lf 6715398554930970476572) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843385361) (lf 1004403883113906214) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781943) (lf 747687705345048612) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 1135014320159031342) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 927836086876094508) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882121) (lf 14765514844) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023663) (lf 101166210285606) (lf 2023663) (lf 2023663))) (node (node (lf 972878685320413320) (lf 131954482479188) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4094124061) (lf 9150666020136072118318) (lf 4094124061) (lf 4094124061)) (node (lf 53332555800657) (lf 103363220307976) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244337) (lf 8117414170323392626744) (lf 3244337) (lf 3244337))) (node (node (lf 1564823) (lf 100060390408208) (lf 1564823) (lf 1564823)) (node (lf 44535120453641) (lf 9298140911126400680014) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974501) (lf 8117414146134136815628) (lf 1974501) (lf 1974501)) (node (lf 3391835) (lf 115461874925636) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 89620667334684) (lf 13355901063) (lf 13355901063)) (node (lf 3020201997) (lf 8264979100320919928860) (lf 3020201997) (lf 3020201997)) (node (lf 102158438002440724053245970) (lf 860290894866645042) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315055288) (lf 7969822192339821985828) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013707411) (lf 1135007172595253302) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 9150548925446248644652) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 630578721870413832) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056865) (lf 7674674290458467172394) (lf 1056865) (lf 1056865))) (node (node (lf 33537050976269) (lf 1135026963804553306) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 8855401025763917086774) (lf 139100906021021) (lf 139100906021021)) (node (lf 9445746397716005126304) (lf 111059801817096) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375425) (lf 7969903268128231079992) (lf 3375425) (lf 3375425))) (node (node (lf 352291) (lf 1135009369000722448) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 1135039055815114836) (lf 14698504331) (lf 14698504331)) (node (lf 110016824881924623630630956) (lf 8117540246923703418892) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309933) (lf 972886378411655238) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 120960372670546) (lf 1597573)) (node (lf 15503646887) (lf 136347495596048) (lf 15503646887) (lf 15503646887)) (node (lf 61028197556295) (lf 122604674187272) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 7969822183543728963604) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 981879287706239020) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 6862972516317008347180) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544200349672429617172) (lf 990896933999181884) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 68726792364093) (lf 107763145932836) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1499287) (lf 13086916680) (lf 1499287) (lf 1499287)) (node (lf 1515703) (lf 8855274920576303972398) (lf 1515703) (lf 1515703)) (node (lf 53332555816989) (lf 747672312182259720) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195149) (lf 11409391658) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 1008892084880637968) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 1080977167783411784) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 6936714439023520940044) (lf 1925283) (lf 1925283)) (node (lf 3162443) (lf 7674737350748855124028) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 107214866432016) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 6420241642551826022428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297806) (lf 105013293449236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147507) (lf 909808495837659156) (lf 8121147507) (lf 8121147507))) (node (node (lf 11610988683) (lf 107214061338670) (lf 11610988683) (lf 11610988683)) (node (lf 925713) (lf 9150404810258172526636) (lf 925713) (lf 925713)) (node (lf 135804116164807) (lf 13557555274) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 115459727441956) (lf 1007727) (lf 1007727))) (node (node (lf 12416360585) (lf 1008919579315667022) (lf 12416360585) (lf 12416360585)) (node (lf 138001394393259) (lf 1116988373153251374) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 7674674271766769500168) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178789) (lf 108863597101106) (lf 3178789) (lf 3178789))) (node (node (lf 778263) (lf 819750793317302288) (lf 778263) (lf 778263)) (node (lf 98531217821732469624815622) (lf 1117015860944044104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023655) (lf 6936804511016068513804) (lf 2023655) (lf 2023655)) (node (lf 3227987) (lf 7674737355146901635140) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7231862348606289805445) (lf 136352529055760) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 783712102706954268) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 11140849702) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1693423836756623448) (lf 7231889378995314442276) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 1140973581) (lf 927841589735833654) (lf 1140973581) (lf 1140973581)) (node (lf 3825623061) (lf 8855364991469339918380) (lf 3825623061) (lf 3825623061)) (node (lf 66526963769417) (lf 884831) (lf 66526963769417) (lf 66526963769417)) (node (lf 1958079) (lf 103365233573926) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 981902377450422358) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 9150422830154240180278) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095537184) (lf 7748515291257270468616) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3424565) (lf 7453367412465659838520) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 981884780365135888) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 1008923970718318676) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 882782500026875916) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 120959433146436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188959098322862084) (lf 981874339434151964) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7315234829) (lf 1008892084880998428) (lf 7315234829) (lf 7315234829)) (node (lf 133605092909203) (lf 12819251250) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 7231970443788607258660) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 927843788759089210) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695334) (lf 9298140892434703007788) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733439179) (lf 7305577260705321746440) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018097) (lf 7231970447087142141994) (lf 17249018097) (lf 17249018097))) (node (node (lf 85835946946058649289785356) (lf 1117015865977405536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551150198940) (lf 9150593966940080570422) (lf 138551150198940) (lf 138551150198940)) (node (lf 942181) (lf 936823496532164616) (lf 942181) (lf 942181)) (node (lf 3522881) (lf 936849884811231288) (lf 3522881) (lf 3522881))) (node (node (lf 1466531) (lf 119852807815184) (lf 1466531) (lf 1466531)) (node (lf 14832771275) (lf 9298140915524447191126) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314358828) (lf 120955675049996) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506545) (lf 8117504252211544850506) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 120959835799626) (lf 90117)) (node (lf 1026915284114751620) (lf 113255335444496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832771269) (lf 9298167939321234718810) (lf 14832771269) (lf 14832771269)) (node (lf 7449731119) (lf 7969732111551181389844) (lf 7449731119) (lf 7449731119))) (node (node (lf 1188989885118226436) (lf 1135014318951071772) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 103915460059301) (lf 1080949679992766492) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929206034056095482002) (lf 1004418177973239864) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 7969840206738331500580) (lf 16980599003) (lf 16980599003))) (node (node (lf 5704491029) (lf 963877535123947578) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418983) (lf 9298239971626505338924) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 6789140484234552836104) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 7674728333653995716650) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1135039060579942512) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1008908577555513402) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 990866692060708872) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 972878681830260792) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 3506559) (lf 14764834908) (lf 1204363)) (node (lf 1368229) (lf 1135024762163740688) (lf 1368229) (lf 1368229)) (node (lf 114912858300615) (lf 860288693293219852) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248952529) (lf 7748479269057321205780) (lf 17248952529) (lf 17248952529))) (node (node (lf 13624500363) (lf 1080971124496269356) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 8043564137036567134252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 14966816828) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754468946140) (lf 108862657576996) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429642887) (lf 131952334995528) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 1080959575597318190) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 7969759126551875895304) (lf 53332555767837) (lf 53332555767837)) (node (lf 3457297) (lf 828760195219259442) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939732) (lf 819749693805658128) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940565910847266882) (lf 123151745450056) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315693637) (lf 8117306059743079727116) (lf 7315693637) (lf 7315693637)) (node (lf 3359055) (lf 7969903270327254335548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630814725) (lf 10939432976) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 774704903452196892) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434569) (lf 860290893927120932) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130803) (lf 8117540251321749930004) (lf 16712130803) (lf 16712130803))) (node (node (lf 774704907278172292) (lf 1008901980485607470) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619585683) (lf 927836086473392172) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 122609640243282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 120957285662756) (lf 2105583) (lf 2105583))) (node (node (lf 14564139169) (lf 1135020368882270286) (lf 14564139169) (lf 14564139169)) (node (lf 9224227824150620029098) (lf 9298122879135705120814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 101164197019656) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 118759201898546) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 963865983540641808) (lf 1564833) (lf 1564833)) (node (lf 1035941177349128326) (lf 981897974504915022) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 8117396131735627300876) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 7969903274725300846660) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597689991) (lf 819744752848519196) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 9297942725255005323292) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353743) (lf 909832139498405930) (lf 132506252353743) (lf 132506252353743)) (node (lf 1693423836756377656) (lf 93469494558756) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 5435957261) (lf 981884785264377910) (lf 5435957261) (lf 5435957261)) (node (lf 4094107669) (lf 1008900880974118956) (lf 4094107669) (lf 4094107669)) (node (lf 16711950553) (lf 6936606350433440595976) (lf 16711950553) (lf 16711950553)) (node (lf 8658067553) (lf 8117540261217354580006) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 1117010368419266646) (lf 12550627475) (lf 12550627475)) (node (lf 4094009373) (lf 9150512902146787754038) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961569) (lf 7674737322161552801800) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522871) (lf 882806689282687032) (lf 3522871) (lf 3522871))) (node (node (lf 6509830161) (lf 102259413696528) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 1080983764853276756) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 7674755338759085572108) (lf 16040943819) (lf 16040943819)) (node (lf 3490145) (lf 8117504250012521594950) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 115462680232016) (lf 155659)) (node (lf 10847144912193109418018) (lf 1080977167783411728) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120960239354052) (lf 1004379691844468744) (lf 120960239354052) (lf 120960239354052)) (node (lf 16175194287) (lf 7453232284685629177876) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885787659) (lf 878304193461829676) (lf 2885787659) (lf 2885787659)) (node (lf 846771849111306380) (lf 9298140883638609985564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132995625029) (lf 14966784056) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250203) (lf 7305793448880598712356) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 1080966176089964602) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 7453223270889304653832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 7674737340853250474026) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730843) (lf 819740897712504848) (lf 121508719730843) (lf 121508719730843)) (node (lf 1056825) (lf 8265123232001670463546) (lf 1056825) (lf 1056825)) (node (lf 1876131) (lf 6789068428839538032652) (lf 1876131) (lf 1876131)) (node (lf 3227975) (lf 7305793462074738245692) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 94568939094032) (lf 1597587) (lf 1597587)) (node (lf 12416491657) (lf 1135026961187029008) (lf 12416491657) (lf 12416491657)) (node (lf 114912858267791) (lf 12818939916) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 1135014320024813612) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 385069) (lf 9297942734051098345516) (lf 385069) (lf 385069)) (node (lf 103367511432038939215151126) (lf 13154902084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104999932092) (lf 111061680865316) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 14563860629) (lf 113260637093966) (lf 14563860629) (lf 14563860629)) (node (lf 11585104750433446281258) (lf 8265069182209072152622) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101305051) (lf 7231925392399170682888) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 7969840214434912895026) (lf 3490077) (lf 3490077))) (node (node (lf 270363) (lf 94563637493776) (lf 270363) (lf 270363)) (node (lf 125357547602052) (lf 981902372551442504) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876133) (lf 7453232280287582666764) (lf 1876133) (lf 1876133)) (node (lf 3490127) (lf 114361826410556) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 119857706909712) (lf 13221568645) (lf 13221568645)) (node (lf 129204361715851) (lf 8855211860285916020764) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 12819136548) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880279) (lf 9932996628) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 1116988376039227438) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 1080958476085690412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882133) (lf 14497079384) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056431) (lf 7231952430489609371686) (lf 2056431) (lf 2056431))) (node (node (lf 972878685320429716) (lf 119859854393428) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1548349) (lf 8855446057362144362542) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 7969840191345168711688) (lf 1827031) (lf 1827031)) (node (lf 3195179) (lf 7305757431078695960632) (lf 3195179) (lf 3195179))) (node (node (lf 1564827) (lf 1116988373152940048) (lf 1564827) (lf 1564827)) (node (lf 48933166964805) (lf 8265105228598277226574) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974503) (lf 7305757406889440149516) (lf 1974503) (lf 1974503)) (node (lf 3539287) (lf 936856481880997956) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208351879) (lf 107212853280796) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 9150404801462079504412) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 11409285162) (lf 50033618231379) (lf 50033618231379)) (node (lf 17249018041) (lf 7305739405685070168100) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570453523) (lf 1080971125167358006) (lf 5570453523) (lf 5570453523)) (node (lf 1387141674337452068) (lf 8043744281021662281772) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 67626206978123) (lf 7674476113383164837896) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056889) (lf 97867943788586) (lf 1056889) (lf 1056889))) (node (node (lf 14698373275) (lf 1080983768276009050) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 1116992771199762486) (lf 8389107741) (lf 8389107741)) (node (lf 9445746397716005191888) (lf 7674755336560062316552) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506491) (lf 7969885253729721565240) (lf 3506491) (lf 3506491))) (node (node (lf 1843361) (lf 1008908577555300368) (lf 1843361) (lf 1843361)) (node (lf 15772278987) (lf 1117015860944044116) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 936825695555420172) (lf 15772246187) (lf 15772246187)) (node (lf 3342691) (lf 8117513257211776352326) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 120960238452816) (lf 1138821)) (node (lf 11745419399) (lf 119852807913488) (lf 11745419399) (lf 11745419399)) (node (lf 120960239304844) (lf 1004406080123928584) (lf 120960239304844) (lf 120960239304844)) (node (lf 16040911023) (lf 6936804515414115024916) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 94568939421740) (lf 9597722763) (lf 9597722763)) (node (lf 103365704188044) (lf 9298239962830412316700) (lf 103365704188044) (lf 103365704188044)) (node (lf 51133264076821) (lf 1004417078730031164) (lf 51133264076821) (lf 51133264076821)) (node (lf 2072701) (lf 7969876235535350530084) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 837765193840148526) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 738665112927502344) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 8117540263416377835562) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638221) (lf 85767544340496) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 113255335444552) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (node (lf 3424585) (lf 7969876248729490063420) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 100066497314832) (lf 1409359877) (lf 1409359877)) (node (lf 101166211170440) (lf 1117024657037197328) (lf 101166211170440) (lf 101166211170440)) (node (lf 131405532684431) (lf 1004403881905946644) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997286160605188) (lf 878304193596047406) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 368657) (lf 8043600165833586163756) (lf 368657) (lf 368657)) (node (lf 119311441748119) (lf 13288333382) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056879) (lf 114360215797796) (lf 1056879) (lf 1056879))) (node (node (lf 10805747849) (lf 981897979403911246) (lf 10805747849) (lf 10805747849)) (node (lf 103916399648923) (lf 981880382318870574) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 6936804508817045258248) (lf 14832853149) (lf 14832853149)) (node (lf 3440927) (lf 7969876243231931924530) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 1080958476085461008) (lf 221207) (lf 221207)) (node (lf 43435608825863) (lf 1008926169741606984) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986798663) (lf 7969759128750899150860) (lf 7986798663) (lf 7986798663)) (node (lf 3293521) (lf 118759872987196) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074183301) (lf 131952334995472) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 6862972507520915324956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 1004406082137194534) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577650871) (lf 91270471270436) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 837769597188259894) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 7896134299634698403884) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287332425) (lf 14764728412) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023647) (lf 7674692302657953431590) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 136352529055828) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 9298239972726016966702) (lf 8389107771) (lf 8389107771)) (node (lf 53332555735073) (lf 7305793433487435923464) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309873) (lf 846777892263657528) (lf 3309873) (lf 3309873))) (node (node (lf 1826967) (lf 927841584031383568) (lf 1826967) (lf 1826967)) (node (lf 48933166964745) (lf 8855446074954330406990) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040037) (lf 846753703007846412) (lf 2040037) (lf 2040037)) (node (lf 3490139) (lf 8117540277710028996676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 107212853379100) (lf 13356032135) (lf 13356032135)) (node (lf 7315234853) (lf 8855274910680699322396) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020455122562727954) (lf 1004421476105519154) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 8117396144929766834212) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 1135014320695902262) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 8265123224305089069100) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072629275) (lf 76974940848136) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249050873) (lf 7969822195638356869162) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 1135026965952036954) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905906333) (lf 8265123229802647207990) (lf 139100905906333) (lf 139100905906333)) (node (lf 9445746397715736690848) (lf 7748569334452799012872) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3408193) (lf 111063023042616) (lf 3408193) (lf 3408193))) (node (node (lf 1351843) (lf 113254932742160) (lf 1351843) (lf 1351843)) (node (lf 15772246155) (lf 1135043453861691476) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749317144620) (lf 972854492574449676) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342701) (lf 118760544075846) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 14093746258) (lf 1138823)) (node (lf 100617059360903) (lf 138546787287056) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465414) (lf 12818907144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657969261) (lf 8117396136133673811988) (lf 8657969261) (lf 8657969261))) (node (node (lf 11476787339) (lf 981891932693938220) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 783720897994670124) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 105015977803836) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227422780) (lf 7674737337554715590692) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1761431) (lf 117660831105096) (lf 1761431) (lf 1761431)) (node (lf 16711622839) (lf 9150422825756193669166) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 91268592222216) (lf 68725718605909) (lf 68725718605909)) (node (lf 3244301) (lf 6936804531906789441586) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730837) (lf 1080949679992307728) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 1117005965339246664) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 7231862344203410636812) (lf 1990851) (lf 1990851)) (node (lf 3244363) (lf 7748524327043827548220) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 10939334672) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 6715389547731715719196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125265038) (lf 12819005460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147495) (lf 111060607123476) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049477) (lf 963877534318641198) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369155862459154448) (lf 7600896322462261133356) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 9076798002144061571270) (lf 13556768842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007711) (lf 8117540260117842952228) (lf 1007711) (lf 1007711))) (node (node (lf 14563844233) (lf 1080977171206242382) (lf 14563844233) (lf 14563844233)) (node (lf 138001394393243) (lf 1135002771931168814) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353181) (lf 7748461248061741924360) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 111062620389426) (lf 3195173) (lf 3195173))) (node (node (lf 10551960966120767406094) (lf 837765192095219728) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 118211393151111) (lf 1135030259721961544) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892551) (lf 7231952416195958210572) (lf 1892551) (lf 1892551)) (node (lf 3277139) (lf 7969885260326791331908) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1105927) (lf 138549404860432) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 7895990175650529263644) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078771728) (lf 14966636582) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1693423836756623416) (lf 7305676355290286866468) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1140973577) (lf 927848737836482614) (lf 1140973577) (lf 1140973577)) (node (lf 4094058533) (lf 9150512896649229615148) (lf 4094058533) (lf 4094058533)) (node (lf 12691792317210438565960) (lf 1826924) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445859000902036996286) (lf 7969876236634862157862) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 981902379597906006) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1008906378532159542) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 7969876220142187741192) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359031) (lf 7674728341350577111096) (lf 3359031) (lf 3359031))) (node (node (lf 2214830097) (lf 1008906378532012048) (lf 2214830097) (lf 2214830097)) (node (lf 48933703852041) (lf 1080981565829988436) (lf 48933703852041) (lf 48933703852041)) (node (lf 8255283307) (lf 107761535320076) (lf 8255283307) (lf 8255283307)) (node (lf 3375457) (lf 13154222148) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205138888510980100) (lf 981891931620196380) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124849165) (lf 1080949679992668188) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970954113218) (lf 14966734898) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255266875) (lf 7305757420083579682852) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161240211) (lf 927848738104918074) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 8855446056262632734764) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003542139091) (lf 7674512142180183867400) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018081) (lf 7674692304856976687146) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 1135030264486920288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135011022429847708) (lf 9150666024534118629430) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 827427) (lf 114358336749576) (lf 827427) (lf 827427)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 123151745351696) (lf 1351717) (lf 1351717)) (node (lf 14027415693) (lf 9150593984532266614870) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 9396125708) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 114362765934666) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 13556875338) (lf 286725)) (node (lf 1368103) (lf 963883575726948368) (lf 1368103) (lf 1368103)) (node (lf 14027366541) (lf 9298276025712291807322) (lf 14027366541) (lf 14027366541)) (node (lf 16175194347) (lf 8117306064141126238228) (lf 16175194347) (lf 16175194347))) (node (node (lf 1122439) (lf 783720904101576748) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 1116978477548601372) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076883) (lf 105015709368376) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980598971) (lf 8117414159328276348964) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 981886984287633466) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 819750794525327406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 6936714436824497684488) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227907) (lf 7969876238833885413418) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 1135043458626453624) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 1080966172667183162) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 120955406614536) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 118759604551736) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 12416508041) (lf 1008926169741606928) (lf 12416508041) (lf 12416508041)) (node (lf 131405666967755) (lf 860290892316508172) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 846758101054357524) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7453250302387237781643) (lf 1116987276527599660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 8264925065921484406828) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003799) (lf 1004418178778546244) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754468946108) (lf 7674755351953225105444) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14429905047) (lf 131954482479176) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 1116988373153153070) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 765686710691774472) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490065) (lf 101167015591986) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615939724) (lf 837764092583575568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953868501719538221060) (lf 131948912214088) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315693605) (lf 738667311950757900) (lf 7315693605) (lf 7315693605)) (node (lf 3408207) (lf 111063291478076) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9463472261) (lf 13086916624) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 7895981168451274506268) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523123217) (lf 1004406082002976804) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130791) (lf 118757188632596) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 94563637723180) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 14094426194) (lf 1777753) (lf 1777753)) (node (lf 2105567) (lf 11006738468) (lf 2105567) (lf 2105567))) (node (node (lf 14564139145) (lf 117658683621460) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150620029082) (lf 8265123225404600696878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 7231970428395444469768) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 120958225186866) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 981880382318559248) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 1008919572671791182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 828739304498331660) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 8117477227315245695044) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 878301993364799516) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 7600878299267658596380) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 990896932791222314) (lf 16175079633) (lf 16175079633)) (node (lf 16712130777) (lf 97867541135396) (lf 16712130777) (lf 16712130777))) (node (node (lf 5435957257) (lf 981891933365026870) (lf 5435957257) (lf 5435957257)) (node (lf 3825508373) (lf 1080958476085788716) (lf 3825508373) (lf 3825508373)) (node (lf 136354476007638) (lf 7231754255613330292744) (lf 136354476007638) (lf 136354476007638)) (node (lf 1056893) (lf 972868786225610790) (lf 1056893) (lf 1056893))) (node (node (lf 14698111123) (lf 1135024764781297750) (lf 14698111123) (lf 14698111123)) (node (lf 8389107757) (lf 981884780365381686) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441489) (lf 7969885227341442498568) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 107764488110136) (lf 3359035) (lf 3359035))) (node (node (lf 794657) (lf 927843783054671888) (lf 794657) (lf 794657)) (node (lf 12175328513094792527882) (lf 1117012562409111636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 7969903243938975268876) (lf 16040943787) (lf 16040943787)) (node (lf 3514795) (lf 936857581392625734) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 8117540284307098763344) (lf 548875)) (node (lf 10847144907794593103878) (lf 1117005965339246608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362766885004) (lf 860277697908342792) (lf 114362766885004) (lf 114362766885004)) (node (lf 16040943823) (lf 91269397528596) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 94568939323436) (lf 5033271307) (lf 5033271307)) (node (lf 103365704237220) (lf 8855446047466539712540) (lf 103365704237220) (lf 103365704237220)) (node (lf 51132995624981) (lf 1004410481660166204) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 7453367401470543560740) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659603) (lf 1080971125435793466) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 8855256906177794457646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 7674584199774221926408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 891806191956049962) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 837755296490422288) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253529727008) (lf 8855419042361449857082) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925351) (lf 6936642381429482881036) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 7453367414664683094076) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 107213926793232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515685) (lf 1080987063388209168) (lf 1515685) (lf 1515685)) (node (lf 131405666967695) (lf 9396019212) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 7674737328758622568468) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652990688889487364) (lf 819750800632234030) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 385041) (lf 819749695013699628) (lf 385041) (lf 385041)) (node (lf 103367511432038939215052822) (lf 13154115652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754468700348) (lf 7969930278730879074340) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 12416376969) (lf 113262784577614) (lf 12416376969) (lf 12416376969)) (node (lf 11585104750433446281242) (lf 9150512897748741242926) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103322218715) (lf 7305712368694143107080) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522845) (lf 103366038880306) (lf 3522845) (lf 3522845))) (node (node (lf 270359) (lf 963864884028997648) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 1008923970718318664) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 91268860657676) (lf 15369543845) (lf 15369543845)) (node (lf 3539279) (lf 115461338054716) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 119859854393360) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022219) (lf 9150359765465805717532) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192777) (lf 11006631972) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880247) (lf 6936723459416915230756) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 1116999921649516590) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 1116987273641525292) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348809) (lf 14496292952) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056415) (lf 7674674288259443916838) (lf 2056415) (lf 2056415))) (node (node (lf 972878684649324680) (lf 123158389325908) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 499771) (lf 9150593962542034059310) (lf 499771) (lf 499771)) (node (lf 1827023) (lf 8117414143935113560072) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 7674692312553558081592) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 1135002771930857488) (lf 1826971) (lf 1826971)) (node (lf 40136939708425) (lf 8855401038958056620110) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040039) (lf 7674692288364302270476) (lf 2040039) (lf 2040039)) (node (lf 3211609) (lf 114362363281476) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 927831143905607708) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 837755297430192156) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618214931) (lf 14966669354) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956054201) (lf 7453313358275015016484) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 1116992774085738550) (lf 10134659219) (lf 10134659219)) (node (lf 1387141674337452052) (lf 8265105209906579554348) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 51133398212635) (lf 7969624018563054534664) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657969249) (lf 7231952432688632627242) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 1080983770423492698) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399599773) (lf 1135007169977679926) (lf 103916399599773) (lf 103916399599773)) (node (lf 8302034753247350751392) (lf 7969903241739952013320) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522875) (lf 891813888537444408) (lf 3522875) (lf 3522875))) (node (node (lf 303139) (lf 1080966172666970128) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 1135030259721961556) (lf 13893197963) (lf 13893197963)) (node (lf 1126030764498567338) (lf 114358605185036) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3178861) (lf 115462009143366) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 13959528528) (lf 1204357)) (node (lf 15503581351) (lf 123151745450000) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1004410478170505224) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 7231952420594004721684) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 107213927120940) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1004418178241675324) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727732019261) (lf 8117450188125295378468) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1237139) (lf 113262784528456) (lf 1237139) (lf 1237139)) (node (lf 8120639543) (lf 7896044228741662457902) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 90169080578056) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326217) (lf 972870985248866346) (lf 3326217) (lf 3326217))) (node (node (lf 121508719763613) (lf 963856087935844368) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 981897974504865864) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 6272631652368769122316) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 882808888305942588) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 107214597963792) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1135039055815114768) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 860290892853379092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126035163082014898) (lf 7969903248337021779988) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 95118293049483) (lf 107214061240366) (lf 95118293049483) (lf 95118293049483)) (node (lf 925741) (lf 8264961094718503436332) (lf 925741) (lf 925741)) (node (lf 135804250415303) (lf 14966898758) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056863) (lf 7969939285930133831716) (lf 1056863) (lf 1056863))) (node (node (lf 12416458901) (lf 981897981551394894) (lf 12416458901) (lf 12416458901)) (node (lf 138001394393267) (lf 1008901980485746734) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 7231952413996934955016) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 107764085456946) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 1116987273641295888) (lf 778267) (lf 778267)) (node (lf 56630687899719) (lf 1080983764853276744) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 765688909715030028) (lf 6912794663) (lf 6912794663)) (node (lf 3342673) (lf 120958896275516) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 131954482479120) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 783712101901647900) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716473473078771784) (lf 122606687453222) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9150697582724241866934) (lf 6789167521225479897124) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 100066497462326) (lf 13892968591) (lf 13892968591)) (node (lf 4094107699) (lf 8043708252224643252268) (lf 4094107699) (lf 4094107699)) (node (lf 66526963769429) (lf 14967079004) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023615) (lf 7969840207837843128358) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 138549404860500) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 9298276001523035996206) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095537232) (lf 7453367386077380771848) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3375413) (lf 103366441533496) (lf 3375413) (lf 3375413))) (node (node (lf 1826959) (lf 100061195714576) (lf 1826959) (lf 1826959)) (node (lf 48933703852101) (lf 9298167932724164952142) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040049) (lf 103363488743436) (lf 2040049) (lf 2040049)) (node (lf 3539291) (lf 972885278900027460) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7305658333200028598407) (lf 963859940924637212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094009357) (lf 9297996768450533867548) (lf 4094009357) (lf 4094009357)) (node (lf 133605361377491) (lf 105015306715186) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615731) (lf 828752498637864996) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 102265520717882) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 8855419034664868462636) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 6051198663690790535176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050865) (lf 828755797172748330) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 1080987066810892384) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916332482716) (lf 9298140897932261146678) (lf 103916332482716) (lf 103916332482716)) (node (lf 843877) (lf 7969930263337716285448) (lf 843877) (lf 843877)) (node (lf 3440961) (lf 7748569360841078079544) (lf 3440961) (lf 3440961))) (node (node (lf 1368227) (lf 5637734416) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314407980) (lf 118756651761676) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3285391) (lf 120959567364166) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 990910672525819992) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008923970718318608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 9127583752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194641) (lf 828743702544842772) (lf 7584194641) (lf 7584194641))) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 7600842279266732589100) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 122608163848252) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672121417788) (lf 7969885242734605287460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 119857706909768) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 927837185985019950) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 6789167505832317108232) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293453) (lf 7231952437086679138354) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730829) (lf 1116978477548142608) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 1135020364117164104) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 7305649320498383061004) (lf 1990819) (lf 1990819)) (node (lf 3260747) (lf 7969885255928744820796) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 13086818320) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 6862963500321660567580) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092016033906830) (lf 9932890132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 936830093601931284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 981880387217866798) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 837764094328520748) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 14966931530) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093889000144529899614) (lf 972867686713983012) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14564139157) (lf 1080977173353726030) (lf 14564139157) (lf 14564139157)) (node (lf 102816351084699) (lf 8265105211006091182126) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 7969822176946659196936) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227941) (lf 114361155321906) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 95662343831568) (lf 1319067) (lf 1319067)) (node (lf 127007486173319) (lf 1117024657037197384) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892519) (lf 7305739392490930634764) (lf 1892519) (lf 1892519)) (node (lf 3342675) (lf 8117459212916736180292) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617319431) (lf 138551552344080) (lf 2617319431) (lf 2617319431)) (node (lf 4094009387) (lf 8264925057125391384604) (lf 4094009387) (lf 4094009387)) (node (lf 12396716473473078722576) (lf 860285396771553322) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13872528070710259286072) (lf 7674611236765148987428) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1140957193) (lf 100066497560630) (lf 1140957193) (lf 1140957193)) (node (lf 4094058517) (lf 9298086849239174463532) (lf 4094058517) (lf 4094058517)) (node (lf 136904298930391) (lf 5460866824533992112136) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105473) (lf 107763280150566) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 1008923977362178134) (lf 10537361547) (lf 10537361547)) (node (lf 499757) (lf 1080963973643829302) (lf 499757) (lf 499757)) (node (lf 106390194929471083827036192) (lf 8117450172732132589576) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3408183) (lf 7748515317645549535288) (lf 3408183) (lf 3408183))) (node (node (lf 270365) (lf 1080963973643681808) (lf 270365) (lf 270365)) (node (lf 12101460473106039095364) (lf 1117010363385823316) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315742795) (lf 7969885229540465754124) (lf 7315742795) (lf 7315742795)) (node (lf 3408225) (lf 111063962566726) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205138888510980100) (lf 1008913529384468508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59927477723173) (lf 1134992876326420508) (lf 59927477723173) (lf 59927477723173)) (node (lf 981902380672499858) (lf 860290895269298232) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 7453331372673524531236) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 102265520816186) (lf 14161436819) (lf 14161436819)) (node (lf 11437512781245968597014) (lf 9150593961442522431532) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510733439131) (lf 666607518889443336) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248952545) (lf 7969840210036866383914) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280076) (lf 1117024659922944112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429847708) (lf 1080966172667084858) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876647) (lf 115457848393736) (lf 876647) (lf 876647)) (node (lf 3178821) (lf 7969939296925250109496) (lf 3178821) (lf 3178821))) (node (node (lf 10773348923200854310916) (lf 131948912115728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832722117) (lf 9298167937122211463254) (lf 14832722117) (lf 14832722117)) (node (lf 7584211023) (lf 6936714443421567451156) (lf 7584211023) (lf 7584211023)) (node (lf 3375481) (lf 7969939306820854759498) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 7969939310119389642832) (lf 548869)) (node (lf 56628003266567) (lf 981897974504865808) (lf 56628003266567) (lf 56628003266567)) (node (lf 14832771213) (lf 9150666047623862812768) (lf 14832771213) (lf 14832771213)) (node (lf 16175194343) (lf 738671709997269012) (lf 16175194343) (lf 16175194343))) (node (node (lf 1122437) (lf 878297596391964716) (lf 1122437) (lf 1122437)) (node (lf 103915460059277) (lf 1134992876326518812) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369477) (lf 12819300408) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315739) (lf 846766897147379748) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 981891933633462330) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 819750795330633774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 7231862342004387381256) (lf 138003407790235) (lf 138003407790235)) (node (lf 3285391) (lf 882798992701292586) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 774704900767711248) (lf 121506572230805) (lf 121506572230805)) (node (lf 499769) (lf 1116994970223018042) (lf 499769) (lf 499769)) (node (lf 1990885) (lf 9127690248) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 120958627840056) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 89620666875920) (lf 1597579) (lf 1597579)) (node (lf 1515687) (lf 1080983764853276688) (lf 1515687) (lf 1515687)) (node (lf 114912858300559) (lf 1004410478438940684) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 103364025614356) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 1116999921515298860) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 8855220876281263800364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 1004421477313478724) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606779068) (lf 7969903257133114802212) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10134659209) (lf 136352529055816) (lf 10134659209) (lf 10134659209)) (node (lf 67623924949035) (lf 1135002771931070510) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 93467615510536) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375389) (lf 7231970451485188653106) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 94562832187408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940559313576148996) (lf 136347495596104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549)) (node (lf 3440975) (lf 7969930291925018607676) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000343173) (lf 117658683621392) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649227) (lf 8043555121041219354652) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 990896932388569124) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130775) (lf 990873289130475540) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 1080959579020197934) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 981879282807144492) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287348821) (lf 14093639762) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105535) (lf 97867675353126) (lf 2105535) (lf 2105535))) (node (node (lf 828750302433935496) (lf 117660831105108) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150619963546) (lf 8855419035764380090414) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 7305757404690416893960) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 11946262578) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 1008901980485435408) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 1080977167783460942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 101164465455116) (lf 15503777959) (lf 15503777959)) (node (lf 3473751) (lf 111063828348996) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11208302727) (lf 837759151358033948) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 7896026204447548293148) (lf 59926403964965) (lf 59926403964965)) (node (lf 131956429430990) (lf 105014769844266) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712130745) (lf 6936804524210208047140) (lf 16712130745) (lf 16712130745))) (node (node (lf 82209907356971112272592904) (lf 1008913531129298998) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4093943829) (lf 1116987273641623596) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 118758396592166) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 1135024766928781398) (lf 12550627467) (lf 12550627467)) (node (lf 8389107741) (lf 1008906378532257846) (lf 8389107741) (lf 8389107741)) (node (lf 123709622460577) (lf 891787500258377736) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 7674737348549831868472) (lf 3391803) (lf 3391803))) (node (node (lf 1319069) (lf 102260219002896) (lf 1319069) (lf 1319069)) (node (lf 12175328519691862294538) (lf 1135026961187029076) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 7969930265536739541004) (lf 16846250187) (lf 16846250187)) (node (lf 3539297) (lf 114362497499206) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 972891875969794128) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1135020364117164048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120960239353996) (lf 860288693024784392) (lf 120960239353996) (lf 120960239353996)) (node (lf 16040943791) (lf 93468420816916) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885804043) (lf 107213927022636) (lf 2885804043) (lf 2885804043)) (node (lf 95119165653132) (lf 9298167905236374257692) (lf 95119165653132) (lf 95119165653132)) (node (lf 46734814781461) (lf 1004411581171810364) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 7674728330355460833316) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175943) (lf 1116999922454822970) (lf 3691175943) (lf 3691175943)) (node (lf 1515577) (lf 9150404811357684154414) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 7969732104954111623176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 936842188229836842) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638229) (lf 85766739034128) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 9298140900131284402234) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 8117234002149041668108) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 7674728343549600366652) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 95668450738192) (lf 1089541) (lf 1089541)) (node (lf 1351817) (lf 1117015860944044048) (lf 1351817) (lf 1351817)) (node (lf 131405532717255) (lf 14966423564) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 8117459186528457113620) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997286160605194) (lf 878301994572759086) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 925743) (lf 7600878308063751618604) (lf 925743) (lf 925743)) (node (lf 119311441748167) (lf 14966882372) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 8117504231320823922724) (lf 1056891) (lf 1056891))) (node (node (lf 14563860617) (lf 963883580894396494) (lf 14563860617) (lf 14563860617)) (node (lf 11585104750433446215706) (lf 9298086850338686091310) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890977949) (lf 7969795155348894924808) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359007) (lf 7305793456577180106802) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 981879282806915088) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 1080981565829988424) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 6789167508031340363788) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 8117540273311982485564) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 123156241842192) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 9297933718055750565916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750363153) (lf 14966620196) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 7674593222366639472676) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 1135002774548742190) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 1135001672419442732) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 14967046232) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056383) (lf 7969822193439333613606) (lf 2056383) (lf 2056383))) (node (node (lf 972878685320429704) (lf 131952334995540) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4094124077) (lf 9298167915131978907694) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 846751503984590856) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 7969840217733447778360) (lf 3211569) (lf 3211569))) (node (node (lf 1237135) (lf 837769590141796368) (lf 1237135) (lf 1237135)) (node (lf 48933703852103) (lf 8265123242996786741326) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712081637) (lf 7969840193544191967244) (lf 16712081637) (lf 16712081637)) (node (lf 3359067) (lf 8117513256112264724548) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 927848736091652124) (lf 11208417415) (lf 11208417415)) (node (lf 4094009381) (lf 837755298235498524) (lf 4094009381) (lf 4094009381)) (node (lf 102157552558725185994768402) (lf 860288695843356722) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16711884985) (lf 7674674287159932289060) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403094675) (lf 1116999922186387510) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8855401020266358947884) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 8117197971152999383048) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056881) (lf 7305739408983605051434) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 1286173) (lf 1286173)) (node (lf 139100906021037) (lf 8265105215404137693238) (lf 139100906021037) (lf 139100906021037)) (node (lf 9445746397716005191840) (lf 8117477194329896861704) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3350935) (lf 108863999754296) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 1116994970222805008) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 1117024657037197396) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930667) (lf 115458116829196) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244397) (lf 8117540278809540624454) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 118761349382226) (lf 1335429)) (node (lf 12282290311) (lf 131948912214032) (lf 12282290311) (lf 12282290311)) (node (lf 44535523139655) (lf 1004421473286946824) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 7748461254658811691028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 963864889196724268) (lf 11476770955) (lf 11476770955)) (node (lf 3154468903) (lf 6715398563727063498796) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 1004421476776607804) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889492541) (lf 882795694166409252) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237127) (lf 10939433032) (lf 1237127) (lf 1237127)) (node (lf 991289) (lf 8264979110216524578862) (lf 991289) (lf 991289)) (node (lf 68725987057755) (lf 6936723444023752441864) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178765) (lf 118758665027626) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 981870486713761808) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 1008919572671742024) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 6789140486433576091660) (lf 1925315) (lf 1925315)) (node (lf 3490121) (lf 107764756545596) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 102265520603152) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 1135043453861691408) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8191291231262545068174) (lf 1004406080929234964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 8117477200926966628372) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 95668451049518) (lf 10537246859) (lf 10537246859)) (node (lf 7583670289) (lf 8855256905078282829868) (lf 7583670289) (lf 7583670289)) (node (lf 119311441649815) (lf 990902981514461258) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 8117513238520078680100) (lf 1007735) (lf 1007735))) (node (node (lf 14563942549) (lf 1008919577168183374) (lf 14563942549) (lf 14563942549)) (node (lf 103916399583387) (lf 1080959575597416494) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 7305739390291907379208) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 7969885250431186681906) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 1135001672419213328) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 1080987063388209224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958119) (lf 97865930522636) (lf 1958119) (lf 1958119)) (node (lf 3162451) (lf 12617351228) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221798021) (lf 136350381572112) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 7600842270470639566876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396644407632502259728) (lf 12819152934) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 6936741473815424745508) (lf 2039929) (lf 2039929))) (node (node (lf 927837190347636870) (lf 107214598111286) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3825623077) (lf 8265069181109560524844) (lf 3825623077) (lf 3825623077)) (node (lf 66526426865737) (lf 1564780) (lf 66526426865737) (lf 66526426865737)) (node (lf 1958111) (lf 846767996659007526) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 138551552344148) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 8855274924974350483510) (lf 8389107771) (lf 8389107771)) (node (lf 106389051217826615441096736) (lf 7674728314962298044424) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3391797) (lf 7305793459875714990136) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627507527822) (lf 963870381587218448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120437257) (lf 981902372551442516) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355549855972) (lf 7969876222341210996748) (lf 136355549855972) (lf 136355549855972)) (node (lf 3277149) (lf 118760409858116) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 85767544700956) (lf 7315365933) (lf 7315365933)) (node (lf 120410953375891) (lf 122607492759602) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 101166076067876) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 107214866546746) (lf 14161207443) (lf 14161207443)) (node (lf 11437233557518980268054) (lf 9150566939844758159404) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 104576584825608357357895706) (lf 7231790284410349322248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050849) (lf 101166478721066) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 1080987068958376032) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198956) (lf 8855446061760190873654) (lf 138551150198956) (lf 138551150198956)) (node (lf 876645) (lf 8117504215927661133832) (lf 876645) (lf 876645)) (node (lf 3506497) (lf 7969930289725995352120) (lf 3506497) (lf 3506497))) (node (node (lf 1400995) (lf 117653516124176) (lf 1400995) (lf 1400995)) (node (lf 14027415749) (lf 9150566962934502342742) (lf 14027415749) (lf 14027415749)) (node (lf 13429788191944845590572) (lf 990868891083964428) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3482023) (lf 13288439878) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 120960775323736) (lf 1335431)) (node (lf 12416508069) (lf 1080981565829988368) (lf 12416508069) (lf 12416508069)) (node (lf 100949364644900102929432590) (lf 14966390792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 101165002326036) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476885643) (lf 1008913530458210348) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 783720898799976492) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254355) (lf 12819333180) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067049149) (lf 8117459195324550135844) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642899) (lf 119859854393416) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 95663149350958) (lf 2039993) (lf 2039993)) (node (lf 68725718605853) (lf 6936741458422261956616) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326221) (lf 7305739413381651562546) (lf 3326221) (lf 3326221))) (node (node (lf 6936696433977169445004) (lf 1134992876326060048) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 117653516222536) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 7674584201973245181964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293515) (lf 891816087560699964) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 113260637044752) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 774704902646890524) (lf 96218878664843) (lf 96218878664843)) (node (lf 1712209) (lf 14966489108) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 114359142055956) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988677) (lf 1008901980485435427) (lf 11610988677) (lf 11610988677)) (node (lf 3959873587) (lf 8855274919476792344620) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 13959422032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 118758262374436) (lf 2105595) (lf 2105595))) (node (node (lf 12416458889) (lf 1117005970372755534) (lf 12416458889) (lf 12416458889)) (node (lf 138001260109995) (lf 8855401021365870575662) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 8117396129536604045320) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 115460666966066) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 927837185984806928) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442498) (lf 1135039055815114824) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 891820485607211076) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764803079) (lf 878296495806578716) (lf 4764803079) (lf 4764803079)) (node (lf 3020251149) (lf 8855220867485170778140) (lf 3020251149) (lf 3020251149)) (node (lf 15101206735) (lf 860288695306485802) (lf 15101206735) (lf 15101206735)) (node (lf 1693419988264353848) (lf 7969759141945038684196) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 44531361882121) (lf 107214598209590) (lf 44531361882121) (lf 44531361882121)) (node (lf 3422855189) (lf 963864884029325356) (lf 3422855189) (lf 3422855189)) (node (lf 15101272279) (lf 6051162634893771505672) (lf 15101272279) (lf 15101272279)) (node (lf 8658067577) (lf 8117477210822571278374) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 1080981569252753494) (lf 12550643867) (lf 12550643867)) (node (lf 499741) (lf 1116992771199664182) (lf 499741) (lf 499741)) (node (lf 123709890961617) (lf 882780301003620360) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 7969876246530466807864) (lf 3424567) (lf 3424567))) (node (node (lf 6509830173) (lf 1116992771199516688) (lf 6509830173) (lf 6509830173)) (node (lf 12101460473106039095304) (lf 1135024762163740756) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315742763) (lf 891789699281633292) (lf 7315742763) (lf 7315742763)) (node (lf 3440993) (lf 7748569368537659473990) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188989884648439812) (lf 1116999920441557020) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926403915789) (lf 981870486714220572) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 1004406083345154104) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 7674692301558441803812) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 107214866645050) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9298167914032467279916) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 81372987424776) (lf 138003542139083) (lf 138003542139083)) (node (lf 1157563659344281824) (lf 846770195682263082) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 85837127663780156267462668) (lf 1117024662070427760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150084252) (lf 1135009369000837178) (lf 138551150084252) (lf 138551150084252)) (node (lf 942187) (lf 972852293551194120) (lf 942187) (lf 942187)) (node (lf 3195205) (lf 115461069619256) (lf 3195205) (lf 3195205))) (node (node (lf 11611185285) (lf 136347495497744) (lf 11611185285) (lf 11611185285)) (node (lf 13624713357) (lf 9150666042126304673878) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 7231862348601457147924) (lf 7584210991) (lf 7584210991)) (node (lf 3408249) (lf 115462277578826) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p36432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4212bc1f704ad0f1e1cd83c687870e6c1e143bf87360efa1e0c39b078112061cf84808977152c25d44bd8a9612f22b7c5470add414630490508a231524288450d8a921432285c5490a15143e2a4850e8adb151c2b6456b8a8e15aa2b8c5470ae145ae1cd916aa2cf0c748b3511183ee4442847c54b211d06a60fc81a8a12f0e0c84b47318e6206ea8b7c7610f931f943e4475f90061d7a8b6c15f033d0a7e36d829f03ad45ae03985c7078d45a606880cd0059459e1c1864902320c228b2c53f0de2156223fc39f08fd458e0ee835102aa05ea8b0c6e90a86456423587cf0fa2206c40887db0f8643bc0d684aaa2bf1ba426a8523228a45760ef915b8fce05ec396c77b0e5945660ac867d08d613d28abc685068545567008e911bfe123474a455d8a7e15721d5c04b0755454e30386050b3d45461c181190609453e0ad802ca29b077c291914b8a7e1ba487791498cb2451e3ef8801900620028a2c53f03be148c2ac51439c563f5c2448fd0a28339247ec848f203144fe36086c90d4511fe319847ea26b44d443f513d82ba02d40cf513b8dea1a9289cce271f5a123c7cb447f81fa11fa89bc6f5218a17142cf513586a2243a899c39d0bd6167a1a2c381068944c60de81c7028d44be891912d83ce071c0d1512b81e61202894d1290916121474951299d6a124474851278d861aa22e2c5c50b821b6a892c23d0685448e0f38146a2430e7c079847ea23f1a141a24e01a23e38042458e04a23f125c2478eb6a18b1bd4862511d873e11fa389c7d90e25446e08c830aa2330e6c2dd83c2a22f3f047e384171f990d1e1c08346a22b0e043428346a227057c0d251118bd6028c12a510f8dbe1a6a153c385054d44368868db104c2374a886c27704ba36d2823c275208d442e15190b38c26183c2cf43a587220e9211dc1f1011608ea3a4d0b31eb609b43a4506984da022c834442587ea10942095109964a0ab44ff50b38bbe07c404590b3047641bc38b510781c603946705105823612fa834c3950bc241a487f5103807a43ea880c1bd038e052287fc1f1012208ea87ec1f30512080a87dc5a307511d262d185df072207c4045803d04761d241d447858fb21e1287cc1bd038e053a101c04f040543de0f486cd0d7e117c29b8570a1eb36142468d7ca1e716342c78690a1e3040c0bd50ef89aa1562876c6e5071943ae1c885a3074d42ce04590b2a1d341bc39c50e78b563a5a872c61d1d1d19ae86886f30db5199e333866b0db5438e048823882a33a642d28fda829b05340df8150890703f424150e1806e0e9c03d90df8e1e1dfa86ec037074d436e1cd806d01aa0f1a163c02d20aa0b1c18450d98a96415c86bc02d02b6075a86ac7dd0e53204439450d38236053a868c6810cfe167a867c15709ed10e62a680d5087143363bb87e38fca1f8a865c04d01da00b2864c67d02b20cb2863c3810d1a431630286da835318cc07e82ce834f069c0de81a8a15b160485685f6877316d403083b8a18707f403e90c18e761c3e405870ea17f182c31250bd8bba3dc285dc04d032e042285cc05f00fd42de37a86a2a16b1fbc39e50b38062037c05650b18e061df2857c5890b060f0a856c7ed10121fa2855c5dd0be542a62ef826d0be5429e0f3814aa14b030c0c1818d03ad428e19b81d6a1431d0c3f6509f874e17dc84ec7810fdf1fec3f7509b8326030a84ac2971de51d2684a8748a133101c6e050978ca604941845093812a424a84ac8090ef91e663cc88090e71424e04990918266049c0eb508f8ca6049425f508d8f32202438b508b82e602ca844c461210f18243125085838206fc15386d10615420e30582a6a10319843ad881b0ff941fe341850ca0fb41f4139827119e141f666f82791a2541ee04b80c28ae7151c2b950798bae17e633286690db517d62fc85770be941de09a90758252075a835c5dd0bed03b607780ed03ad10e630a8438854b0e1415246ad8a9a185421e46ab8d561afc3564007800e000c83550738a9a10e2838d05303ad1e363ec878ca0cb41943a4478990121e62381c7030f1141be4048748800b001400185df04713c0608d81d68f77177c2ee8f008e0f1c1c3dd506d8b5a4172835c5dd07c941a61f2870b8e161d32833c5f70f32419640487ec8e8b202c3a2479f8b523a62150c38505411c2e385879ea0c71d14405874aa0c316ac2d48d9a8e8720243a1505f87320eaa82ec1f30405416e0798108a0b31f84391c7f70e45415e08f812300594156090811d0059414e08b8115005941462a4846107d210e2827c0f1059d4136139827104b636d2825cebd04f23682824cec504f2369a823c27904be3bfa822c1bf038e0692821c1e70232053a820c6c50d860e6c1ce843ca07f3eac7bd82d51e7940f60e081c9034940ee2458f7e83fb07b40fe503983ea163c162821ca06b40d481c8e8905ae3cb281ad03505aa0b8473250318d8e1afc0af8344919340c446482ad10a940e681a8f54a06f03c4016859b05a140d673b82db1e4940ce15789bb857226ea818c2af057220c2817c6c70d8a40b6035806f03ad40ae15782b91395300636286bf02d614325fbc319023205325facbf709aa132c5fa4bf79802131c5fb5029809a0422813c391092a0e9266ed02719ba00c401a8d8899bb409c67a803b19b9409e0198039007e337a812c1e50719) (ReplayFast.packedGroup 6 0x10428f8c15f23e14966089864103761d8417d525781a2086c1534c018d7e300292ac045018548ce30a9232a1d343a40fe5253854249460e7830ca49f17a412a5223a44605ea926c41d24971ea43f0524981820db488952478182067a922c2bf219148ee089923aa48703c41655241824a130291fc11b098148f62ac90efa1de1a6a91dc5430c820afc17d8763103948e606480c7165948de8b482a6a46b0e7c1ce850aa467035415352318c820bea917c439222244921f8c3f102d2143a914c3e9245146ee8dd87a6a45b044c32090dca45705940eb52298d7e1b0c28781c920e5489e36086c3242d489640b817ca4471cac3b55221809a030a90fc23f054948763b28709065a042c15e8308a437072428751c984220a8c15086d1239148661fc8510a42f084415391c9839e0c2a600c16b2392300290ac5c700e60f12909c23d224b035489252118e3e1e1a907c00f0e9948361f3879b0e09482e37e8624a38f07a48e351e587024792032c04700ca00b2904c1190295481e0b0852f034947ce12191f2a40b16ac10152039b9a09e47d452018f8a1f7a8ffc17d23fb1cac3bb51878dee461a8fdc6f5217d47e63659198a3ef1f048fac7db0ab947ce161802ca3e308f488a51cb82aa472a8f7c15b02ba00b28e5c35b239547b60af9114a3d71b0436486a8a3d31c7c3f951e78c961b6a8f2c689068a478e31686daa3c3014c82e51df8eee1f8c2ae51cf82be473a8eec5e904ad476e3468346a3b308f48cc81c92229475e0aa835102f9475629291d38dc6156a8e8c2a304460a328e7c23d233247363658346a39719e419751c983520d128e3c6fd0ae13c062a58f00a38b1bf487151c38fea1dca8e0c7950fc146fe0838105005946f63d587eaa3771f1425651b989be434a8dbd169054946d615082a70c1e09528d9c7410f0d46c60e78146a35f119485f51ad83d615ba8d5c465231146a682a830aa34f032c20f51a58d1e14428d1c4cd23430ebc8cfc641022612b28cec1190611466e344816305920d228ccc23d0549465e3e78726a32b0fd420648178e5a205a8c9c1590cfa0cba8c8c2c30609463e12b828ea31b07040e78148a31717ec312518983d615c28c3c1e90a7215c28c2c5350ae1438e0f490e2a3070584287518182ae147c8bfc67709ed45f685a85f6a2f70fb4052517987d210e28bbc16b0d1e143a392c7250eed45d686a817ca2c343342ad51598bfa0ebc20f514d875e0f7a8a5c1570cee11ac27a51378c160a92892c6150549446e3838782a21719dc27a50fb839e053a877c7f50fb9438e29b8570a1c31cdc3ed406580c601940eb50dd83761faa867c60b054543163b687e6a18703f431982d0a14b004400e81088e9309b43a4509f83ea44da14fc385053d426e02690a4884b0e7421242c787060b1a845c391213d421631e9160a06f13548a550278706446a412c3852215208e1c890e0904300d4861481f89aa453240dc6e921dd00e601c908a902307e481b480f8a824562405c681218920261c2912490070e4487d47fb872243723fbc5e121c51f962a090ce8fb3070c84247d3808a426a11bc1f1046d08e60f882388ab714fc2ad420f83de083a105c1ef041508360f7820c841307bc10443e5872a0f921d3c391074d1dee020902687470e441d143a987220ea2238c39708e10ede1c983b688df0e5c23744f78a8213da20ec54508391cce3bd87328ef31dec3bc476d8ef61db23b1c77b0ec506ee3f281ba8e571f9439547ab8fca1eaa3cbc7e50fa51c963f287248edf1f943cb47418ede1d0238fc76f0e3d1c563b78714801f1f6400747b38fb21eca38ec7d90e391ea63fb87a88f2b1fdc3ca475990061d623e2c8030f891e4e40187928feb204440747d190221f423dfc8110f7d1d9e40887668eaf20443ab473790361cda384c81b0e111f3e40d87ce8f83206c3e047a390361e8a3b2c81b0ec91d6e40d875a8faf1fd43eb47b18ff61ec23cdc7fb0f351d463fd87508e371fec38d47cd90161f323d7c80b0f5d1d3e405874e8b0320242c0470190121c023dbc8090f6d1af641086bc903b209435e4819903a1af23f5c8230d791fa640f86bc8e6f206435e45818fd2160239ac7eb0b0106ee39a81ba8e671cdc0dd472f8e6606ea384c72f0375003e384800e8e0b1c1400747018e02003a8b9c3f50846104a27ac54109e912a62a184a88957150c25544ad8a8612b2210c5450841106e2a2841a883f151420f43e7872a0f9a1f1c39507c511ce1cb84728ab314fc2ac45558a7e15522abc53f0aad45960f29164a2af0e048ab43ab87320eaa83fc54920fd449e3659126a20b152c882513383ee44ca88fc381223d44ae1cf912aa1cf16a4873420383e6080a87fc5e121fd120e3198482a15f01a485743b987260ee2841c385210545c62d4905e8f3f16ac3cf42a3870a0a8a154c385055110f62a6843c849f07dc127425383ee094a128c1f704a114262a4850887eb0e741fa504f83f2413a21bc54d086d10d62a684348877153421d430787060c1a185c38306150c361c1830c88f70e7c23d434987020d221a1c38106850d061c08340843b07d410e425583ee0952165c1f905950b3e0fc82ce88fb0e7c23e43c587360f12261c54b098513062a584c0897f152c25f430587060c12184c38306110b4e0fc82d2859b07e416642d183f2)) (q (ReplayFast.packedGroup 6 0x4d4e1b986a88e0b1c6c38252858cfa4a149225351835a15729a6c1e50de219dc28b8361257a4d2e8e1869aa5d74bd404152e3852e08328e2c54b0a9243a6079847c89070e7c24150698dee14e49484d1b950e29fe28b8a7e903717743b3c5a325c51c0623291c48c5314fc290881b0bc3451c32e457f86320c2a239c56708cd0bfe030820c84771d9c19642078096015c01784692696345410390f508060ff46bd8d871ae209fc2d281fd011a1774975420780ae012c68a934b002a081c31386291a620b9c6a882ff08e635c41fe83f71b0e36146bd934d0e2e41bc1688321066208ea239c3e100964d2c02b8d15040e0b9c6a886291a62189c00a80110afe05cc6c2840308e635ec6c38d2705a20c848348415082e44646b4457f811a0f84025802f2696015c68a820705ce35443148d310c4e15fc00a80b10e2e41bc3c483e709d2361416884730642361c11dc23b1a4d081e02b804b1a2a4d2c10382e71aa1081e02580571a2a081c17fc27f1b0d081e02582071a4e4d446b8808d269603a401784731b0a05cc27482ff016111ce02580571a2a00540098011080635ec6b882df1a620cc4168858f0b2a095c21c83c301c635a420b8a02840f012c9a88d7100ae34549a580e9005e00541cb82df040e34c217fc4730f6e1c5a103c2e51a8609946c385a5040e346c17f82cb064243a411d42078b4a099404681ed040e1ce40fe42078bc241bc3808581040e1fda9a8c057009634549a5802f07fa0fdc6c38d851af609fc2d2934d269f1c7439f81fca69b038c01c534b8096015467f53498d0614229a3c08d01594d160a1813103ad4d0e04685dd07c908ee2ef826d04751d163a281fca6830bfc167533f87960e9a93cc65324f1419e04685dd20ce0f9292fc37124bd339601d803519c94cf6121816706811d163a2873aa67713e48954c2385e2308a99cc0430b4e0ea299bc1490462052a99ac6eb071a4cce992865ca663312c6348c7905be30ea995c2f1190903ae075932aa65f169c02181fca637169c021931aa65b1d040fe532b8c5211ca994c5df0bed4c9e33785d6a64b1de4403532381e640a2990c04d032e416a974c5bb25d131a66348c4b07020e0c98b82cd0b0e30ec61590fd193e0b8c1168c86a63f0a1496d531d8e860832634cc690b4e32aa634d317195630ac6348c3aa5bf177c2f94c69a5be31a42478cc4a5c70ea484e85f298d3010c97181fd04b2096c96d8c68a6374b8c0fe531980ba01e298bc3810706490a98acc0d040a08ca989c48f07514b8e971873ea62309fc0fe530fa16a17ca986c4e308cd4bc615885f2996308a40a74c5783a2070c0a74c0d8706315c1c285bd043a00448b88cab18ae08a460d8c5725e230341e68cb0981b4c342d3838318ae0e141118229181a16f410e805b25f14c3662b822318953036021803718194c2e2ca8256a61307f439f8785074d4bbe1c08383070a0944977824ea60f017c97cd2f9074d4c1616682cb0b1e007410e5303812e095a980c08b01594bfe3c287faa5fb0e041c292fb8bd6028c12b52f98f0e1c5403f52f78f9212b297ad0c103f94bce2a280cb03754bc61c183850b8f171c039821ca5df1634976c01b04394bae39c873f0e7a1e2438e87ef07ca02b422585f2a5c3023497052e9895e4b9e03483c4812302442f083e6a5cb023405852e38f0a0ea2970c73f0e3a02c296fc38107064b7607e863305a54b6e1c0838525914b6602b92d78b5a417a96ac1d10386051a969c08b01614b4606e80aca59f02b40048078a59b01548b852cb833240a2964c097049d4b062d481d103864b02963c4af258b16ec1e244718c5203ac23852c380aa417a960d05f257e01540a352bf8b520eaa952c46325494af61b090eca57719e439b52478382072492352b986a6044c32082bf06220bec87691b38eb61dc25cbd1b325722e5c22589faa573114c22389f2a36727f45cc8449176d0e8e02183a3236607f295bc58f07864aca95ac1f703ea0a8a959c4790985478e31891e2a56318fc15f831305f11a7633c869ca55f0c5c7bd521f805a45a490f52ad83b605f2955c2a5054e090410a859ea55307ac08d856f0d821302953c63d09a21962952c6fd0ae54a8e08d8148a543145c33b86e303be47541b590eea53f0274049840c8d6703243e387c10f521f6c20f86b32519437e02e803700fe437c1d2529d82d61a3c286523d8dc648f294dc6fb25214a660f591858dee461294bc679065944561b79114a52b14d437b836f0d514a4e37185170ab54a460f4856ea51f1bc4946502f8d8640bc153528d83c6113c2ae528b8c82044c17e52898a4a05f2943c75f0ed14a163b38818a50703dc01650cb812e07dc86552818a3e14745f6517583be055c28c91750ab149fe13c82731b2d49f66e282711ce949ee93d8af90a32293a93dc5170a4a291a825d04b04e609c46f95279824a130a93bc63d0cb949d60ad819e81ef03ec07b81d6971b19e433b8b8ca4e7147c1f352718702057c0eb526f82be0d1a936c16107de143a935c6bf0c4913de33b86f102b213dc3e7880d0d3549a630a80d5087545ee0ae80cf22f548c60899230a4cf490c81a52658ece1dca8f6c37123d92e6e5cd8a0d088227fa5cdc44f08922e6a931c53b0d51447e0af911ea4c30c444ef525f8a7207a4889525d82ae1474878525b87ea) (q (ReplayFast.packedGroup 6 0x34329abc01126ad514e87286970ba62c041a5830f06322adc31f89b328a31bac0f0838d289f1dd4400865aa1cb16ac87285d3289e39da55cc31706222ae2a27c31727f1508673494211a0551361989388a8971eac40254498312030aa23d09d1005511636c86d70c2a446400d80d1288701c4851d1b521460a82a20d3a1077e006c068939f236a0cdc1505063a0c608323c6c7470f1a0ee2a1fc2b91359439634b85ab21c950f69c3837e9d370f2c74d50afa1ce42bc75e542ba85650f468383cb1a1150f61e983d91d1550ee8738d1307b23af2a1cc0ed00c950de0f29400a86b10a403983c2a1cb08c49f886150b061b0c2d4941f1d8a1874a1a81eb21ca50dc2b785370a6a0dfaa1bc1eb27e21b2c36b855f09be04f40989387280645541bb837f08fe49c40af829d069143960f590e50ae6137c1df54358c3a4fc430a84671d6550ce5cb84671d61509e31e84d1284d50c626f923ea85f1e7ca16cd15079a3a8aa15cd0f1d260f3474e50e59a1a4394a14c3cd1d35509e1d7914d095a1f043c854258852508e0399118a8430f34735541f8572269a8e0d1c10ab950760198d06a15f0f541e590af1d610bf63fe88070eb61de417e81ad0719506e19b809f2369506619b8254a82f1de41c654158db21b5c16782cd066603d40eb541383ca1782a08c1df0bc1503e0e79053281b025c150540b8382064c83d82a0a8130ebc25654078a6a1a8aa02c1e509b25002a01c2b9135543368b290cd2049500637891df20494ffe1578a9aa7fb017c41153fb9a8203746e253f9857226d29f9c31713690a7e14d86cb0dae1b0c368837706fe057c0c993f3053d4fde6f580dd1af14fd601180c2a7e74f641a453f1855e4f8615c89a08d2f4f842d5869727e23a222f0c4d90bc215729f8c3871ced4fbe108857ea7d71c749a34697861e1b2c36186a50b564fac13b93ef16061a5c34c8ec30f3e08c42e98d1516022b2c1eb83d91d663afc331855f100a2bec3f18554a7df1b2c36186a50b564fbc9f540b38c7e1982057c0b3000602ba9f7c27727ca08c468a82271ca601743cf861d1d6609dc2d086991d860abc15c882313420f6430a8ebf27db157c23353eb8b563a229f4c06922314f9e2248ad89d0b101c74253e5857226da9f1c15f06894f862d58ec4a7bf0c5c51953dd862e3d529edc29b0c2d2b061b0834d15814f6607a82cea7af00dc3c3871501054f5603483c2a7a710a49d050afa15e3a829e8c319209d4f3e9e7827704ea36929e7cd9904f23a1a857c429215d4f3604f8252a797056c07f52f5806a4bd290fd2b5243d4aae85992aaa4b3150c92c44f786c213da935c6cb24d510962f18424858f166c163508b8b46422a989c04126254cfe01e933e8c531b7c31446b3888a1aca1d1c5a707454a260ef9288a10b133c842539381f24e4a9c6c1df271905f628c817ca62300ec98853bf807a0ea2835c5a320d54a0628c9280a05f034481751cf86da473a8acc44322b1452e28e914a8aa3169c2a8539b84da4efa090c121273515fe08c857e99cb010c67252b38c964aca954c4df25514a563429294a3e30dbc8f8526d8a6649b2903c1e9240d47560ef91d4a37307ac8dc51038722440a3fbc1f10fed40963789024a453117c91453c984de096c77d53c781c6039466f53c583f207dc9e1c37727830dfc0af8348a77f022c2ef8238a77b46d412753bb80a64ee60cd8108a76f03b408452418ca649029dac5b70b721b6a314c4d50c514ece31f82faa76316ac11953ad812e024c1524bb38ab6492c20f4b95a75a2ecc4fc844917292e5e5e98b96a75f058428653ada75a113c2228bcea75b28942208a06a7570b9468a53a98da21b2c31a9152a74f16442c485d6979b2f3450f844314092f362228451179935966b283d707a23eea6b2cd650792356a9d1c1c7037e068295bc01d023e4ada5e9d3a3274e11142288bd2a74f4e8c504844314594e962f183f4a747113c226844114154e862df83c2a73f1b64368854b024613049cec06d03ad4e6e10b830a96c32d842228b5aa7334e6407280e319d94e666ba80dd1bcd4e5e71f82df1e794e5679c82df1c654bd697a8078a72707340e59391a3c60b429c7c1130c820c4415f84ab22de48c29c6c5190ab14e0626793808c1b18342cf52298a560fa49148571037a070428786cb20e54e2e064844b0bfa107a860d0c100f14e2604b8254a70f1b0c36586a2a4571524915417d82ae05f29c2c1df02f505f60ef817ca3af07748eb5383856a0ae44d853818dd249da238c49d08e14dfe0cb8097050e488268dcd1b150145d63749174a6fb2f1c5f48449142d445611e9114a17300cc85c537b86e21a9a9bcc0f1021145ae008905e9903065c9104c518a961534640916b18a11c363a1870ca6ef025c129478f8e2a1e3a5e8cbc30a422f422a8c043074d11762a8845ca6eb0ab458c5373804604229b8c46b17894dbe02e8820a42348441d344ed802a417a275c4ed09d643729b6c54b0a9a316c8b58cb481d713a4075536b81e20b429b4c0a708214d9e32c936590021fa29b1c7c50e5d1ee62ee87b90e0e1e6c3c183e70006200a9b0c19d0d494d7e2ee84e907c54d762a38549150e2f9c28c8beca6b715242a69359814617ac1fa53578036030a9aac33106ed1f3618582cc89b7136c3e6877e80f701ec055871b0e21) (ReplayFast.packedGroup 6 0x163f687f320de1d0400281fc853f11cc2c485850db21b5c361829f04de09cc12d90db0c2a1dbc04290590f32119c0f59471027604bc0eb829d1cb63bfa3ccc58908e60a7c838876f21b609bc139825b010a416402286152882161c36187d305662e5c0f585710ae614ac26f90e308f6289c50b8bcd20f611ac788476fa1b61854a20825b04e607ec3b782330b520a6c1098d251e0e4e843cc476fa1b61854a20825b04e61614361876f08ce07ac84094708edf185412d827304de1614361876f172e07ac2b99081827a396c6805071856a0a7a3e9c0450db21b5c7d48f0f012e0a743e990709e1b0a6c786476f8b0635e47d48f0f053616a485187459f960f347f2429f814e17ec368829f00ee1d144d98acb055a0784553861515b2032422280e70e421c8c3d187e1083e0eb41d78aef0236130426284df251e2bea3a2c29f00ee11cc2c485870d961b0c36893f1283e18547858231010a4e849f7947b0e8a119c202840707f607ac954856f098a04ec27193f928061b9c31f90590a1e11eca0393e50cb24504402851b0ede2bac8a68ad4a0b3011404a914f24a91d169f886151e160a542d0947b045216a42e993f9062a3d6c76680430e893c660f184d90aba41640734ecd9d9a3d9c17fc5b505fd0a7e23981fb053e26cc56582ad03c22a9c30a8ad9088a3c6411985d3040a08445808ab70dd618fc18a85e115f646e457784d121024a2a78cc9b30d2b0c3c36586c306320c7c55b8b010c7e51441a583610d4a2c0a14fc47303f6161c36193f10c2a1a542338f190466174c1028211280e4fe4a3d86e70c7e07aca3884c50cb21ff43ad829f157240d415e82f89e334fc430a83fb080e119ca0f86cb0d860c3c18c831f03d651ec9fc94710dce18fc26284df0cc2500c40287c9287e044c25684ab075e11a4235850915a91a56a0f93f10c2a3c2c23981fb0d2a08cc2e9821115723dea34ad41f27e2185478584730b0e16142c186c30da20c3c18f93f9044e51f418c947b0c7e1a5478c90a3272e505416781a9039e033400a84c30292030c87184e48d2b1b9c36586c30bf61a949f28fab197e405432d869526c951f6373830f27e2185478586d90dae07640df81c105424e2404b909b28fa51ec31f85e103d64e0aa3ec6d1061a0cc471f82e71f553c2e228844313513c0e7ad8d39079a3d9a690cf031e160f34690547b8572268aa29c0f928a551e60ee836721d951de3e88772a8eb00ec9a79300a8db00ec9a780ae9acf3efc6bf8d670796357a7dfd46d1f7e0f4c7ea546d879a0f647f84f0da86a34947838799879a3c320d5ccff05be34c20c0c79907cd05fe0bf81ab0301518688786b70cb5513601f81fca877144c35454398a6a2c0aa07c41f28170eb4260515f8206457a872c19b082142be137906184e609c46e94f198db21b5c0cb92210252033404a81d69cb7392c16f8f19289a3d1a72cc52523aa43540c04e018ffa196a680c26f04e63eda34bc3c301a20a822b1c5110a7911ce87285630d2e34042d5945f0b12436c30a829b28360a749f4944128da42bc72c83c928d211cc9f68e009cb341848734e018db21b5c9c3837f06ee068412394388ac71a5c87285631a0216ac02285890b0e1b6436586d70da2436c30a85a90ba608a49f494412836502c2bf940f03ae0a7406691692876396472d9255020a0f240ce814b2866119c1fd84df0a1e11ec70082b528bb2fbc18a8b68a87739d49e3c2611ca934062b190e51a02436c9d8829b0b56517a680c56321ca16142c193b10b5216ac9e394351a0250ec9bb94609a03160ca1a85ab0b520a6c6808e591cb60f34a2053c78b5616a42c2945d278e436c2d085830c2a084c14d83c31a02396472d83d727f9436e15a90daa8c3340472c83cd1cb5517ea2f9460a15f412c85783cb20c309e483045638462158aa39c24706ed396672c8e969cb7396c1308ea0a8830ad4a205449812a5122a38c467080e15baa37ce9704f2366aa36cd9d28d709e475054699d6209e46cf4e5984c23962a1dc2b52875519e37485e0a8cb14c4351543da87a518ea3183db07aa341aa31ce8f07b23432a1ecd0f1d5a0f5c749543b85562c8aa17c16b0691158e2d590e50d2e160c2b182b50b520acc11389fd287650ac13c942f21b6428e30a943d214550be83e904b07b241829e3c0e5278e0a6c6804e5f9d7a098472f4563856a436c11382b50ac618542338567288a50bca2054619cc2097c6d2540d819a50329e3d3c701ca4ddc680cd1304c234023cfc79f07ae3452a2fc27904c23652a2eceb1286609e414d93771b3d50ce75882611cb9158e15a90db0d8651042d482272866158c871918506fd50ce30a8b97286650a413c945ca8533434a148e8ea8bb367ca22943da2320044a05456383d2158ca1e541b8392506c150545b80e212dc1e2545386660b42a20c2b313f9436e15982ab1391428ea2090a321b5510e33c923aa1b7185436c86d7078e436c00d9442a80f1b2c3619406a8831854a2050a38c2a1b6436b84b72742006c06890a2a1cb1a5c2d590e528a62b2ca2d834b0b061b442e98b010dd616a411480850afe26cc55b82ad03c20c5431f8aa7071a39a430a87750786200473583cb0cc1516e2c182330ba616a45808acb062e340c734942107ae50d473754598dbe1972a2bcd1501ca3acaa2acd9f01ba)))) (q (q (ReplayFast.packedGroup 6 0xc443d64ecd8a7a1042452d41f114a134ca0148a58c261854305941f08ce0a5476686c30da20ae40f28d210fbe1f14a46948b114a0c7ca47c4e10ce1522e783948b077e26b41d78fe6a91b0a5476681e51a421f7c40086ed0da24fe4a3e93ef28f5522e108831b0be1522600686130c16175aa43c4bf0976048c1e15485873e0e6c25d5483869a50daa40c1f9073e18cc2cf547f869a2692452c9a91346468c4d647d984221f6244fc8a5114e167a44ec89d113e167aa3ec315016551c629585088cc7190408986cb0da21f143af8662a8bf3c345774af195e213442648ae695e32b7c26b8af0a8a311140648f0ca88b415c2604663895648c423482bd0c69197e33186b10cbd50d6416882b0b3d50ce1558756a73f4f541df83c3254600749cf818702112aa64da82ad15512a6e54d82ad134d2a9655289b09e1f3c3ca19541182c20682a05c11b28154ffe06b81d68fff14c4287400d8ba200323abc2b313791d5615f863f05d61d5c3aa81b327fd1d5e17587550eae1d943ff832d0d5e196a97bc805075e044c97b53ff8eb64eca9fdc63f27ef1ba4a085397935211044d353958fbe1f7440087f50cba1adc88750af82aa110426981df0a4642ba975c09b04a53c3e1398f0e9cbf4bac72f4f0d82263c329b2c67702ae4c7634d881702f53c3e787825b1d614c2633c832a9e1b0ebc3208f0ca5d7096c1398f14a51f0d84866504da09a517a8ddc2ab138d2a761568a9ca2c30ab45554aa5855a2a928aecb0b057e2c5a8adc6e90ab90bde3ad82f6a15f456c2ab50a38046007406b42f78eca0bdc14b832aa14304941864e5986d63962840c113095541c6a0691b4a0b345742ad4fe588a63f9280ad3e713653f9622389a89f7f43542ac4f19a72e3aca0d5c1ab1a291e363c682fe9e231b8c29085589e1b46ec20f4eef8a4a0d9c8664ee1a1b64fc2766cecd154a2b2430a844315ad3b36226844727fe18545614e5b80220f0a6d6c6f122c24092693c46b271d3486376855c9a331bb42aa4bcda72a3a8a3fcc52d0a1d1eb61af94368e8b06dc20f4735a1b64fc420d400d8b160032390d41b03ad1a5626c8675888250da31cc7451af1187e07c81d68bdf1a647c34473806a4baa14fc35f219908de02e92f4801b11cc14f800d0c2a436c30a8237083726cc1568aa6801b11cc14f83930019082e07289fc801b16142c18617052a11cc14f82370b4217ec36889b315962b642a280c9088a174c580800d08ce501c58186df041608c411493d503c2106c2f793110e7a1fbc2f985dd0bb610743d486bd0c7e18f455b8aef0be3049418545ef80ee03246d680e70e421e8c20e841f0bba0bfc85085f28837106c01d81fd0e721d0c77482ff1fed106e18b8dc48417174c58086df0b522b2c22280c90a8a0a542d085fb19ca07f439c873f0e7a1d0c3c287ef08364ec418785ef0be615f42ee85db083a1e9c3d488010d7a023c31f880304163b722f7c1e119ca07f439c8743088a032477482ff083e1eb43bc92bc88370a542d085d316022b2c2c18227053650d41088ab7062a4fec8dc876f15de0ebc777400d88e60a7c11b85d3160216a44d98acb15b211142c285830c2e0a542d086d1001a08c411493d5202a106c98887390e863b3418a93ef156d106e18b8dbe801b11cc14f823713662b2c222829503da16842fd93f719ca07f439c873d0fde1bac0068d210d2a4ec2006c5df001a17c21d9c44d136108de11b839384e209cc6fd4237a7e218547838545052a08dc0f685a10b0617eca0f93d50ff2186c2d482310ba608a49fc83b326221ce43a0874308360ec430f839327ca4fc430a8bcd1dc2501c2334393872617bc39a86750c723b743f483cb144f200432c441ba7e218545e6941f1e0e17ec7f3940300ee135c1ef8ff30f224fb43d1841b08210ece9f88615283e3c1c14a8a2707660ec46d6820d0e861ce40fe8317008636ea513c3171b791fe62c1823727e218549ea85a10462174c11493f91fee1fe43a1873903fa0c5c01d8dc48ff34fc430a941f1e0e0a5430f8ee88c774c7439c461f87660ec4106423783f608dc139904d04e2436c857907d053618542d48dd928820f5c1ec83cd1bd6412c6ef84670ace511211bc61f0b4216a467281fd0e7e1c7438987390ba64fe437393f10c2a2f34783829503da160c2fd87f908ce501c9f285ef001a0ae411b863b263233cca01934728da35c429383f91b0918ee9f283611b5a3b64a36816f06fd08de9f88211044e0a6ca1a947b1a4e0c5403c805f1ddd023e26b8662801b41bc2a287f7047208dc006808f0cf210743d486bd0c7218ec2c047f98c3e16842d48ce503fa1cfc38993f10c2a2f34a0f82950ff234846f68ee11af6037498c47f983fa1ce4837939b1bd9187e9f88615179a17ec2e993f90dce187c3fc87ab0b4216a467281fd0e7e1c4c39c874320de507c7838583144e119c72d8d191e1a3ba498c8d869a330a542fd80c9271610741d683b307620f8410684111a32157c7df4e5b8dce187c3fc87ab1e0e4fc414a82350fee396c20e80c505413c1e15c89a89cb74fc4108822728f60ae4a3a83151b89289e51393f7081a0eb44d4841b87c2106a692c44f0dd23c6268ccd2505363462690c6150536084c9d08d20979b3c2c561844b134d289e6bc8fcb1fca1f4e1e6879980864c223b7c5df0be6) (ReplayFast.packedGroup 6 0x85c82a8074a9ab0b7479254d380e64e823e9cead201e3f846ba8fc90b4a1f4aa68c3cd26dd06be31f81aea99f04841635445a90a511253ac34d06be0d8453a54cd851e0a4c1b68256a99307dc0f9828ea98f5324a6394cd099e246aa64d4c912f1533626c94c696bf0c5c5af54bba9762edaa65c6eb0dde2ef2598c4d709a22cc41578bdaa993258c2668926a98f2574268892096df1bac18788a50eea2004a3e86610c7a2dba548ca61055e2a42a61d4c31519531636c86cb0dae1b0c9da8ee10b0a185aa61c2af14b953062d18822a7bb0d849ee51fd83ba0d7c45291fd02f12a561af8361152947fe0ee835f23fe2292a5fc6cb2275294e1af834d14a552f61af834d14e52a4e54982af14c70d7c1b08a6295270d7c1b08a929cb31b6436586d70d863962603cc07055e2d32a5dc2af16414d461af886a8f4f0794a1d47a3875e107c3d387a30f8a1f6c9a89408a9731b6436b94b7812a024c0eb47218db21b5c14d829d0e4152be008801301ad523603683c28e8b18f41d78745095952262f28252a82f0afc91847cb813e075a0d7cf0d291a06bca0b87ca95431b0c36884df286215bc2df8aa09cb3171410e49bf83be39623abc75729111f062db86168eaf0034304860b0c0e1d5ca5494331cb60efc3e0831905660aac4df89c3075e0c5c7b747c19cb6182ca19860905660aaca5786eb137226fc4e1863f09a252343e087fd24ed52c621f92988eaf182c304800d29520aaca58875709b20acc4df835d062e19d2a5ac4d5099e2cc2a59c2731dfd52c615989c6a95f0acc18a89b8a95b13648fa53c9a79239fc12e8e5ca95707241a454a985560acc4e554a7875a130aa52d2870651205e33b851f02ae205a944c39f253a25ca7dfc5251f7e4a22a51c01b01a246d293fc2b31459443613982711b2109861308e56a08f411c886527da4fe49f2a4cc6cb0d861a92a49c2b50566214a929c2b50566215220dc1f703ea07e4929400d801a175420d54918da2048484b812527425204261547b911e22342cf543b88820ebc2ae924b234d4e7e227939689e7007c1e1400d89e62aa4279800d292a135c54d52f78c7e523254ecf1903560f445e64a3d8dd6217e31f92f728f90036279885f29122a6c3048e5b001a0c5c54e400da912003442f488788ca15ca006c4f30c122a6c72d939f062e1b448ce81210afe07ac279800d0d8611942b888872072524c29c8a3d29454e7e18783191539396e0f586070c121b0c36884df286215bc550ce5b273d2a763758a970c7e197440287c928762a74156948d154150ee4d4948d135922960ee835f0719217e42f84f31551217ea4c88a510bd4a3ea3d814c90bf13cc42f8aa4a2c311d431a485f862e526442f928f2922458437484f30d961b0ca4f834b152e18fc32e88050fc650ec8b24a97952e0ab44d1549fa04a526ea4d8774a2c313cc8b054918836181c302800d0da2046418c8309213e5244162949290bf106ca4c84f3001a0c5c37486cb0d864a3c42f94a11476293c31f865d100a201c3f1877922ca4094289834b0d51217e94786070c0a1b4408c83190afe0c24a0f8121293e528442f859f147a40e4a51c3751ea95286291829ea93f0dfc527835f1ea9527637493952289526e400865ea93313cca4a48a589aa135c564441b914a13cc20d528f8a424a3a14fc317053d525e0ee836721da51669929458a86b163c2ca8616910f181c30284f3001a50d444382ad1109221e303860509e60034a1a9153055a221aa4aca9f055a26aa8b0d161136d205e0bd8817221d50e69d084c2a79b0554979509f8a764e1a51eca3d0696181436593cd213e0d7c42f509f8db21b2c36b86d122a6427c0fb81f9287128f61af834d1479524e1bb8ac11ea94f361628343279a0d12a1cd4390619524645488ab0b3d4c76293931ca3eb1b7c8fa5489801a3b82a2fd45f0ab151ee08d84e4a8bf1f7c91e88010d6e19628fac1df23e943c60aa835521e150e60e38348a83f07d40fc8306a80717949bb5395a28e197a8fac36b0a4a4e542ac4f078a86452c33b88198fa22062770c5b70bad2b66394817a914b18642798ee08c1b184430647e985622a623d4c1e50de20c5435ec4cf0aba4e0c3ef461381920ebc359841f095a1e8c35891f489e7185430588a515b226cc06486130bf61b445728f0709e64fbc18f8ab7159652442228aef09923c32279c7e90c2a182c4528ad90192003445088a321661b0c2fd86d116024fbc0f58ab70ae60c540f086eb0c7e10fc35e8aef0996044c9c184f30eea4af458146bd83d615cc21f856f0a8a441491f8475075a2bd420f87a90d7a19dca1c50158a562bd23fcca4b06ce2c0a3f4c8a5098a18543058ad9019217ec36893ef09be2adc5658aef0e5f111478644f38c7a151436585fb27061e9c39787e9083a054c27983e10ff22bd2783c8a50d861b447839015063e19c280ac8a51e0e182c30a8afb202a2b644d980c90bf61b4426293ef09c22adca2f8aca9e0f18543058afb202a26cc5728b0109aa078c374855d0fbe200436893ef28fa2ada452cf07114a522430986150da2500ca0f84c9063e5244a1f4f07914a522430986150da23c1ca0f93ef063e138ca3d9491077e50fc1d783111ed5435e82990d6a92350c49ea91b8a91b044ca045383900249da452c8a52705522e10980748f5b)) (q (ReplayFast.packedGroup 6 0x28d44ee863f0bc154b63048c07069653a2a95d48d098551469ee8a00952b2c445978b2728a22d0a457c2ad116a22bc54a88c4aa53294452e8a9514a9542e5888b4f164e2a5631f83151529217e375898f1322262c42f8994a97f1bac50089e1141e217c5114eef940228c44f08a0f088218fc18a86948bc32d843758e29205628b40f28eef0bc21134060899aa92318fc18a9334a827169c3cc51758b6e1744302860929212776a8589dc973b11245ce442f8eae03042174a9583c652fa34ac6eb282510be8ba86210ba210bc18c8695152952fe374844f0bc11a5630484c5061e17ec34a84df2a364a641568a6316091a560f082ad0c12131418795230d2a549c1a594beaa4f4cd4a4f863f16151a56a938a5514ba295c5318694aa4f2a4431f8b0b1dde2c42a91c2ad29762e6c53087ad161d2a563108a9506961824262830f29d2137ca919525a532198aa91c6eb2a3219840ee8805131e26544c8898b0f924bda331c99d10b2277c42b8a21146e07748a986630eea4af2a74d523293e276ca748998952b182431084c5061e16dc60384df077e18241879299152a1bac33088050f92547ca8c81dd131e26544c892f71315547e1b0835f133d2a564ff8a0d14422a541d78fa0980f1824a9186090d961b0c3758c070d52144c32f8805100e1f8c3bc9165114a2662603cc072a3e54944c789990d2a2642a92c1dd1dde4cd431f89daaa3f283ca928a30980f301ca8f83612a4b28044f0899f08821eb2a91c99d13be28bc5cd87ac960b078437582ad29de4cd43ba863f10022c140478b06aa430ab4466551f93220d9c507551d8c7e2c22a8dc2ad24722c3c5928b2d0e5e2d02a8cc6eb29de4c9433048b5855a22d2a8bc513219954561578852aa270ab4586550b855e26e28bac757018245d2a73c3bb00e945d6217950b22ea13141878b6109be539c31e94072a230ae41568a5f292e2d4a8bac4c5061e0c6426f8b6129d645d431e950f855e2a444cd52bb8a864aeaa85c42f2a161314187950d96c228b43748b23272a4a32a85cb61145a1314187831929d65426157899b06be527a217c757018210baa81d503205528d64e682af1469541e1e68ff2aa0b07ac2b9550396c25314a818b2385722c8aa81c6c30da21344a7381eb2a0350c42148572a9f72d8436186d1298a38a426881eb0ae610a491f9174885f10bc36181eb29db15bc20385729523077454854eb931226e4a74c1dd0c7e2a42714ce2913f95346a739175a9a2270a516d1751459539e15694e6885f4a0c2175175857245d2a73c2b9167d28b6a768a2ca9a30abc50f5283a506530ca6894e7055a2c82a73d4d109ae0ab459a54d1855a135426c8b1ea9874bd44fd84d714294bd626c84d513e94a0e94194bb25ea0ab459254bb855a2d3297ac4d3055a2ce2941c9ff145e134c50c502b96c240ac15c917509b22c8a8bac2ad169540ae8158a2d09b227f2815d4ed09b238a615789bc96c32d8481582ad16a12d868158a328fa707942ae46618cc202cc31e89d6885f08b4118830f0b6e029c3ab82590da210bc2e886210c0a182405c80bf0fa65214a439481063248fc1e1905f003e00748a9810908ea440495193a529d2076420594fb20220a342898b95069638a48ba93350c7e2d844ed5175889e45d2714d0cd0356039451747d38eae09642db8231045a10bc2e886210c1202fc1df905f0fa5359650489fb075e2872603cb6f055a298a5b7c35f13311f4e1878d750fa60c644ff89d113f6263c31f81e515230d7c99a442f845a089c11885b70eae096436894c5274e537c2eb85a10b1602e405f8a9120ae511494184bf08520eec21781bd026a00b42058bf708ee03f4a7d94e90a7a50f480886931c52539c0fe873d03561fbc1eb85f51fa92a4618c8231045a5314a6f85b70bae1d5c05f85870b42089c12c86cb0d862a4435286a306de101c20082cd29f635d4a1e83c52022016c00e81090356039497a4a91861e1d5c12c8a91180e10a4217840b29f6144c8088b6f16e22a4c99a81dd29d52dbe2268b6e980f0c3c6038b7115264cd4a6181e51aca52ea603c259180e10fca68834b29870c3ca1b8b6f96de530a603cd75180d534612c82b915265342548d02b152153b615789c6a5071b44a4285b70db21b5ca6285d70b16415ca2284bf077610cc9414c079cb2187460354cf8da2533c18494ed22a553fe6a580dd1b9d53f669e80e51eed3b9659082ad13f51f4e77280e50fa553ee72c8ee50816039428989ff13a227eca7cc6eb22ca451ca3e4e599f92403c72c8eaca2eb11048ba8990980f35fc0728c06a9cf1134228861d29ce271a591c2ad16454d4e38e80ac8c3f1b6436b80f50c3d4aee31e92bb0ffa4a9a29cc6cb0d8614e49a954f784860292a7ac6ef071953ce1158221061553c604f94e0a38347041ef4e29808600fc71454ef8dd60e32a76c02b05a1536e8f994db29c153ae86694c2a9d31b2c143834529c1301e75e8fd50b4e301a9b7c5a327f93b966878d7f1ab639662d28798981301bc72c4c079afe3af49b78ee496e318f431f8b709523301c5488eef181153467c98d4b1f3a3b54a688e82a9cf3b9414b8f14a9cb05cca3654e39e260a5c77154e18bca095a6bacd651aea3f241e68fe0a9bf16a477054dd802607fc8c754db80460b42a6cc5bf077d535e00f801b0022) (q (ReplayFast.packedGroup 6 0x5314a6847c183d64a440cd81488bc32d8436585fb023604642f094d113ba1f0429783f08f83150c36f82b906c22e343b1937488672d840dc835503d60b1c3ab8a9308660de414982910eda04644ee83130f8110ce0dc8a9316c20d5446482c70eae20744ee831308660a3c1168dc701ba08bc6a1443383722d844ee831306aa1d5c16394c90486178421982830f8337547aa80dd04563542219c5e503d61b0c36c86d705260cc419b81d70f8210cc2168573164620447bd80e31b8d20460a2813d1539178646482c70eae414c60481ff010e08cc09494df00b108ee0e381cf014a414a0dcc35503d60b1c3ab86d90dae17ec36885e12a4a457c29c8a3506ae19e40dc831902324674090876d05220a3c0ff94f3224606149b5881103ae033ca1a41b996c21bac93089dd057e1d8c0dc81b504764eca8afc5e106aa07ac16394072a4a2d8437587570bf628d41bc867905221db408d811929a2498491d89dc8bc30d544648757058e5324a9885e1103b07ac36883190232467409082c323ea0a3c0ff94f30212051a2f0cb610eae0b1ca6488c92a6254a43759261114a2d844ee863f24c21baca27435596c21d5c1aa85e1103a1d745b083550bc228b415682b9297a2c6452f815522be2cdaa99c201051d2076516953328bd1db636c86d70bca095ca78809b03ad1d8e31f8313057e20743b1876d2a734ecca9bc1b3065954ce0f182ad05720d8458c86792a4e2cda2f0c757058e532446495312a5e1782a98c6cb0dae1b440f3815f06da49bc0cf83450486041c08291bf20a654cc93845e196c20d54a2f85e11459520e6c280dd1bf147d616294c90662536c0ff82928bc30ab415c831714be17848fa545f8572520a1aaca2d0eae517ca988a350eba54945b0952902aa0d548af91deaa6b088c1475531945a2d84a92867906ae0794a9391dea8bf23243ab82c729921b6436586d70da254c451a945f03ce057c1b6926f033e0d141218107020a414c8df81d72a6701ac069857f286a0b3aa2fcb61145a1ba40f295290a4a0dac815945eaa631d5ca97c6cb0d860dbc3525529885e266aa93c4d50a4248f2a92d03313d9548ea918a0ea34f417c29a84650825441e10082929b7f0ebc26891a724ed2cb68838dbf01ba34e251bc1f703e60a2a506ca0d055a2cb23d1c7a3146d512e2fd86d1097e130c26283ad0cba469ea2591a6977711145dd4b9d889e2e72a91c441140154868619278aa3b0184107551b889e112458e5513933a28dc5cd91d4aa230ab45a74b11855a2c42931d2fb051d1d761b986cb0d86498a11dc23b0eb92d5615e8153068927765aa89dc952b2c9c54a84d11685543ea8d8b251682132459c5509855a07843d18b0f16364ae45a0498d86be0d344c651838a5e460aa81c2ad0dd649dca8e865ca9fb214415688c4a9f703240638b2aa9d70ab458554bba97628ba40bc36b102d531636f81e1062e4af4992d32524ed52fe26f814aa9730b9c71f52f785724bdaa41c2ad16a54bde1568b36a3bf285c15789c093e307948ef81e513e145d60f29174a55f0d84a0049f1a8024af41a689f0a2eb547ca004b558572544a30fc61f005929861569437069a2c6a52dd48313dd2946a9088588f4f0ab453047a3855a2d5235ec6e90d79178626a8b36885f0abc4c442c7858e10bc2f087a70c421b0c368857f023207ac3d18229028e15c401592ca8f4f0b1c2f0842f11921e8e3688121283e15fc08c919d03d608a4a5c8147009a03c48df81088c2703f424045b78a5a1a8a252cd43079a3d92163c42f0da2178409085b70bf629442e886210c0a18248ba83c3058e15fc8ce9283045252043d381e1055a0e2c18b923929762d045968b2517360ebc30987a3094a3f7a3d3c4e529f90b1e21786d10bc20484528860922ea18842e887570bf615fc8ce92830f4e0c5c30486d1283e17ec3d38a5b03ca0b1c41e89f722a618f481c9335069a278a52dca1d0c7a2a440608998858f1824368941f14b6110405c80bf10820b1c8a94a5b89ca3dda3d3c9ff139628345178a210de21e9a528c42f0da21784090941f0b6e1d5c4648b610bae28b42c3820114a22c8c227919d14b64aba528cb61085e0c5c5284b059f9a3f9c1e68d7a94b71b2c36180c1017202fc203802d29b61a8c1618a5786f20a32528d02b16c21d5c7148a2d14ae29449574a5783ca1b2c361843f2802030420386a32a3d294622689c9018254222f0c6c30bc2131494181eb0ae61884a8194fa8bc317ec2f094bf298a182472d951b062e52fca6286090bf6178472d951b0eae17ec15686eb160a14e432f8805100e1f243bc88a514a2295452d92f714ad2c161568a9506c22c12a62d4bf0bc210bc3ab8b61298a0c5c7c284df29a218f422f80c125325442a5fc5e1297e53ac18b950d855a0c4458754eba9d61d5c0f082ad2a4e0d7c0609528a9d718243ab80c12a4552fe5b083172a19178621787570d8649842f081eb29d6174431086091cb615c4a8786eb0cc2201c3bc88a510be14e40ce93dd297d543e72d926101825492a75c5e103d6498421785b70eae1b0c5b094c50bae1bac1008f8509be534433087fd0eb6117c2b8863d13ba044c9d982bd206a0674a8794ea8bc34984a9785e0a4c30c5c930552f8eae0304a9645e196c20c5c5b08a2d0eae1b2c36185e10d4a0d2ca4f45e196c2) (ReplayFast.packedGroup 6 0x1c248ff87ab0cf619f4086811101c602a4906841c8ec70c64368919d023218242bf90c30c0e1d8a3aac5890ea91d8e30482ad2a36078c18b8763296a50023d3c7a30da20bac2bf81b90c12046418c919d03b2430c30381310d861b2c2fd94bb1736283491c86a30a26078c15686f116822ecc1d78b248f471d5c163813105d604640ec875d0d861b2c3d387a313d626645b786eb062e07741c686a30eee144c39590f114291e8e3d382eb023207643ab82c70f460c5ca61949e8f4f0bac18c86d1233a048408c81310372182436182c70eae1b2c52894bb17360f1c37881e50eba27bc4ce86a30a26156c3ee872921e228623aad4c90b0e0804a6d828e85d706e43048757058e53240ec82eb0eaa17443d394fd29d61ea48a9475d83ce0dcc3ae47a9862618fc2fd86d1055a07843758b17165645741a68545071a4a143ba8b450ebe20049188b3d08ea197426291048f4f1d5417581d903720b1c3ab81e30ba2182415683172a36532436887a702361d8c81294370ee2131426a8765290a12fc5838b13248a454c23a8b328ec70d2c3b18a528f4f52d437494010aba0d343ef938316291d763b682908eab0bac0ec81b90c1252ec5cd8a0d247217ec36882ad2a1a2c6c5878a61057e0d3426290250eea1ddc3af87ab2462107ca058b4085d71d54930813103721d5c3ae82ea8f470d2c4c687638ec60a423aad26103b206e430485fb0da252ec50689cb13de277c5cd80cb0de2079415f834d14b60e3426287750eee1d7c3d59231083e502c51044338d961d5c1b7913b03710bde3bc88a483b31d5ca9781318eae0b1c368813105ee1e9c0ec82230afd0d566a180dd1b8d07663ab82c702620bdc3d381d9037210cca5d94eb06260d52219c757058e04c417b87a703b206e43aa8433037218245cd87a3141a48e43d4475583b21d5c163813105ee1e9c0dc950908670c5c1aa42f783b204c40dc8609058e1d5c36882f7063215fc8ce8121078e0e7c528860729fa0ab446888bb099e53121e3c2c5299210ca17bc1d905ee0f1c375951129d618fc18981e1289e4af21e3c2f703b204c40dc82c70eae0f1c30482ad062e546c0f186090bf61b443aa8361257a5014a1b8777098a1eac26083ad163a032420f475583c61ba43048b2f01921d545319405164d1d5636585fb0da2079c1b6911302be0d1428981a9294e2eca1e3c1d905ee06e41e383610ea90f1e3048b9d078d0bde0ec813103721824a5d8b9b0f46283491c82f70f5317ec368950d06c24094a1b8777098a1eaca0742f783b206e430487a329762e6c156950d06c22d04a1b84cd1649076636882f70afe1d5c163813103b2088c3d3c293051e0de43b1c1e70ed9181e36894d309850bde0ec82f7037218242fd86eb0c0e282451889db13d615142f0c3610bc1181e0ec82f724c21d5c0dc8605058e53743048607087e174482f952325ea104c1b095168c0f1baca6189f085ef4984a5d87a313960d844f789df204a19e415f823b8ee21d94a9b82f683b306e430386050eae0b1ca6486d10476076418c857f233a0b143b183312a691d8e883859f27ba21720ecd261047606e4163875703b228c4a61952d06da4f74116829283b3498411d81b90eae07641b682eba98654b20ecc757058e06e4098823b24c20764304829325ea0bac11693dd2a450bae0f286eb255e1b2c4e689e1141e18fc50d944b09aa06a49f1917483b308ec3ab87a703b20db44cc81dd0ec507663d38a1d13b6044c0dc8609026228c41b089c71412498416387570d961b5c149829103f6090c17581d903ba266493880d700da35947d042eb86c24af43ba87770eb24bcc5aa82ea8f4f08ec0f287638372182493092831dde0d84a8c423b837218243ab82c729921b44528823b061e49848ce82c5024210ce8fa953322a508ee3d1836129761b8c0f290250eee2e6c3f195130ab6079c1b68513222504c608d8119026208eca8483170eae0b1c0dc811b023204c411d950908660d2c3aad283055a0784a8594c529222c22219c35505250f1e1568b110f522d0a1aac22d0f8108ee09881190236498411d835503f60f1c1a584328bc319e43b14433a50654640f289db0eaa27aa1e3c11b02620464930823b0372181c3048117078e06fc0e382c70866067c094812b1ede3e1497a8d648867046493081b92506301a1aac11b023204c411d9261022a0b2c60481b9058e1d5c149834b06f20d541198127025e4a0c70c8e7105be3c821aac1190236182416385fb02524e8c28992830dd63bbc8668a1d13f64aec4f5423ba9761e8c4f78a2113be079495c4131823230240e781bf038e06e43048757058e532436585fb02620d541b685e10f4e07fc1418349282a166c11d83e108660c5c3ab81b9058e178408c8c0902621e9c3e0c22f0c422cb2219d4bb173610ca3d3c11929920a3c1198243010e414c4578a508bc31d5c36582c706aa0db41a5811903721824930928329d10d5614981ff06a904c61168130886752ec3d387a3141a48e492691d486ab046408a81c729920a441a28243059e166c8294131825a04c4187811903721824163875705260d2c1b6862125064e64a7441b986aa501c0dc422b879a375a0dcc6c303720d540f588c916c21d5c16394c928be10cca9885e10eda0a44147881103d64a443e0819b0456052a408c4c509be))))) (q (q (q (ReplayFast.packedGroup 6 0x131406080b7017a1c042a393dd14652c6e8b490da94671d5c5b0836114660e1495a8b1b213621648b44b1d8a6e1aaa569d16915a51d163e487ab0e892b761ce839908152a9e11985bd0bad282e50582b905662b92403c0c10e02201c5894a5b934e0ae45654807900e1c04060872509c628ce37786eb143f28cc1598b00900f201c0f485370696068c0af81c9038e1c9427180c1016e02f438085470eae2c54a3f82b9055a228c4508ad3154d201e39284df09c61314060870116362c944038b1c9417285c15a89aa900f1c9426f84e3018202dc05e8701100a201c3e48779071a06b459589b31466287c42a885321b62b748298a5b14152cae39284df09c6030405b80bd056a20ac41689ad136a4fc48298add14b626a2592d3df056a4fca58ecb25056a26b458e89b4964b28cc50f8b1d862e49da58dc2b9056607845778b01062e4c941c64ad3870a49c40eb8ad320e12c56a49925321b6414c1c282a703ae2b4e109914e94b707a42a3845f01aa49c491747258a6e1c040f485470ade15b483486bf0d8e1bec21f845f080a0fec8c187250b760e6c05b80bd09e6414c9ea948d14b513ce2c984f28e4b1b0491f86c70d7e1b740608ad316264e9c3928af18b26162c2eb4725818202dc05e80a720a620440a48a5b0632065c082818322d22c541a390db15e22b047c98f9d079a1c9258ac24f25d60d142ca904e962313244a94a5b816e296c0a44ad38d8248fc36386bf0dba030405b8b13162a03040538ad3018202dc05e8b1b038e2c449e2925320a52c6e06080b714b649c40a58225236a436a56ec63d09a25022569c07716361c9639281b7163a03245698add15b61344a624b1d935226d4a1389ac8e4b1c944d489b3136a26bc4d689b70a8a17f48ac86770c7a46f258dc34b1582057c58847258e4a0ae418b8b00962b1b043618085039e035c9f792b504622c52392c1e101ce1c941c64b158296065c08291bf0b12166c10182cf20692c4e5899441134d2c4e15c944115952c4684881a2911b2234447802c9613163ca464b0793ea0ae45d24a958a364502539c3c500da41ca538c3730d55298e3ba87710ebe1d94a9b82fa94c3172c2e890d094bb07ac27186fb0ae5296e060909a940f0e6c5034a5380664c62528c5a3267d288e28a90848b8317942e04a218c964ada507c5a5262117c632985f0941b047c9594a098d1649b2502c371223d13ae2a084ea9177281445d8bb9098e2ec2503c5bf0b3d14e613585389177281426a88ba940b2e8c5d384cf173d277e4b0896d08d62542135c9df050209ac13e8d9493bf277c6cc82671b61277e13f89de93e301a49d049e9a28612542438e409187230c70449e589f218d24f0c4d709a22f6a2e0c5c127b5277e13682811cad275e2df84290c2d274e9a9874c933b07dc0f9828c932b121c75c49919eca123c7bf498d99fe35842478d7c9187123c75c48bf89a2135c4a348bb89962eb2457c4e510bf046c261481d85365222408d053029d1ff62438d7c8f834f5c3fd47a99fb61e9e81084872035187e0fc861e8f4709fc8be47639b360f346ce46138c66184a3aec03f19ed1d562d181508e130d44484467ba8d209cc6f5827128d1198e826800c8cc32ef418a8b5c8c0f0774a4845e1a51e051a29ccdd31dfe0994743443381ee11f20dcc1b914960d3c53943c782ae14649c242eb8c7e0be2163cef91a3e0f5c77d41d98e5605e20dcc36306a22afa0d7c26528e904c6098835306ce29c2098cb9106a22a3a088c23d02be0db41a3410d847a0dbc14640cb81e618d2054c1eb0d861b4426f950081130b1c3ab86d1011207ac06580a90afe04643b6953481531d5c0dc8605058e032ca6e80891cb61744054810d03d618248d381ae821b49848d386eb0c1217ec08685450222288c4f485e113ad044630481eb0d8618f4088843f0ae613145488130822317ec30486eb021a044426884cb13e9044631e85450dd6197440287fd0f921eac39b8745140219e44f1410d941e2794502944313a502a60dc80891cb618242fd810d0372182450680cb0112396c3ab926113be27bc4e58a210152044c15f86410a720bec4ce876103ba4f32065c08903d606e430482c70eae1b6436b86d101960c6408c919d02420f1c01380d703ae0cf41998290819710cc0dc80891cb607ac30480cb022206be36185fb055a078418b86eb152a4af41b087750ee620043fa9503098a15bc28994608223032c21980890372498472d81eb0c121b0c3758111087e15cc2628661100e1de445281318e02217a088ce5b03d618242fd81110e0217ec361951f0262131444341318dd604c40d789d7132a18fc99988a4835f1bac6df9277131e0bdc40341318dd626e44e181af137904463758a0f140a274c4f985430c7a044c2689277100a1ff440387c90e6e1de42558677114a11a450389910a5e4a72065c1b90112396c30485fb01960436156950e819702243ab9295015306e430486c3141a272c06580891cb628844ff89df24c207ac054843f0ba215cc38084c50cc502a62fd8f0d09922862044c1b90c1218143ab82c729921b0c36586d102620bac18c857f0232467409081d929ba1d7486186070f461e9c3aa94cf011244ec351834b0a261d8ca7d85fb0da20ab40f086eb062e2c5c45f88c31656297459e88a50a8a05543bb8771243a) (ReplayFast.packedGroup 6 0xef402490690dee497c59881a7034205745d8816106e63bbc5698b9d07ea16b4208904d1576296c898804b15e1296e2628a5a95770f041df80110b06301a52dc319179a2b4455d8a5a95a350fc5774abb875e2abc56a8abb1a4e2b422d6c5ad00ae1042598c12b1662075c36786a2966306143554049877a2cac392853703d2151c5988db1009236fc2b28377240e06940d3815d020e3022024c5370e4a2cac5988ad3167a01240f48d65168501260f980491c5202148f74b3d8e0214dc3928b3115a62cac0f48d1f167a38a40af8377034e041c578c08515e247ba59ec72516561c840f485371a3e1c042a38b3d02be49c40d08119022e04a45538583043a08ca59ecb310e4a14dc1bb81a7020e45c429b8725077a2cc41bb920703d206940ae8b3d0e0214dc39283bd16620ddc90381e9034a057468f841107ea16342eb4c09881e0fd42c28c089b631c0429b872516622b4c1de8b2b0e4207a468f85470ade36fc1bb81a5034e04ec09e87571b624e4c81a4dbf82be49c409581a09b6307cc0f4856f1a3e151c1bb9207034a069c0e5815d020e04f45898dbf237e4b5ca6b8db09b7f0efca6c85c321e61b6a598c53703d21c9459587210e02151c6df8e571df215bc5a186c7166204a40eb818505252cc68218b309df3395c6df853703d21c9459585471df2068409e812b262a075a77cc15d1b7e14dc0f492490e4a1c8468f8701051e2d0412b4e579b7e14dc0f492490e4a2cac3908e2902ba395c72d4eefa72650d4a294e5ba4c6104272bc04b20be16148c74dbf8a6e1c945958dbf1c5201240f987210e02021446491ee9c5307a42a381a1212204ec363856e9b7f14dc0f487211a3e1c0411682230b5607fc2eb905f0b7216ec2bf8b2303d2347c6d8cb6113ba0c4c2524b3183d2347c5984d9586262772604d05f08252c761b08b1c968744040d043bd8e4a2cac39081e90a6e151c91490f708be15c48c3856d0d821b0c820843b20e648541f683eb1686004400f801d022e01a41de847d24e2095c604828f25ae104a604c377034e04f418592430c6a4ec42cf4b4388be2cac29b81e90ae21b0c83983ed208210ec1e285930e4a46fc0d0815b005a0fac390815f04ae069c8c3922906ee45cc02b828e965707a429b8725039240f40d08b4321ee117c06780d3230e103c595839d237e07cc14793c4964b1c9429b81e903421c8426f8b2496632c8c5988b6113ba0c4c7c24b3196622d825a1c5370e4a2d0c04e8c0896871c8406b806d0a6e4aa43928d95165607a40e481a1020e1c8468f870100c62d0c6d892d7051d36c659194d116c213446cecfd72a0e3602591cb231c512d0e03581c900c614dc954872503d2068468f8d9516862cac08381050e421c0409e828f25ae16ac2eb858f0b7244749b5919d16c227741898f871da23d946a18f7f094a122c86f44a5894a3dba2d6c4110b5a301a6cac72101ae01ac0e480630a6e2d0c0f48725034240f41bb9069027a36540f485370e4a068408393b1180d365637b81e90a6e347c3808d9516820fd26cac6830d452d0e59581e90a6e1c940e481a1207a1c041b6925f15a62d0c6ca83f5253a1a3c9e28349237e11fc03692a89b2b14dc3928c0983d207240d0810722e214dc3928410968707a468f8b418b1a16142eb4b2b83d214dc39281c90342041c81e872116560db497585850bd6301a595c25725f63022390c1e90a6e347c3928721020a041c5958d950e422d0c09584df03d214dc68f8b2b03ee1c942a38ad317362d046ccd215054e1854a6c4b4383d214dc68f8b2b03ee1c84083810516861c9438085470ade41a43618d951b32053c8228ad3029e045c0fb8811243e51ca6ccc2a702524e9c1098b9a9b2b07dc56991689a3f1bec271856e96571c94595828f03e62cac3808201274e175c111858f10492e6e0838105070a45a468f4b2b9656138c5cd4d658b56478268fc1d702ba46fa5cdc721020e04143808757256a0a949d3916896571c8408381050e4a14dc0f4856f0d862b4c95a91b68e432e6c0f485370e4a06845a191012746051c27187210eae0724150821f051d1c865cd861503d214dc39281a102ba05845a191012746138c0d387010e42537c5954c098b0a301e82f84109767117c9344bb18a6e1bdc1b98255173b1a043514b9b83d214dc39281a11686072415393a3044e051a5a1c38503d2151c5a181271736057406681d6973707a429b8b43027615bc3618107020a1c945698b6e971b0ae442c4b6fa56a00b48b48067054d2d0e392853703d206840e4816102ba2dbc871856f08be138c5a18b8d054a09041fa8b7e971b4e945bfd2bf08212d0e0ae815f03922d0c3ab82a496df1c940f48537034207240ae816102be4e8c36182a7054a2dbc112814a96df1b0c26f856516864854120843b07ea103a5aac1f505512d0e88882550b0a0eac2084b41810a522a59ec58524b52cbe2c1905e9657090492d4b2583d214dc2b6845f0ade1b1c35f86c11e0250c4882948d00da163c06b83f122552c761a68b7e9637146c2359018962b11ac1d78fea95a70e741cc8410946704640a348ab88be10e2403c1e126691c9639284e3018202dc05e870103d2151c4038197020a04ac58e8757162a28cc45588a916062b4c9f84b15a926494c58d8b1494671c94403813d025604140cb84df09c6)) (q (ReplayFast.packedGroup 6 0x22ba8d5c6fd235550560b09234a8234ffc439540f87360e742fd85fd087a24b29ffcad3108a03041598894818f0e6c1ce80c701924ffaa05c0d50d59501e21f840aa803237c93c8946a7ff24b435688b8a7f318bc23d5209863a48229f9c1e724e14f9e0f39410a7c71184a1153df86a6549a9edcf7b1d660b847d5432b8cf20caa9ebce99279b3d941728e2aa78b494c8619166a767486c70482dd1cc94e4e91993a1054d140636d850127091ec63d88458a70708f41bc829293e327c49c18624a70b349c240538388c24fa29bad2fb08214d4e26c8317286d45b61b6916ca67f4cfc185529188564a4299fc5c30ca64b9a999d09103414c960b394f6a63f38fc247900aa63302841fa53158bd20ce412b49f18c1227c2988d4b727fd4c3e1708fb2a5ef1afc31a52f589f214f2979c9b327ce2bea96bc99b055a297a95dc0fd211d419696f90650fed4ade7498eb5091e380a959ce6f04e63de2957d3ad24a94aa60f38b9b0295287e50f82b527f14a46218840ca51f392c24a9020a50f3df46fa5285807a0e9a936c19b082549963f785f4a477165491d5095a12a3b3a931c60b0111497e14980970519496e8619096a4a7046c32384e1097d492e06484cd22b2492c52d50b1a16215428adc1e322b5428632990a0a34f469c74c524d89f2184a922c2450d1a0d2291dc241104948e61ab82bf248a4a1c918522580ba01fa3a5c74b0e9e0aea911c4232845487621183c2a437486c16f82e71e59486e71382db1c21483610882a6964b192459243bb8c120eec21d5207aa42425a8ffc2311eed1dbe13385a5052e18743b751f7852e4e6a8fad31f2661479e0f2923ca3bf0e041bc51d5857e3c6a8e1d1f7234546f62a591e6a36f101c14947bf8dfa1194312432982aa0ca222ac04708a912662ac84990f7e1f72196c6b706590c4e1ab83128f97093c04d87caa36b264470f4f0d8c2649e26dac4430bfa3c326d2c5cd0ba6167a131cda504c636d2140c2811b2d469e79a82df1c553df62438dee9c333d7c7be848f1c312d560fb8b5485db0c5c1b082eca34b1924184519788464fa28c3c5a5261e283a8c1d3eb0e7d418e02393b7030e4242700c54b0a9a45723ccc5dd0eb717cc99687f28aeb169c1ec87988473022c3ad85770aea418c11c475b83fa18ec39c857d20de08e231dc63b03f90c4e18982bf0c7e19e436f8e010eb61d94a9c517d8a4a077c91e51758a36203a8afc51d24ba465c40746b18d621abc23584ab09ea1f0e3e887c2a2bb16ec1df41698a5a41fa0b2c16902c9453e82f80112231447e0f38148a237079c0d05107a44a1a6a87bca8d08a22662877c69b238653ba61ec435187a41ca846d2291741421618a9496a0db16ec973416582ca00b261ec1c9086214422b5c6f70a6a15aa5d6c435086e1b440e784c2975710d421b86cb24351f5e0b591a48d1714c428446878d0e1a2c2cf47bd8c1241ca3dac741141d1ebe77085d70b7610ea3cec5b90c96167a3c1c6f50c4914a63ce87d70a511dfe028905e874b0a542e342b782de51b2000c2b7195a0004019d2bf1839000601985450a7e0e9401987b50e2a0394000477b8126026483947078a8a15042ee83e288af01f438a87b4874b039422b42b7856e0e9466642b780660adc61e85430a7e125426d877a874b0adc61e80330e0e331c020877f19a6125c1d2877d0e06150c3c18cb3095e2e7a3bfc2b7187a00cc3838cc70a82150c29f877f0efa1c0c3c18cb3095e2eb42958baa8f0715142a183b70772017c62c822918391dfe15b8c3d0066010484647078082123c1d2911b0efd00ce15b8c3d006632b402083d707aa0f2460e8ccd196616ec97384af198e123c3bf87070f060ea42d38057845e3132019c2b7187a151495f8c1d07a20f6c0198cb3199a16a42dd905f0022014402b83c5185a313425780df198e1ebc3bf848d19a60ff466c8cbb04fe2bc23d7c5a920be015c6268051185a1ef43a08a0f19b11dfe2a0854301d211ba22ac0f300590ade83690ef189a0adc60e908501ca151429f85510f62115a15bd0f721de31342d385450a7e154422a877f0f5e115c15b879888ab151429f8454a1df08bc8778c1ca1ef0f5409d8ccca1df00dc07290850a8a14fc22b87af0efe42368758cd8a10b0f5c836d2cd195929c629d8a70a0d317741f350458b4e07f2820c05720d940f611785ab23c208b40a6408189c20202816c6ed0ab536b60f28dac9edf07ac2b645c98b9e17242cf4ef9a05a0872777c64f0981395e1e98bcc9a5f0ce49274d2da3c60b32695cd2f1a5a0f2c6954e2982aa488c8e54dbf8abe18926d8c2272105349e317862b0db5302632586db0c5e130a22ac5510f621152603d1190b76523403990828f631ec43c04bb18d0a0d22195d26506552e7637c90be967b0d1407f868f0d1211ea598c6e30a4219e4877855496571914321859e964b0c748134af1a68e42349a14ad18c924fba52dc6ed14b52aee37986a294b7078c229855c8e4b17d48f480ae8107068405393308103191c26040018106000404044f380a245c21dec01d0785012629b870103d21c9468f8b2b0092046c26f92a9164a15bc2b681cb02c20574360845f097e13cc1de8b4322561c862c785870bad16b697b91de877b0e6c034808721b1012e2e186da809314dc392854703d21c0468f87211656) (q (ReplayFast.packedGroup 6 0xe741cf894b269248d4a0a850912ae06f435f856f2861083e75d83991fa6010c2d3839b1fde00840138597046208a40fe8f811dc61ce403085b50c761d0c14a94e3041e095c1788f4106620e1c7d74db385ce39126b6cd6d1d7e00846d98139293d36ce2cd802b07320e747c282d71e8640047eb82d10aa20c84198877d21fe3c5a6b6cfb31d7e0b841738d238042391409c8f8491ef00ac1cc8019073e44a495b810903363aea45ac02b00324ee2447c5a31d7922361ce839f1ffa123c71a4239807608e2010c39900423f5a3adc0350b4a1d6a278c7190e1e01e2010c8f7296a00846e7888f282622d47414021a96a0e6c01084f10b4e504c6f282b319da4ff46ee44f191ee52d41cd8d0f1d3a368402f80dd29823af2010d4b5004251fc1a588f7073a0e7c6e7888f282603046878ea71d6a20f443584f11a450086a5a802b0042009c00c8d6d10d636cc060888d1b9f0acc41e4db3a96a35b4435832111ee009c2cb8dcf0a26505448f8df12826379412c825b04aa36ca6f8c39d073e3a9c2748eb49b9f52d46b6886b11ee373c75d8df11bcb09c4a094dcf869614ec29b8929124219e48f34d6d864223dc6e78d0f296a504c12c8d6c9b9f05541a594b51a4620f26b6c8f7296a00ac01080270b2e006444682551cbd348ea5a81dd11ee4a9c1ce82b30572039406e9413124a3a9c75e8ead08ca177484589210dc63efa47bd4b50b12006482e8d23116b35b445a935106c20d3449491f111ed35b6a5a883c9a4752d441e8d231a9600dc1ce8fa30b12006482e8259296a039406e8fa71b9e0a147d88efd0b4617743fd908b0efa0304203878910d63ebc28f80909a47162400c905d04b2534ca5a839d21fa0a0c78a8d2301ba37946d98df30bba168c90887fa9a4735b46768d231afe177401e85a3074e48463be878120de1fbc97887f69e2b52d478a8ced1a4635fc01e93010b46484278ac03700be01f4388871b298237cc9808f14a9a70e6c7f954b59b020e6ca8350ffa0de43faa4fd1351231521637d91aca54f00dc0218d0ea44f168c3fd426d8b4609b42f9909d0ff5474636486bf0ce145362da951ca26b0e641cf8fd711c339142479016919b1b24352485f8baa0ab4a3e88cc8d2b078c378949f0aba1f8439187df1002226c2ea885f0d2a51f449f88e10192029c07348e187320e7420889850a761eb443f469590be175444d81e30de215743f0872311c2474407380a70de215743ef879307360e7c34a893f11de453493c89628d2b153c1cd839f226a1a544579484a3a3182c44d80c50192483446d513587320e7420885130d7a259c29d829f10ed23862ea81e307360e7c49388d724f2246c35ec3170d79217e2ea81e30de215743ef880110be249ca3e922711ad217e03b85d503c61bc42ae87db0eca1f7c40094b5226a489c378839b073e23bc34a91d110be23828e8c1e30aba1f7c40092a68d2b18dc18b8694a26b182c2ea889b0de2153c015801907360e7ca3e893f0d66258c08d84c3226a44dc15191d10382089c1b981090bc144d6345896f046a08f448781590cfa0cbc1a591350a7647aaa5ac5d50de22614913947d11e5489e2cd802b063208448e49151047a0b428fdc1e30de2527c2ae87df100252d42ea91fb130a51f44798319244e42faa5ac2ad11a21bd4a5a54cf81121892a61c6f523f652d631285d50111529e479927912cd527e21f844f0892525c48a49e9898a27a227ac461292d127e24f84f4a92f0e6c1ce8fbca913046ca44549382aa0d6c33c900ca917119452e544387360e743048463086950fea1f9443110552261cd839f09be12f2a3fc39d073e23dc3eb891ea8eb239c93c895ca8e720d493c8848a8d31ba42aa84d910795186a3089790dda25faa30c6e70dd225daa27c0c10525510ea21897aa80f0e641ce9406a897219493c8876a88714644b95349873a0e7c9a4543fa87e147c2928968a87f21f428b887aa86350c42938525129950c6439852110f9504611e8290a6d3046c25e531d8c8e52128d7c6fd235d46ae2328adca01b040c98e500986b6055433c86e10a4e441a7fcc1eb1a3d1a761ad869c8d170e741cf86830d153f3e29994149137185444d46b3875e468c26686b291370e6c1ce80d5087921be8d5941110de38bc44d8fcf0baa139480f4fcf91360e6c1cf8399023612f48a08399073604ec6c2cd851fea0f347ec4a959c5e1aac44d941507320e6c1cf896912f63f3c4ae927911ce3fac4bc8a95062a407c09e8f869fd70e7c9294fcf87320e6c1cf846b1f9e3fac1e483af2012118449c4e2f873e134c26b84c912f2494c4ae4ad381822b4a44dc59b0b12165c1cc8591073a226c20880c110a20acc44e489ba82a0e641ce85150822030442682b3113521be8d59411073a0e7c43e886f0a421454441934910f521be8d5887d282220a422781e309a60e6c1ce839f0aae1f6c717900d1ff240247f1943110de3ef630484349c5f50447de91ab10fa20a40f184d3089e155c3f08723005600641cd839f26d23fac24781091c5d4da6230886f019221f422781e307320e741e6936901cd3ef68d5887d282220a40f184d3089e155c3ed839907360e741cf8fd31f9e3ef47e2943108c221baa18c87d0a7e0e6c1ce839f075e106443b927909c2219443f88af0dd218fc36487370a1213bc43d54278d92) (ReplayFast.packedGroup 6 0x84159869482f725bc4b1853b02f51a5644f8859124e25e437883e507360e7c272927911de1a5442f417b90fe055c493897903be254c28a84f5127e0f946919135020605ec39387290f9e1f748a285570d5e1f9420b8ad882f71bd41cd839f02f60d2ca1386a49a4700ac00c810892c725bc4c2896310b12c460f3819e92c7249c4bc867712a61454493897903c60f941b0923c924f4e9c8d5852b12de5224493896295b30e6c7194927a74e254ca21893f07360e7c2358927075e3fb24adc3e5062e4cd2481c83d0892114c48a84f5124923de220844d12791af60f286bc91b71ba49c644cb87360e7c31e84ca917f22fc2268982918b0d8418b9024917f10fc220949712852256301943a911f22341f287a526cd22361cd839f0c7a18fca3a47b98a8615044ad473387360e7c46d927912611cc61cd839f28e51c263eb89128b031ba41f2839b073e19749c084cb8c7e529a251c39b073e18f431f944a87cb13142bc8581098a0f942659485129a1c2425144cb8996128a2c0c58109451c2626489208b630c4495e44cb8b62249c26589188b63134458845778e1221f2277c87d23ae2422250cf65090e3dfa24fc1e7033e071c0a543e587ca131424f84ef0af21282277c4c7099e254a250c94709aa258a24fc3e50a9e131498e85810f710f9639983e5111a1cc427785130a6a14ac4ab894b123219dc0ab84d112a629741b3846508be12844228951125a0774377849e87cb1cc427783e50b3600ac9dd85350b620b3c18c8576911b223c277473189de223c0b783e5111a13bc264853512520d9c398488d80560e641cf93bb13d113be262857909dd1cce4a68e2f1241160626684c712310f9639983e50b02126c2ea94c68e671ccc1f2858112ee133449247d192d21f5c484473387ca1ccc15c88508f4b17f42ff893911362312399c5810572133441e43e58b020f9429a82bd0b6316c426484d10a26254c4ab85370a56459c52e888d0fa2237c232845f02ae19dc089884512a224b40ed86e1093f03242fe849e8b63150c29a85370a5624a448c888d0fa2452c26581570faa249c8b38a5d11ae117c089883d122a076c06487328b0316c4251c4a312ba13be4a3891b09ae258c52e846512c20ae442444a3928e134c48d43e58b6216041f28877128e14dc3d243e58b020f94447839f117e22541b084a309de121c7d648bf916a131c29d8872916b14ec43e489592f6131c4ab488f8a6e223643984c910d51f464a584c9123d16062c087d10996134448c47d18b0216c445f891a8b0316c41f2888d0b02251c0b7888f0e6300ac1cc80190e621f440848e20911f0d9c29a89668b0322342c0836306ce0d4444788ff112a4a544ab488f86ce132429a89288b0322341f2816f09461f44015801912a604242c047d1805600641cf87d0911b05bc2d883e5005600641cf87b906be128c27787d18e62121c0848e228f73251c3d2ce2f12351cc61cc839f091212547c844a387320e6c1cf8f91093a3e2a250c39b073e12842518f9a893f15040dd87310fd61f4424f45b1898a15e21f2c4c50af20f942cd802b116a251c3d289530b620b3c18e85768b0313142cd802b073607ac90482cf123216041e58bcc8f4b0f9445f89188d7f240c3eb895a8c0307740ab817a8b6719dc372869a8b630e6c1cf8f3f093a3ce22c0c39907360e7c798849d1e5d15e61cd839f26d115de262839b073e49e408c8947029607ac277c94d099a24621f2c02b073200641cf93b913d10ed60e686da87634a1c6eb40eb81d60ec416f8d22876307b475f40eb83da0e641ce839f05aa0b6416b8e831c063a4c7538eb511ee22d475d8df101d61ee475e438f8c920c1a107c15f068102c605881ed845e0082058cd6d041e1afc058838f03da0ec484c8231004107b6010839b079207b21d8d1ff00410e3e0588021071e08c4738438f816200841ce838f04623dc21c7c08d0d7e169c1c7803d0042411439c873f0e861c743c280ad277e0ec409c91348763008405882291d9e0ab417f438f816200841cd81ed84623daa058c38703da02c478a85790d7e010c0fe873f0f0a15e471a41ed8d7e083c1ce8ea71f46169c02181fd0e7e1e141d488b5111902c61c386bf0aee0ec41da80b11dfa3af44478ee281631afc01e838f03da169c0fe87390e7e1e242c0871d0f0a02c21dac6bf041e35b41f285a700860ed21f2c39b1d3a36841e484071d590ed634986bf041e35b41da906b213a0f921dac39b1fe20f241da43e58d7e41ac1d487f3265a3bf21dad00f080e37ca1d8c57707160e1c35f820f1ada00841c7839b1e2a07b42d3804303fa1ce439f87890b021c743c280b107623e742da82291da90ec61cd83b107923fca1d8c3e5076216c41da85b3073e0ea41f184e70a8218040ce84070a7a401c52e948909de4d9c4b14601873e4a1a1f2c39b1bba101c7f040b18d7e083c2898d6d07360e7c04680b1015a0f9c1f281db088a03640ab83b10c02107c7f487a526262b6278ac6bf041e35b41cd8e9d07923ab44478efd080e36847718ebc9dfb23dc7414ee3807a0ea440d87870e3e0ae49a345778bba3af435f83870aee010c0fe873f0f0a38d635f820f075244d445a8fb2841f083c35fc3991fad083e107839f0d7e379624590168d7f0e7c35f931b1d691afe1ce86bf26363a9a35fc20f09d2)))) (q (q (ReplayFast.packedGroup 6 0x168c072882280f715541cd839f0af23fb41e483e5202e05bc2658e41033237bc046803d027635f406f805f00f515e629985370aaa132c247876b0e8a11ac39884f5073624c42bc891507920f5c719813b1ad11dae21f839907360e7420b8e33033210322aac555280e14cc1cc839f1fa21554a03839d087e0e6c88b874508d614dc39884f51272245422788408e631cc449c88f712291cc621f839b073a0e7c5d688490e6225723a2c43f07360e741cf89350a6e13d45d68969109a1cc622989de8aab132c21f85550e621d141cc839f1fb23f44274887b0a4e4a223a2c0c70732244c483851b1fb11cc6063839907360e741cf87d71756445c47d455587320e7c7e8843f018e0e641cd839d073e445c2aa853d0fae23ec484872389ea1abe41c8453121915561cc839d087e0e6c88b80c70a5652242aa846b126a13d442689df08a251fa2aac399073a10fc1cd9117126213d442489df08a2246a265c399073a3f1c1ce8555073e3ffc24584cb091e38ec0cd8fa507ca400409e83871ee51a2e1e489288aab1554063839b073a0e7c7ff8fdd09160f24265853d0c0752242ffc91b08d651fa2aac0c707360e742738fdd079251fa265c39d200512b6374855486b30f941ce8ffb2006157c80041ad8b3600ac1678a0482f7094c8f640c7818e01240d640c78996031c439817b064200ac1cc8019073e04241ab8722835b132c06380e7035a21f42ac8872835b132c2569415035a25344b4851b06b106b625694150996039c2ff894b0a2e06b418988de8bff039c2ac84ca895b144c07384cb07ca14cc0d685ff129a12b446f45ff8a2614cc07384cb06b2156633c81e527bd12b61a9831521990d6626580e7035a0c4c473432f8d2a1f0c8ba41ad81ce132c36f867907ca0e6c1cf92790f720d640be894d1296251c0ac85ff125a06b43b587770fd6180c45c8353204a0cbc1878235239106b63f187c90f2e15642aa917f035a105c25645ff87ca226c27a88b9108a254452d85ff21c10d661cd839f24f21ee407384cb0dbe19e41ce835912ba22344b4917508d61e5c7ff8fed0fd610643d2893909ea25da1acc4cb01ce0e6c1cf92790cf21a2c1ac81e52a4d1a2e1f284e50161132e063817b01ce0e6c1cf89571106132c93c8967009225ec5118fcf12e5132e0bd80c711061a2c0bd88f301ce255c35789730a2a132c3ef8801062a1602357c17b018e3f3c441468b809225ea265c6e907ca155445f8928818f031c0bd80e7099625ec0ef83e50dd2255c34587308997039c0bd80c70d5e1bac26546af873a0e7c339867d28e225ca265c0e702f6031c4ab868b09960e6c1ce839f0e8a250c44d84f508be48a44688983175a1ee44b985ff0d5e259a3a2c0e702f6031c4ab868b09961d144c191ab0a5625cc3f291af11a11f962a286030fd61e5c3f2474582f6031c3a2885c8fcb203ca4489668e8b1514073817b018e132c2fe87eb0f560324a44896722b224a2345c4cb07ca0e6c1ce839f0a261474291897312f648d428492292356071c3648673128621744c184c30a8a17f422586e712ce1fac3a28928818f05bc073839b073a0e7c33c86df0d16144ca18851f0a4e46ac4a5817d108a254491a85092452071c0e486c9125a031ca0784c30a8a1fac4a387ab22b22462345c35b01ce1b7c33c83e50d1605f4393c69b144e204a32ec3170cb91a2e0bd835b02de0c841cc839f0d161c8e1bc91388d1705bc691417b8d1605ea357c819101d15de23293a682fb039c1cd839f02f905ee9d3817b08ca13be1cc839d0a6a102a0bdc0e707ca05ec27789690dd215dc058884d03c61c8c21f855d0fbe2004357472392d21a4c1f291fb10991abe07389690dd20f941cd839f09ca49e4a3e88e48aef0acc42644ef82f61abc27788510642039c1f2839907360e741cf81e10aee104445a82b306a202c427292792922239a2bbc85103c224844a680e7111a101c2bb8a950696256a2bbc85103c2039c446857712b513be07386af111a19f42a086f506420e641ce840b081a144c29d80a70dd613bc393918b0e6d1abe357872307ca039c4398519053d1c8e29d93fe8d5f0c84013859707320e6c1ce839f0a2a1abc29d841101820954391913f115d1c8e1f280b103da3c4c75d826720391abe28a80e714460f941cd839f0d5e21dc93c94f910c91abe28a80e707ca077c39188da82f7039c1f2839b073e51840bd895112ee25b4511851512c249e447586af0aaa1f7c40087e18c7e0f9418a865c8d5f0e6c1ce839f087e2eb447b892482f705ec3574731a28a1c8e3ee872921e11abe15c884c82f719f40bd854128c2223c073469588d642020bdd461057205ea0bec63d0c7e50020bdc67d0a82039c1cd839d073e2114511851510921cc431f817b0e6e1f6ca34843f088e2eb4420417b8bfa17fc420889b1061039e0738b8d12fd039e493897912a60e741cf80e70fae1a2c48789850cf21b8c0bd853310fe077c1ad8155201905ee493897901ce1a2c4c289530a420e7c1ce83e507361424a13901e81cf039c45382b310b1039e493897912a625bc28a83e522ca1f7439480e7130a05ec1cc839d0822029c060887f06ce05f2073c17b124e25e44a9896f0a2a13d449f83e50b3616242cb83990b220e74349840b082210fc05388590192078c2ab87df0fc2200439180e700ee) (q (ReplayFast.packedGroup 6 0x3a1a0bcc179110a0acc417417983e607dc14694c90712233c053820f10c2128c45881550696077419687770e5612ac0bc432d873e0cb41a5820f10c20774a7785d511950e261078693071110662ea92628713233c4308379083200ac45e420f865a083c38088c0841f0e6c1078373119e148445b420f841e22c41cd834b06e6233c41786790dca07849a583888957040c45b44a383f207dc1b79156883307741c483e58ee61fd41ccc36707310e7e0fa83170622232c59288ac873b0304a64439b818228da1ccc51f0b650e261b081f903ea43b4187831122a222b2107c1f903ee0db4107432d918e0ae441742fb865a0bea015c16b005502ce37480b286b312bc90a429f868a0d042f4937681d7450c4f488e081cf35d407580e707aa0f2c6b1417b80321a2434685c881d7039c6a983cf1aad039e1e983db07b23ee2063c491090a3f42058c51d0a4e148c601402b83f207dc3478348804300640e780cf01a6053c22a814a8033006415a80c6803300641f280b10056008427180c7089a0a7a010c0eb00560f94058817b0042039c0a28f7a853f1144428417b81ce00641cc866f07120f347ad402b853e05ec1ac859b00560e7c1ce87d705a2139c28980c701ce00641f2891b28fe14ac49089031a321f7c3af941722ce235a1acc3e5016200642718921053e03ac1f280b11236247c48c846b1206039c00c839f0cde3dd214fcfeb003105ee56e80eb87ca02c400c84e3018e1864233889b1191031e0bd80c701d60a7c00c839f11d6215492984e312c225dc35984191191031e063801881d70a7c2cd802b059e00641f280eb01ce0c7c790402187ca0084073801907320e6c3378d3506b234da20cc89b12790e2e1438d2e8713039c1cc839b1eae0f5c7b34359879234e214fc0190baa0a7c00c822916490a7e00c9167063a0e6c1cf92790b3600ac1ce8925053e277c3eb82d0853f039c1cc839b073e3da47ae83cd1a7507b63208694835b101c0cf417d83d614d468f40e78032039c2ea801907ca0a7c12c84e30161039e0f6889b07160e240738019073e05ec5cb817d057224f49298ad1035905f644d80e7172e00641f2839f1082214442a925315a23484424817d10690a7e14f882d056a215214fc2b90566228a0f6c0190baa23220d6c3e511d625dc8e1896082fb48048d1417b8baa0062073c019107a0ae4063c5d5124901ee324830a804f00dc97c401982fa0f941cd839f0032009c05884e524f201ec063853b15a606b444540279b9e09640b7807b07320e7429d840b10de05f403d80270b2e119c44d817b0af1006600c882902fa21f4435844f01ce0f948ad87df1002039c0be887d0dd2128c1f28658803305f41f2802700320a7c27280b103da0964061904a853f4e9c1ac839b073e046c26186c90da21b0431b92790c4a144c21f829f0a26077407386eb02fa0f942cd85890b2e164432c88050fc612b4473889d06c6524214fc07b227605f403d80c701ce0f941b7829f12110d661cd839f0236130c36486c10d4601ea0bec07b0aee13ba03dc4cb06b225ec2bb8359073e0e7406389130fae25cc0be841912ce11ac255807b073615541d78fde88330d64265948912f50d66265817d018e0e741cf83590a361f441ac851323564e9a1acc36100f616042ff9489083219dc1ac44198956031c20c83af28fd10661ce839f0d7d0d662c0807b01ce0d6425585ff08321b7c2a2869b101a1cdc0be807b01ce0f94015839900320e7c0248109094644d48a081030abe38fa2ffc3e507363fcc7fa855f1fcd160607386df0996031c1f2839d073e242444687d712d219dc39344f581825042265c3e501ce01ec0be84f50a42132a27ac17d00f6031c07383e5073a0e7c48987d712e6145425687df10020c5c2c044ab89ea12aa2bcc0c7121a22cc1588838895715e40be807b018e039c1f2839d073e250c47d89390fae148425689350fbe1f6c3e288010f9e17fc399863d08d606ce25581b3221517fe36f87e08af315e427ac4f5274d15e62bb817d00f6031c1ce839f11f61f5c805893508d65224498455582fa01ec063839f0bfe402a0bec17d125a226c27a88b9108a0ac44a8417d80f60e742aa85791ff601ec07389570dbe0e7c1ce80c711fe1f5c4a586770aaa15e42a0817d07ca0e6c7f3841926cd15e62328951057221122aac957073e0e7406388ff0fae252c073807b07ca253428b84cb895a1f9c3bc88c480f701ec21f8919099624b4a4b895108a22112265c919088a211203dc0c70aaa132c03d85790792180a2bcc48f018e0f941cd8ff31c6604eca448d6907ae17fa03dc57900f6031c1ce839f0a7a139c3eb89090e4623ec220947e899715e403d84cb087e031c1cd839d073e3fb420b868b0a7a1f5c48488fb292e1aba345c0e70d161b7c2aa839b073e3fb41e484cb082e01ec21f80c7073a5224a3f891510d6246c21a863d0bf63c1a345c55507360e7c3458fec8af301ec2aa857907921d14384839f0ed64062384c0c7073a0e7ca1f94310e111dae21f8555099615e420b83c90e8a0f94245901f07360e741cf84e5175a24523a2c0c7073e5224494947f1636246a2bcc39b073e3fb42458ff480f7501c2aa857900f604041cf83e5202e10fc1cc839d0e8a35f40a291b5081a0e7c0ce83871f591d161cd839f1fda0f2402f901b0e63) (ReplayFast.packedGroup 6 0xbd41a582f30056212c33b8157201a210a11dc23b107e1af4427844110751af6a58823a85e70de417a423b82b20ab411d881105ea0d2c0ac801f0b26209c41f884f03be1bc41e1883b26a6106c42b8081108d0aae155882a847720440ac82ad05560bd40fc81f5109e20ac1b68373106e216c33c823b1066428417988470d7a215a11dc2f50696056418882bf04764092408c32d00922042409c4190f7d20460fc81f31022119478c48118052005c084480f83a6075403a40838396070c041480d8b320522038c07127391ffe38481a08fd7028c2f582528fcb079c0d147e181a600b23ebc1e32a4d1f4e0ab910b28ee51e23e8c43928451f3e13994128f8709c406e80352306283a3a5c4bb2482192c167425f84be1d2c9cd47b99afe3f541eb900e8f4b164c2de85bb00ea00b219dc33b06f11e7e2d2823685fb1bac1a783150c7e0bf23ced29d0ed710043eb45bfa40e508c2f8404b8b7e012a3a2c31728b24af200cc01925511cce00c92368e5f006491d445580321152396c0191b491a1e00c86868e4f00643ce416580320592391c01916dd1c2600c91ee8ddb006453046e180322caa35fc01917351ac600c91a88d5f0064408461f8032187a34ec01923e5183600c860c8d3700649d446958032487a345c019255519ae00c91be8cc70064865461b803242ca032c01900c9180e00c91528bff006441245fb803219aa2e4c01921b1167e00c90d08b37006482a45998032414a2cbc01920ad00b600c802c8b2300642cf42fb8eea1dc43af876505f50e4e1c990488b1700641c293ad21ae49522c4c29b051e198a2c0c27104e637622bcd0ab1f8d15de83f83788ae7148434d45718d8215ca197c32f08190ed60e583b48aab0dbc8ec44f786964eca054c1eb01510016133800489df1bc43e943bb81a60eea275c60b2419132e34187fe8717025c1c54001800232fa255c019052a05648b444a783be416220fc51f26c902a60548aa0883b0c5c548441b899a2252047c6df011d00162d28004873716ac3cf43898a2e13da1a7c6eb28f90cbe209853307e90cb60ac82ad2a2a0562193c2ad02b10bd617a82ab85560562192c34d0622475217ac99d02b20ab441542f383f207d40bcc31b071d020608d808082b305e4196815905e6129c23342f382f20bd4179834f064a1124253885285e70bd40bc832703f207d40fb92b5219e0a8436885fb0d96214c06281c908360d2437682f3056a20aa179c1e5106e20cc29f832f05e60e2442d83111b5a1484421438986e6209c1888dad0a46210a179c1f903ea07dc7948efb05e63b4a197c34b07360e22193c2f502f20c9c15c832103e607dc19284a7083a0d2c146832e883b03240f1832d03e607d40fb92b505421b442fd86cb0392073c20d88e9083a0c3c18a823312fa4fa404089230d66257a20ec6f1204a36b4a1b87770a2613143d5841f083a0eb41f084c10a1e257c4b58641022613aa193c179057207e40fa81f7256a433c15086cb2956242a192c32d03ea07dc867893a85eb05640bc84a712ea0ae442742f3864a0c9c17982f521b9129e0fa81f7219d128e26a8f10873f2ec41ba434f82b205e4196839f069e213a1cfc15902f20cb4229844b126d0e2641b8351104d0d3e223883e865f22841a7890a865b035430a8b5482b301240bc92b503ee07d415081c103921b2c36192330b3a00a4012859902b20fd4295850d0ade137c88e415982f24ad40fa923303ee433c15080c503821b4420d81cf03921b2c361859d0052007c0ac856f0a1e13142408389065a20fc4298833108e36d441d432d82f24ad436181f703ea0a840e081590ae2007c91986cb03924f4c2b784c50a1e0314368841b03f20d242fd832d0a860cbc0ed839f11b224ac47c89330c82044c0aa851d0cfa1ac486e439f8b3a00a4240839f11c6237446a851d16290e7e3978641123a245c47a86950a3a1f0c407432f90da218c3978868865b05e495a81f5246607dc15081590d96072400f81cf0b3a00a42878481071205e40fa81f7219e0ae44af415982f24ad40fa923303ee433c15080c503821b4420d81f903921b2c1a481cf0d8617ec2ce8029003e07cc01280170a260cb4262855f230a14ac24083890946132c1cf80a701860a341a58159128a2594480887509de257a0acc179256a07d40fb90cf05421b4420d81f903921b2c1a485fb02b22414255886682b315140bc92b503ea07dc86782a1018a1b4420d85fb02b222044c088f112e2076c0aa84a70c82044c33e861b21b905662a28179256a1b4420d81f703ea0a8406285fb219e19e41978949129e21c446e81590dc2076c916432f82f24ad4368841b03ea07dc867832f10f225ac277c1db20110cbe407832f02b21f54431872d2559132e42d8833106e212c421832f108d128e4a088d9125624bc47c832f12650e7e1cf84a310c6219c43c8871065e2202251c4a3120a12ae46988fd1216244432086e11e0d129e0ed84a712aa457c4b844a782aa076c2a286790dc21a7440a880d0f5606ec39b84a72715128e0f981f7209a532444c88a91112224c197c641065d0e7e4a28965120221d44af89590cee0d6c370815503b640321c4c6d128710cb62b984070b3a00a40f9858b0b32164c0fb852b209a5324240948728f620ac44488931122225c264872e84c3096ca59420f84c2))) (q (ReplayFast.packedGroup 6 0x73465a4397890e0f6488190df0efa11c49b641ef827a333c66d82ed19aa09cc2048575195d075661b800f18fe04f464b822d188a04e464e8c130b4a09cc01a81fd0e7e089c3898c5300ba01fc1e98e01191d073620b9066801f0c3c31385ab105e471402988390da6074c40a8205061608bc0f986cd039a33240078ca305aa31ec0789243068e090c0168e01101d003e1cb8c1f00ba08140ea86d7054e07bc2a5854921fa0a0c6178c6d19b600c406e808b23ee0a5c3a689c5138611b4007482f861e074c4178626907b307c65783cd196920e618781d30c4e16ac11781c523c2051a40ac6270446316a313cc4f107a205407882ed19aa189c18782e126da328c0cd883f03a6071441c483f85da33540cd813b2596042460f8cdb185e015413f8caf079a504a40ac81518f5189e313883d989e0b9461f4627861e1b4c0e98205061607bc1768cd50a8e15248e288151c024b3462782e1199231ec65a8caf19460e5c07892430b6a169c0cd82cf066214f466d862718da1a4c2ef8267215920ee023810890730424023814e906f0bc48a64835879a20ce01b93069063099c994482f838a20a61178146904f152c2a683c0902b0b5c62744718f6e11c23b4c0c10e691b16139875a898f131c60b83cd194d131e1e983cb1829121624e83b8890715242a5874b090633221b4c54b0a9231dc2418cc2865b09241ba430d865a2f12176c2ed0a261b3436286a285db0bb41b4830d26b90da62a3854901620da428a851b151d0da62a4854701622a2c2908a88861b0bb42a38549061a29fc540430d8a8e1524292851f17c10bb61768c4f0a2607340e2830d03420da420dc5ab21f90bb617685470a92121420d85210a360acc512441b883612141768369098e124c24681d30a8e152c3698549056628c450e837105ca27ac9c789db06320c242418c82898f106c242849306d20d2c2a385490a9a14541728b95286d121617684c7090a106c17683690a8e1da41a582e505be40943b8876521920acc50d837113cd12161768547090a1da61598a14890b0bb42a48517090919d62ea8466898f1524242c2b31425106e1868c3e863b13445ec430d85da0da40cb82591aca0c34289904d26b64b0c208430d8a2616a4208935b20990bb620d82ed063a146c18685130d9a1b142a381c5039a068406086a315fd106e1868369238a106c1b9882f1991106e8e282ed063a146c186882919910c7618682ed0a26151c0e281cd0da6152457980c12492068418e831116e64fbc5a282ad14490c768e2841b063a1214664431d991615242a38b8b063a04f49218b73057e31ca20dc5470a9615245fa883119150c3617683690a421454186854b0a922fe41b98aea861b0bb4263851506d20d2c18683730a92153456a841b0cea2b1a20dc5490a9a2b5437881e50da60c4455993ef1546106c563430d85da131c28a852106d20d2c2a48827286e0c3c412830d06222dd2186c5490dae1b4c90b82ad16910bb61b485130a8e152c0e2854905da2f845708bd724920dcc5c08be703ca4ae41868b648d530794267863d0e890c362a3854917c2152c5eb854d17861b4c2bf86f103ca0844599841b17410bb61b4834b0a26151c2a581c5039a1b4c176830d0d522ba45ef80c1249206845c4867d03ca1bc440a8b6d0ed20c5c5f993ef103317542d647698a962f7c378867d03ca20545b681d30da640943b8876521920af418491671062133c5f946a98a8e0da4176830d069607542a5837106e62af456f867d03ca1bc440a8ab113560ae41568ae509d62a7a186cae306e62fb2176c3690696144c2a3854b038a073428b8ae317b2030492481a117060404354923916ce0bb4113881885db074c2a386d3061a0af486487690eb20bb45928bea906304f466748198a96151c5ec854d178a074c369830b040a2e8c1d78c508d53151c369831116ce4fbc59a82ad14290da628981c5039a15240d280c10d520da440c882b105b2ba428b8ae09057148428a8af890330d7465143699056073428981c5034a03042a38549105a20bc1b48c93080a0fec6468819192120be2a3854b0a922bb4579846b15c50da6354882d06d220a2416c513038a07340d191c5199120ae3548513038a07340d191c5034a03042a3882710563254417882d15c60da45f6482f8a8e15245798369180520b62a3854d0a362f545dd8a3090571aa441385470a9615242a6882b179e4dc45e5482b8d52209c2a3882b142a11145d1482b904e20a42a385490a9a146c5ca48298a8e152c2a48bfd180611ac5f648278a9a209c28a85171792112450d48278a921534412844917a12096509852114551aa628986cd0d8a1aa240cc4e909162f8240ac64106220afc531838c8fa745bca0b474b987e31ec2c9c2df189d14de29b929a873b1904840432d8892112c5f44327a2d60f0a08fc74b023e12f2015c32d0baa1f4c015815903ea0e7414b8ed08057056401582ad10ad00ae40c881505ea0d2c193883b0056213c0f284d9292100ae015832d03f2007c0f9859308c607ac95284df027a05141e28a9c903307e40fa831922a1205619388328fa70cb40fc81f5061e17548a883170fa5204634194648fa70c4447646bd8c8e19c21cec1f71ded0bce231823a8557147c3e9423b8dfa421a015c32700560e74155402b904e077411d885b0dca) (q (ReplayFast.packedGroup 6 0x79c78048e381ca1f0246ac385053616f446a48df8592164246ecf991a920f347c748d7808a07042558105034523562eb88cf8dc21272263c04524aa166440544b78eae0a9a034c4b704ee01a476244b780d23a22137c5bb264d097612e82771cc1098673e84171cf5093e25b83c0827f04fc09681d680d309c4139825b04de01a412c8eff1936374ca019377012e16342c285e9049e131c2eb82311a9e50cc2c2858d04c23ea420286231f2a12141ec83cd1f623e7c3f2c4b508c20efa130c3d70efe3e52034c25904c223540348233119e4f3c04b824f26ee341439a94330fca39fc20286231cf212141ec83cd1d06235c73d47e587ae0f4473c87e51cf5233e13982711ba6353c12c8097049e4ddc39a9433119e3ea420286231f2a12141ec83cd1f623e7c46bc4b52429233e1eb83d11f2a3e7c3f2c05100e6235a034c25904c223540348735286623749bb80970b1a093c92a815f119e101420384611cf24f5473d83cb1d0604ec3f248cf84b2098446e8097008a1cd446f93770b0a175446788a111c30acc93048dda79e01a612c826111aa233c1398735286623749bb858d00d210142308f9527aa3e7c1e58fb102762382034c2731f5201a47cf92bf07923e52034c259012e495413982f500d219ac470c2e51c49237e022806711ad237646a906091af4ddc04b858d11ae093a130c8d504c2083a46dd26b068d098646a82608a8f151c10e48d9828204bc0eb48d785ea00b410e816305860a7a46ac387119f233c13782771ce9234e38481d691a303c401648cf9cce09cc7a948cb805a19ac05e81a09193055c33b9106918f1bcc460c59f0d4522fe3438888917b00ac06188b98b32429a45bc9d1062a27fa45ac595059922ce161824d005922664d1831513691126224889891630b94824450d82ca1432456c2a30e691426343850891530b9475f48a18056166c18588a1114f1b0436886249147045407f48a1823201ea44fcb6129a21344591489d85ca3aca03dc07b061616e42eb489b851e0cdc149444991361124561489ba73e111456b4899a72e26c23dbc6cf0a1d11262248ac88f3316943cc40038f121d04834800303f911be2d28e4a80171e243db9069001611ba44bc03b269e224a44ac5970979224e01d9346912309fc2ee9186830317740c0488f81420274333488d8afe1b0432685910c0b1814312488b8c4e0b3a283c5071113179c1fa45058a0a0ed2442c6990be9220e343850e82f70e040bd83969103105c578487f82ce00b243ec3970d46477a43dce4505be3d0a43cc16710ef058c016487587ae1f3a439c03125a121c66a583cd1f3921be22684ee90db07048d8486b870604640eb4869a7820d0a433c31b23912196067846690c70c7c27181eb023232c45924861870a046c0f386bf1e02051c043870890bf486c744485da266103242dc24702ce473415248598662430a42bc4b909f613f442ac397001e4f4a429c6f70a6a15ba428c54509a2044c9b191a0909f07ac08d94be909b12ac154484b80de01ac0eb484981fa18cc9a048478d9a21160c181d69087191ca4748418622409241fce491c82122c715483d813e075a41cc31f029901c614d94e0801f003c038404b801e012a417c00f1a59162e007858a904f003c9884815801e4cca280c00f0a01203e00793849017003c9f94019801e00622fcc00f0bf11f2e00793448f4f003c3e5478f801e418a219c00f08651d360078c088e97003c9c846bf801e1afa36dc00f296d1b5e0078d268da7003c77c46cd801e4eda333c00f2121198e00793b48c4f003c8f145fb801e49c22e2c00f0cc503de00780f680cb003c032454d801e47922a5c00f21351526007880a8a8f003c2e244c7801e199a24ec00f0bf5121600790c68907003c8494459801e41e222bc00f20ed1106007907481db003c0764397801e1b6a0ebc00f03ad0df6370867086d30f4420b805f08ae1162176c00f00e20f0a0f8c61d0d89074e1b38dac839b42d485541c5899a2f72007c1f1045a003c0f885470a9619bc272400f86fa0bb466a81d3038a003c0a4819b039a110407881090022209c65a41cd86fa0bb466a81d3038a003c0a4819b199e0e5c0e68c4f06d2015408480f118f50da61b48441839a31ea1b4c4c705da33540e981c5029207c407892cb044e0da4220827f185d110660c8ca90f4e437c62a4369839a11041b48c190c4e32a2220cc5b0882302c6148627184d1106263846d182a3294238878f0909003e0078c3f027207c2007c3970a9a332466793e9001e127465a400f872e3324244854b173e152c2a38bd90a9a2f041be834b001e0bb42208dac88db09fca09437d86fa07c40e682ed19aa11b46278c7b19460b9c61f80f10906333c13792cb185e04e460f8549021205bc3138caf0806336c66085a501be51b2313c4870b270f641d14549802201544138caf107a121c1d14483987e04f40f84471806a4892236c37d19920e5e23491c509050df611681f1801e322a0f7c08b03e201741cb41d586620df20e6c00f039a0b6c0f741cd801e322c0e6822d0b25073615e800f03aa0734619822d0e950e5e90791f6839b003c0e681ef991608b462741cd85da33540cd800f191604f466791c51992151c2a48139183e07bc617853d0d26336c13f85a505da33541cb8caf08060ff47008cc1197a) (ReplayFast.packedGroup 6 0x1a24346872c91ef23dc6a04957a576425a4aad0fd00cd254e2dd8eee922b0e041cb8485122918e631c82732851254636a81d10981253e2f68726929b1d5c033892b0c491ee63dc894d1abe0f546bc494d87b20f6c7e5494b929234d41ea8d3892930f641ed8f5a927b3d7c7bb83d71a792486364893c8ec716041e689210b020f343b182731bbd251e4768279128b3d8c6a083cd1ed9250e74983c91d3922f664088bc926f0114097814108c224da4a0d43329521364496493f896203fa49ec5ed0ca124ee347942e9273103420983ef0a79096e49c8ef504b639d249cc273278d24dea248826926b425c90a49338dae4472498c143027a0682497c3ed20e524b615991ba92571bd41bf4929a4b6423a493c00f03ae10c44134925801e0f12491c02301ad2486138946a923f1d5c37f8396923b18fc84249038d3e240a48dd2ef03824bac2c686d284c3006c13047479cea1d1c70e4919895e536208fc1a9023d245e24b883e922b1a242c8426180220982327d1bd0c9e16423edc4ef280a1f6c18a8765139e464c4ec4913916e50dc4fd487b945e28a44f79193218a13ba428c87b1d7d1f5e2ca82548d6f264c4fa8a1913aa284c5018a1103ba055c428462983c61f5c35b862892232884272490f94320c544ea4825904a145428b8a1a921b466c1a4890b8d1a1642484cde11bb60f3467944479406111c50a49078d0e458227cc4f926b124169ac85310825123e2478dee92071a841cb4901833a41ea47fc33703120dea47ed2f5081923ee0ce92ae91f33e1c24b8f64892712542498fd88ca31944326859091eb0a540ac8385048e0cdc2cc81d691e7119c5cb867a91bb1a1c0b2850e902b179c1cb42b5856a49fa2c0c58128dd1d1e16f8f228d2346f4899458b880e44fa25bd10d1b1209e4703436583ce205213bc0e301ca33ca13ac3970692189c32a425d866e0dd2107c6310d2101f646e807d1a8e0f246a2407d87a20f5c7c5406780ce096482088fb00fa411c2d5822f044608b482e91e10022004c00a82530b1a17a410788f3096e09741e688f911ea44641e2842b0be244c42c5425da86601f647d825900ce410414a820f11e616ac117822320ba478425b923306ca0044017911900ba23d41e682ff0e8e1c4c85c807d04ba3632107c8fb04b2019c13b827511fa083c2d591e105c6364247ec22d00cd23ee0338259240923e6033822f096e480c1eb92d911e523de7b183d71ef123d67cf82791b9523ce7ca82791b9123c66998f49079a3d2a476cce11b760f346de48eb9e9a34cc1eb8f4891d334cc7a483d91e9d239e68e8ef107ae3bb246bc09b01ad1f46095813703ad1cc602e87308b174ef412983450b2a0b3a263c2a70e66073c04d919104a912de6a7827919c509be1378dcc86cb36a413c8ed684df038c06e8d4884bb09e406e8d4e841f083c13b82751b89083e6dc82791ea501a637986a480cf0bd412c80691a0223b4107809700ce0974263827706ca09bc682436584b201a468088ed00ce09742c584c704ee101473c923307b20f341b28e7b180e16ec1df8467291a137425b44c780d2097412c88ed00ce083c04b8d0105ea1f44689826f84de131c83847d184b201a468088ed041e025c033840504ba162c74b923307b20f341b28ea1180e16ec88c8467291a516c00894a30ace17ec061458b80d20974919825911da019c1078405012e340414a8b13210609bc603858b04ee393473c8d051cf6168c391c2ff25fe1d1a2c5c25900ce01a412e92331626420c476820f012e09bc60384051a020a547288e971a2600dc02e8ea105fe1d1c38982b300f909be0e488e724a9097612c88ed00ce083c20280971a0201a41c282f505320a6c2e288f104de09747438e790082162c68283d9079a0d9473d83592446508c7408e7d082a123c401877d0f124d7c742426f9a02097412c82f500d223b4107809705320a6c2c58d052882019c74384051cf2168c1c285c511e2010423083a728461e1c73d87152171097613b8d0104b201a4476820f05320e142e288f1044e0b8c73a406791da083c04b806904b223cc12e804500ce48cc92a8049172e182c8418625173a1c8c0e481c1039e4fa436088d7033208c499b88af01fa40d2130c01d0e45019e476825d008a083c04b806905ea096414c829b00cd097647988ed041e025c680806904b21f44919826f0c1649ac31288e9180e1bd42e885cb11d60974682826101ca27ca137cd0104b22c4c11988f504ee34141eb83d107b639e473d83650b5209ba47acd011a260f5c1e883db21ce3a84137836491e7340473f82771d611f461078d0100d20a6c3e88625173a1bd447488eb1a0a39fc07289ff0422089c4e883151ccd23ae13b8d131d62039447548e991da340403488f304ee341473f83d707a239e44748e7a91e7344c75883d707a23a5c75088e987fe23a23e8c8ed1a0201a4a208ec504ee341473f83d707a239e43e88e7a8f3b07240e081a286cb340475e82771d0509762f583f50f3a140c2f591110f3a52041a2420f9a020974107436386ca0d8c54348f19a02381c13b8dfc8b8b025c2e2922091df4554505479d812e17ac888879d07e923b668093ce91d70d94500470d8e1a0bfa474c439180d239e20388d68fa30ffc3e8458b808a019e033925503ce162a2e2c0970a96063403785c491cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc44f2429d84e60c7c2e98271070a0064033825921fa131c4af84e308ce2e5c787838b103a17e4119941b053a2362263c25900ce09c413985d3063e43f400c8b1309d608a410988391902025c9d684c7224a4e844ad44eb8466503402288bc898f09cc2e9877e896f23f420942b38a564652139c273056609cc12c82710eae0dec1c943598b5608bc8f0814c84e709cc12c875704e2006403393ad1902106c58984b70462089c18c82a724660a8c1ac80d1223225942028a9c896f0964015875703d64eb40338c81096e2c4c5a084df098e16f411492150bae21b42d482a527120cc44b244c78466012495744b7a66e073c2cc82a7010e089c0a642b5881a104c295935884e709c400c8273045a089c91988f309e60964138875704e6089c15380d12466446400c8231045a0ad21acc331059a16549c442b584b2119c5cb8639162509ce25b827324fa006412c8317143d09ce00c82b504b2287c25b875704e200ac053827300ee08a402282a724660a8c5898b41018a119c5cb8d25098e4984959427380ce09643ab8271275a320443682a51a5e006450f84b704660c5c2de814d070a2c4c5a085d7271216a419889650e8e0d6490a84b504e6247c48188ee896f09643ab827106f716ac117822323c20cb643682a684e3006486d425ba26228cc4b1401984b646bc12d8271045e17542e585d1045208c400c927d065a04ec45884b6865b096c138822f0baa172c2e882290462006493e908311c2073c0e0823104520c14043933701e212aa00cc06704b2433c84180cd1a5e48cca4681cf0eae098495f838500564abc47d8c81008a0064255832d0816188c1cb825900ce1d5c130802b255e0064a0d892704b21d5c1c2802b09ca1d3439384b104920b34451432d922244ca138c25b235e09c213cc6e922924a32138c27904e20ace116839284e309c413c825b065a21b427582b2865b096c1c285d10056019c12c812b026e4784826823304260a6435f825d0fa10ace2ea85d104b609e4138886d226244dc12c8757054e088c83e82b30c460e14015806709ca23941bd8397065a1c9a159d27d0cf60394930427184f2096c12c85d50eae17442e5802b00ce09c48f0904d20960acc113908324660334068948d1a5e19ac1bf83750dea092448a90bf0e4e1a8c45d84030ec50ace13c82590ba2096c13891e1209641f42ea927d0466084412c91e105660bf61ec92c30b010ace15988b684f3096c1c282590baa1d5c2e885cb0056019c9d68c8104e209e411390cf07160bf43118397080e13943938249216e0dda17ec067219e48cc841948d04b21d5c01586250d821bd41bf8377033a09242c8923304b21d5c01584e5115e283423a873326b20144205427984b6096403385d50eae4eb4640827112c217442e5823310da0814108913700ce09643ab93ad190225a403382590eae4eb46409131098a00ac1a58547087e101c1fd888304f20acc4894279870a09643ab80670716188c1cb843f046a1314015834b09ca1c9c12482b310f61f6c17e89da84e3053411390830382073c99b425b84b217543ab87bf04b609e411882290baa4afc12c822f1282412c826927d028204ec097806704e21e9c198915111c109e612d88a1072509c6998827104f23122450c25b04b217543ab85d1045a4784898814d1142079c0d085e10dfa36fa2f0c1e70bc1228612c85d50eae1efc12c904104b208b42e891e10baa0534272825900ce08b42e891e125aa17543ab802b04b60534450837b072e088ca1984b50be223844a348a180ce0964495454784b2253212dc5d50ba2151c11482312952232c0428955257e0964033812f2952232c0cb819d032650cc0229449045e01dc0539331126e236436d88a1238e03144968d2508161fac930825a92ab019c0cb8045046200ac05b88b8919750cc12c8067008a512411780a724aa41ec04988cb1cbe136449688878dfa07ac44348cb8276236495f933090d317b42c84547919611942a38961119610142ea94a92866029c12c875700ce24b426c8e5f10d23034998820511ff04f4119486989b210fc1a588690326065c0c4895490d3188c2e885cb0056101c1fd837b0bda164431390b710d223fa1bdc5d10b961b24376891506f5151e4658465119609642ea92db00ce4b241988337012e32044b0843f295250cc1a5892d09b2151c0c9885112ab25bc436830f286d151e2ea94331196188c12c875725b6019c1c5839725920cdc4b0840520f6422400894af2232256c3e582330a8e249e32984e491ff101c85b837a91971754a54943304b21d5c2e8802b00ce49ac31286c10d8e1bf437a892d09b225544658e5f12d60dfc0ce8197031202dc05e896f0b3221b418c837710d206a4457892712e1232e2ea85cb0ba209643ab86250dfa1bd44aa94a9286624b426c86c700ce025c96487eb11fe3204198896b06fe0674428896f119610d4a578971a0be102a465c1cf00ce067412c8c810056249403684af01fe232a4b7c86b0f9625b64b1823292d7079c1bf496983261782485c04d02991d562d387551d891a261a486891215259e2498e488ec71d8c83e4965979a469c1e681aa92c716f436949618ba22552115cced0456377240ec38b012e20742fc495f870a449430a838b0bf1257614d823292b750ac1398d6692b31b4436186708d1b) (ReplayFast.packedGroup 6 0x488257cc0f10e952bb64c98a130a3e286a575c1e129212b7e1eb81aa95bb433ca674ad98dda42da280c4b10a012b564fa8807174d2b4e4a78aa39a7a2a8c7af4a23879233e2322c645144506b60d681a28bdf17bc7c441238d0e22fc76640d38246034a563c5dd0d892b0e1e48d689567356c06e8dd683e31eec0f847258c321c92551c3cd1ed5034e06994e692f3096430c8f5f1f0608cc1428ef3212a25e41fd8f7092831cc458e926f13061cc247cc8f91c3d1c9600c8d3d1f0637047a780dd12821c941fc8f80926f2a845518d351d9624dc7764aa38ece177c77b4aa199c236ec6d780371541097e30c8d3d1f06370411980dd0506097a49bc0dd126d1d9e01e87669543177c3b34a9fa13a0e9a052c1cf01492a5634283748d3700ac97d869b226509b67c48ef71eca350c1368dc68d234bf434849538bd6028c45f864e894312847c2494d92a61644393894c95231b5c23d4a8b9a620b5c68a4a1d848a1642398cf4d1d9234cc7a487311ea5253e50e894f1a6921c64388f92950f02fc02c4a818c161cca539ca7322b929fe1f4853c94fb3d7ca098e7094f33d24a098e66943328647c24a6f946e10ea535c5bb0879152e0fb804d012e4b6c2cc854a94c3070487d4a378b762492514c24b0551185e1cb86630c2d03de07b81d6944f177c72a4a238c8e0f12510d1db0b212846961840c8d5b0e5c0258654860f1944183467b8026417a140c28114221ab473a4281942219ec1404a1d87b20f2c69b4a19a61e3afa508cdb91cce09fc7a94a058da249421a1c343068a091c43b42698162148413449dfa53a277a4b3c967092513fe209840d09fe22224c1c36106be29f225bc32f096d24164c1836706a22e22135c8c31d31098e135826290bf3a6416d8f3489ef13dc42f436386c62ba41b38a42832b2414206418b832a062c0eb49ef82ca14420b1c163121927a60c9818903ad279e368892093cb00b44a1c0f5128525a6205843b263120fe8a08969107d14e69c1828e81ef141407b40f981f203d429c82cc93bf4ebc1bc49d98032504a40ac5e3102927567e694131d651db611e8378886b10dc21a92690382073c3b6495192c60b4219ec9510c9d0b4e19e930b05a5273e8929111281521762c6858510b9270e122816c933b425c92692788e4b1a640bb8724930b1b4436586350c1913e620684f908250ace1598412930729bc1a98a8691671944358470b8fee1c2c04845c5a5de17120bdc6f902f515ce0fb88b284cb1b8c2b940218382008211cc26504711afe0f386be91df0d744774901850e240248dc299123520c62d288308e674ad4399472f8b0a1cba4c0c01927e11a2e015868a8bff00ac2ff42bb80320aea47dc63111f5216e066885a92ff04748c8497d80324cba1b5c36b201909b62ef826c92f7058c59e49798b4641924bbc27f230d0d5e1ab8b3086b70d6c714497583ce2d0a34ec1f90d39003600c800c92e30b9c70f434782c60d1a4b3c49112cd24e647e863512721642249cfd7092638aa244c9711c2a12247ae4973a5ba0914a40476f8ede3f52301c02b0c051dbe7498edb1f921dbc7824971890e125470b485d8b2a2172275c4eb1ef525be37e95048e8f1d1c756496186c225821dac6210c460ed22cdc309283e166a4b5c28f12c6095a4b4c48d122e3f424b1c28f06620a4a4b0c35f151d257e36f90ee8d63507c358495b86222d7a4aac31712aa0c445bc4955862229ac5b58b63215e2d624a7c3d31ead097e84a825f1de525064a090bd1f05253636b84be928f18fc3a2434984860d2246fc36f04ad0d1e17a88df068d250e07c81d692833d7c6e08f831ee2168c01e85f323d24d1a18ec31d17d524de14b825e925b0b2c51082cc92572d3c5858b4d06262c5a32dc6df0cb5237e12288df0689187e36c861e8c7316542f48639072d21a62cb84be8c07180c434491f8a9e22ec0e2c4d309b20712489c597095e01d207bc0f7101d244618a8aac8167451c059490b8dda0e5a479d4230b7617c41df48a191e62282327c64f072d23fe26c949b118923ee19a82cc91e70d7c51f48a3914623cc56484d715f923ce26984d5159923be1b0835f149d2386364894e873f0e7c1bf48cb87a23a2a45ec33504e922c694e847f1275228e5628ae709b22b8a450d4371591227628d8af290f7059428547b783961eda052c1c7014a166a40ec2cf27851a6e32589148c3f187c01680f70d351f6e370817a8a730e040eb427b809a1b32134c5151515098e29c826304d209ec73047b192161aba3b1c7b121d51d5e2cc802d01da052a128c5e904a10f3e4a183cf07aa3a2a3a3ce9b1d1d1ab613d8dc48cf709f413f8db8849f003c12781d68c7316e432a460f803644622c0c3d72981151e5dc8b5b0c0e29e2275c89d1c7d131e71f82d91e790dee1ec83d31f810d6642891a707b206aa17ec65123390a764c683d7131a0f447e04273827623fa138c09f2831019e84b84e48033096400c827104e62c4c14e835900ce138427188f301aa48cc6cc822924d21ab41fb876280cf0a741ac801904b209cc58985d304e2412c0339233045220e417e907c80cf0a741ac801900ce096447981eb10a601241bf4359853a09cc18f85d304e20064015806704b208bc11191e106b20dec919886d0cca138c365860f0c360a8496c8467081a028c1fa91110826)) (q (ReplayFast.packedGroup 6 0x178606e8c24829f498401588db101e130c31b814f0bbf0b5448480dd1a61053e13c814e8a93037457842758246013c085825f0056188c31082c701820a4c2d585cb030e15340958107020a079c29d827506431294643892a84eb2c7432685de84bf1784085414f855a2104587412382161c0408582c70056053408381e7029e166405a804f0c42315c31190d3020a24cc82190f9146e08cc12c861904be09d4250812284bf0a0c12f827592b64984398891f045603746c0425f8f5a1c92085c2c7046607fc13a810b26f24542091c9371f11042e02786210f7e09d4163804f046607fc091810b20b6097c272905b0b961744310802b0d21097e2e8829109ca04ac310802b08c20fec19088e10985042e027825f0246433c13a8101058e172c2e886210c4600ac62b90f90c72042c1a585490c5a256c23089548c5b22f4344410b92b61744316810b070e21c2316c2910c4218b231cc63912b515262e585d10c42188c015811b0a9118e6930873109b2543212fc63909ca048c163804f0fca25e412f82908fcb18e4027810b0f5b253c45d4639824609d40278233058e07fc2e585d10c4200ac31c905b0d23042407780f1121a0de4376869107f242da348c5cb0ba200ac30188e10c6915264a68595209e1a241bc86ed0a9217b41fc913e8c7309d4163804f046607fc2e8862100560a4431c897920b611841fd832111c222ba31cc2910c421314316c8e726464412091c12309ca013c0918233058e0a0c13a81ff0b96174431086230056315c87c8a610c721534841937304ad048e0278233058e0a0c142827503fe172c2e886210c4600ac82d8109004603bc31681230d221a6c91988be824700ac23084110246158a326cd3301ba36e2316c5cb0ba2188c2cfc02b068d09d60a6859f0fca013c326814d0466172c2e882c70c42188c015827506f21bb485b855f0c9a013c3118621058e17442e582330fca09d41bc802b0dda053496a8397216e0a0c272802b07f2238213ac2830696053426292d5226210fc01589150d120cd431b862d035209d430184df11d6256c930873107f220fc13c8a850f5a2daa475d1b5094a2b523f2c04f04660b1c326828325aa44c40a685d10c4200ac3f2902711e6108c49047e58b9617443108623005623ac1bc86ed0fca0e5a475c02b122a1a2436484b50c5a1ab2326c14d0b3e19323a4c11b0e99193602786230c424b5401585d10b960d1c16391310a9a19343a48387105e1d9e3b38e2691cf00ac1fd88e08e933d542528b1c8c9b00ac02786230c420b1c2e885cb226215343a491510be2409c32682d1003a4b123a4c14d28b6051c0f5802b0c461884898854d25aa1d244ad86230c4220bc0158347021612d425783970d0e14f441f890508c225543b3c2d91e591d260a6802b0c461884898854d0c46042c0158347095e46d44828f548a9b153450e8a208dbb10ac1764321a14a4462163c6dd064244c496a886d11ca0b1c0a6432186421b766b282328643053419080191572167e2f88a3303d61392190c04f08ca013c11985ab23c221b4841905d0022172c101903d0c42188c015813100320c841bf83750b3e245402792d50c42188c015861908c24464476894509ca193c25885d9236a1d9c7b243218b9600ac31183470c42118419043478b3e1a92190c02b190e12941df9119096a006c0918396821711848ae404f8466172c027810b167a07fc9318321068e0414540874924da16ac4ad810503ce00ac45382910c4a1b1c37e88e702561b72473d0f901ce434c51b474986420d1c027926d009e2cb408592630f0608cc190834703fe041454081e7167a172c2d585df129624f40958783165a177c4a5893d0056229c14886250dfa1b7636e92fb14211b76363903102be06a449588ae8bbf51444ff43478642042c9318783046607fc02785cb0b5600ac453926b0c4a1bf4209810901e224e2190d2630466042c59e804f0b9616ac0a6913110da4b541a3814d098a44c43c1802b0642256c93085df05060de445386250d121b7437e81a90e621d241d688ae8e93113c0f191c10c0f03746f645dfa4c20e1c137432184b200ac30c8b2d2a3e181c475828306f223dc47383210d12177c0d491b515421d243b38d348c0f263c4e8860713fd24ae00781d705da033c01648db801e075c04d802c8e630c4418b8b788217013c11985ab207a4784262886d210600649318131167a2ae459689b513464b5443691310c7e0d3c20e8805130e1f240f3912311ca042c53789ad281226a21a3c8e5058f1c04272426f84de038c0728ce28263006454d404f9686030446d873116862cf4119895b050a433c93082890b9616ac93186250f061bf40279243070e04c41638ed31e520a5c1788317161d013e9358289009e0d1c08448db8e622d0c59e823312b60a148679261051200ac8988b3111b6498c31287830dfa04c41c38faa82630394227813112560b1c14b8d168e6308cc5a18289050a2b7437a86fd018249ac4a087312a3e25842278f7a96874814119473191d61cc2328c651204d2cf6453902694df44c44368a6e862b2ac418a8ae69667511c2fa4b31817602d4595c599224520f604d883c96372c6c8144a218a9a288258dc01527e9232e58d88cb1a0d2c6e1e483d71a1129fe2098a7f08192c5e05e80b70b312c560958b0b8db6) (q (ReplayFast.packedGroup 6 0x7142628886838b07143d688ba9763088c117804e975b00ec0fe45c5853217125d3c1f70b322e9a43fc12b020e04140f381f7174e006c04d86bf10fd2eae34c85f6974f095412984ab10152e8e4d4940a959314ec0d344539596269c2298ac897432e4c22589f480c7018c06b4b9f94f60ae44c74b9b9efa376a5cac53b0d552e4636092f6971f20fc2af80ea971b101c355465590222224351462b8972170c3158654971714ec0d24441830a11024cac9951d7d12262448e189713135c48e47a38b4a1e8c5074b5f8dee1a924cac9951d31012e02583c48fcb0d7c3f2437b86f62d7a034c68500d12cbe1e083bf00222cba5c3d43717452e0e16a8f349703232c58284a515160b5c1eb8f3496f73c3484b4acf89fa102a3aacaad159a28fc48e8ace82a31d540a84b7983ea01cc0164b7595fa1074524487f825607dc07687d110fe1e9a5b9c205181a28cc89886d2952b1a8c54a86aa96e317c459284e496df1a3c5b744a78a46129a5b7d21925392db639384c296d70f347164b679a2a0b6c6984b65a58a039a5b1c311062e2dea5afcd611ad20f2c6ce4b5b9cba0a5c7274b498daa1b1c36c86cf10f915de94e8576916b258c45a896a85a7075c4a182d295f30dfc4b18378888f49ec2234915922a2be208fd241023d2aa600c8aa8961f0034906873495d30844919485f90be3e5a51ac02b005a2d24061488b946a222a573c01929292af65588ae715d20c4c55e4559934a26c44db8559136912eea1b8ae2867b1c9c25d833c8c0f181c6bd427784ee3c624cbc51b132d21de1a0933d10ed24de587893696b3353406e8dd091af0a6446b4b559f0e3ed41708ec296931c2407f4af385ae3d223edc5cf0fb5096e114825a9197232ca144967a4ce25c248bc4c512cd042e1c2810a84d3153c13442d3813e0b4a0b1c91715e500a60148162922f144c48b4ac186ba2b0251ec0b722f528a60668a289237072448d472f80561cba283c0a10a0d23460fc88d09227134451e488d8056223247fc011122523560fa88d491c31b4447047db8df21f6a12dd2d504b5232628f88c8908f013442341ef806207ba3a3c31711fd0f3e1e78746968b1354a4e4af38742450248bc3a1122d123e68d8269091d111e57f8af30a3e2922186d37d061a111a5a1d3e516052cf64b8904f206905de9798fe51362112c56b4175962a05dc0ba8d8a861b114c1864b318e12069258ace131ea205cc6dc4b0f81ca038c6774b09a0763d92578ca4b15bb0ae44c348ad801a22b256ac9b105722bea136c4b104d92a8618c8a32953f08442f8421ba4ae086c36886b0953739dca098f6492e325c454d8e8905c638224b8cf5512e239da54dc2e505c2389a3b3c7671ea92a3e02986cc950b250c16546119f6636cc75f420799d6081c6b94437a0e610dc30883c48c6718cc07e8a84951306ac72b8850950b1f8430690729407514c0d04443942e110c50149419c7e402c2469012927b084c4a0469584261a52412c825127929be325910494db1a5410e462f81e62252259c5650dfd03de25984b101ed12ee31784ba946b0e041654a31847e252a497c02d0fc224ba517c78f033d28966958f33079a3cda510c03500f1282634b85c693d73e5c7d083cd1aa1276e37d90e2935b517c51a4697a24a1a5a4d4cd9901a203541e0498d8bfe466c4a548e784261afa34bc8e72846160c34b49798e4e48fa4b0c1c10add10d697d8434929712ac150494185361a5249ec93d1429077e0ef855c927b28c428d8a24927328bc51889db062627aa49bcde901ba35da491d0a50d9a248c0844123931a03740914921806e010467a491f83ee085414d88ce921b02d405d802c9213485484785c6920b12c441f48f781ba369a475c4af08fd239e89294230bfe2c2415048db839207040cf40cb854617fc15086d10d9612ac07880ca917b12ac152484187b20f4c79747e1819e1f823f2c34d14d919065b88b7b0c822ffa3d6c91f09ae13245fd41918322061c0eb479385ce38aa3a6ca1b06ce264a392c48719891a6e921904f0c6249ba348c68327f11a26541845113250c8676183211d311936165882f059a250c21694348c731b5c890454d818e1532316c361069a2e22063c0c71bca3f5a2f0c34d171d177e1b0834d1721153680f8fd9090e4062285c1610a15123e547851b151107160e288ba8713504c79a432189163ae218ecfb31e860b6c75f40f981f20b3a0e2c1c506390b1e7d594b91d6509e6335912284eb2a7c2f9404f8baa013a136c6870a21097e09b8b14829f0c5c1888b6a8247364c2478dda82170414083818709561f42027c10b0e02048c262810b058e013c310862304be0414083812b09ca17c4060814f051e0a442d5834b030a066c1b683730b9609b43989261087e118420882751856037460d427587c249844ad81e700563c04495809d0e9a22fc2c88397141218dc13a948304f2148428a8c0484eb4d4c5f98be507122e1a136c10b04be0b1c09180c1029e0a442e581850256041c08281e700561864190826c829f0b1c0a782830465053e02782c70216097c09184e5018217c40838105150204ac3108623087e00ac14985ab0b961a6c208818704ea15344ad87312486144c93081e3098a155c3f387790fbe1e4c0f38533029e18b42ef85e1182118b693084c5075a0f7c2f082d518f1) (ReplayFast.packedGroup 6 0x14cc05e819d07ea0e0416443f587ea2e74a5785cf20bd0fd62718b97063e4b6427542c9a53e103427f93a50bf102f61fa81e7053e057c0cf82c9017a12ac0e784e112f60b0c197891b24de12a6015868c8593079c14f815f033e02f41fa84ab039e13844bd82c9065e00ac00682a304921cb21fac1e7053e057c0cf80b700c60c7c436432f86da491a14fc1ad02be0e040f3802b0256041408387d10fc20a7c299819907ea20f42548245259a0cba1fac4e1035a041c0af83810fa20414255802b0fc20fd4346926e89534d6443f858514210a7e27081ad020e057c1c087d1020a12ac01587e107ea04ac0f391132492209c14f806b164a1a6c827859510fd0fd61b681970336103c04e87eb11620fd42098585258506b60af8381005619d4254867508c2079c0af81ad0f3e0db439a479f8cea138c3cf84e117452016332817a8ceb138c33a479f82be0e040f3802b07ee0fec1fc8931034204ec08281070fa212ac3f0809d01ae119c035804e8953041408384a88e3307e497e80a313c907560ea89708dbb164430d8a288afb1b04180888a871347e4404432d8382073c0a5430b803204c455484d915490bfe0068732855f36545b040a5814a279c185417380322082055c125141102461c48ec7055e1b74055832d1cca27640488f3d07aa20c2055c32d1cca384417f80ab1a624afc79a84951e8605141728f248157024479e83891d8e0cb4732805d01563cd41eb879e81570e24763805d065a399470880911e7a15f479d80ab1e8a10246db8f4701be09fc27840ab9c2215f479d83891d8e01741968e65007e024479e84f31b6e037c046817301561c643878a208afb0cb473280911e7a0ffc2be479f8b4e009a2bec3fd1b6e3d1c7a280df0b4a09fca7242ff865a399400c82ff26363cd217fd2bf05fd13c601f84f111250bfe1c48ec7055f34c40488f3d01ca0cb473280190f3e3d1a106c01901ca251a0e6c5a5003207344be40919e8e0cb473283891d8e201479a897d0e7a1fbc39f87850e3a1ce43a180192636010c04883fb07f236dc7a28bbb0922125c79f8f431c22244c2fa87a30afa0bfc0568009055e083217fc3891d8e03741588d3105fe4ba479c49138032149c05780dd027634c2048c32d1cca201479a897d0e7a1fbc39c878900324c6c79d906b1226101c7a284970d32149c28d8e111e5a02440cb8eeb050e036a489c32d1cca0e24763897d0e7a1fbc00c85a71e7642ac39f871d0e721e243a18db712261f0c9a182b11a62105417f93e91e7120161968e65003210141fb84031b6e3d1c79d8f45141e16942ee808d07be1ce43d1878924e50e261c48db704522014698498787ae4a12489cdb7065a244c7324389940628cc4c38f3900be3d1c1968e650032169441080e51e7a10141c4498780e6261c2de801918f2508c1e28227147128ce1138a331e7201cc2de83c52846261c00c8c7914733c9484b85c7141218541c58097050e28e46408e109473425c03b8101029a17e455c4a33879a0f4479a84051e79280e1148d30930f0cb41139034928f0f444104805900a3d1a489c8931e75201606e832d1cca006401a8717941e1cfc389871d259d0cb6466832d04b20a241418f471b6e3bac1178d3100620374980871720de47dc402432d919a0cb420d8db6865b410479a822d007a08bc2d58d65044634c482e8e111d8e004c00c800d01ba294c388871b015a4c040468eeb1e7617ac1968252919b3cb411683871e4920c609d8f42900b088c76346dda57e3cd2050c0a111b1064e0c986dd13d11f26861927912591f1ea6a8e1e8f4b0bd437985cd0ba60d1a3cbc10527951e5636088cc8f271e4c7cb46f1845a2ec20adc1c902b61e9233fca03034d19762c68585118109c69c482708a1f1a8c277c6810cfe1cb2138c2710341130622f935889531f843e8446b91e649e21efc03b25c22eb2002c00510610ec696991e926510ebe5cd83b0873b130425e86c10d92143c407434f808e052a0f6d11d0a9906ee36386cf0d4d06ce024846682d348cc60340db94860d3c5248add1496036ca458a4c81b7290c1a78a4915ba292c51f86fd01b6135c0b48a4117b211944b7918909be14ac5228a470c7a0ebc23584a90f8e1e541ef416994860d3c5248add149607ac95284df148a18f437e84632312144c51f84d7245246145238a4f08d61b7c32c88050f921e5c0d94153845248ca06dcaf10cba290c4c3834f149228fc03b84ef149e1bc452284c901b607ac0a98a3b070604645198b0b062e0d520a9ca45130e0d3c5248a3f055a28e448989a91482118c93440db8a86261c0f0834f14920c3c18f8319149a28ec375811301b649dc40287c903760e740f6815308d205a452346f194860d3c52481eb09be214a277c98703c2290c1a78a49147e13bc8dc831f0632293451d84d7128d13be277865d8baa2932277ca43147e291426494c5130d0d3e2a78bd5069e134c51f434f95ba292c27787df10021bc44c382ad14721754526834f14764fbc31b865c97ab2f545244bd9888a261a5ebc45f14b92f5651f844f130d1f5e16582cd00461f5a30bc8150c2d0d5e269835697a314ec1ba4bcf8b4e3d925e5c28f24be090c1bc4bc99ebe4c6c7384bc59ce64c6c7b04bc3879627625e0c5bb24392eee245933897734e5478848bb872e0c0441747ad8baa)))) (q (q (ReplayFast.packedGroup 6 0x1840a682271c1a33fc71f8e4507b64634238870f0e7619d46c983ff08123dbc5cb8839093d19d65078e4a88b71f0c67f4181811a283c0c085dd04fe0f7c28f87a28867018467f84331b26392c33a8e2b08b6392434d8e090f8621d471d83f91c7d1a6e33a86f088b7186472584331b26018467f86751c56116c2d180dd0032283ca36931b0e7a149c932467580c233fc2198d9301ba00c400c8e4b25b21c5c70445b580be0f4c0b944338b6a10cc2edd2d91c1116d6219845b8de23822219c06119fe0064237803503fa1cf43f78e4b0c3210cc8558e3a886710cc1ff8e2a8867018467f801908de00d40fe873d0fde392c30c8875215638fc1fd8e3a87930a54484436587ae094e67f80618b6a4afc71580611c7e094c9f48e3307922762129ce4b045248cc20a92bf1c5625f439e87ef0e7e1ecc3c280190b4e010c0fd80611c7e1f3c30e836510060f240e692df0bea17cc7228e331c76383c2ed92e90fd6058c2008d930526038c1a5946d22fa116a030c061257e38aa030c019045e3824118822900c202141298e45086638cc9f4906d08564e4c4278a2d2826134c98d4433845e2f0c70442539c9605040978085010e08bc70482291c1a25f439f87850e721d0c1188e1f005630ec1298d93080e1b6c724802d1776390496380fd1c6620dc048425380c208bc70482291c1a08c470f801912fa1ce43c4867516820504097873f0f0a41bc61d80a7220647dc707883d0d36137c233923304a625ac219469b845e38241148e0d12fa1ce43a182311c3e0e8483684e51c662e3c8a6847f05e2024233ac4e109c60b5c23380912636105423f8163080e0fe46c98e3b2686392a325c3f92815018611486230c42392c95f8e2b0c9638cc0308e0c8b6b08bc70440618b6a018400c8619187608bc11885cb0ba2382470f932f039a1ce471d8743229a4b8c1788e0f0122189c899464b9c96186411791971c12073471d460f85ae0242302c319059917ee32589068bdf4b6437845cf8c1e22fa2cbc59716d915ae36593af2749158e89b85cb0439127e7708a6b0bad121e5848f86843308646b2402787b2168c013419983321aaa134c22305410866111828504d20864026820101950aa616a809084d301342d5905f0de1086610c804d01824de210cc289055208b41348223043210ce8a882ae84331aac10c89ac84d308b4060826905522c8c8b389dd04020a24015824d045e173424392cd0865121e8f59127093910ce549831111d10b261fd85ec84d3030415482c907f6013482d8289005609342d690a5026e21ec491845f145a1aac54982691f690b2696c90a505520a14144802b009a21dc09e813b0d5640fc1648a9308650aa62b18401040210240cc8285051200ac02690a510ee101c154822d059340fc7cb8b83297a18747b142a980560b248b3831f14ba2774154903f145a04ec591844d07ae113c4f694bd057e34a2164c8cd059204f409d903f086652f416a861d1f1110ce7db8d510b460f5c47142c98b5a1ea41648fad090e3eca164ca93297a15ac30e902b20210aa64ac91d10bda1b84164424d855210cc625824d093e1b3c1c08b5f14ea327a24fc049055110ce0fd82a90d8e070c21994ec8553127c1268c0d040a0aa41398cca85534b3424f824d189600641548cab0ac61c9498d44cf945a53442678b60893f0aa42b181990d9e1b1c0e58401093d158e07992ca893f1a942b142a98552065c5a442a985523342219cc0d040a09ca154c38505524b34655843318961b1c36786a7003228b44d68521263510ce15486cf0d8e0e1412686a7135a0d8464f424d814e4b34634828904990d961ea90ea85531b6436382a90c321b6436380190c4a10146558c4b02a24cbc39e87ef07f6335c8558cb88553189420286f0853f0e041c289bb1631093696d81cb032e0e7a10cc5ef1ea905ee415889d15fd04b61c081bd0392057c54740bd8432194205dc1e7017a0a7c99b829f017a20e405e829f017604540e781e7241204b411491d112b20d941b8824d05522074321817a849b021c05e829f025a0d9405d8959039e079c015859911ea09343ed873486cb04b40158b17093d02ee0f3802b06da45b489e80bb0b310a7e18f838102be0d94333829f03ce02f40828107098e024c4478b7e86cb0d940f3838102be02f414f8ff920860cbc1b681970baa10cc8928467259a104a1b2c1e70702057c05e8105020e131c14f80970136091c121886b06ca10ca263c02b00ca1aba14fc107020a02f40af838103ce00ac0cd829f065e47441a281a9059e29bc4ac85cf098e1f842fd8a37022e1c6421e45cf8332066c083810502be0e040f3802b0956091c51786ae898f066c1978199020e057c1c081e700560fd42fd8a2f0b32090c219d03d12d90fd6530809b00c50cbe0af869b06810a7e05e8b250452410a0d6c9a924d105ee015800d02f502f60f3802b053e02f42fd8b1722da19940d6832f02f705ec39a432f805602f40f385fb053e2c5c8b6800c835b138414f838102be02f401581e70bf62c5c8b68b110cca4e8c2998433035a092419c8331059318d439641ad801a0a9205ec29f065e06b405e80d50e6906b605e802b0c12201205ec29f065e06b401580bd0df2003430287da817b0a7c05e832f035a13842718b971416250423f84c7063e3dea05ec1ad053e) (q (ReplayFast.packedGroup 6 0x29c12691f483df327c14983850de207bc538829f86c226b20f7c6cf07021b1c3528a74839b067c14880a7049a31a414f9330833f067c6308385003232ac36c86c705e21cd44c08c410c4a25f4633873d039a1fbc63185f507f21a64632419f870a32ac1c092fb05e226041c840e18582067c0f780e1045a30e41718c84858303840418c9a833f07bc0708235010630341c081c303960e149988019014e067c14580db052e2a641a88c9a83df038411a8083049a07bc00c828b049a30341c081c303960e1414b8a9919360d441a980db17162aaa0f7c2f10106093431440e1846a020c070824d05220bc4041823501c2093400c8291195630341c08385052e2a640f78c69184a0c8c61041ef87020e1460682971532168c01e81af03de310c1a983b081c308d40418cab0386072c070828d26620064053819f01b607be6068381070a0a5c8fb8a9920de0d4439c897d188503861168235010603840538c6903de30d463e82d918e107be1c38c3105ba31ba070c08305220bc2041c1ef01c2020a14fc22d18ba0b0462f40e1845a07440e188288107020c99880a707020e14147823525f619d434181512662029c208840d19560e446258cd7197232ac4be873d0fde1cfc38e87390f12144c00c808d0bba0f7c44983e720d605bc07082b109ce1a4c14f853d06b6157c2db4683870a16b233ac619070a0e040419331014e0a3c97d8cab0723312c66b81cd1971020e99880a7010610441c0837707022f421c1c085010e00b2041c3850e6a1b64363862507020fe4041837485e30e143788734858330341c1838505e21bc44ee41af8b4e00f40fe873d0fde1ce48378675035d07be126931719560e441c18385058216ac11691e1045e0a0c37889dd0d4e1a0c1888c0d18de317c0f78c0e8583093436783810d8e0e1416085130d46396c1bb46a7981a308c61042c1849a30ac6558019049a0e041c281510582066c1ba828f25f6312c1c0819b06f21a4c00c897d0e7a1fbc65c906b19ad0b0636783810db21b1c36a838510fa1a8c623816f06ee0f7c14792fb196d07be16081ee8d3712bc2724683981a4cac63a41bb870206ec53a8c988ceb42a4158939a8c67360c06e8df6815f1c4438d80ae8c5308d4148461f81ba03946f5460381ca181a2fdc413082211849ac45db8926245c24b901e8b6f32ac24a8cca8b3f167c1eb8b6a8b3f288c67d459d87ae1fea28ecaed133e1474515457d8caa10422a8c311057e0ba228dc5d10b3d007e00d801e8a0309344234025804a1b720c0c5a50301097e126825e897b168c855443b8b3a10ea241c24d09050d1e37b8346896f1b442be4349822a1e5a0b3c1670691127e03588d6891b0134061818d049a21120d2ca2f03490ace15984b688e307244b441f783ee254a237c385123d116e280893284eb168c13a401f803e23fa22cc7fd1b0107e60fc86328877163c2fd43438b7629ca17ac2f5068510ce6cb94131b7510a62c883ef0c050d964799240868f1a0c2db428990262c8a098cb23051207942149109068e04c41b28a0082630d1c18b813114e2263c5a289f4868f0c5c09882ad068e2c9c5388a55168a2c7a214c5d516450e9e18889d086cb0c5c95e87770fc6128c4fa4347855a0c5c1b08629163d0a264098ee484a70bd40f38b3084a3018c30f420ba34e3c640d58bcd01ca4ff2101cdf900a212346f741759d8638242468eb882e312d44d4416382ea2c546e181711c35037e25f84bd0b860f0a045c1e70ffd018614988df051d014604580df00a238ac72585a3074e1e1c38a806119fe080c704808b01be088c0b142038032022c02894131c55022e0458e4500a238ac1ec825282c7489470640df80a238ac01b82528117022c71f8e4b0c3a01447158365086601841058cfe8117037c704808b04463832045c16301be38240288e2b00c233fc2d58205011607cc2198c3b045a0f3471985bb28b6175c03d866504060a0c12886cb0bca281c214891913ae18d41df823d1259094621980df1c1216ac2eb866903e60d1c713806118761164346912314e9080e2dd800d08b21a3412894a3246644620b1c0df1c1201447158e4b00c233fc2d5805d0116168c41180dd1b260a14101408b9c1e058c70680511c56018467f80371c96168c00c8297087638cc34b82891b26022c9cd80dd13a50a26725806119fe0144715843301be38242d585a31c1a10ec71985bb0bae19a41018e4b19fe014471585a31c1a10ec71985bb0b5607cc21982891c4e0d1c3b48a9288770f34391416381be088c70440df81be01444ec8e2a81bf037c71d80511c56018467f80371c960f3471985bb02c6364c2038e49003217742d181fd26361ce439e87890fde41ac41f851b095e0f8c20a83be82c7392c030845a81bf018467f8e4b00a238ac06f83cd1c6616ec21183bf07f60fe42578d9302c60ffe13f931a81bf01447158e4b0aa21e1c3a083fb141e364a028c5db00a20fdc71d84031c92392c2028d9308de0602028ce3f00c233fc96c8e0900a2089c706801901ca11bc11b405180c238fc1ff8cff1876387c436913122e201446c980df087607ac52e84df10d628dc71983d1116d10ee71f806119fe10cc1ff917100a2364c06f80110b522e5c3d784e1086e4b141fe83e9087639249c3882487ff01840a683ff045a38221ffc4330b52) (ReplayFast.packedGroup 6 0xf64666827d185a09fc000842307f20efc66984af2636122c66344918a8a150c02f83cd076d09f600084910e721e24383827c892300ec01a85a504cf00640fe41b5836a30b42028000836b00ec00083f70f8632ea0d8c3f7195900ee60e8267185a00ec13f85a500021aec2a281b503621ad495f8cad09220fe465d934320ce1e843c4871f0efa4b941b593be89234afc6568267185a00042a1853f19a610448cb8cb30a5233342488a510796136a294c14502763224172c2e500a1028604e80a084cf000413383e3880a32b2133c00104ce09f61fd8cba84cf011413385450a8217741f187a10e824cba133c0010a8a150429f825904ce09f41fd8c6b194232ec83d8405032e24042ee816f195a334c1f184970a5116d61fd80008867137c882923f03d61bec7fc871514b9105e2f485f885a701bc10b82d2800f169430e80e501c633a467385dd082e17cc3f687f30f121d0400381fc87230e4421987db01ba16d47348e6b26de39d22dad4131ec63d5c2d285b48fb734d4a098d028fa350b474c4787878a10c4341470d96e6013a374c629051d1a0601584ab047e16ba32ec02b010e02141f045af8b32075a20ec21f02190e260f58852869f046c0f383e1069e434a0acc1590cba2cda0acc5d502b1070e931862482b327040e18b29163e111459c85af166a1ba40f184d90aba1f9c3bc85ad15ce498c0ac88c51675056658f8b3509b20564538838914b218dc20e45af902616b2231c00f2231070e2d6846103862cd458f89c11672113c9a986090f0616ba0e1c65d166e118c20a81c28cbb0ae44e0450d805a11dc286463b8f0e00b22d7c3611675110e34283968503079481b420386621f420b1c28102c6036a0bac00d054a1cd201cc0390b5200ac29a86f7253207ac22f840507ee15bc96c92c320be0eac35193871182137c00980150d0a2cbc36685350d56012437b86a30d0a0dd440881eb0ade137c9fc87db19ba00ac32e85bd040605d45e6805f04b21a4c06e8061088601e414a870c807316a401580490a6a1bdc349929903d605f422f840507ee15bc96c92c320be0eac35588110d464e1c46084df19ba004c00a86810d0a16bc597816d06ea1b3412c8aa1029e1fec5e681ab0b7a1b5c02f8061018a0a5435b80dd1bf6369c2d2863b00711fee73b85f780a20b7e16f809088873ba401cc5a503fa1cfc39e871d0fde17dc2ee8dab1c163b7c06e803883a3074422147dba1ea014209fc1dd01b5020e041813e898f020c26341938106064a050c08301411f56041883c873b020c1ce46178106185a3e8c0831175012e041804a8883020c220427b810609ea3e7c08312d91f2e0418a848f6f020c48a42d381060b4a07bc08301ed069604181a48c73020c31c4191810606423d7c08312451936041864c88b7020c22d474981061d223d4c08312991e9e0418a908f3f020c49541f7810607da356c0830d591e5e04189328f1f020c51b47878106250a0c5c08303151da604189e88eaf020c40a464f8106193a127c083049d1d3604187568e97020c481472581062492391c0830fa11c6604188d88e2f020c47247158106215a37cc083119d1b86041884a8dbf020c42a42ed81060bb2007c083001d1b76041882e8db7020c41346d98106203a2fcc0830bf11b5e04187ca8dab020c3d346d3810646f2367c0830f1d1b36041874a8d8f020c36d46b181061b5a353c0830da51a56041922a8d13020c366468381063c02333c0830ccd189e041862680cb020c032449d810612722e4c0830b91115e041845681db020c076439781060e5a0ebc08303ad123e29e840113dd02c6247928101622f9c2928be0892f125c028467582060142331c1cf2a5518a6041883d04ad16de00993728a37175428d459b808e4de228fc37f01760dda28dcad10e69139e1f4940a892b020c099806487a7004c1e9448986da08f410f828c88970db40cf444789122f2210fc21f040207fc11d43e78422472411f86b087cb0e241bc43e18106079c46943d3804628c203ec28300f90ece041814d010e1d5a1d8c6950e65074e29281d28723006453e438981061bd44854387802a0b0c2cd43858b961bd428d43818106198a1a1d2fb07f60a421a0c3f908790c8e24a805083771a7410b81ba85e321c417883d307963512178cf8b07b2351a16ec05d29810b0613392de849b114c1d989b2848702140a3423b847a26320e8c1d1178e11445c941d1889607420e6c813039907be30483431f79073602481cd0d1229da0e6c1cd087e4a640f78bf108a22ea20f7c1cd03b616b421f8a5d0476090c5f786df06ce0e34a2e8ae903dd090e15c81cc847707341f2823b08a242345d0423b839a2f8c91481ef978e07462228ba4839b10fc0e88a132532286c02489930b5a27d422188ab07c246043ea87791436264c3a681cc83a3285c9148443174107360ee843f14ba43b44878ae9088627d20e5c51f0cee1dcc3fa910e838746bc11d8b288377091412188b2833f08f41a081c907110526042808710f10386109894a81070e140a48735033e0c7c04185a901c20e0482f877f1682004c8c7414981064afc0e886d90d8e070c3128403259a0fdc0a487b708ca067c04180e100321b3c36c86c703961b5431290b7080a24c443e81bb0526111a0cfd2c10105038696c8083810603840cf81cd03de))) (q (ReplayFast.packedGroup 6 0x229a076c5d5009a026412f80c1026e09d4272926302561b1c966872301da2de416988a70f0622bc19e8503159d0cf6240853d0b2a11c2169c0ed0d8e17442e5802b0c46101c1fd80f709862db428489c311c1097e09581370d8e00ac12f848d00d619aa13ac099026e013402482f3235e1eba0fcc6fd08ca070a0c6c06b05a504960268217024a425c36388d081330cf4113822914c207e400c818d0452175411392cd067a026411189a704ea0e449f18b2c84eb2b341108910831b08a4966833d0132088c2ea85d1044e06344ad833d04430844098418d85260964530802b0722498c098921500e6090411e8861031907e689b8130831b1c9c1f240df83d621aa04cc275009a174411385cb00560d3c0df81c1031a037c04b80990ac62384920908f212e23cc0fc86090c461eda06fc04d005600b407980df10d2088423087bc831b063402682230ba2089c2e5802b0036085c0399357288a225445383fb11c20a1c4b99034869f089c11490d2831b089c2e582750182060c0c6804d00560d3c1e68957024a1e7a1e6ca090b8a171a1a7c18d03061b840159241079a182c3534275867a4b3411182290c321eb490a8019041b05cc13a94131ab63f547dd86c50b4a017c2ee820d069e3f0a13acd0f1d263af474e803704ea017c2ee94c11d4e03941a7c3fb1cb105ce82581731b42343c7498ebd1d3a03749b74173a826356c7ea8ab31f76169402f8172867b4b34114834f08c2508c19e87ad1b390f8e2e585d100560fec284846501822b64058854d26363f4a19ec34f08c2508c2ea822924c6089c2e5802b067a101c1fd83cd003a01bc87c839c879b0134920821d275a18bc016434f8baa08a496692630056229c0739215284601cc19e877b009a21a4079802c867b1754966926300320cf490592cd0baa089c114833d01ce10340e1942300e61bd41f48431082600ac1a7853c867b088c11485d10b9600ac30c86230c421184a118d672856169467281fd0e7a1fbc2f985d9067a1642115c22b1ace25dca1543c188c2104a1dcc09314690ede15c842e86e3008c161825686030c04181823284a7036c5588ac513562b8457183110a32113c6d64247896a1ab2110c72707d6037a0d1c3010afd0666897912d0f3a1972000c0010e6d056e0ae815a82ef29c429d81770e6a00ac56c417782ee14ec0cc8a710442182c1238373020a041c54088bd042644440d18252848f29c41db82218a7605dc0158049270e091c89282a3054a084c0e780cd0d7e09e4110827188ce2e5c2754247805614ec0cc818f0d56079c88881a3168209c20d1c197259a10420ccc1e70a7600ac0af91ed06e2091c0cc81a3205e19aa1b9c1e703424e8c0e4865d22610666342937a831f1bcc287417783320ee41b98177031e14ec0f381a1044e506a0ccc19907720dcc39a424d849a114c227845115f506660cc83b90056427c3a58ad8877305dc0c78ac882ef063c02483b7172a0dcc1b8819d07720f0486180190e6a03540bb8a0b107e10144a043c187722e541b983b7045a063c02480190e6a03540bb84671e310ee65ca802b162e1da21dbc6f500562b643769360833314ec89f418fa59a2e540c78105020e110401587e10a76066402484110826027432a86f508cd06660cb81988253245c24985db092e390a04ac0df0781002e09481350a01000e31180950bba0edc37880031d2a186436289f11ab9000e04a83b70de217742dd86230c32006484493d522ba508c24d84af009e000c74884e90772002c3f681510be50ee609e9154800700642ee85a50d8a17cc6ac87ed0fe613a400143b78c4616a4844914e8327006443941898312064a04ac3b70b7618843118619211244649ea915d2846301c00d84b5072e0ee42028fc51aaa013c00c822d1d1a16943ad80950f761cf498a87ef110a3e321dcc6232112446400883b722e210421dbc62105bb188c1fb8bc1232e108c911806d22ba013c25a83970a0e1b5a13ec9351411025601a81fc8127024c04a871883e71c5c08387e08363191c219407b8a5e05840f481a080af03cc9dd403b8d6218e489584b109f60e5a019c4dd0df61af2000ccd9007631340d8800100ae00cc65d83f7195a01ec0f98c2d01ba0b7426d41f3806616d465d4033800200640f98cad080a30b4383808d0f421c7c439803283e701ec01d8c4d0e0e1e243be9227036101ee01d8c4d000215141178c1d00f632b420283f7185a32ec0dac031036901ee02b803b189a08bc60e85ab03e600042a283a10b4600dc1ec8ccd045a088c027801900f632ec2ee87070f121fb40da8c2d080e334c5d5841b194106d600c854880f716ec2eb86650cd2516c03d85450a7e108c5e08757077e173c0088591095e137430b863515ae08ec49641b1845e307202bccb3036200ec6268057183a0f3496c8cac80af00ec02b41b1807631340d88c1d04fa1c0c3be92bf195a06d4616803d21d509f62a183b9044231620dac03b189a150c10c8051036a1df438183b9044631620dac04121d506c62a2854300be0edc381877d244e06c461683e3000106c62a2854300be0edc381877d0f161e6c0008031268632ec87581b0807700ec0da8cad04fa32cc1e690b1092109f613e8c2d036a32b4245846c89b7488c62c448b84fa30b42a2848b19764d0c3da87a0891700ec0da8cad0b76) (q (ReplayFast.packedGroup 6 0x24c2e885d50b9600ac30c839311ee180c311862108ca118407f84e52232046c5b685d90eb603746fd410b8ba21dfc0498d8725b2024c67980b11a2a038c0c08d7b07ee35c207dc40f07da02ca058c0b10ba21754279905f0022004c07d86c10c461bf40599119115d03ee28980b10ba2417c00880fb0b9600ac31283f708ca142456c882481f7175436886c30c4218249d09189115d02c628992cd0ba217542e5802b09e6417c00a8ad901f602c493180fe8163144c2e885d50b9600ac31186fd081e139405883ef08ea164207fc45b0f2e1b6444184b10a0903ee289870127ce2092067c0dd1b4502ce17992cd0126175405992d909ca12bc7de926907d2184c54e81308167421c37a82f324d64b3404984c50baa172c059912525b20a3c82680d701f60c64067834b11de49bc56040cf85e6421c37a80d7019e181a07dc23316e6079c1bf88ef04dd035e4d389b513621d1c4db40b3a10e1bd417992cd012617542e580b324662ba493491790872089c111807328b60ff4275802b01f609e40588f8681674b3404985d10baa172c96c90870dea0bcc304926b114e1314050840f0f7a30f428981c10a7a21b455088db061e0d2c0598019219a2a92059c513210e1bd4179916d116a09dc866893881431fac89985eb0141024e95f8092814325ac31a4093814217440438085028204bc11780b301260a3c3ea80ff0c4a1bf43c1822901ae48cc1478413081a21741f494cd0a79035e05085d1010e02140a0812f045e02cc049828f0faa03fc31286fd0f06229c2ea93e910ba0acc45740938282021404380a10ba2024c95f80ff0c4a1bf406b40ff80561824305825081af02cc0508229046208bc2e885d50b96035a07dc95b24c2113c39840f9a19a256c227926081af1e0c04380850056024c01688a70afe49ac06080d709ca14f423b848e81af021c042802d0276096420584e501f2035c47c8bc481f304ec27280f7107e053a07bc0fd08f203ec2c89133248a295a06bc50d016102ce05088a7045215fc0508231045e13142ea813b016625c41a580190386033c37e89b51132268c4d894910aa64332067c0cf15d62b34222844f15b60bcc57e40cf955a11142278aaf05e62ad2059c13b01420296118822f09d5028611482310ba2172c01586230c42033c0438085027604bc050809307f6101c230802d01862b6446e93e90cba066438480d705464d541dc810b0f4d02860a0813b010a021c0678229046208bc2e8802b016619448a880f7219e029405081910c7503de8a8857301ee0ddc4b840f782ee0dd41c240b38032033c2ea8ab90165033e11780cf01fe0a3a067c087028203e40678229046217c409d822f257e188431185d10baa172c015809302461ac407b85910e5e0492067c229046217c431086230ba21b7411d80ce8247101c41f814f0ff503fe2e585d10c46188409780f9010e021401581410faa00b411482310be204ec95f822f0baa0a4c07f85910e5e17a4067839709621fec0a782e504d503fe310862300561ac431386d301fe0d24376833a81f311942ea84e4819f00ac2e585d10c46189c2c8888b0dba03e40118485048a064447040b384624afc232843f045213142ea80190ba2021c0918aa9154a052405980a103221c6406784610a0e18dc1da4191884e018a059c019005610440528513152e02cc2564149825e050401587d50daa052438c812588c2018a091c5cb0baa174493182290c46119409d812f010e00ac15181692466420c39981c909ca042e3a485910bd209241cb87c9127d033e00c802b010e021409783e102622aa4552813f28cd00eea1186230baa498c01482230ba2089c114802b0c32053443691310076157c1fc80cf0d92139432787170ca612c447085d90a2214f41c2834b02160904098825d029e048c930410b8032094c55c91b4819f00a411485d50ba2089c0a6855f226221b431192630b9600ac1cb86870dda139438b853c807700a411485d50ba2089c0a694230c46498c11185cb0056104401d87570b22119435888ae80771044436814d24c600ec3868567019e0a3c0fb84e4819f0534573890509c900ee89b81f708ca1392014c5d524c6026496680ed019e508c014812b098a17542e882270452172c0158019021610fc311855f007613941fc88af08d61d24470849f0e460644092425d91da25144bb9420824b429410e868b157209741c281248217508c09b812b114e49ac31286f50dfa139445788fd030e06440cd810b093e49bc2df86a681db02649668029045217542e882270446033c20984650c42188c21f85cb00562b64076425f85260a3c1d88bcb262a277c9ac412591de22841bf88f081db006420894230256131401584e50e9207dc2c8828f07de2dec89580ed090e12ec57388e706c503b600c80ed113205eca4140ed80322b9c1088314819f00a404c92cd0baa089c2e58125078204ac06781c9032203b2067c2f3026e00ac0674125824a072482841258056172c2e8868705e618240148099026e175439186e101aa08742728653072e188c1f48a10819f1c8c37080cf01aa19ac10e84e501da2dec3c3841081db0bcc84486f50a7900a604c825f018204ac09b86c7009a088c2ea85d1044e08a42e5827509ca049493180ed039201ac3e78a6d11a20a6482d828d141200a426183790b16) (ReplayFast.packedGroup 6 0xc2ea802b003e0f0c4bc801911461cbc941401f8baa498c0438085045208c437885d10b96000c015908908c2007c49786c10dea008c8828455004222e407b87bc8017175493180190126046c37885d10b96000c01588a3012e02641198135014242243d4872f02620dec1e182ed291a42940c38161030a002c2fd8290814300643608623247e05a4098946301424c6c6b083db1f99028626b84d32975025e2ea926301261bc42e5800317ee0534113805f012e1b0488281a906b1025e8448359023e0ef444540938baa071202fd18d210604c2014cd2b1082289200fc2f324660c2a003c293051e229c3b680288007006400386f100be3b1430c8093000e1bc4001805f012e028440985d524c6054400f80b1006e02cc3c087ef097a4b7c2fa8eab1cc61a6475182dd1d12104c7599457050e0f5c4d340b387520c8434d8ea28163024c00386f100be3452050c093000e1bc4001805f02a220d468a40978006001c378809300be007c6888151012e20d474f40978006001c378809300be007c68880370baa498c76085cb0c32025c23082dd077e3aa425783211035025e00180070de2024c00f8d11006e3b0430c8eaf07ae03943b18131082a301a02fc0032636017c0038003003e024c2ea883f011a504c0fc84e5095e3612046c4972635000e00380031fb5017e00386f1003e017a001c01f000e1bc4001805f81da09ca001c0070de2054400f85d503f2498c00c80930ba2172c30c809700be188c001808d22660282046c74909c9017e04b80070de2054400c801f0126186420584130162023439e87ef00be0a1c8888331234d017e00c85f500be3f62058c0070de23a6204bc0070de2024c00c81510c32025c96f8f08814315e404bc7f30e823a64046c1fd289a00d467b405f8d323e5a02cc0350eb900ee7e68fc107a23582014c0a1051d007e2ea801f0dfa157c0e1401f8baa139400386f1012617442e5802b003e18242309089077649ac37a8029027a050c01d853d00be10041f583ed00b2164449785c90862283202fc007003e422437a85d509ca1184935803b0a7a00a41139233027a1bc4206819d018200640988aa501ae113c163403b88c218241f48c3d095e3ef2014c007003e422437a85d509ca046c049804f0052448c43690510a79007e2ea84e5000e1bc404985d10b9600ac00f831908d6194c84b88f316f62dc44ce847708ea13f409094810d0e14cc2658029085200ec42e8097005a2a1c0ea401f800e024c02f8407011a007c02f83f9080e188431185d509ca046c00386f1012617442e5802b044e04f402c80b10d0e00ec1cb81c902ca12d403a40b18a7a001c37880930baa04f402c8143044e054427285d1005602c406786c9096a238405984b7040649d2059c34912ca2a0409840b1895e184c5e68965035620cc8d3405f80be007c2ea84e50236001c37880930b96229c058813d02860544059853d019e12bc30989650415033e2ea84e50236001c37885cb0986198c88c880b0316007416584f68167229c28985330166130c331824f0d2a05ac165837909ed02ce26284af0352259478c898301f2151a058c007114e1754272811b0de2024c02780292846448c457853d08ee11d416787fa80bf007c2ea84e50236001c3788093061e013c0149423224644c429e803b114e22bc23b8475059e2e044ad403b8056172c2e886870c4618841fc826d072d007e2ea80070126007c187804f00be101c01d405f8dea070a00fc6f50baa007c21f81c2803f007c003802b0dda1bd42ea84e50de2024c2e894c30c42101c1fc83970f2a238402f808d8076013a02fc4e5072e12d425884c5027a080c00c8965234e2e1ca0988c2803f0d2c1c240078ba2001c230801f081219ec059401f8ba21dfc003846101f5001e05892cd0742024c2e885cb005618640918007003e188c310840507ee000c07f92d919ba017c6888cef112235ba02fc05f1b1e38dc3e18e0480bf006430c9003072a1774085875b0af6033c6d18eb71d3e4d1c04680e900be1c12085c5dd21561d6c3f880cf27d6368a00fc5d10efe229c00381230162024c2e885d50b96103c49b92d9003204946888d7719de169493181f9038651b422486f502de042c88c83bf291a508c008801d003e097a092c0930162001c09192cd0ba217542e5914f19ba24dc45381f9021637a47578fe3141e017c860410b8032103c224828f22664d6408588ae800f048c96680930ba21864204840307fa4b6482f80112232049400380e501ba51545638de2800f006409785dd000e33ac4bb8d0c800f038c0038cde825f33a40718d6a824b024c66e8619024a00640a085dd025e34244bb8ce68283024c00c88a70ba217542e5802b0c3233a468585a512ee07e40e1946d0bb2139445786f502de1644a40843b0a7904be3cc8cdf11023432092c09319ba186400c812500be01e4388870f0e361d4439d82bb052a04c41e8812f0bba4d1c3628d9e825f378c5078ea4824b18647ee85dd0d8a3a8a091c0b101261744279905f0022446409186330806187c6bc80e319e1048e27992cd01264b6466e80b10c32048c67e8e471c62100c1fe8e3d06d238e2091c4f325b202c40498019204637ec7fb8d871d8a0ff402f84f12009042e23a84e481ff13b407f40b1821602c42e884f320be004400a85ef0a26))))) (q (q (q (ReplayFast.packedGroup 6 0x19c401991d106fa190c3cb81ed0bb20ebc06383f912ee1e8c9cd85ed06b6092415c89a484db0b740238053046616f4001800d00aa013400b80130e6a0b8c2e9826d0bf2449445f84110abe13fa171c04700a6000c58982330e6a08442de801900aa00448dc8ab9078a129216ec04700a608cc00187350422097c0018735001a011c02a801700262c4c16e826d224a1a5c233803a85bb000c13a8a0b0032287c31f8107103e036a169c6fb0ba60df2159c60f1ef500f601e8ce51a0e00c46cd427b952a0dfa0fcc1f91f0d09e63058609214509de13b831f143d09de13c827704b9097e00c825f134509e613a830f06c240940f287770fc6128c505427780321bac13a830f02ee036c09f8b13049a13642ae82f70fcd09d600c8ad484e3246c1cf426d81fe493c2fc425f85722ada12ec0191685094e3a6825188ce0fb421e424f8b76516a115c5ab041b16ec091420b82324f62101c9ff05722ef20fcc60f1d8507de171805083ab05bc82d414794ba2e5a07bc1d51545013e0a3804f01ee3dea027c2231cee013c00c931b1ec9051e0278229044600548b88019028e07dc681931b1a6907de1eb8f64828f00640a380e51cee051c5e78472828f340c1d18d34809f088c028804f0b5207da027c5bd024607d40fc85bd003a087430d8229022a051c0e082a5009e05320fcc22300a200542c3905f03ef264407e87fa83df16f409141d5a58a253a0e1c4a1263502ae0559214837f139c233411580de089c0e781bf0b7a07d41118229023604540e192c503aa1fec0958f8503de048c2d481ab01721ec20f7c5d3258606ac486827a83ab01bc08d92c50386089c11181c7037e08a408c87cf039e1fec81a800d02560a947c2937f259a06aa0e1c119022a0b3c31885870452088c00182270b7a07542eb81ef038620e20f7c119022a0b3c2c381a9258604ac0f4c4a11415075608c81150596071c0df87cf0006073c11e9199224a046408a82cf0b0e175c4ac812b09c609c20e1c00d0bf106ae93e894f07210686243860f064106762278ba48083010c490403f808200fca0e41998b1a1614091403b80762c120c8c0030e6a41043378003259a100c202897106fe00ac0d3837702be03fc0d0861503d2119a0c0d0f3070105ee2fc81698702048a04ac42b0129052633686fe82830e5c19a86cc826b0b9c028412f95da14742938996824b05ec4168ae28247000c2eb410ba4d210d207fc68d0bf103ee90a823281f3138488e40f781ee4b6473b40f788063e1c2028dc707ee3dcc0c08f8881db192c9f640e9a57e053206bd387118244fc24e86f50bad02f601585830b1a02f2067c3310ff502ce26a8bb8807b00f401b804319bd02c605882e51a8502c668193ab19e900ee01d83d71585028626c928c81331bdc8d640978032037411b405f8c96119a027c4170e5900962c48088803f088c2e0828e80171d2c0c740078e5e22ca001c5d5000e00ac00186ed0dea42dc20181c28007000c00585ef003e001c96685d10efe184457c8850800f002c0018fd7003217bc0058003000e4c6c75f40078bde002c0018ebf0baa07e400c8007003e002c0018619265e169c39e87ef01d604a494790ab0bea1a4c97a9000800f000c44385ef0832001c079804f0006002c00c8099003e17442e585d50056186402f862308c21e5c35886d902361ea434384290bb20fbc1cb84110ca612e429884fd012e00943978249092a2af41bc8ac129fe156204bc131045608c41fa866680bf104c31286f511f9001e02f862308ca10fc001800b0032007c003813f01b604042ea802b01261bb440886a30d4a0e5c289834b0c6e2dd42ab87dd0e520f1c57b903715c1024e1bf88ef1f65017e003804f0006002c00c8099003e17442e585d512de104c44688a7081a189488286f50eaa14f41f48449077e039c55c91fe800f013c00f85ef0ba2172c147805f24d610343c180a3000d017e230804f0bde0a4c1a587bf0006002c04c8101003e17442e585d5214a0f0c02f8231010e049c09987af0476166c1828f8512aa256a02fc0030016017a027c0030bde002c00c8099003e17442e58619163640a407980ef01e2025c027813501260bb4106942b01ce101c1f140978056007c0018099017240a407880ef01e6007402685990bde17442e582310266025c304860b0db5025e01580b90b320c1404986db054608ec1438966812700ac2309089114e2e44882859107d607ba00fc5ef0016172c001802b03ce007c0498099020a041c5408131012e060c58b80b70f3e01946ce409782a200640b780971fae37d48108ebf035e0f7c78b87eb2001025e149828f06da066c9ba4093803e079c2f7800b0b96000c2ea802b266e045408b811902360f140498231162e0dcc825853308fa111c075814e81272c5c02fcd9d02e5007e02485ef0016174400185d5259a1dfc1d5905f12ea2fdc0a6918d002614ec20193991b62412c06b88b510a1002e2e8800b0b96007c02f8461064d017e00580930006221c2ea85ef038a4b3408d8bf7029a089c45384bf035206ac78c83db00bd024e2e883aa803f002c2e883ab003e4b34005401f8006002c443801f0806229c91f8092803f000c00f81bf2202174400587ad247e1b44453905f07ee00541ce401f8006221c95180928017000c443800b010a08a404985d10b96) (ReplayFast.packedGroup 6 0x41c57d87351366045c572815d02b614d40838afb022e26cc39a8ae502ba056c04c84c50249056e08080db020e2bec006802b16061fe429394790eee1cac0ad860102fe2bd406e852b0d1e34fc94e83f104c211520aec10715f62b944278aef15961324092415b81b62c0c37281dd29262afa092c10715f6045c06d81dd156e3e1426f84e31602190448e8b030dee4cd41a581b90d0a1a9208bc10700922bea083c117020e146c1888ab6822f2c0418b8107822e2b942918521020e036a08bc54f049a36b41768361020f05dc581410585663aca07bc2e30ecd037e87c8a6101bd02de31e8806816b13840a540af801e0dca03ac03b0511019622c8d6080b7008c3174031855a0562007c00f018202bc015805b03ce04140188065020e1f8423184ab00ea45c405a405b815e016c0f381cf001e1f5414840b5807604c2057c05b00ea003c0188105020e115c0f38723098e02d48b88667015e04c41e9868104460a2a02dc1970336016a057c7230d061e3c0734075801e00c408391710006041402481e70056119c06087e103ae166451e80a321ca00c40f3802b020a041c024800308ce1f8443581d70b3228f4051800f01824c94165845703e61e3c391811704a61854333817722e201d458e80f705aa00a203ac2f10261003e0188003020a041c02481e70056359400792cb033601d423381f30fc21e3c22b81a510d6017c3e7407583ce041c0bb800f020a4b2c0cd8003009202bc1268d65006245c420680b700ea04940ad8ac080eb0414083807482b7000c024800f015e09340cd8d65065e0c649ed41259b9a3e3c73f8fa9035e3bea05bc5e70bc60fcc0cc85f9063e131a057c19b020a4b2c6b2810722e204140838263081a217403ac0a3174d003e6b28031020e45c400181050092079c015805b032e2c5c05b81d70cd6019425587e1001e119c5cb80af033201d497593c8815f0c7c28d87ce80eb00ec4ea405b8062041c8b88003020a01240f3802b0826104423387e107da16ba018c1770392071c32e815f02ba06140c1810703ce00ac01880750d5e08b41498ac0806300ac083870900b607240e3865d02c206140c18187009205bc01880af00320492057c0490392071c32e8183030a05840b7810722e2061c015870900b600c4412826f02be05740828411052210941a1893d0e6500c66e88d4d006200645ac80af00f101d609d810702b600ac384816102be06140c381c9000601242ef862d00ea145429085e080eb04f4095813b16aa088c2d58075024613844d4829e85e700b4109873285db0d7c1ae80da85cf183c7c2421b8022086a160c5a50581090e08b824281c30044070415b838e056a171c1f70f8d099e01a826680b3010c02c42d980460e1a05ec31901790a06262837a84db05ac5b740cf819e25c20a0c88b06060502122c05101220b643fd41bf9b8e183c6d3419586ee05dc1ba409786463e1202ac935071d0136029804d0026258c4b58ae9248500be2098bc10821005e00b8319012d005e02380530006041c04b8233042200bc026801305260a3c98a8055002e02240cc80610dfe0e5c31b8b61135a28b42d685210501005e017804d00a60a3c1498047046616f404b8017032a1794122803306f1065602380530ba6025c017804d04660844009801712d60bf202ac053005e013404b8047002601544318233042204c40cc896b0167425c90a84a50c1e1f4204bc02f00a6011c0268011020e025c18f85d50166092204bc107005e014c023804d0022025c11985bd00060874059c1bf0a71025e09e80b3020e00bc029804700aa0134001822702a20e2429c828916c216b426b8ee71b0237d404b8ebe816709b4017805300aa0134001822705260a3c0599233047a041c0ca837881670b8c0cc802f04da000c026805305c60c3c009806116c228b44d681e5016616b2171c31f04d90ade30782b684db011c0298233002216f410e802f009a0a3c11e8107052609b41bc42dd8c1e3d9215bc8f7151509b600181be835706ac7c2419588ce0652124c2330b7a08720dfc011008e014c11985bd043a00bc02681bf0ba60a3c0f6c24108dd06fe00885bd043a00bc0298055009a004c1478589053206fc0ca84670a6a1bdc2be41bf80a600bc0268293021a011c55385a10e42066402a8013002206fc12486c10d4210441f49173225622bc0f6424982ee011c02a804d002a004c40886d902da1c8c1248f851eca350c1aa83d90f8109260a7926112b61cc41d780dd09a611646ad41eda6d249a40e2805f1f0a15340a741bfa3724b145d940338c92174c24e402f805e04f400680030e6a00bc11382a7038209dc429802f044e014c0238055009a054408388ef06fe35446ea8e89012e3b62017c04700a608cc0018735042200bc13a8a0b04da006458984d31f0a2ae413680470006282c0178b130e6a015401980e700be06fc2a6808121d100ce02380530ba609b40018a0b005e09d458984d30032093411985bd001a01540268017284648540a88647093a00cc211841103da0dfc50c41ed80a6066c50c4033803250f49cc8de7056e29fa017c26d008e000c02a8011005e2c4c171803316c900be22f800d04da000c505873500322c4c171802f00aa011c0298011223250ac6b385a503fa1ce4837804d002e005408085d30a6e04fc06d86fb052a)) (q (ReplayFast.packedGroup 6 0x48c11380d70b5216ac0fa869304b204341148029052a08441098033050e1a5c05f80b9005a00dc02780f3009a2514a108407000a121c98d8eec806f1f6c7b28f89282600dc513908a806716ac08685a904b22a6c01485ab051e0a6c11485a90b0e035c10882130ba6000c086804d0066046401784a4806710fc1a58ad3284600bc22f85130e9618ac25083551b5a2852014c5d301ae02d42d485ab0b0a16f4019828f02e24bec09880890822016c014403380c202d42d58587026201341228033059901860868115016a161c2de8a7126d6018489f8309214a0872030c0b50b0e4dac2de85850b5616a4086822900c2101c026813080c3018414781710136027c84b8723242a06aa086c10d009a174c110895a821b02d42d485ab0b0e1614086828f02ce000c11485d30422018497d802312a2425c90a84110a6a0714272811b02e5059e00185d302cd05c6976806082cf498415c8b6282331a8434f874b0abe091c02f410d821a00ce10880030b5216ac2c38585080e00cc89f919c821b000c06b8287016a161c16682290b5216ac0fa8407270e174c05f80b9055e0a94179886d01e606840a740d78b561aac14984070b5602d4113858505260a3498182110ba616a45388259009a1f944ad8a78816b0dbc05a949904c102d61b786ab0b5646dc026403382ce0b44861936b0046018420381188053089c019822903ea16f402680b5000605c42e9810d042e00a406b80df023505c611481f50b7a013405a800304461bdc379810d0236485484b892902cf0dbc5c68962823749042678d9c821b171c1578ad281af48549e98443125100a611482230602194c90a8028806716f409187a506de089c1118a710066087498290a5048900ce001822303ea16f409188c7009a101c14780b50a621e941b78227045200cca128959003e01c4a789207085a008c23e8723051246d440c40b58b52100c06b404d8b7a088c0fa804d0b52048c46382290f4a10241b7828f03da4b0c05a803301c719ec03840b58b8e4c1454e404d8006088c1138229016a013410894230872185434b824111aa161c2e98697021a09643498b3d059a0a1c1228105007a104c0df933b0e96038c0b892610f7212847b2861d1665013605a9215044e171c026836f125213841b790972186194c001872126d602243a58119907e16b2026c227242a171c84b80732846088c3d28293051a0664981869d009a25c205ac2290075016e29a89270e9500c60ad803102b20ab450b403180620acc568831116d100c60188bef00b602d44f08ba4816b00c45f780b50eea2004375805b24ee2f6a018c03115060d7c02d8bdb142e2e9408c8be9089e1334a1b411982fa0c7c02d8bdb00622a0c0158bf1023251e45f4877503d63fe452e886309c61bec3af8b69251648c4a0b8205057a2e14346838102ce2e9411f85d308062b4c042808707061d3411d8bd72145016e0188a8300b6494c234827917e204641558be903622f8a08ccbf100622a0c0ce81d280b700c45418bef0dd602d43bb87e300b607ac08c8be880b72fbc05a877700b62fbc37587e317d200c45418119858a077c26c8ba480b7137c02d885317e102863ea828e80b702845f780b50eea200401884df0056016c869831916d202a631f865a80b7137c08d8087035e016c07982530ae24412050cbef016a1ddc3f186eb142e02845f4826309be213c112831901522da44298bf106262e141568159047a0a8a050ca1701422e9205ac6eb006222945414031942e0b540bb8bf103c21b9402482e317d2144c2ad87e70ef24af4018811b001e079c18780b5056500c60248be9174a2f6c2668a1703c205dc5f886e505aa0b8c289855b0fbe1f1408c8b690d66467c5e383ad0062017c0d641198092003c0f381190632052c2728ad10b590b8e0248be9001e079c0bb82ed05c62f8c9f380c114150bb602482c485c72fc450b81e32526145c3ee87f500322b94924862d0b650b560e682c5833a2fa2159c31717dd06760ce8a16853f003c891428b8646404204cc13d013108362d4820c85130b943e842798de60c7c421426f86de20220aec11b02b9098e0f584df254509862aa813084a74294344810901e6025211fd2e721f21c92014d42b15a60b5c01440fba0da03ea0f9d23305460a8423386c312c106e614788ac835f003c41d417f82fe1b720d2c6430c69065e8b190d522c9061e1db92d6830b40cc58c82ad13d9060e00b812482ff0b2c13c87ca82bf1654162825682bb003c88f415b8032041a003d1c9047e001a09fc2a1140a0a8a092c0f1022f003c0844107822e0c6439a81251602045c54f8aef020e13445654107822e00340838afb1366485c31b812516020c5c02482ed100d04960838afb10c6045e08b831f024a056c342810715f62c04375804901b6077408b830f05da229409f877715ca14b4395925d15e9056e580810715f6012406d81dd022e0c3c55b81b9157e53bc3ba8771057e1d7c3b282eb0652081411a88ac827f00340838afb024a1bdc1cb86370092036c0ee8117061e2aec58091ad098a4cd2092c125022e041c57d831f16060d841878ab7160218fc189804903d62afc4d9813f01b60dfc40392bd098a1dcc2b787f518020e6457a4125822e144c581830f020e2bec024831f027e1fe4580895f0cee405208bcab70622) (q (ReplayFast.packedGroup 6 0xac22a418b80561cb20bcc02b0d0d0596015816482df00ac357416b805618320abc02b093905060158598805b00ac016413f830e19d42d640c38e6a030c91981b2826308c44b8411f80a60492089c18b082104462278000821f021c0f580850e9903d690a83c50b86409a074c6f708be4622070c0f10281036635188fb0d55007e18f801e81932a7400040a983ce1c5c3c7401f803e01862d492c301d1007e20484e125b245c495f92cd0806004443683fd086e01840018233003e0032030c4e108064afc966886d22e200441fe843725b201840a384ea80c349ac2fc400180060002003c01d010a0ec44ae80e080032c4c0988001000e0364054823d0d2e219c4e883a7036e28041b092bd0eea1ddc3af872b017602045cf8b0713ee497491889f9057a0182054c00701b227f4000813113c60d34054869710ce27441d394f50eea1d7ca0b808113ed02a600389e3046a02a44e883a7019203660f281dd13f601244c740c9857e0d3400389fd019253d4500877102ee1d941948b9e815304c45688000800f000409881e10572036400381ed015208d45688b5d019207145df40c9857e0c441a6832b257902a600381ed0572078400081310d2e44944338b9916ba032418880a914f605dc5df92b903b502a65ae82bf02aa07d2000cb130262000407a8211021e08f405482a105460d2c0e491cc821f04c407a821100020ae40f08203062e07b41a694ef0ee21d940878bbf022204fc8508235175e472c3548a7b00922eda088c203062e00040f082b9021e2efc0f6834d0cf2257c28994ef0ee21d94589813101ea08441e98ae9057a430c08f90c9261229ec5da82350a1615ac151410f826203d40ab8b1281eb000415c81e104060c5c098829516ba043c0f6834d057e0c4ca778bbf0eea1dc40bb81130ebe1d945cf92b1282e0ca407a878d046a1a5c78f410f8002001e15c8b13026202a40db8361177d0006101831729962c4c098810f036e28041b08001089601845cf89f903962292000c20302622c4c003810f036e28041b0823d299606a4000821f0912258c1468b9f014e0cd40ee88c913f21dac4ef40018406001c0988b13021e06dc500800100a24f741b681b1173d043e1018007000207140d74007862e2c4c098802b0032084418c800704664afc54d4001802e0404589813112b605ac08882b90ce61b2c4e883b101e205e4101863f0572532c5898131114a1dd43b887590002043c2fe89e3242627ca088d4cb0406005c0808b130262256c0b582b913a205bc15e80f1248612ac11e811105422e7c10288a523660baa0b7c9d112b62c4c098816f02f3263c0bb844b035d05bea658203162604c40ee88a50eea1d6408789e300c209bc4fc88171401043e1af81dd021e15420b5c95b04060404589813113fa2d740f0816b02de02a4a7781ed0eea0afc1898759177e0ba40bb810f173d05ae4fe8017162604c407a80f1248629ec25591ce81b3005c4fe8b130262036407884ab07621b440b592430152473c1af8b9e82d70c6c1f340d982620364108817881b327f40988b1302de02a40f68b5d057e03640aa816a82df0d2c1a6819f16f9036618f8b5d06223c6c06c816b801e29ea06cc9fd015207b45ae8311020207840b7837904f22ebca0b92590ec203640ec410f857e05541af831102620a5410194cb0c7e53bc8fe87750ee20bec3af8765021e0be411c832881eb0af415c866116ba532c1018131005606a41af88a501521dd40f682cd05961d7c0aa94170b1e16542c3801d01ea07bc5d783c316d9055e108831922a20f4c10d815303bd047e15e835102aa0ae494b87650ee251e408f83170405047e098831115a22d72054cb1305720784098823d0d2e047c5cf80a910ce2d740ab8bb502d6018488a82bd177e0c44372838d0eea1d7c91881da82af047c5cf8b13057207840988157042e067c1b78bbf0dca19dc1b58b06842f047c5cf815705722c4c098823d0152219c5ae92131732032434b81e1057a0c440fad25903b702045d7411f82622c4c1b684f48153532c1018131162608f434b82b903c20c5c45287750ee61d7c3fa80a923922d7408f8bbf036f54bc2aa411f8c7e0c5c3a28399098a2ed403082bd023e48c45d740a9a996080c18b88a50eea200458982b9026210745df831901522d72089c17700062c4c098841d0fca0c3c5cf829500320c7c10181db13a21bac4f1863f057e07741c6815503de1dd43bb877114c60bec4f9875f0f561d9435c867d036e044c17583290f1a1c2c21041efa46644941028235294a0baa0edc00302ee2e7c5898131083a07b40ed830f063e080c3f282b929de2d743ba8771057e1d7c3b290c905d60ca45da8205046a0a8c361881083db0ae45be41df800607160bb8b9f00a206c60818b06800f07fc1008211000d06be4e889ff13c60c4c50041a7834e35820a3c43f028d069e1918d80816b02d475f419d9eca0f646a141938b1e16f43e6406986de01a20bec37112a104b6096834480f301e4004819282e716a40f741718b52048a0b3d2cd1f99058e827810482bf057c50e82d082a7005c468411b82a64fa208cc0f324a50436001873481af29d411d8a92816b0c8c74c408987b23e12030c23d1275016e07888d10faa252a01fc1a702c500de23384071ff100ce01f8dfe8053000c08340058b7a) (ReplayFast.packedGroup 6 0x16a027c2cf209e013a056c16309d500266a180dd000200643a9874f0e3a1cec056934704ce00247348e6d284216049118e6e819b088c11481ef044e084493080dd056e413c058401b863e07ac2718049003605342db821b0299006e0f584e31ff22974024822f010e006c0668bd7080e1ebc29c8214803708bc7fc8a5d009208542038bca8023004400d808502dd036e33782448007000c06d421f8006087a0a3c003028d0616001818481af000c06b4037800600da0f9c00303e500c600180308373000c0dc415b8006056a04fc003013d0856001825c8293000c0a440ed800603b2105c003154d074600181d08407000c12641878006061a0fac003055d07be001872083db000c4d641e9800612ca0e7c00306190726001889e838f000c2e041c1800627720dec0030b5906de00194d08363000c51641ad80062d820d5c0031dc106960018bd28337000c37f419780062cfa0c6c00316a1062e00189c882ff000c5a541758006297a0b6c003161905960018b52827f000c5a3412d90b6080a051c06705190246001846680cf08b40334075800604fa033c003045e030410c886d027e0a14134405b805e04f4852828f052604ec00b805b0136035421688d1262a09242fc8066809b014c9668001002e00bc03a841305260a3c09e819b04660134003804b012229fa03ac02f00ea0a1c00b800100a64b3409e8125046609f45c04091800246e407d803a80eb014c017925f00024b3409e827300ae01cc01d4057802e234481a4007827a005c003829900b5014e6b28003044616ac10c92cd00a60a4402b8721024608ac2dc8413081a4cec45782b5246601d202bc22304320a442d592cd081a2174051818b0b9a047c02b92fb246613e40db81a480af047c254812c80a7088c2d58053259a0a0c06581650cd219942e682190826103452e8057033602443ab811f14fe07640d8416584564b3401d80008123014c025c00f0095020e16d809080c7018c041415785ca3b120a5cb671aa1025e04b80e68227087481c919c821f0a4c01740e781ce3d92083c0b91795039e95f8d42815f0ec4374405f89be46b2025c1370f5d007e18f80af09c6017c26287a50cca000c087810301ce063c289801f062200bc15c836f009a409c5bb819716ad007e3d280af0cca1384271800306961314087805f0206039c00f818f0e961a7c28981770de64334028813b214a012c78181470c2a28b200fc01f031d039e27184670cca017c26287a5031e144c3a5861501ce040c5168197030902be05780770de619c400191d10d46256435e8177003e053453090a516ca19141a08106815f1bcc8e886a3003e19c4321864900061af4408847b015e128408740af88f6000c057810f857200c2057c0eb00ca413c11780ae81cf01a4017405f821e05dc26287a5069613840008003031e082c0c3943715a226a41888a6700be262c0d680e6821f05dc4cc82b900062a32083c53508cd03a60de81c70392052c36790f881cf29a49258a6481b70eb44d489dd030a53443e9919e81a31da408940cd865a0332036c1cf00d9033e29a80e8819b090c0f6409582fe1932036c06d0129030e5458d42814b084c0c64093801e07ba045c00f011500be0018019005e09dc02480db1416040c049813d00a1024e017831f143e09dc50581eb0092000442984d70125027e4328250807f00643f489a4805f000c0068735007e05d458782a7005e088c109805b013e1f5c122409f807e000c0ba802f0e6a0034153821300b6088c587801901fe2ae4067405b802e003c391809f01de05940ef816c807f000c39a81c9039e0344066803f10da0a7c00b88d11aca08cc81a821104e100fe001873501aa033406881cf03820064083822f257e08a404380011e1600fc0528273033e016c50584a1015f183c4ca40a5865a4c34052403f8032000c39a80d5020e0004785800d04520a8c9f480cd042e021c117819904aa25fc073832d014a03b423380c3015e159455c827b007d039e11480030e6a033410b800d0546066412a897f257e08bc068801904e6067c55c81e8805f000c0ba8735001a0a9c114814d0a96003c00b8213042a4b340d585d303ea039c9628645005e494c0ab824b11f9039e00680030e6a05d41538229029a005c0d591d103ea4b34000821301ce043c02f8251139e063c468851f05e906ae0018735001a0a9c114814d259a05d400c800f01b6152c1098223161e097c55c81aa84bf000c12f8a1f0c7e000400c92c5237209d41268ab927ed092e0a6800f002e000c39a81f500be0f1482d925283eb07ac0fa824b02dd082e87b844d041501060ee81e50081098623f826a84b30b9c75f419d8c1e0674173424791520b947014241813e1c62105c44f1335043e5cb846702ce0e8408741938416064a11fd25f02a508e626c8000846b52b40004221909203f44a5421f87ee502c233421b802e05ba02cd31f1f9901060f089988067010402c8032821f039c000402b8056043a0afc02b02bd085e0158382840b00ac277420380560bca0fac02b05a503fe01580fe801700ac005418f8056063a0ddc02b037507be0158b2a83db00ac1d941df805621e2045c02b0115076e015859683b300ac4c241cb80560c1a0e2c02b10f506de01588be836700ac3a641b180561be20d7c02b101900860158020833f)))) (q (q (ReplayFast.packedGroup 6 0xae44e3801b00d6013437d80110dde012427191ad02b22624295810303ba107c4e2401b803601ae01c89c7003e2c8200dc01b169d017e15c801182b200440b2803902fe062c02f817500d602bc0c6405f802205dc0b240118d2602fc04e817f009205d41b3805f02da02740bf818d0316004418b8197039202da05fc05f02da0c643728693031607840ad8863017e19240bf8175014e0b64000844f254204fc04a80b3017b08bc08382168167192418c82d9017a2c9409081130a4a2fdc26284e101f203d40ac826d0206167c24c4095802e042202fc00100be0634059815880bf0004349831f017e031437d81eb14ba017c0c282ef06f20254192405f89c60c7c25483111f0a138c7fc831f02b203a402f84c9032d031634980bf02ea062c0bf844f0622074a05fc0bb0092029c0bf40b38d26195c5c4809d02ea01240bf40a7814e059415c89cc814f0614053818b137a05642268356814f06140ac835303c619e4088852123a61f743fa8264814b08b418e409f831a01c615c8070813b01c402782b902c901c64e5818b0dce0c5c0388989114a1ddc3f189bd00f713644374071809e05dc4e6406b89aa5282027c04f00d600644d0406b809e272c18b934d138a01ac4c494ad1379013e02782b90319013e03886930222013c9a9800080e301ec3ef880100e101ee11c8a5a80e308e403886e30cb2197c31f863d061e07040db85f103ce003c12d407180e20ae40ba4071835a0c5c11a40619432016e0038970804313dc0d48020807f3e140038050802700bc95f92cd002620e401f4057848e3e1201fc1ef041a4b6400992cd0b524afc01f805709da0b4201fc20d25b2004c96692bf007e015e5448000807f4b64279896280274b6400940298b72064a009d2bf0052004c1194029805e13cc96685a9257e08b4337828f052608340f781ab00ae00a40b4833900c2016c01f4061a57e4b34279822d0cde00bc149820d03de015c0148171051e16a40b48339030201ec1bc405b843e027c8ee40578b5219bc0d581ef041a08b401784f305260a3c96692bf00720dbc01f821f013e010201fc605019100a60a481e90ac215a4064867f15f1004e96685a9257e0e8400c85bd044e088c0b9805b075a508c90a807300ae1314963866909e6029426e824512e2417c15e834b002600a41018001001a0f746f6820701fe05ec3c880dd245e00fc0bc8765219226ba009c5a902e6015c82f8013044e088c966824509e616f40308963013a01c42fc405b844e4b3495f805b029a029611381730b52100c0c78405044616f49668191048a0a3c4b1809d01c617e2030c4f3051d016e1138223074202cc2d4822702e6015c9668223048a25c402d84f300320a3c101803913b60dfa02dc5bd0662042c04e81c70bf1015e113806080a7014c1708e9907b23452029cd5107b23e5a027c36102c901361b089cc805b4a44a46400b894a2a6a003c02f027a00b400b800f027609cc82d92cd009a013c1088213000e002c147840703de00141fd904f038a07e40d08030809f00b409d804d087e09cc09b800f027a005c0808187009e0a3c053800b000a07b44df81b108be1eba005c02d02760a34147804d002e003c82d85d3001600dc09281d8809f00b4139813b026e04ac3ea8041009e015c0529034809f0cdc9bf83310f9e4694004404184ae4774a7085f9033100b609e802f005a0124111802d0072000496c8017021203bc27185b720b6086411793b100a6013c115805b01ae159422f8381082222242bb89ea805b005c111813d017e003c09b8689021203bc2db905b0082047c10c822f002e13149d892cd00a610fc048842703b203542158411036206f40c385130aae1f7439490f1030a03fc922802d09c902fe11793b123c1002e332800b01fe0de2016c0d303b603cc016405b8abe016a018c12f057200c2059c16709d5018e01c8ff900920de41bf8333066202e405f812503d605040eb806301aa01d2031c1eb0282075c06280b30ada06bc031822503e502ce27984df08fe22c441f831900620ae435b40af803e0002035c161018214cc03540a385ba3a6204ec2050bd205e4107409b81220694275409981360902043c60f1f1102060ab8f88804309ac09a913880230c640f584df211e46e41b289290022008404381df10d5017e52e81eb0df6020432386de80b308f401e404b80b2051414e40398a6a00e201ec0a3052100e635580b30dee46b401e809900921a8c9c38347019e00e4025841107160a8c03a404b9112141c04e86d6807b4a64059845f00721bdc8d6805f0d464e1c1a3803d0822222428384c10026008c04e8723109a02bc0de403d80921bdc05980cd2532117c06c86a3270e46b41c5803d017e019c151804b0489033689f9026816701240c78005007902be3518691107d02b608184a680df07340e7406b801e446a02dc13b0099013e2718122807b1bdc54a40098002088c1148173033207bc1138009042200bc059802582fa0a3a004c22303de00241668963005d0026113822303de16f459e8229004a00040b98199048a06fc00b8009043a171c00e806f00d60a0412c802f026e1c8c1478337015d00260008223045205cc0a8803d03de084414a8227019a350c08a80dd1f122cf400482bb0c3a02b40278f65048a0f6412c84a52446508c21580d108be) (q (ReplayFast.packedGroup 6 0xf4075801912e1002e2e985cd0026002c11980af01f60e9403994230c8a0154270815d24a609e49e280b515f20cd41988087290205ac164400b8016006600c8085002604cc093801f033e032404a400b8032004c00580d8803308a4009827309c2006406c40eb8ba6173411980af01f60e9402a895701d502be0098083000e0a2405740899a860224032405983d646e43c7401180b20042020c295008102d614a811280eb0a5403a400b801602d2076c00b1ced03ae14a815e81d3046c00840e581da0042071c29506e103763ec801081b30a5440c40d7852a18a206ac23b0021034e1e9801081a30a540c340cf852a07d2065c00b16b503260058994818f1a5c00840c5852a07b2061c94b002102fe49e8010817b032c00840bb801609aa05bc00b079d02ce14a896a815f002ca1040ad852a0722053d393002102965688010814326a4008409fa466004204ec2950381025614a81bc811f0a540d8408d852a06b2043c00b2879020e005942a8103002c1cd407f8016232a03dd1c9002101e62ff801080e30a84008406b8016394a034c00b1cd501960058e6880bf002c739404f85320042025c00b1d7d011e0058ec28087002c68a403f80163b1201bc29504ad00d630a80108067002c751402580163a62010c00b1d11006600582610489003642f814b07b20c72005c1fb0032003400980250066016c010857500160b6c579400b80163c9c1708f1c804b00340098019001600dc0fd860f05be091406180a3007e001c2c984a126420092006c00b006e07ec01a8013044e003442f814b09ee054476c82670086001c02e873f014a1c4c1ec807e806b00640098047000e012c02780351fb615d4810404f806e358498d932100c900d6025801303f6011c0a88007003200d40fe873f0f0a013c2ba931b0b3a404420390bb01e61532027c04b008e4dfc0098227009e101c20081f102cd013e00381fb1fae00640a8803503fa1cfc3d9937f1fb2017c02781f300223b7414b8f08809f059c027861d08b9017e01a81fd0e7a1fbc39c906f26fe03940b383fb0f7617cc1588fc70fee3c22025c01303f6011c0a88007003200dc67281fd0e7e1e1402f8dfb1b0e3f6c4c3804b006e361c06e8575112e40441fc90048097017c01b804b1b0d017e0238013000e005c01b805f1ac233cc1ff806501e6045a02fc0190026011c00381fb02a200dc67281fd0e7e1c7438980690aea017c6fa4069806e33940fe873f0e3a1c4c034404b802600640fd8151006e33940fe873f0e3a1c4c025857500d3376c02fc0dd00f1012e0238013000e005c0fd815100323f5c6fa901f2636037406381d528d9011e00585f6806700dc6a882e11a850096005803703f606fc043819d08da028a010c00b1f0a0b8416b8f2a801b020c005c013001a009414a800b044e00840788033002e0bfa019c03d047a0c64921402183f6054400c8037006604d40fe8d510e721d0c76c805d04120bbc0108046801b07ec0058025006e08cc109821112e2259c078823f002e00340964025804a002c025818303f60c64010404b804a012c9e8831f03dd012e005804780324c6c3c94025804a002c0fd944f021900960fd800b12e203c404a400b8306002c02580250002006401b931b034e04a41eb84070515009600081fb004a011c005804b044e00bc143804f080e04a40f981bc809f3f341ed876e809700bc000802500160a1c060804b080e018c048912500e9012e012803703f6002c543828701820064027931b00ea088434b804a809f00640fd802502a2011c7e680e5044e08dc76e4025804a0064a0993cc804b4f340058019004a101c172808d1f0d00969e6803703f602c41eb84ea80170094005804f044e00640fd81b910b203ac98d404f801607ec024c66f03de089c0dc833103460b32012c1fb0016054402382670e721d0c02482271dba0174113800103720cc442c819501d606f4919872f03a200947e681ef012214dc01c8af8809307ec0058151008e099c39c87430cde089c0cc81ef1dba0174012c1b90662065416682ef004a0a541044047806e3582005c00b006e0532005c1fb05ca02047b28dc704fe00dc0fd83ff001623ac8da4037808e00dc0fd84f7027240d2023c0470092120c026c08502a5012601b81fb021d011e01b81fb026100de009823103f6011c0938133005e007c0038037010a067c00c81fb0c1e070c0514047806e07ec1224037806e011c0924037803201dc0fd815105ca020402880e7005e0234a268f870e7e1cf43c287ef006e0a1c2038ef709d61874160403792c6371c86189912205007e24180a0803700dc1494011803e004437780490072006c18b82b903da061c4528775100226f404781588037006c0d640498036012404f8b4c80930124008801b00e1012600f8b21062e00443778187114a1ddc3f1807b0361007e00d8049003e05dc04e8b4e803f012400d804f0361006e00d801f02ee013200fc01b003e029c034806b00be2734292898880d7006c00f80a700d20044000844d03ca1bbc81687e70ef201ac02f89cd131227140e9830f0b6226e432482d9015a025405940ad80d202f2053c01100324f82035c01f00d2004400d8001089a0ae44e692a11311007e008801b000211343778185014e1e9400f834b131205540568158809b02ec053401b8022) (ReplayFast.packedGroup 5 0x40078139000e004c035803f004a012c00d8042801f000c0038017001608cc093801303de4cfc0078133209e028c12c825307aa0412001c003045a000c117814d000608b4001822f0016004c11580010076002c0018201024616e40d5822b03de07fc008803d01ee00a419f81bb02f606a42b288ae8023002c0018201024616e400980010456088c0f7822f050601e4252857f019d000e00180130022005400084eb00ae0f549eb40158006004c1188087000100460018013001600441188227000201fc2dd8123002a020416340158002004c00a8019001601fc2dd8123050e031c04080ca803301241494015a34e2b7c78c40118006004c2758001002202c41eb93d68023004c00184eb001608a44b881ef033200541438045004e0004122809f0186004404d401589d609144a8828f12c6008c07e80370176027c037401181fa02ec0e640038006101c00a86ab00320044062803f008e1a6401040198016005427b801903de181200ac0130006005400c8227080e000400e8027818201d200ec287013e031c048806312c9006e02e802680330054001800b041608cc4b88583050e000405780ab018e062403a40158006002c0f78231048a25c4060840707f60a1c00c80b9018208c44b882450026002c1b79177042e03f416180bb00290066166807500f500560a7803100bd000e0058015051e0a4c0cc81ef00260064113800300020d64041895110b2008c00e806d0166029a001c0150032089c00084c5061e002c14782930332004c02489650b76093c016831902861b5c44d800304c6035c04f80908033002c0048232802b0054118800b033207bc122828f12c62544166811d01c6037499b40158462002c11481ef12e20914147896312a2026402082cd002a007407480e5019a022c57c400b80020c7c005801b259a001c7c28019045e019c6a18ad321f201641ec89491b763d8c0488423082a06d47ac401980364b3400580071f0a019404483cb00d20064074401b8016006c7c2883900ee08bc0738097079601a406c80e88037002c02884e1002603b4117913110da129405080a901b2040c068400b8016029400d822f040207fc96c822301a6027c06a8093028e00ac0038055248629840488071050640fa015c09f045e053443684e309c201c404880a103ee01f200dc00b0056005c003800f003608cc05780c701f6046405f401b8ba6004c0748229016e027c06a801b012200e41bc402b8ba6004c00580a5006a20e419680e9045202dc069809f0056024201ac4e300b619a406d88fb013600d40bd405594c207ac344400b8016088c59283110139002e005805b24be))) (q (ReplayFast.packedGroup 3 0x2c004800d045e004c115822d0036000456982a905e1006e005800d0402048c11681ef001200f40018017005206ec827400d8012000c003800b0002004c0f7801500324f44006401980c2014c0444015a4be000c09c804d206900260048223002900260048003000e005c0058015045e080414180bd0002004c09185b9247e367400580ac802b00240018007002e004c00080830272049c0428133003e234412c80a300230f2c0194009801608ac00880010006001c005801500260024113808726fe509413e8a0901c2037c0cd401580e6001c00b8139024e04cc00f88d1033e06cc13e83c9009d0046005822b0006) (q (ReplayFast.packedGroup 2 0x234068808f27f60272006c0130006001c00b800b001a003c117822b05e22b4c09282a8801f00340098003000e005400c400d8012002c002819903de004c0018007002e0dbc9b5800d045e0804141822b039602f40678ad2801b0024001800b03de0dbc9b580050026001c12c80a3001e0042004c003000e) (ReplayFast.packedGroup 1 0x1780010016002400280390026000c006822d000e04e40438091013e10fc18781770632)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36432 : (runProg 6 (evenMask 217) (s36432,get4 s36432 0) p36432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h58 h72 h76 h84 h88 h90 h96 h100 h102 h106 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R (R Z7811 u58 58) u122 122),(R u1 Z3 1)⟩,⟨(R u84 Z903 84),(R (R Z4867 u72 72) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1959 102),Z5864,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2823 63),Z7047,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4186,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1096,(R Z5174 u106 106),Z1096,Z1096⟩,⟨(R Z2134 u106 106),Z6460,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),Z7242,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨Z1371,Z5415,Z1371,Z1371⟩,⟨Z2338,Z6749,Z2338,Z2338⟩,⟨Z3317,Z7445,Z3317,Z3317⟩⟩,⟨⟨Z697,Z4726,Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5688 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6877 u58 58) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,Z7678,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R (R (R Z7848 u58 58) u118 118) u122 122),(R u65 Z27 65)⟩,⟨(R u84 Z999 84),(R Z4892 u72 72),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2003,Z6050,Z2003,Z2003⟩,⟨(R u116 Z2891 116),Z7118,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4302,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z5321,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2193,(R (R Z6531 u58 58) u122 122),Z2193,Z2193⟩,⟨Z3219,(R Z7263 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z555 79),(R Z4576 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z5469 u100 100),Z1447,Z1447⟩,⟨Z2360,Z6786,Z2360,Z2360⟩,⟨Z3392,Z7573,Z3392,Z3392⟩⟩,⟨⟨Z719,(R Z4784 u72 72),Z719,Z719⟩,⟨Z1712,(R (R Z5769 u100 100) u106 106),Z1712,Z1712⟩,⟨Z2541,Z6912,Z2541,Z2541⟩,⟨Z3670,(R (R Z7704 u58 58) u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4020 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,Z5080,Z1053,Z1053⟩,⟨Z2035,Z6174,Z2035,Z2035⟩,⟨(R u63 Z3037 63),(R (R Z7162 u58 58) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4354,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 Z1238 26),Z5362,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2240,(R (R Z6652 u58 58) u122 122),Z2240,Z2240⟩,⟨(R u127 Z3249 127),(R Z7288 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4646,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1494,Z5497,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6827 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3496,Z7623,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4806 u72 72) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),(R Z5817 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z6977,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3716,(R (R Z7740 u58 58) u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),Z5100,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2059 102),Z6306,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3096 u52 52),(R Z7200 u118 118),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u24 Z367 24),Z4448,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u26 Z1299 26),(R Z5398 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u76 Z2278 76),Z6719,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3266 63),(R (R Z7382 u58 58) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4684,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5628,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2492,(R (R Z6847 u58 58) u122 122),Z2492,Z2492⟩,⟨Z3578,Z7648,Z3578,Z3578⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4837 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1871,(R Z5843 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R (R Z7008 u58 58) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3761,Z7777,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,Z7819,(R u1 Z8 1)⟩,⟨(R Z938 u20 20),(R Z4879 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1968 102),Z5872,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2840 127),(R (R Z7052 u58 58) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z4262,Z194,Z194⟩,⟨Z1119,Z5183,Z1119,Z1119⟩,⟨Z2140,(R (R Z6491 u58 58) u122 122),Z2140,Z2140⟩,⟨(R u127 Z3163 127),(R (R Z7247 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4500,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1390,Z5437,Z1390,Z1390⟩,⟨Z2342,Z6755,Z2342,Z2342⟩,⟨Z3325,(R (R Z7452 u58 58) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z705,(R Z4753 u72 72),Z705,Z705⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5692 u106 106),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2528 113),Z6884,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3642,(R (R (R Z7687 u58 58) u118 118) u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3980 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4896 u72 72),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2009,Z6080,Z2009,Z2009⟩,⟨(R u49 Z2932 49),Z7132,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,Z4310,Z258,Z258⟩,⟨Z1181,Z5325,Z1181,Z1181⟩,⟨Z2210,(R Z6564 u118 118),Z2210,Z2210⟩,⟨(R Z3227 u118 118),Z7268,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4588 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1468 u31 31),(R Z5481 u106 106),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2370 u38 38),Z6807,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3452,Z7581,Z3452,Z3452⟩⟩,⟨⟨Z723,(R Z4791 u72 72),Z723,Z723⟩,⟨(R Z1737 u38 38),(R (R Z5773 u100 100) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6921,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3684,(R Z7716 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4028 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1064,Z5084,Z1064,Z1064⟩,⟨Z2039,(R Z6226 u118 118),Z2039,Z2039⟩,⟨(R u127 Z3051 127),(R (R Z7169 u58 58) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4360,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R Z5378 u100 100),Z1280,Z1280⟩,⟨Z2244,(R (R Z6672 u58 58) u122 122),Z2244,Z2244⟩,⟨(R u127 Z3253 127),Z7332,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4654 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1499,Z5502,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6832,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3517,Z7633,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),(R Z4810 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1819,(R Z5822 u106 106),Z1819,Z1819⟩,⟨(R u116 Z2678 116),Z6982,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3722,Z7749,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4150 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1084,Z5124,Z1084,Z1084⟩,⟨Z2083,(R (R Z6346 u58 58) u122 122),Z2083,Z2083⟩,⟨(R u116 Z3114 116),Z7228,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4458,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1309 26),(R Z5402 u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2300,Z6723,Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R (R (R Z7397 u58 58) u118 118) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4696,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1518 26),(R Z5635 u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2499,(R (R Z6855 u58 58) u122 122),Z2499,Z2499⟩,⟨Z3593,Z7654,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z788 79),(R Z4843 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1899 102),(R Z5847 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),Z7018,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3765,Z7782,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R (R Z7826 u58 58) u122 122),(R u65 Z19 65)⟩,⟨(R u84 Z948 84),(R (R Z4883 u72 72) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5986,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2849 127),(R (R Z7106 u58 58) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4282,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5190,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2147,Z6504,Z2147,Z2147⟩,⟨Z3175,Z7251,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z530 15),Z4510,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5442,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2347,Z6760,Z2347,Z2347⟩,⟨Z3353,(R Z7477 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z710,(R Z4760 u72 72),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6899 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3652,Z7691,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3992 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4900 u72 72),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2016,Z6122,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z7143 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4322,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1192 24),(R Z5345 u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2218,(R (R Z6598 u58 58) u122 122),Z2218,Z2218⟩,⟨(R u63 Z3233 63),(R Z7276 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4628,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1478,(R Z5488 u106 106),Z1478,Z1478⟩,⟨(R u102 Z2382 102),(R (R Z6817 u58 58) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3462,Z7591,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),(R Z4795 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1771,(R Z5777 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2606 49),Z6935,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3691,(R Z7725 u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4036 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1071,Z5089,Z1071,Z1071⟩,⟨Z2049,Z6248,Z2049,Z2049⟩,⟨(R u127 Z3062 127),(R Z7186 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4368,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R Z5390 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2250,(R (R Z6698 u58 58) u122 122),Z2250,Z2250⟩,⟨(R u127 Z3257 127),(R (R Z7342 u58 58) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4664 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u32 Z1503 32),Z5506,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2465,(R (R Z6838 u58 58) u122 122),Z2465,Z2465⟩,⟨Z3547,Z7639,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4828 u72 72) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1825,Z5831,Z1825,Z1825⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6988,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3735,(R (R Z7758 u58 58) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4162 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1088 24),Z5134,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2107,Z6406,Z2107,Z2107⟩,⟨(R Z3120 u122 122),Z7233,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4466,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5406,Z1343,Z1343⟩,⟨Z2313,(R Z6729 u118 118),Z2313,Z2313⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7427,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z688,Z4706,Z688,Z688⟩,⟨Z1536,Z5640,Z1536,Z1536⟩,⟨Z2504,(R (R Z6862 u58 58) u122 122),Z2504,Z2504⟩,⟨Z3614,Z7662,Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),(R Z5851 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2775,Z7027,Z2775,Z2775⟩,⟨Z3816,(R Z7789 u118 118),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R (R Z7839 u58 58) u122 122),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R (R Z4887 u72 72) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1989,(R Z6024 u118 118),Z1989,Z1989⟩,⟨Z2859,Z7113,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z4294,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5315,Z1167,Z1167⟩,⟨(R Z2162 u58 58),Z6518,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3197,(R (R Z7256 u58 58) u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4564 u100 100) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5451,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2352,(R Z6777 u118 118),Z2352,Z2352⟩,⟨Z3373,(R (R (R Z7488 u58 58) u118 118) u122 122),Z3373,Z3373⟩⟩,⟨⟨Z715,(R Z4764 u72 72),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5765 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6906,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3661,Z7698,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4004 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5073,Z1046,Z1046⟩,⟨Z2027,(R Z6162 u118 118),Z2027,Z2027⟩,⟨(R u63 Z3019 63),(R Z7150 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4344 u106 106),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5350,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2229,(R (R Z6626 u58 58) u122 122),Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R (R Z7282 u58 58) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4636,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1482,(R Z5492 u106 106),Z1482,Z1482⟩,⟨Z2390,Z6822,Z2390,Z2390⟩,⟨Z3488,(R (R Z7604 u58 58) u122 122),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z737 15),(R Z4800 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1789,(R Z5784 u100 100),Z1789,Z1789⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6971,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3701,Z7734,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z87,(R Z4044 u72 72),Z87,Z87⟩,⟨Z1076,(R Z5095 u106 106),Z1076,Z1076⟩,⟨(R Z2053 u38 38),(R (R Z6291 u58 58) u122 122),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3092 u52 52) u58 58),Z7192,(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨(R u24 Z356 24),Z4438,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1291 26),Z5394,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2259,(R (R (R Z6711 u58 58) u118 118) u122 122),Z2259,Z2259⟩,⟨(R u127 Z3261 127),(R (R Z7352 u58 58) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4674,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,Z5596,Z1509,Z1509⟩,⟨Z2477,Z6842,Z2477,Z2477⟩,⟨Z3566,Z7644,Z3566,Z3566⟩⟩,⟨⟨Z758,(R Z4833 u72 72),Z758,Z758⟩,⟨Z1833,(R Z5839 u106 106),Z1833,Z1833⟩,⟨Z2700,(R Z6999 u118 118),Z2700,Z2700⟩,⟨Z3756,(R (R Z7765 u58 58) u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4170,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1092 24),(R Z5153 u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2125,(R (R Z6446 u58 58) u122 122),Z2125,Z2125⟩,⟨(R u63 Z3128 63),Z7238,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4482,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1363 u31 31),Z5411,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2326,Z6739,Z2326,Z2326⟩,⟨(R u127 Z3295 127),Z7434,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z692,Z4716,Z692,Z692⟩,⟨(R (R Z1549 u90 90) u96 96),Z5648,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2511 49),(R Z6867 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3619,(R Z7671 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4863 u72 72) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1952 102),Z5856,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2779 u38 38),(R (R Z7033 u58 58) u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3831,Z7799,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R (R Z7814 u58 58) u122 122),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R (R Z4876 u72 72) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1961 102),Z5865,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z2826 63),Z7048,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4188,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1107,(R Z5175 u106 106),Z1107,Z1107⟩,⟨Z2135,Z6472,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z7243,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4492,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1382,Z5416,Z1382,Z1382⟩,⟨Z2339,Z6752,Z2339,Z2339⟩,⟨Z3318,Z7446,Z3318,Z3318⟩⟩,⟨⟨Z702,Z4728,Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5689 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6879 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3637,(R Z7680 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R (R (R Z7851 u58 58) u118 118) u122 122),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4893 u72 72),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2004,Z6054,Z2004,Z2004⟩,⟨(R u116 Z2902 116),Z7122,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4304,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z5322,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2198,(R (R Z6532 u58 58) u122 122),Z2198,Z2198⟩,⟨(R (R Z3224 u118 118) u122 122),(R (R Z7264 u58 58) u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4578 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R Z5470 u100 100),Z1452,Z1452⟩,⟨Z2361,Z6788,Z2361,Z2361⟩,⟨Z3395,(R Z7576 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z720,(R Z4786 u72 72),Z720,Z720⟩,⟨(R Z1733 u38 38),(R (R Z5770 u100 100) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2547 49),Z6913,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3680,Z7707,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4022 u72 72) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1057,(R Z5081 u106 106),Z1057,Z1057⟩,⟨Z2036,Z6190,Z2036,Z2036⟩,⟨(R u127 Z3045 127),Z7163,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z294 u72 72),Z4355,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1273,(R Z5374 u100 100),Z1273,Z1273⟩,⟨Z2241,(R Z6668 u118 118),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R (R Z7289 u58 58) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4648,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1495,Z5498,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6828 u58 58) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3498,(R (R Z7626 u58 58) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),(R Z4807 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1814 u100 100),(R Z5818 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6978,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3718,Z7743,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4138,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1081,Z5101,Z1081,Z1081⟩,⟨Z2064,Z6318,Z2064,Z2064⟩,⟨(R (R Z3097 u52 52) u58 58),(R (R Z7201 u58 58) u122 122),(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨(R u24 Z369 24),Z4450,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1300 26),(R Z5399 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u76 Z2287 76),Z6720,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3267 63),Z7388,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4688,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1514 32),Z5630,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2493,Z6849,Z2493,Z2493⟩,⟨Z3579,(R Z7650 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4839 u72 72) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),(R Z5844 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z7009,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3762,Z7778,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R (R Z7822 u58 58) u122 122),(R u1 Z12 1)⟩,⟨(R Z939 u20 20),(R Z4880 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5956,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z2841 127),Z7060,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4268,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1123 u88 88),Z5186,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2141,(R (R Z6492 u58 58) u122 122),Z2141,Z2141⟩,⟨(R u127 Z3164 127),Z7248,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4502,Z512,Z512⟩,⟨Z1392,Z5439,Z1392,Z1392⟩,⟨Z2343,Z6756,Z2343,Z2343⟩,⟨Z3326,Z7454,Z3326,Z3326⟩⟩,⟨⟨Z707,(R Z4755 u72 72),Z707,Z707⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5698,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2529 113),Z6889,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3645,Z7688,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3986 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1010 84),(R Z4897 u72 72),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2010,(R (R Z6098 u58 58) u122 122),Z2010,Z2010⟩,⟨(R u113 Z2952 113),(R (R Z7136 u58 58) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4312,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5326,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2212,(R (R Z6566 u58 58) u122 122),Z2212,Z2212⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z7271 u58 58) u122 122),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4622 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1469 u31 31),Z5484,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u102 Z2376 102),Z6808,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3456,Z7583,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4792 u72 72) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5774 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6924,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3686,(R (R Z7717 u58 58) u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4030 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1065,Z5085,Z1065,Z1065⟩,⟨Z2040,(R (R Z6230 u58 58) u122 122),Z2040,Z2040⟩,⟨(R u127 Z3056 127),(R (R (R Z7172 u58 58) u118 118) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4362,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z5379 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2245,(R (R Z6686 u58 58) u122 122),Z2245,Z2245⟩,⟨(R u127 Z3254 127),Z7333,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4656 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1500,Z5503,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6834,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3519,Z7634,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z749 79),(R Z4811 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1820,Z5824,Z1820,Z1820⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6983,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3724,(R Z7752 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4152 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,Z5125,Z1085,Z1085⟩,⟨Z2084,(R (R Z6347 u58 58) u122 122),Z2084,Z2084⟩,⟨(R u116 Z3115 116),Z7229,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4460,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u26 Z1310 26) u58 58),Z5403,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2303,Z6724,Z2303,Z2303⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7422 u58 58) u122 122),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4698,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R Z5636 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2501,Z6856,Z2501,Z2501⟩,⟨Z3595,Z7655,Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4845 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1900 102),(R Z5848 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2745 113),(R Z7020 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3774,Z7783,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R (R Z7829 u58 58) u122 122),(R u65 Z20 65)⟩,⟨(R u84 Z949 84),(R (R Z4884 u72 72) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5988,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z2850 127),Z7107,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4286 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5191,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2149,Z6508,Z2149,Z2149⟩,⟨Z3177,Z7252,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z4512,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1398 26),(R Z5447 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2348,(R Z6762 u118 118),Z2348,Z2348⟩,⟨Z3357,Z7479,Z3357,Z3357⟩⟩,⟨⟨Z711,(R (R Z4761 u72 72) u106 106),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5761 u100 100) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6900 u58 58) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3654,Z7692,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4901 u72 72),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2022,Z6124,Z2022,Z2022⟩,⟨(R u113 Z2958 113),(R (R Z7144 u58 58) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4324,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5347,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2219,(R (R Z6599 u58 58) u122 122),Z2219,Z2219⟩,⟨(R u63 Z3234 63),(R (R Z7277 u58 58) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4630,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1479,(R Z5489 u106 106),Z1479,Z1479⟩,⟨(R u102 Z2383 102),Z6818,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3463,Z7592,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R Z4796 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1772,(R Z5779 u100 100),Z1772,Z1772⟩,⟨(R u49 Z2608 49),Z6941,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3694,(R (R Z7726 u58 58) u122 122),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4038 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,Z5090,Z1072,Z1072⟩,⟨Z2050,Z6252,Z2050,Z2050⟩,⟨(R u127 Z3063 127),(R (R Z7187 u58 58) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4422,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,Z5391,Z1287,Z1287⟩,⟨Z2253,(R (R Z6699 u58 58) u122 122),Z2253,Z2253⟩,⟨(R u127 Z3258 127),Z7346,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R Z4668 u106 106),Z618,Z618⟩,⟨(R u32 Z1504 32),Z5507,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2469,Z6839,Z2469,Z2469⟩,⟨Z3550,(R Z7641 u118 118),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z753 79),(R Z4830 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1827,Z5832,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6990 u118 118),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3739,Z7759,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4164 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1089 24),Z5135,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2108,Z6432,Z2108,Z2108⟩,⟨Z3124,Z7234,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),Z4468,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5408,Z1355,Z1355⟩,⟨Z2315,(R (R Z6730 u58 58) u122 122),Z2315,Z2315⟩,⟨(R u127 Z3291 127),Z7429,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,Z4708,Z689,Z689⟩,⟨Z1546,Z5643,Z1546,Z1546⟩,⟨Z2505,Z6863,Z2505,Z2505⟩,⟨Z3615,(R (R Z7666 u58 58) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4860 u72 72) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1907 102),(R Z5852 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2776 u38 38),(R Z7029 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3817,(R (R Z7790 u58 58) u122 122),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R (R (R Z7842 u58 58) u118 118) u122 122),(R u65 Z24 65)⟩,⟨Z960,(R (R Z4888 u72 72) u106 106),Z960,Z960⟩,⟨Z1998,(R (R Z6026 u58 58) u122 122),Z1998,Z1998⟩,⟨(R u24 Z2874 24),Z7114,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R Z5317 u100 100),Z1168,Z1168⟩,⟨Z2189,(R Z6526 u118 118),Z2189,Z2189⟩,⟨(R Z3200 u58 58),Z7258,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4568 u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u84 Z1429 84),Z5452,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2354,(R (R Z6778 u58 58) u122 122),Z2354,Z2354⟩,⟨Z3375,Z7567,Z3375,Z3375⟩⟩,⟨⟨Z716,(R Z4765 u72 72),Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5766 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6907,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3665,Z7699,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4010 u72 72) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1048,Z5075,Z1048,Z1048⟩,⟨Z2028,(R (R Z6166 u58 58) u122 122),Z2028,Z2028⟩,⟨(R u63 Z3023 63),(R (R Z7151 u58 58) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z290,Z4348,Z290,Z290⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5355,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2236,(R (R Z6627 u58 58) u122 122),Z2236,Z2236⟩,⟨(R u63 Z3239 63),Z7283,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4638,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1483,(R Z5493 u106 106),Z1483,Z1483⟩,⟨(R u102 Z2394 102),Z6823,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3489,(R (R Z7611 u58 58) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4801 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1809,(R Z5785 u100 100),Z1809,Z1809⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6972,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3703,Z7736,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u72 72),Z88,Z88⟩,⟨(R u24 Z1077 24),Z5096,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2054 u38 38),(R (R Z6292 u58 58) u122 122),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3093 u52 52) u58 58),Z7193,(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨(R u24 Z359 24),Z4440,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1293 26),Z5395,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2264 u12 12),(R (R (R Z6712 u58 58) u118 118) u122 122),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3263 127),Z7357,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4676,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5613 u100 100),Z1510,Z1510⟩,⟨Z2478,Z6843,Z2478,Z2478⟩,⟨Z3572,Z7645,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z760 15),(R Z4834 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1836,(R Z5840 u106 106),Z1836,Z1836⟩,⟨(R u49 Z2705 49),(R (R Z7000 u58 58) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3758,(R (R (R Z7768 u58 58) u118 118) u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4172,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1093,(R Z5154 u100 100),Z1093,Z1093⟩,⟨(R Z2130 u106 106),(R (R Z6448 u58 58) u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3139 63),Z7239,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4484,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1364 u31 31),Z5412,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2327,Z6741,Z2327,Z2327⟩,⟨(R u127 Z3296 127),Z7437,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z694,Z4720,Z694,Z694⟩,⟨(R Z1550 u96 96),Z5650,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2513 49),(R (R Z6868 u58 58) u122 122),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3620,(R (R Z7672 u58 58) u122 122),Z3620,Z3620⟩⟩,⟨⟨Z864,(R (R Z4864 u72 72) u100 100),Z864,Z864⟩,⟨(R u102 Z1954 102),Z5858,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2806,(R (R (R Z7036 u58 58) u118 118) u122 122),Z2806,Z2806⟩,⟨Z3854,(R (R Z7802 u58 58) u122 122),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R (R (R Z7817 u58 58) u118 118) u122 122),(R u1 Z6 1)⟩,⟨Z917,(R Z4877 u72 72),Z917,Z917⟩,⟨(R u102 Z1963 102),Z5868,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2834 127),Z7049,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4254,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1108,(R Z5176 u106 106),Z1108,Z1108⟩,⟨Z2137,(R Z6486 u118 118),Z2137,Z2137⟩,⟨(R u127 Z3154 127),Z7244,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4494,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1388,(R Z5433 u100 100),Z1388,Z1388⟩,⟨Z2340,Z6753,Z2340,Z2340⟩,⟨Z3321,Z7448,Z3321,Z3321⟩⟩,⟨⟨Z703,Z4732,Z703,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5690 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6880 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3639,(R (R Z7681 u58 58) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),(R Z4894 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2006,Z6058,Z2006,Z2006⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7126 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z244,Z4306,Z244,Z244⟩,⟨(R Z1179 u88 88),Z5323,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2205,Z6548,Z2205,Z2205⟩,⟨(R (R Z3225 u118 118) u122 122),Z7265,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4580 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,(R Z5471 u100 100),Z1464,Z1464⟩,⟨Z2364,(R Z6791 u118 118),Z2364,Z2364⟩,⟨Z3397,(R (R Z7577 u58 58) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z721,(R Z4787 u72 72),Z721,Z721⟩,⟨(R Z1734 u38 38),(R (R Z5771 u100 100) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2548 49),(R Z6915 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3682,(R (R Z7711 u58 58) u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4024 u72 72) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z5082,Z1058,Z1058⟩,⟨Z2037,Z6192,Z2037,Z2037⟩,⟨(R u127 Z3049 127),(R (R Z7166 u58 58) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,Z4356,Z300,Z300⟩,⟨Z1274,(R (R Z5375 u100 100) u106 106),Z1274,Z1274⟩,⟨Z2242,(R (R Z6670 u58 58) u122 122),Z2242,Z2242⟩,⟨(R u127 Z3251 127),(R (R (R Z7292 u58 58) u118 118) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4650 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1496,Z5499,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6829,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3500,(R (R Z7629 u58 58) u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),(R Z4808 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1815 u100 100),(R Z5819 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6980 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3719,Z7744,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1082,Z5119,Z1082,Z1082⟩,⟨(R u102 Z2070 102),Z6334,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u116 Z3105 116),(R (R Z7226 u58 58) u122 122),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u24 Z372 24),Z4452,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1302 26),(R Z5400 u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6721,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7390 u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4690,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1515 32),(R Z5633 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2497,Z6851,Z2497,Z2497⟩,⟨Z3589,(R (R Z7651 u58 58) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4841 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1894 u38 38),(R Z5845 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),Z7011,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3763,(R Z7780 u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,Z7823,(R u1 Z14 1)⟩,⟨(R Z940 u20 20),(R Z4881 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5962,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u127 Z2846 127),(R (R Z7067 u58 58) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4274 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5187,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2143,Z6496,Z2143,Z2143⟩,⟨(R u127 Z3165 127),Z7249,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4504,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1393,Z5440,Z1393,Z1393⟩,⟨Z2344,Z6757,Z2344,Z2344⟩,⟨Z3351,(R Z7459 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z708,(R Z4756 u72 72),Z708,Z708⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5699,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2530 113),Z6890,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3649,Z7689,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3988 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4898 u72 72),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2013,(R (R Z6099 u58 58) u122 122),Z2013,Z2013⟩,⟨(R u113 Z2953 113),Z7138,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4318,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5342 u100 100),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2214,(R (R Z6567 u58 58) u122 122),Z2214,Z2214⟩,⟨(R (R Z3229 u118 118) u122 122),Z7273,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4624 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1470 u31 31),Z5486,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2377,Z6809,Z2377,Z2377⟩,⟨Z3458,(R (R Z7587 u58 58) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z727 15),(R Z4793 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R Z5775 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2577 113),(R (R Z6931 u58 58) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3688,(R (R Z7722 u58 58) u122 122),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1069,Z5086,Z1069,Z1069⟩,⟨Z2047,(R (R Z6231 u58 58) u122 122),Z2047,Z2047⟩,⟨(R u127 Z3057 127),Z7177,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4364,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),(R Z5380 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2247,(R (R Z6687 u58 58) u122 122),Z2247,Z2247⟩,⟨(R u127 Z3255 127),Z7336,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4660 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5504,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6835,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3524,Z7636,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),(R Z4812 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1822,Z5825,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6985,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3726,(R (R Z7753 u58 58) u122 122),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1086,(R Z5128 u100 100),Z1086,Z1086⟩,⟨Z2096,(R (R Z6348 u58 58) u122 122),Z2096,Z2096⟩,⟨Z3116,Z7230,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z434 65),Z4462,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5404,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2304,Z6726,Z2304,Z2304⟩,⟨(R u63 Z3272 63),Z7424,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,Z4700,Z669,Z669⟩,⟨Z1534,(R Z5637 u106 106),Z1534,Z1534⟩,⟨Z2502,Z6858,Z2502,Z2502⟩,⟨Z3596,(R Z7658 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4846 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5849 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2750 u118 118),(R (R Z7021 u58 58) u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3810,(R (R Z7786 u58 58) u122 122),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R (R (R Z7832 u58 58) u118 118) u122 122),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R (R Z4885 u72 72) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z7108,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4288 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z5192,Z1129,Z1129⟩,⟨Z2151,Z6512,Z2151,Z2151⟩,⟨Z3186,Z7253,Z3186,Z3186⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4560 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1401 32),Z5448,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2349,(R (R Z6763 u58 58) u122 122),Z2349,Z2349⟩,⟨Z3359,(R Z7481 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z713,(R Z4762 u72 72),Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5763 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6902,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3656,(R Z7695 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4000 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z4902 u72 72),Z1023,Z1023⟩,⟨Z2024,Z6126,Z2024,Z2024⟩,⟨(R Z2961 u122 122),Z7147,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z281,(R Z4332 u100 100),Z281,Z281⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5348,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2223,(R (R Z6600 u58 58) u122 122),Z2223,Z2223⟩,⟨(R u63 Z3235 63),Z7278,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4632,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1480,(R Z5490 u106 106),Z1480,Z1480⟩,⟨(R u102 Z2388 102),Z6819,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3465,(R (R Z7596 u58 58) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),(R Z4797 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1773,(R Z5780 u100 100),Z1773,Z1773⟩,⟨(R u49 Z2610 49),(R Z6944 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3696,(R (R Z7729 u58 58) u122 122),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4040 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,(R Z5092 u100 100),Z1074,Z1074⟩,⟨(R Z2051 u38 38),(R Z6288 u118 118),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3068,Z7190,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),(R Z4430 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1289 26),Z5392,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2254,(R (R Z6700 u58 58) u122 122),Z2254,Z2254⟩,⟨(R u127 Z3259 127),Z7348,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4670 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1506 26),Z5508,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2475,Z6840,Z2475,Z2475⟩,⟨Z3563,(R (R Z7642 u58 58) u122 122),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4831 u72 72) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1829,Z5834,Z1829,Z1829⟩,⟨(R u116 (R u84 Z2691 84) 116),(R (R Z6991 u58 58) u122 122),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3741,(R Z7761 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,⟨(R u24 Z1090 24),Z5137,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2121,(R Z6442 u118 118),Z2121,Z2121⟩,⟨(R u63 Z3125 63),(R Z7236 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4474 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5409,Z1356,Z1356⟩,⟨Z2318,Z6731,Z2318,Z2318⟩,⟨(R u127 Z3292 127),(R Z7432 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,Z4710,Z690,Z690⟩,⟨(R (R Z1547 u90 90) u96 96),Z5646,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6864,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3616,Z7667,Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R Z2777 u38 38),(R (R Z7030 u58 58) u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3823,(R (R Z7793 u58 58) u122 122),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7844 u118 118),(R u65 Z25 65)⟩,⟨Z969,(R Z4890 u72 72),Z969,Z969⟩,⟨Z2001,(R (R Z6027 u58 58) u122 122),Z2001,Z2001⟩,⟨(R u24 Z2875 24),(R Z7116 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z233 65),Z4298,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1171,Z5319,Z1171,Z1171⟩,⟨Z2191,(R Z6528 u118 118),Z2191,Z2191⟩,⟨Z3201,Z7260,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R Z4570 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),(R Z5465 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2355,Z6781,Z2355,Z2355⟩,⟨Z3378,Z7568,Z3378,Z3378⟩⟩,⟨⟨Z717,(R Z4766 u72 72),Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5767 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6908,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3666,Z7700,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4012 u72 72) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,Z5076,Z1051,Z1051⟩,⟨Z2029,(R (R Z6167 u58 58) u122 122),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z7156 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4350,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,(R Z5356 u106 106),Z1235,Z1235⟩,⟨Z2237,(R (R Z6628 u58 58) u122 122),Z2237,Z2237⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7285 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4640,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1490,Z5495,Z1490,Z1490⟩,⟨(R Z2397 u106 106),Z6824,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3491,(R (R Z7617 u58 58) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4803 u72 72) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1810,(R Z5786 u100 100),Z1810,Z1810⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6973,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3706,Z7737,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1078 24),Z5098,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2056 u38 38),Z6298,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3094 u58 58),Z7195,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4442 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1294 26),Z5396,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2274,Z6713,Z2274,Z2274⟩,⟨Z3264,(R (R Z7361 u58 58) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),Z4680,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5614 u100 100),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2479,Z6844,Z2479,Z2479⟩,⟨Z3574,Z7646,Z3574,Z3574⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4835 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1839 u52 52),(R Z5841 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u49 Z2706 49),Z7004,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3759,(R (R Z7775 u58 58) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4176,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1094,(R Z5156 u100 100),Z1094,Z1094⟩,⟨(R Z2131 u106 106),Z6450,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),Z7240,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4486 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1366 u31 31),Z5413,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2328,(R Z6746 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3298 127),Z7439,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z695,Z4722,Z695,Z695⟩,⟨(R Z1551 u90 90),(R Z5669 u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2514 49),(R (R Z6873 u58 58) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3632,Z7673,Z3632,Z3632⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4865 u72 72) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1955 102),Z5859,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2814 63),Z7042,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3858,Z7803,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z7818,(R u1 Z7 1)⟩,⟨Z936,(R Z4878 u72 72),Z936,Z936⟩,⟨(R u102 Z1965 102),Z5869,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2837 127),(R Z7051 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4256,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1110,(R Z5177 u106 106),Z1110,Z1110⟩,⟨Z2138,(R (R Z6490 u58 58) u122 122),Z2138,Z2138⟩,⟨(R u127 Z3162 127),(R Z7246 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4496,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1389,(R Z5436 u106 106),Z1389,Z1389⟩,⟨Z2341,Z6754,Z2341,Z2341⟩,⟨Z3324,(R Z7451 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z704,(R Z4752 u72 72),Z704,Z704⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5691 u106 106),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2527 113),(R (R (R Z6883 u58 58) u118 118) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3641,(R (R Z7684 u58 58) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3978 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4895 u72 72),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2007,Z6064,Z2007,Z2007⟩,⟨Z2912,(R (R Z7127 u58 58) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z247,Z4308,Z247,Z247⟩,⟨(R Z1180 u88 88),Z5324,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2209,Z6552,Z2209,Z2209⟩,⟨(R Z3226 u122 122),Z7267,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4584 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1465,(R Z5472 u100 100),Z1465,Z1465⟩,⟨Z2367,(R (R Z6792 u58 58) u122 122),Z2367,Z2367⟩,⟨Z3451,Z7578,Z3451,Z3451⟩⟩,⟨⟨Z722,(R (R Z4789 u72 72) u100 100),Z722,Z722⟩,⟨(R Z1735 u38 38),(R (R Z5772 u100 100) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2551 49),(R (R Z6916 u58 58) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3683,Z7713,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,Z5083,Z1063,Z1063⟩,⟨Z2038,Z6218,Z2038,Z2038⟩,⟨(R u127 Z3050 127),(R Z7168 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4358,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,(R Z5377 u100 100),Z1277,Z1277⟩,⟨Z2243,(R (R Z6671 u58 58) u122 122),Z2243,Z2243⟩,⟨(R u127 Z3252 127),(R (R Z7331 u58 58) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4652 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1497,Z5500,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6830,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3505,(R (R (R Z7632 u58 58) u118 118) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),(R Z4809 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R Z5820 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R (R Z6981 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3721,(R (R Z7747 u58 58) u122 122),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1083,Z5121,Z1083,Z1083⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6342 u118 118),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u116 Z3106 116),Z7227,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z375,Z4456,Z375,Z375⟩,⟨(R u26 Z1305 26),(R Z5401 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨(R u63 Z3269 63),(R (R Z7391 u58 58) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1516 32),(R Z5634 u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2498,(R Z6854 u118 118),Z2498,Z2498⟩,⟨Z3591,Z7653,Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4842 u72 72) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1896 u38 38),(R Z5846 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),Z7017,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3764,(R (R Z7781 u58 58) u122 122),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7825 u118 118),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z4882 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5982,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z2847 127),(R (R Z7081 u58 58) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4276 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5189,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2145,Z6500,Z2145,Z2145⟩,⟨(R u127 Z3166 127),Z7250,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4508,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨Z2345,Z6759,Z2345,Z2345⟩,⟨Z3352,(R Z7472 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z709,(R (R Z4758 u72 72) u100 100),Z709,Z709⟩,⟨Z1659,Z5701,Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6897,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3651,Z7690,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R Z3990 u72 72),Z35,Z35⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4899 u72 72),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2015,(R (R Z6100 u58 58) u122 122),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z7141,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4320,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5344,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2217,(R (R Z6568 u58 58) u122 122),Z2217,Z2217⟩,⟨(R u63 Z3232 63),Z7274,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4626,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1471 u31 31),Z5487,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2378,Z6813,Z2378,Z2378⟩,⟨Z3460,Z7588,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),(R Z4794 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,(R Z5776 u100 100),Z1770,Z1770⟩,⟨Z2594,Z6934,Z2594,Z2594⟩,⟨Z3690,Z7723,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4034 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,Z5087,Z1070,Z1070⟩,⟨Z2048,(R (R Z6232 u58 58) u122 122),Z2048,Z2048⟩,⟨(R u127 Z3061 127),Z7181,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4366,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R Z5381 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2248,(R (R Z6688 u58 58) u122 122),Z2248,Z2248⟩,⟨(R u127 Z3256 127),Z7338,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4662 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u32 Z1502 32),Z5505,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2454,(R Z6837 u118 118),Z2454,Z2454⟩,⟨Z3546,Z7638,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z751 79),(R Z4826 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1823,Z5828,Z1823,Z1823⟩,⟨(R u116 Z2684 116),Z6987,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3733,Z7755,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1087 24),(R Z5131 u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2105,Z6402,Z2105,Z2105⟩,⟨(R u116 Z3117 116),Z7231,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4464,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5405,Z1341,Z1341⟩,⟨Z2312,Z6727,Z2312,Z2312⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7425,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨Z1535,Z5639,Z1535,Z1535⟩,⟨Z2503,Z6859,Z2503,Z2503⟩,⟨Z3613,(R (R Z7659 u58 58) u122 122),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4847 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5850 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2755,(R (R Z7026 u58 58) u122 122),Z2755,Z2755⟩,⟨Z3813,Z7787,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R (R Z7836 u58 58) u122 122),(R u65 Z22 65)⟩,⟨(R u84 Z951 84),(R (R Z4886 u72 72) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1978,Z6012,Z1978,Z1978⟩,⟨Z2855,Z7112,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z4290,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1130 24),Z5314,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2154,Z6516,Z2154,Z2154⟩,⟨Z3192,(R Z7255 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4562 u100 100) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5450,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2351,Z6768,Z2351,Z2351⟩,⟨Z3372,(R (R Z7482 u58 58) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z714,(R Z4763 u72 72),Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5764 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6905,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3658,(R (R Z7696 u58 58) u122 122),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1045,(R Z4903 u72 72),Z1045,Z1045⟩,⟨Z2025,Z6128,Z2025,Z2025⟩,⟨Z3018,Z7148,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z282 102),(R Z4342 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1198 24),Z5349,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2224,Z6614,Z2224,Z2224⟩,⟨(R u63 Z3237 63),Z7279,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4634,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1481,(R Z5491 u106 106),Z1481,Z1481⟩,⟨(R u102 Z2389 102),Z6820,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3467,Z7600,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),(R Z4798 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,(R Z5783 u100 100),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6970 u58 58) u122 122),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3697,(R (R (R Z7732 u58 58) u118 118) u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4042 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z5094,Z1075,Z1075⟩,⟨(R Z2052 u38 38),(R (R Z6290 u58 58) u122 122),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3071,Z7191,Z3071,Z3071⟩⟩,⟨⟨(R Z349 u72 72),(R Z4432 u100 100),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1290 26),Z5393,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2256,(R (R (R Z6710 u58 58) u118 118) u122 122),Z2256,Z2256⟩,⟨(R u127 Z3260 127),(R Z7351 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1507 26),Z5595,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2476,Z6841,Z2476,Z2476⟩,⟨Z3564,Z7643,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z757 79),(R Z4832 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1831,(R Z5838 u106 106),Z1831,Z1831⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6996,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3746,(R (R Z7762 u58 58) u122 122),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z141,Z4168,Z141,Z141⟩,⟨(R u24 Z1091 24),(R (R Z5150 u100 100) u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2122,(R Z6444 u118 118),Z2122,Z2122⟩,⟨(R u63 Z3127 63),(R (R Z7237 u58 58) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4476 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1362 u31 31),Z5410,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2319,Z6738,Z2319,Z2319⟩,⟨(R u127 Z3293 127),(R (R Z7433 u58 58) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,Z4712,Z691,Z691⟩,⟨(R (R Z1548 u90 90) u96 96),Z5647,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),Z6865,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3618,Z7668,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4862 u72 72) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1951 102),Z5855,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2778 u38 38),(R Z7032 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3830,(R (R (R Z7796 u58 58) u118 118) u122 122),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R (R Z7845 u58 58) u122 122),(R u65 Z26 65)⟩,⟨(R u84 Z998 84),(R Z4891 u72 72),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2002,(R (R Z6028 u58 58) u122 122),Z2002,Z2002⟩,⟨(R Z2880 u52 52),(R (R Z7117 u58 58) u122 122),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z237 65),Z4300,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1174,(R Z5320 u106 106),Z1174,Z1174⟩,⟨Z2192,(R (R Z6530 u58 58) u122 122),Z2192,Z2192⟩,⟨Z3213,Z7261,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z551 79),(R Z4572 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5466 u100 100) u106 106),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2358,Z6782,Z2358,Z2358⟩,⟨Z3380,Z7569,Z3380,Z3380⟩⟩,⟨⟨Z718,(R Z4767 u72 72),Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5768 u100 100) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6910,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3668,(R Z7703 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4018 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1052,(R Z5078 u100 100),Z1052,Z1052⟩,⟨Z2030,(R (R Z6168 u58 58) u122 122),Z2030,Z2030⟩,⟨(R u63 Z3025 63),(R (R Z7157 u58 58) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4353,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1236 26),Z5360,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2238,(R (R Z6651 u58 58) u122 122),Z2238,Z2238⟩,⟨(R u127 Z3248 127),(R (R Z7286 u58 58) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4644,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1491,Z5496,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6825,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3495,(R (R Z7622 u58 58) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R Z4805 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),(R Z5787 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6975,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3708,(R Z7739 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1079 24),Z5099,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2058 102),Z6302,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7197,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z366,(R Z4444 u106 106),Z366,Z366⟩,⟨(R u26 Z1296 26),(R Z5397 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u76 Z2275 76),Z6714,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3265 63),Z7373,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4682,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5615 u100 100),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2491,(R Z6846 u118 118),Z2491,Z2491⟩,⟨Z3575,Z7647,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z762 15),(R Z4836 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1843 u52 52),(R Z5842 u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2707 49),(R Z7007 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3760,Z7776,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4184,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1095,(R Z5173 u106 106),Z1095,Z1095⟩,⟨(R Z2133 u106 106),Z6452,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),Z7241,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R Z4488 u106 106),Z455,Z455⟩,⟨Z1369,Z5414,Z1369,Z1369⟩,⟨Z2329,(R (R Z6747 u58 58) u122 122),Z2329,Z2329⟩,⟨(R Z3316 u96 96),(R Z7442 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z696,Z4724,Z696,Z696⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5671 u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6876 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3633,(R (R Z7677 u58 58) u122 122),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4866 u72 72) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1957 102),Z5860,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),Z7043,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3859,(R (R Z7807 u58 58) u122 122),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36432 ok36432)
