import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s33990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 8707908146763358076998) (lf 57349)) (node (lf 2214830105) (lf 9150485864056349065240) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 990896931314827284) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 7305757406889440149516) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490004103) (lf 3506559) (lf 13490004103) (lf 13490004103)) (node (lf 7315365901) (lf 9150666010240467468316) (lf 7315365901) (lf 7315365901)) (node (lf 46734814781461) (lf 1004423675128807474) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 8560181044298291658772) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 1135009371618508858) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058732695606) (lf 900825484228100160) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8389369947) (lf 1099005867393450088) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 1044946171204288548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107389979) (lf 7600923328666862616592) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 122608834625599) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 8707854069482969071624) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 8707854088174666743850) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3244381) (lf 1335435) (lf 1335435)) (node (lf 864779649611399312) (lf 8855419023669752184856) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1941645) (lf 105015977410596) (lf 1941645) (lf 1941645)) (node (lf 16175194345) (lf 8560235083095773691916) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 819744752580083736) (lf 11476770955) (lf 11476770955)) (node (lf 1433745) (lf 1080959575597416494) (lf 1433745) (lf 1433745)) (node (lf 7986667591) (lf 1004410481660166204) (lf 7986667591) (lf 7986667591)) (node (lf 141303956283625) (lf 945847186716147748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 1080977171206242382) (lf 1220629) (lf 1220629)) (node (lf 138001260044443) (lf 9150548936441364922432) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 7231790284410349322248) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 8707664934791293583398) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 9150548910053085855760) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834058006599) (lf 1004413776705437704) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820872) (lf 9002677717688710758412) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 990895278289027128) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 7379535384781250838556) (lf 12282355879) (lf 12282355879)) (node (lf 16040714383) (lf 129757338239012) (lf 16040714383) (lf 16040714383)) (node (lf 7718199347) (lf 1044916484390027284) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 900809546141335580) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 8855337975369133785142) (lf 102816619585683) (lf 102816619585683)) (node (lf 712729) (lf 1062957277017636932) (lf 712729) (lf 712729)) (node (lf 16846315707) (lf 846774590507466788) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 1135039058432458864) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 9150566955237920948296) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 765686707202113544) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 8707908129171172032550) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638221) (lf 9297861658262689251352) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 860290892316508172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 747674507715854348) (lf 1925227) (lf 1925227)) (node (lf 3178809) (lf 1098993765584617528) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 8043681221830785957916) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 1062954526560845862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681428) (lf 945837291111645204) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10035172900632860393480) (lf 1116988376039227438) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 9298023806540972556346) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278171) (lf 1062972121162809418) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792886373586534460) (lf 134148203675684) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677893641) (lf 7379481334988652527632) (lf 1677893641) (lf 1677893641)) (node (lf 516143) (lf 1117010363385823316) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 8117414143935113560072) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 7231970447087142141994) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850932691550222) (lf 837753099212242968) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 128106595131529) (lf 105013292859412) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501029) (lf 801717703244398604) (lf 8389501029) (lf 8389501029)) (node (lf 3522881) (lf 8117459212916736180292) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 8707854110164899299410) (lf 90119)) (node (lf 2214797329) (lf 8043708241229526974488) (lf 2214797329) (lf 2214797329)) (node (lf 1810635) (lf 1062954525352886292) (lf 1810635) (lf 1810635)) (node (lf 16040911023) (lf 9002857861673805905932) (lf 16040911023) (lf 16040911023))) (node (node (lf 110511187435657) (lf 783715955024183312) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 837765193840148526) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820693) (lf 122608700391480) (lf 6241820693) (lf 6241820693)) (node (lf 16577880247) (lf 9002956945263654748180) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 981890282822516800) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 9150485886046581620800) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 630578718380752904) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 1098993765584617508) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 900799095949033488) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 860268901815189512) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 9003074032256896827400) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 7305757427780161077298) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 9298239960631389061144) (lf 352291) (lf 352291)) (node (lf 15906611341) (lf 108864469516324) (lf 15906611341) (lf 15906611341)) (node (lf 17248952557) (lf 8707854071681992327180) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476885643) (lf 89620398899224) (lf 11476885643) (lf 11476885643)) (node (lf 1974465) (lf 9298239972726016966702) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 1044957721713770556) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708437736) (lf 801734195516096548) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10182981046451145187346) (lf 117658683621460) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227824150619963546) (lf 9298276011418640646208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193522637176864) (lf 801715503818375176) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023615) (lf 7231970444888118886438) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 9150666003643397701648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 1044940126038065160) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044872) (lf 76969572335628) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309863) (lf 891820483057057848) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882786900221427845) (lf 3342697) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15503646887) (lf 9297996768450533867548) (lf 15503646887) (lf 15503646887)) (node (lf 1695889) (lf 1004396186532397094) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 7231871355800711905300) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 1080953531236483100) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 963870381587464246) (lf 16443138197) (lf 16443138197)) (node (lf 991317) (lf 1004413780866187334) (lf 991317) (lf 991317)) (node (lf 9298289549712696230074) (lf 990889780730806308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 7084234350616960499728) (lf 12282175639) (lf 12282175639)) (node (lf 12685107357) (lf 9298276015816687157320) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 8560054936911655288840) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 7231925411090868355114) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572181645) (lf 7600842268271616311320) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028805) (lf 1004411577950584844) (lf 7047028805) (lf 7047028805)) (node (lf 7181262891) (lf 7748380185467472363532) (lf 7181262891) (lf 7181262891)) (node (lf 3326265) (lf 1062977062656868408) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981793255562) (lf 927827290783072284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981902380672499858) (lf 1004406082405629994) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 1098959680723943444) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784712) (lf 100066497560630) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 9298059835337991585850) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 1044957723190165586) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180221) (lf 990895278289027108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88520954912905) (lf 9150368766067990708240) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564847) (lf 1135026961187029076) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 8117414162626811232298) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 9297996766251510611992) (lf 1564833) (lf 1564833)) (node (lf 58829979639883) (lf 1004396185324437524) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 8707664920497642422284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 9002920942854914785348) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 9003074072938827055186) (lf 1106053)) (node (lf 270353) (lf 981868287690965016) (lf 270353) (lf 270353)) (node (lf 15906611403) (lf 105014500835364) (lf 15906611403) (lf 15906611403)) (node (lf 70926084186217) (lf 8560172032700990390284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885787659) (lf 900809545336029200) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 7600959373956556062766) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045637) (lf 122610311200824) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 9003056024455457079316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 927851485340483656) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 9150512907644345892928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 8117197971152999383048) (lf 68725718556701) (lf 68725718556701)) (node (lf 14093889000144529899582) (lf 1062977062656868388) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14698111115) (lf 9298059812248247402512) (lf 14698111115) (lf 14698111115)) (node (lf 11953868501719538221060) (lf 1004393985495842824) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781959) (lf 6567707499954620760076) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 8707746006181656166450) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 8855220867485170778140) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 115461539381284) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105585) (lf 9003074034455920082956) (lf 2105585) (lf 2105585))) (node (node (lf 1155085) (lf 1080953530968047640) (lf 1155085) (lf 1155085)) (node (lf 11289668611578869858322) (lf 9150422830154240180278) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108007568553951430) (lf 1004411581708681284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 891806189405683748) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657363) (lf 131952334995540) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026781) (lf 981894675970031688) (lf 35738222026781) (lf 35738222026781)) (node (lf 827459) (lf 891787497707962376) (lf 827459) (lf 827459)) (node (lf 8658067577) (lf 7305793449980110340134) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 7084252369413516525592) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489772093634) (lf 1004384090159480844) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257865) (lf 909804095509135372) (lf 15638257865) (lf 15638257865)) (node (lf 3359023) (lf 1062957271447273528) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 1908903) (lf 7896071240443822080028) (lf 1908903) (lf 1908903)) (node (lf 1974473) (lf 882810541465698342) (lf 1974473) (lf 1974473)) (node (lf 16846315699) (lf 6936741465019331723284) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 837765199141748782) (lf 9731956875) (lf 9731956875)) (node (lf 16376021140) (lf 9150666024534118629430) (lf 16376021140) (lf 16376021140)) (node (lf 8120868889) (lf 1044943978019749958) (lf 8120868889) (lf 8120868889)) (node (lf 68727329366077) (lf 103358120001572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 8855121781696298680336) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 1117005965339295822) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 9002812823478508863496) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281792) (lf 882798990016839722) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8117288054694580748428) (lf 9297942723055982067736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512069) (lf 1004418175020449804) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 765688906225369100) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 8707746011679214305340) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3375485) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2885984269) (lf 1116978477548601372) (lf 2885984269) (lf 2885984269)) (node (lf 6241820755) (lf 1044940128319766570) (lf 6241820755) (lf 6241820755)) (node (lf 16980582645) (lf 8707709960891962720276) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520417976457) (lf 864793393975787578) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107989974220161174) (lf 981886979388637242) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003407855771) (lf 1099000918718709842) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224653501) (lf 891820483057057828) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84122707067016) (lf 819734302656217104) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806492703664705601568) (lf 9150566962934502342742) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 8117450191423830261802) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 7896071238244798824472) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 1004406080929234964) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 891789696731381772) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 9002956971651933814852) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 9003074085033454960744) (lf 1138823)) (node (lf 12953329821) (lf 8043744270026546003992) (lf 12953329821) (lf 12953329821)) (node (lf 1941701) (lf 105015306240036) (lf 1941701) (lf 1941701)) (node (lf 1657395039200723048) (lf 8707754992490189996044) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033385995) (lf 1080953530431176720) (lf 5033385995) (lf 5033385995)) (node (lf 96218744414351) (lf 9298059828740921819182) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 129757338239032) (lf 1761367) (lf 1761367)) (node (lf 8121131065) (lf 91263223513124) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013756563) (lf 1080973872671359048) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 1080969471202066496) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 666607514057605128) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 765703199876530214) (lf 2105567) (lf 2105567))) (node (node (lf 51129237069837) (lf 1080943082922999824) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369576645) (lf 882810539452432392) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 7748299120674179547148) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 9003056040948131495986) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 7379517370382741323804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198023) (lf 127556167467044) (lf 13893198023) (lf 13893198023)) (node (lf 7986896979) (lf 846758097832935444) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940491) (lf 783715955829489692) (lf 9731940491) (lf 9731940491)) (node (lf 12282388627) (lf 864791189650931766) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 990899682979577924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1044928579017981988) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537345173) (lf 138549404860500) (lf 10537345173) (lf 10537345173)) (node (lf 68723570860061) (lf 8043744296414825070664) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 1098953083654012936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 8560199068592405823526) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730843) (lf 7895909108658213191704) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489704943750) (lf 860280996711710732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 1062926485121433612) (lf 16712081641) (lf 16712081641)) (node (lf 3522863) (lf 1044946171204288568) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 9298023790048298139676) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 1004418176765280294) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727329415253) (lf 8707628896098669903892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892706439) (lf 95668451049518) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 864793388674187322) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120770585) (lf 1004418179181199434) (lf 8120770585) (lf 8120770585)) (node (lf 114852675792889672658419772) (lf 115454224302116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 7084252365015470014480) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9150666037728258162766) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 990866690986672136) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 990885382684344362) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615890572) (lf 8855256894083166552088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490512009) (lf 1044940126306500620) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 8117333081340843999244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 8560280145480326545468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143287027277830) (lf 3539325) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7315218445) (lf 9150548916650155622428) (lf 7315218445) (lf 7315218445)) (node (lf 51132995625029) (lf 882810542271004722) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 8117450179329202356244) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 963872585778118714) (lf 1187981) (lf 1187981)) (node (lf 66524816023607) (lf 8855419042361449857082) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1099000919389798492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 1062957271447273508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959660571) (lf 837748701165731856) (lf 3959660571) (lf 3959660571)) (node (lf 17248559265) (lf 9298239996915272777818) (lf 17248559265) (lf 17248559265)) (node (lf 1099008067021611204) (lf 8707754990291166740488) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490065) (lf 8560181056392919564330) (lf 3490065) (lf 3490065))) (node (node (lf 1826967) (lf 7600959361861928157208) (lf 1826967) (lf 1826967)) (node (lf 13893197963) (lf 1004411578487455764) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 1044912086343680012) (lf 7584210991) (lf 7584210991)) (node (lf 3342663) (lf 8707908145663846449220) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 9003074066341757288518) (lf 90117)) (node (lf 2214830097) (lf 9298059816646293913624) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1004423673115541524) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 8117414146134136815628) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268778629) (lf 3539327) (lf 10268778629) (lf 10268778629)) (node (lf 1351139265865924644) (lf 9298239962830412316700) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 64327135158293) (lf 1044957721042681906) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 8560199058696801173524) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 900825489529700416) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058262908952) (lf 7896107289032050409536) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 6241869853) (lf 5460866824533992112136) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 1062960569982205988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361555) (lf 864770298930003984) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 122609103093823) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 9003001974662858768392) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 8707908131370195288106) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 9150566928849641881624) (lf 1335331) (lf 1335331)) (node (lf 15906611397) (lf 122608163455012) (lf 15906611397) (lf 15906611397)) (node (lf 1974511) (lf 8707809035685718540300) (lf 1974511) (lf 1974511))) (node (node (lf 13624254603) (lf 837759151089598488) (lf 13624254603) (lf 13624254603)) (node (lf 1974447) (lf 1116988373153251374) (lf 1974447) (lf 1974447)) (node (lf 5839052823) (lf 1004413780195098684) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410315284712) (lf 990883183660941348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 46731190542357) (lf 1117005968225271886) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 9150566950839874437184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 8707529810309797806088) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 882796790993584166) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 9298122862643030704144) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 945860934235734024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044900) (lf 747674506507878412) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 1044938474622779448) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 11745419399) (lf 837755298235498524) (lf 11745419399) (lf 11745419399)) (node (lf 8781650092016033906830) (lf 134153237332004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 1062930883167944724) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 927831143905607708) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 9150485880549023481910) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839069209) (lf 1062972120760156228) (lf 5839069209) (lf 5839069209)) (node (lf 16846250203) (lf 882803388063301668) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 1135043456478969976) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 9298140907827865796680) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 6936741458422261956616) (lf 1876131) (lf 1876131)) (node (lf 1056833) (lf 9003074048749571244070) (lf 1056833) (lf 1056833))) (node (node (lf 121506840682637) (lf 6862972505321892069400) (lf 121506840682637) (lf 121506840682637)) (node (lf 7047028807) (lf 882810539720867852) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 6936723446222775697420) (lf 7315742795) (lf 7315742795)) (node (lf 3211577) (lf 1044956066809086008) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 8855337961075482624028) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020455122562727954) (lf 1099000915765919782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 990873288056438804) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035172900632860393480) (lf 1135002774548742190) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633159703) (lf 900822185693216826) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978123) (lf 1099000918181838922) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245805) (lf 882808885621522468) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3825410069) (lf 783705505637187600) (lf 3825410069) (lf 3825410069)) (node (lf 1581247) (lf 1135024762163740756) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 8560136001704948105224) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 7305757423382114566186) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 7896044216647034552344) (lf 1319067) (lf 1319067)) (node (lf 15638012041) (lf 122605478903828) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314408036) (lf 6936777489418304241676) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 9003002015344788996178) (lf 155655)) (node (lf 4362346521) (lf 9150512885654113337368) (lf 4362346521) (lf 4362346521)) (node (lf 1941707) (lf 1062972117538930708) (lf 1941707) (lf 1941707)) (node (lf 16040714415) (lf 7305793435686459179020) (lf 16040714415) (lf 16040714415))) (node (node (lf 13490069641) (lf 819744752043212816) (lf 13490069641) (lf 13490069641)) (node (lf 11142328850567594852366) (lf 9150422825756193669166) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433477) (lf 122608834625592) (lf 7852433477) (lf 7852433477)) (node (lf 16577781975) (lf 8707854076080038838292) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 1080969474624847936) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 9298059838636526469184) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369941) (lf 6936606350433440595976) (lf 8389369941) (lf 8389369941)) (node (lf 1056879) (lf 1044956066809085988) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 7896107262643771342864) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 1004384089891045384) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 666609713080860684) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 8707709977384637136946) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 9298275989428408090648) (lf 417827) (lf 417827)) (node (lf 1062970471896088716) (lf 122608834625572) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974509) (lf 9003001976861882023948) (lf 1974509) (lf 1974509))) (node (node (lf 13624369291) (lf 107212584943640) (lf 13624369291) (lf 13624369291)) (node (lf 1974417) (lf 9298276001523035996206) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 1062954528037240892) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477928) (lf 93462246801444) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182981044251920580612) (lf 117653516222531) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 927851480038883400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 74770549080072) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 7305757421183091310630) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 9298275985030361579536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118210990497927) (lf 1044957718224109576) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860028488) (lf 846753699786424332) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326247) (lf 945863679390810168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 7379562406379015110684) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932169) (lf 1004400584578973734) (lf 16174932169) (lf 16174932169)) (node (lf 16577880275) (lf 8707610881700160389140) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 1116982328255512604) (lf 5301723147) (lf 5301723147)) (node (lf 16443220117) (lf 1080963973643927606) (lf 16443220117) (lf 16443220117)) (node (lf 696345) (lf 1004418178912763974) (lf 696345) (lf 696345)) (node (lf 2072701) (lf 1044932977064558628) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 7379382255796850196496) (lf 14429659287) (lf 14429659287)) (node (lf 16980091067) (lf 963883575726997582) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 8707628889501600137224) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 8560090984400371990570) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730837) (lf 783709903683698712) (lf 121508719730837) (lf 121508719730837)) (node (lf 4899512329) (lf 909832137485139980) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 8560036924712169029644) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 1099008059235991608) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 963856087936303132) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 882810541734133802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114419) (lf 7231970434992514236436) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971768328) (lf 963870386754863158) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968320663) (lf 927843783457488954) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388745191374874) (lf 1062964973599031378) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224719085) (lf 1044938474622779428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 720660063086346376) (lf 9297942718657935556624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 1117024657037197396) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 7453367386077380771848) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 8560136020396645777450) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 7379562404179991855128) (lf 1826977) (lf 1826977)) (node (lf 50033081278475) (lf 1004400583371014164) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 9002812825677532119052) (lf 16980517101) (lf 16980517101)) (node (lf 3260741) (lf 8117513256112264724548) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 8707908158857985982556) (lf 1138821)) (node (lf 532513) (lf 1080947480969510936) (lf 532513) (lf 532513)) (node (lf 14832722061) (lf 122606686879780) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323242088) (lf 8707745985290935238668) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 927831143100301328) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 900815588623450158) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 127556167467064) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 9003074038853966594068) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 109962102210632) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 9298086860234290741312) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043740) (lf 8559919828922833928200) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105595) (lf 1099005860212703268) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 9150512881256066826256) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 860280996443275272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 666609714423037964) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 9002893911361545863218) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069256880132) (lf 9150368772665060474908) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1504245711217672206) (lf 122609640030244) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1990771) (lf 765693303332306964) (lf 1990771) (lf 1990771))) (node (node (lf 1140957189) (lf 1116982327987077144) (lf 1140957189) (lf 1140957189)) (node (lf 11289920813158002606098) (lf 9297996782744185028662) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 999917328870719638) (lf 1004413780731969604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 909820588183601188) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876947) (lf 136347495596067) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311931) (lf 1080973869248577608) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 909801896485879816) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 8707745999584586399782) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 7379400274593406222360) (lf 121506572230805) (lf 121506572230805)) (node (lf 7896134315035445444742) (lf 105012755988492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 945832893064970252) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408175) (lf 1098986069003108408) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (node (lf 15637733513) (lf 8043645193033766928412) (lf 15637733513) (lf 15637733513)) (node (lf 1646737) (lf 1004410480183771174) (lf 1646737) (lf 1646737)) (node (lf 16309182643) (lf 7231889370199221420052) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 11745222795) (lf 11745222795)) (node (lf 134153036513428) (lf 9298276005921082507318) (lf 134153036513428) (lf 134153036513428)) (node (lf 991305) (lf 1044957722384859206) (lf 991305) (lf 991305)) (node (lf 68727329235005) (lf 107756703383588) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 9150269686876188377104) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472861) (lf 1135020364117213262) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 846751500763332616) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 891806189405798442) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 7379517368183718068248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128106595147973) (lf 990896930777956364) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 6936741460621285212172) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 9002893916859104002108) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315218469) (lf 1134992876326518812) (lf 7315218469) (lf 7315218469)) (node (lf 5704933445) (lf 1062954526829281322) (lf 5704933445) (lf 5704933445)) (node (lf 16712114405) (lf 7305793440084505690132) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940489) (lf 900822190994817082) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 1080966172667183162) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675210) (lf 1044957723861254236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 945863679390810148) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87971199107208) (lf 9150404794865009737744) (lf 87971199107208) (lf 87971199107208)) (node (lf 11806492703664705568800) (lf 9298140915524447191126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 8707745983091911983112) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 8560172049193664806954) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 8855301930079440338968) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 882810540257738772) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 909804095509299212) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 8560280149878373056580) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 8855401009271242670104) (lf 10805780625) (lf 10805780625)) (node (lf 1613965) (lf 122607492284452) (lf 1613965) (lf 1613965)) (node (lf 1657395039200706664) (lf 9002902897670079692812) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 1134996725959720976) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 927837186387722286) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839151175) (lf 134153237332024) (lf 5839151175) (lf 5839151175)) (node (lf 8121032761) (lf 846767993437601828) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161240211) (lf 1117002666804314147) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 1116998268757901376) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 6272559592575707807752) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 6936741474914936373286) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 1116971880478834704) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490495621) (lf 1004410478170505224) (lf 13490495621) (lf 13490495621)) (node (lf 62129454243913) (lf 8117234002149041668108) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 9003074055346641010738) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 819740899725983772) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893197967) (lf 127558314950692) (lf 13893197967) (lf 13893197967)) (node (lf 7986896947) (lf 882786895388770324) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246859) (lf 819744752848519196) (lf 10537246859) (lf 10537246859)) (node (lf 16308953267) (lf 8855301946572114755638) (lf 16308953267) (lf 16308953267)) (node (lf 712789) (lf 1004423676336767044) (lf 712789) (lf 712789)) (node (lf 16980599003) (lf 1062942977795899428) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876933) (lf 1117010368419266646) (lf 10268876933) (lf 10268876933)) (node (lf 4362575901) (lf 8855401035659521736776) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 6936723444023752441864) (lf 1892581) (lf 1892581)) (node (lf 1056889) (lf 8707809049979369701414) (lf 1056889) (lf 1056889))) (node (node (lf 88521223348365) (lf 8043483061248158040088) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 860285394758287372) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 1098955282677268492) (lf 16175145161) (lf 16175145161)) (node (lf 3162419) (lf 1062960569982206008) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 9597689991) (lf 9597689991)) (node (lf 3959808043) (lf 7600959364060951412764) (lf 3959808043) (lf 3959808043)) (node (lf 50033618214931) (lf 990896932522786854) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 9002812830075578630164) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 963865988708352046) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796951) (lf 8043645209526441345082) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900401952093700120) (lf 1004423676739420234) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 114852675792889672658288700) (lf 120952453529636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910025) (lf 7379400270195359711248) (lf 1677910025) (lf 1677910025)) (node (lf 532543) (lf 9298276019115222040654) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 1062924286098341896) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1044928579018096682) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 9297978751853001097240) (lf 270363) (lf 270363)) (node (lf 128106595147913) (lf 1044957718492545036) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8560054939110678544396) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 8707854098070271393852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143287027277828) (lf 3359103) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4093943821) (lf 8855419025868775440412) (lf 4093943821) (lf 4093943821)) (node (lf 64327672045651) (lf 1004410480989077554) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 8560172037099036901396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 981886984287633466) (lf 1187977) (lf 1187977)) (node (lf 66524279136281) (lf 9150566947541339553850) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 1062977068226936936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 1098986069003108388) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107144219) (lf 9150422809263519252496) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 9298276025712291807322) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 8117513223126915891208) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 8707755008982864412714) (lf 3522833) (lf 3522833))) (node (node (lf 1564815) (lf 900803493995544600) (lf 1564815) (lf 1564815)) (node (lf 15772377291) (lf 1004413777510744084) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 1062926485121597452) (lf 7449960495) (lf 7449960495)) (node (lf 3162443) (lf 9003056050843736145988) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 8707908148962381332554) (lf 155653)) (node (lf 4362346525) (lf 927825091759816728) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1044940126843371540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 8560136003903971360780) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004101) (lf 89620667195420) (lf 13490004101) (lf 13490004101)) (node (lf 1351139265865924620) (lf 9298275991627431346204) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 6241820741) (lf 122608163455032) (lf 6241820741) (lf 6241820741)) (node (lf 16712130743) (lf 8117513229723985657876) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422740499) (lf 927847087293972544) (lf 3422740499) (lf 3422740499)) (node (lf 11511308769138242404376) (lf 8043681241621995257920) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 68725718605909) (lf 630578717038575624) (lf 68725718605909) (lf 68725718605909)) (node (lf 9335178535360133824700) (lf 990907372917112868) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537361547) (lf 9150449830861283524624) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 127558314950719) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8707908112678497615880) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 9003074050948594499626) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 9298140881439586730008) (lf 303139) (lf 303139)) (node (lf 14832672909) (lf 107764957872164) (lf 14832672909) (lf 14832672909)) (node (lf 16175177961) (lf 9002956940865608237068) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476787339) (lf 864780748853870616) (lf 11476787339) (lf 11476787339)) (node (lf 12953444497) (lf 1135002771931168814) (lf 12953444497) (lf 12953444497)) (node (lf 65426781003847) (lf 1004418178241675324) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284712) (lf 1044926379994693668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182728842672787832836) (lf 1135020366734786638) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 9150666030031676768320) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1056861) (lf 9002677715489687502856) (lf 1056861) (lf 1056861)) (node (lf 2023663) (lf 990883183661088806) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 8855419019271705673744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 1004418174752014344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 765688905285795852) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162407) (lf 1062952873400696888) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3260777) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 8855274910680699322396) (lf 15503581351) (lf 15503581351)) (node (lf 1695945) (lf 134155384815652) (lf 1695945) (lf 1695945)) (node (lf 16846332147) (lf 1098959680723779604) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 89620667334684) (lf 1140973575) (lf 1140973575)) (node (lf 12685041813) (lf 9298059833138968330294) (lf 12685041813) (lf 12685041813)) (node (lf 8120885273) (lf 1098986074036666436) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 909824986230177828) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 5756068777307456864272) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187741) (lf 9150666034429723279432) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 7231889363602151653384) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 801734195918815274) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719763613) (lf 7084333434206809341976) (lf 121508719763613) (lf 121508719763613)) (node (lf 4899528713) (lf 1004410478438940684) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 7231871351402665394188) (lf 7315742763) (lf 7315742763)) (node (lf 3277113) (lf 1062970465587003448) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (node (lf 837765199679471754) (lf 9150485866255372320796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 105014769418282) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 1044916484390191124) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1224988445433233416) (lf 837769597188259894) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 7896107285733515526202) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 990907379560972370) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 891816085010481188) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3825410057) (lf 7895990169053459496976) (lf 3825410057) (lf 3825410057)) (node (lf 1564859) (lf 1080983764853276756) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 8707709954294892953608) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 7453331375972059414570) (lf 3227913) (lf 3227913))) (node (node (lf 1319063) (lf 8855274908481676066840) (lf 1319063) (lf 1319063)) (node (lf 1044945627757707400) (lf 1004393986301149204) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091627) (lf 7231925394598193938444) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 8707755023276515573828) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 8707908153360427843666) (lf 155659)) (node (lf 270361) (lf 9298086838244058185752) (lf 270361) (lf 270361)) (node (lf 1663117) (lf 1098983322371915796) (lf 1663117) (lf 1663117)) (node (lf 8855513644349823500462) (lf 7748515293456293724172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13490135177) (lf 837759150552727568) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594819598) (lf 7379562416274619760686) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704818709) (lf 122609103093816) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 9003001981259928535060) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1116998271643877440) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 927847081992372288) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820701) (lf 7231754255613330292744) (lf 6241820701) (lf 6241820701)) (node (lf 1007727) (lf 1062970465587003428) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 8043681215233716191248) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 105012487553032) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 6124985642184786214924) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 9002857882564526833714) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 7379481341585722294300) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 111063492804644) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 8707908114877520871436) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624500363) (lf 963859940656201752) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660560) (lf 7084387493895012302902) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164759) (lf 1062972120223285308) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754200461544) (lf 846770192460890148) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10182981046450943836164) (lf 117660831105108) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 9298086864632337252424) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 846751500763168776) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 8117414160427787976742) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 6420169582758764707864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 1062954524547579912) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 882782497342259212) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162411) (lf 990899676335603768) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 7600923335263932383260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181585) (lf 122606687027238) (lf 13893181585) (lf 13893181585)) (node (lf 16577880243) (lf 9002758786880050085908) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 1134996726765027356) (lf 5301723143) (lf 5301723143)) (node (lf 12617924756) (lf 1116992771199762486) (lf 12617924756) (lf 12617924756)) (node (lf 8120868937) (lf 990900782491205702) (lf 8120868937) (lf 8120868937)) (node (lf 70926889492573) (lf 1062947375842476068) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12282159251) (lf 684626313834856464) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 981897974504915022) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 6936777487219280986120) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 9002812842170206535722) (lf 17249018049) (lf 17249018049))) (node (node (lf 121508719730829) (lf 8855220865286147522584) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259970569) (lf 1004413776973873164) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 8707610877302113878028) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 7305793462074738245692) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 981870486714220572) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 1004418177033715754) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549875) (lf 7305757411287486660628) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956877) (lf 1116992774085738550) (lf 9731956877) (lf 9731956877)) (node (lf 855784546461073558) (lf 9298086856935755857978) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003542139091) (lf 1062972121699680338) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 1062952873400696868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 720660063086346376) (lf 7084369458605781860368) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806208975238779568160) (lf 1135039055815114836) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 7748515291257270468616) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 8707709972986590625834) (lf 3195149) (lf 3195149))) (node (node (lf 1269911) (lf 7600923333064909127704) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 122605479067668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 846753699786588172) (lf 16980484325) (lf 16980484325)) (node (lf 3293509) (lf 8560235113882099269700) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 9003056064037875679324) (lf 1204357)) (node (lf 10805813401) (lf 1116976278525345816) (lf 10805813401) (lf 10805813401)) (node (lf 15906463885) (lf 105014769303588) (lf 15906463885) (lf 15906463885)) (node (lf 1657386792662171752) (lf 9002893890470824935436) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885804043) (lf 89619862028304) (lf 2885804043) (lf 2885804043)) (node (lf 11745419407) (lf 7896107279136445759534) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045589) (lf 127558314950712) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131113) (lf 765703198936973348) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013723795) (lf 109964249694280) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 963875879145603136) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 8707493781512778776584) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 1099008059235991588) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 963849490866536464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 105012487716872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 6936642381429482881036) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 8560199075189475590194) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 1504262753983479822) (lf 120959097602084) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7852679251) (lf 801722100888141844) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 1116999920173121560) (lf 1946296333) (lf 1946296333)) (node (lf 11289920815357025861650) (lf 7379562420672666271798) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951382) (lf 945863686705791044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 945849385739436068) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 136352529055828) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 1117002666804412488) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 1044909887320260616) (lf 942183) (lf 942183)) (node (lf 1056893) (lf 9002893904764476096550) (lf 1056893) (lf 1056893))) (node (node (lf 103914386186381) (lf 7600761203478323494936) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486430125394151096454) (lf 860278797688422412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016101) (lf 990868890009763852) (lf 16712016101) (lf 16712016101)) (node (lf 3457327) (lf 1044943972181000248) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 1908873) (lf 8855301932278463594524) (lf 1908873) (lf 1908873)) (node (lf 131955221397648) (lf 1004411579695415334) (lf 131955221397648) (lf 131955221397648)) (node (lf 9224480056519836713138) (lf 8117333085738890510356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 900815593925050414) (lf 13892706443) (lf 13892706443)) (node (lf 16376103060) (lf 7379562422871689527354) (lf 16376103060) (lf 16376103060)) (node (lf 598041) (lf 1062972120894373958) (lf 598041) (lf 598041)) (node (lf 68726792364093) (lf 108856349229092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 9297843639466133225488) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 9150548944137946316878) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 882780298319167496) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 909820588183715882) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 7600878297068635340824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 110514274869385) (lf 1004423672578670604) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 7231889365801174908940) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 8560181066288524214332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4093992973) (lf 8043744272225569259548) (lf 4093992973) (lf 4093992973)) (node (lf 7852433491) (lf 1062972119015325738) (lf 7852433491) (lf 7852433491)) (node (lf 16980549861) (lf 7453367392674450538516) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 927843788759089210) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1116994970223018042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 1062970471157170268) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 990899676335603748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 87971199090824) (lf 7084387473004291375120) (lf 87971199090824) (lf 87971199090824)) (node (lf 12953559201) (lf 9150666042126304673878) (lf 12953559201) (lf 12953559201)) (node (lf 15906676933) (lf 9002893888271801679880) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 8707746001783609655338) (lf 3408145) (lf 3408145))) (node (node (lf 1237135) (lf 9150449835259330035736) (lf 1237135) (lf 1237135)) (node (lf 14698537163) (lf 1004410478975811604) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 945832893065134092) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 8707854102468317904964) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 12953329817) (lf 9150548914451132366872) (lf 12953329817) (lf 12953329817)) (node (lf 1941725) (lf 12818251812) (lf 1941725) (lf 1941725)) (node (lf 132507192107241) (lf 8560199054298754662412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722763) (lf 734172511369134104) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 963865983540953134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667603) (lf 134155384815672) (lf 7986667603) (lf 7986667603)) (node (lf 113643749955258445950943288) (lf 882796790993436708) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 1117002666804314179) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 1135012667535818816) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944732) (lf 666607515399782408) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 7231889380094826070054) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 1134986279256752144) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026930679425286276) (lf 891817738707189768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 8559955859918876213260) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 882808885621522488) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9150404801462079504412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 129749620351012) (lf 16040714439) (lf 16040714439)) (node (lf 8255332435) (lf 945837291111481364) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 837759151358033948) (lf 10537279629) (lf 10537279629)) (node (lf 12550824083) (lf 9150449851752004452406) (lf 12550824083) (lf 12550824083)) (node (lf 712777) (lf 1044942878508122180) (lf 712777) (lf 712777)) (node (lf 16980598971) (lf 1098971775351734308) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312389) (lf 1080983768276009050) (lf 10537312389) (lf 10537312389)) (node (lf 8389140541) (lf 9150548940839411433544) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 7231871349203642138632) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 8707854085975643488294) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638229) (lf 8855139800492854706200) (lf 103914654638229) (lf 103914654638229)) (node (lf 4899528773) (lf 105012756152332) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 6272640659568023879692) (lf 16712016073) (lf 16712016073)) (node (lf 3309875) (lf 990907372917112888) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 900805693018800156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63228026183699) (lf 1004423674323501094) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434676557187077582389332) (lf 846758097833099284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 981880387217866798) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 8855301948771138011194) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1044957722653294666) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 127550328602660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3825410071) (lf 702640712344371216) (lf 3825410071) (lf 3825410071)) (node (lf 516155) (lf 981902372551442516) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 7231970428395444469768) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1062942977796014122) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 7084387477402337886232) (lf 270351) (lf 270351)) (node (lf 15638012101) (lf 1062954524816015372) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 8707628891700623392780) (lf 7584194661) (lf 7584194661)) (node (lf 3473729) (lf 8707908141265799938108) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10268778631) (lf 3383707) (lf 10268778631) (lf 10268778631)) (node (lf 7315365925) (lf 9150566931048665137180) (lf 7315365925) (lf 7315365925)) (node (lf 51132995624981) (lf 1004411580500721714) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 8707745989688981749780) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 1080966176089964602) (lf 1319057) (lf 1319057)) (node (lf 66524816023577) (lf 9150666026733141884986) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 1062977070374420584) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 1044943972181000228) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107127827) (lf 9297996761853464100880) (lf 6107127827) (lf 6107127827)) (node (lf 565315) (lf 9298276037806919712880) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 8707809033486695284744) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 8560199070791429079082) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627507527822) (lf 7896107267041817853976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698504331) (lf 945860935041040404) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 1098955282677432332) (lf 7449731119) (lf 7449731119)) (node (lf 3195211) (lf 9003074065242245660740) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 8560280157574954451026) (lf 286725)) (node (lf 270365) (lf 7896134288639582126104) (lf 270365) (lf 270365)) (node (lf 1663173) (lf 1044957719029415956) (lf 1663173) (lf 1663173)) (node (lf 16040911055) (lf 8707709956493916209164) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268844169) (lf 734172510832263184) (lf 10268844169) (lf 10268844169)) (node (lf 1433647) (lf 819750795330633774) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 107764957872184) (lf 7852499029) (lf 7852499029)) (node (lf 16577880279) (lf 8707809040083765051412) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422773267) (lf 105564055699520) (lf 3422773267) (lf 3422773267)) (node (lf 1405189058732695576) (lf 8855337980866691924032) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 51133398294557) (lf 6272523563778688778248) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872510601273245884) (lf 1062964968028782628) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550643867) (lf 9298023783451228373008) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 860264503768612872) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 9003056017858387312648) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 7231970451485188653106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 9150666008041444212760) (lf 319523) (lf 319523)) (node (lf 15906414733) (lf 122608700391460) (lf 15906414733) (lf 15906414733)) (node (lf 16175177961) (lf 8560280119092047478796) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624270987) (lf 927831143637172248) (lf 13624270987) (lf 13624270987)) (node (lf 1581201) (lf 9150666020136072118318) (lf 1581201) (lf 1581201)) (node (lf 47834326425623) (lf 1004423675799896124) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477940) (lf 1062940778772611108) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 83418980732527781374738436) (lf 117653516222499) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 9298239982621621616704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761889) (lf 765686706262540296) (lf 761889) (lf 761889)) (node (lf 2023647) (lf 1062940778772758566) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 9298140877041540218896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 1004423672310235144) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 801717702841630732) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260711) (lf 1098981670956531768) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 9150422815860589019164) (lf 12282290311) (lf 12282290311)) (node (lf 1974479) (lf 860280998456541222) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 6936723450620822208532) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 981874339434151964) (lf 3154255887) (lf 3154255887)) (node (lf 16443220147) (lf 9150512902146787754038) (lf 16443220147) (lf 16443220147)) (node (lf 696393) (lf 1099000917779185732) (lf 696393) (lf 696393)) (node (lf 16846119099) (lf 945853783786012708) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 6715299469142098378768) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472891) (lf 9298239987019668127816) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 7305676339897124077576) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 6936777505910978658346) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386137229) (lf 7379481339386699038744) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 891817738975625228) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266891) (lf 7305658327697637818380) (lf 8255266891) (lf 8255266891)) (node (lf 3309881) (lf 1098999263142838328) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 9298059818845317169180) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970954113218) (lf 860290894329774122) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250566740) (lf 1062930883168108564) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1224996691971784716) (lf 864791194952532022) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 100617327796375) (lf 9150485882748046737466) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 1004423677276291154) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 909830483788398628) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84122774184073) (lf 8855220860888101011472) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 1117012562409111636) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 9002857859474782650376) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 7748479281151949111338) (lf 3260681) (lf 3260681))) (node (node (lf 1319055) (lf 9150422813661565763608) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 860280997248581652) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 8560090967907697573900) (lf 16980484331) (lf 16980484331)) (node (lf 3195205) (lf 9002902928456405270596) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 9003056058540317540434) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 963853888913047576) (lf 4362346513) (lf 4362346513)) (node (lf 13624713357) (lf 1099000914557960212) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 8117450174931155845132) (lf 1974385) (lf 1974385))) (node (node (lf 7379382255801213173892) (lf 864780748316999696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 864786791604420654) (lf 11745452199) (lf 11745452199)) (node (lf 7852433429) (lf 122609640030264) (lf 7852433429) (lf 7852433429)) (node (lf 16577650871) (lf 8707908119275567382548) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 1135012670153392192) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 8043708263219759530048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 7305541231908302716936) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 1098999263142838308) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 9150485859658302554128) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910847266882) (lf 122604673597448) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040911015) (lf 6272559594774731063308) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 7305793456577180106802) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 783712102706954268) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 122609103093796) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974505) (lf 9003056020057410568204) (lf 1974505) (lf 1974505))) (node (node (lf 7453250302387237781643) (lf 963877532842246168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 837769591886659638) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1099000917242314812) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 882798990016725028) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046451145187332) (lf 119857706909780) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4362575931) (lf 963880277192114248) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 882780298319003656) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 8707709970787567370278) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 6715317487938654404632) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 860268902083624972) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016103) (lf 891789696731217932) (lf 16712016103) (lf 16712016103)) (node (lf 3391789) (lf 1044942872669356088) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 1368201) (lf 864776895999770652) (lf 1368201) (lf 1368201)) (node (lf 16174932113) (lf 860290894061338662) (lf 16174932113) (lf 16174932113)) (node (lf 16846315731) (lf 765693304271880212) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 819750800632234030) (lf 5301985295) (lf 5301985295)) (node (lf 16376103090) (lf 1135007169977679926) (lf 16376103090) (lf 16376103090)) (node (lf 5704851481) (lf 1004423676470984774) (lf 5704851481) (lf 5704851481)) (node (lf 68727329366109) (lf 1098976173398310948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 8043465042451602014224) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 1080977167783460942) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 7231925392399170682888) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 846770192461004842) (lf 17248952513) (lf 17248952513))) (node (node (lf 6936696433977169445004) (lf 9150368770466037219352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047028745) (lf 945860934504169484) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 9002758782482003574796) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 8560172059089269456956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 4093992997) (lf 1080949679992766492) (lf 4093992997) (lf 4093992997)) (node (lf 8929206034056095482002) (lf 990896932791222314) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 8560136008302017871892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187983) (lf 1135007172595253302) (lf 1187983) (lf 1187983)) (node (lf 1107989974220161190) (lf 963872580610719802) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733439131) (lf 1098993770618060882) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 1098981670956531748) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87971199107220) (lf 7379517363785671557136) (lf 87971199107220) (lf 87971199107220)) (node (lf 11806492703664705601592) (lf 1135043453861691476) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443580645) (lf 8117450172732132589576) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 7305793452179133595690) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 864774696976515096) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 860290892853379092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 882782497342423052) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 8707809066472044118084) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 9003074078436385194076) (lf 1335429)) (node (lf 10805813393) (lf 1134990677303263256) (lf 10805813393) (lf 10805813393)) (node (lf 1810629) (lf 122606955348004) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723052) (lf 8560181039900245147660) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033287691) (lf 981874338628845584) (lf 5033287691) (lf 5033287691)) (node (lf 16040452263) (lf 9150485876150976970798) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 129755190755384) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 801731996492808228) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 963880284506996808) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 981890277923520576) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 9002641686692668473352) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 6567806593440074252326) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 981863889644453904) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 122604673761288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 7231790286609372577804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 8707908135768241799218) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 7084369465202851627036) (lf 30239724199943) (lf 30239724199943)) (node (lf 1504262753983447054) (lf 122610311200804) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7852679219) (lf 81367618846740) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 1134996726496591896) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550856883) (lf 7600923349557583544374) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553853078) (lf 1004418178778546244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 990885382684229668) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321931657349) (lf 138546787287075) (lf 86321931657349) (lf 86321931657349)) (node (lf 8389107771) (lf 1135017065582329928) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 1062924286098178056) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 8707755006783841157158) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 702645110390882328) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466154191170060422) (lf 1004393985764278284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 1044912086343516172) (lf 15638241481) (lf 15638241481)) (node (lf 3506479) (lf 1062958370958917688) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 15570616456) (lf 9150449837458353291292) (lf 15570616456) (lf 15570616456)) (node (lf 47834460741651) (lf 1004413778718703654) (lf 47834460741651) (lf 47834460741651)) (node (lf 2007157) (lf 8560054943508725055508) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 927837191689322542) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 7600923351756606799930) (lf 1499191) (lf 1499191)) (node (lf 991257) (lf 1099000917913403462) (lf 991257) (lf 991257)) (node (lf 114852675792889672658419804) (lf 111055640920100) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7896026202252887867526) (lf 6420169578360718196752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1135012671898730652) (lf 8855419053356566134862) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 891787497708126216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 945849385739550762) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 819738700702728216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638012103) (lf 1044912086343737356) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 7305676342096147333132) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 8707773033276978577468) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143286557491204) (lf 3506557) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7315365931) (lf 8855401011470265925660) (lf 7315365931) (lf 7315365931)) (node (lf 5704933397) (lf 1004406082942500914) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982863588) (lf 7748515297854340235284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805715085) (lf 102265520816186) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558553) (lf 1135009369000935482) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 1062972122370768988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 1044942872669356068) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269787) (lf 7379535378184181071888) (lf 1269787) (lf 1269787)) (node (lf 17248559293) (lf 9298239994716249522262) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 9002893906963499352106) (lf 3457297) (lf 3457297))) (node (node (lf 1564823) (lf 9298023787849274884120) (lf 1564823) (lf 1564823)) (node (lf 15772278987) (lf 891817739512496148) (lf 15772278987) (lf 15772278987)) (node (lf 7584211023) (lf 990868890009927692) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 9003002007648207601732) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3178845) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 9298122867041077215256) (lf 12953329809) (lf 12953329809)) (node (lf 1810573) (lf 14965735460) (lf 1810573) (lf 1810573)) (node (lf 16175194349) (lf 8117513225325939146764) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403029131) (lf 783715955561054232) (lf 10403029131) (lf 10403029131)) (node (lf 1581231) (lf 981880382318870574) (lf 1581231) (lf 1581231)) (node (lf 5839151127) (lf 882810542942093372) (lf 5839151127) (lf 5839151127)) (node (lf 136905775554793) (lf 891803990382395428) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 113260637093966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 8855401031261475225664) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 6936642379230459625480) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 8707628905994274553894) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 8855401004873196158992) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1004411577682149384) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 8707529812508821061644) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 891816085010481208) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 7084387479601361141788) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165199) (lf 129755190755364) (lf 13893165199) (lf 13893165199)) (node (lf 8255332403) (lf 990873288056274964) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 864780749122306076) (lf 10537246853) (lf 10537246853)) (node (lf 16308986035) (lf 9298023804341949300790) (lf 16308986035) (lf 16308986035)) (node (lf 991319) (lf 1044957722250641476) (lf 991319) (lf 991319)) (node (lf 16846315739) (lf 97860293378084) (lf 16846315739) (lf 16846315739))) (node (node (lf 702645114753925252) (lf 1135026963804553306) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723839311901) (lf 9298122893429356281928) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 9002758780282980319240) (lf 1990885) (lf 1990885)) (node (lf 1056881) (lf 9003001991155533185062) (lf 1056881) (lf 1056881))) (node (node (lf 121506840682645) (lf 9150287705672744402968) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259987013) (lf 122604942196748) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 6567788564747913576460) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 1062964968028782648) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 7896107269240841109532) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 1044957720237375526) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681444) (lf 882786895388934164) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 9150449853951027707962) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1062960575552520266) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 129749620293668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759285257) (lf 9150287701274697891856) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 1080981565829988436) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 7305757404690416893960) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 1098971775351849002) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 7379535382582227583000) (lf 221199) (lf 221199)) (node (lf 13490495625) (lf 1098983321835044876) (lf 13490495625) (lf 13490495625)) (node (lf 8389533805) (lf 9002776796880513089548) (lf 8389533805) (lf 8389533805)) (node (lf 3506497) (lf 9003074060844199149628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110511187370119) (lf 3473791) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315169293) (lf 9298140883638609985564) (lf 7315169293) (lf 7315169293)) (node (lf 64327135158341) (lf 1004413779524010034) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 9002893894868871446548) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 1116994973108994106) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331224) (lf 7600959383852160712768) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6241869909) (lf 1099005865245966440) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131196) (lf 1062958370958917668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959644171) (lf 7379562399781945344016) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 122606687084582) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 9002956938666584981512) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 8707809052178392956970) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 8855337958876459368472) (lf 1318945) (lf 1318945)) (node (lf 15772246155) (lf 1004418175557320724) (lf 15772246155) (lf 15772246155)) (node (lf 16175194347) (lf 7231970430594467725324) (lf 16175194347) (lf 16175194347)) (node (lf 3244363) (lf 8707854103567829532742) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p33990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203e436880e8e2321fc388483d91061c4241dc8810e2120e643d87108a7320e429c4837906e14e241ac8350a7120ce41985388f2f20f429c4795907614e20f0c79503c11e4e3c981e08f1f1e5c0f0475d8f1e0782007c75d001d1d4e3a9800e861b0d74186430f86ba0c3a188c35d06210fb61c083ec87e30e041f844638706118a810c48d204144ae117912aa11f0d94847439d870a0e72874c36321d1432e29090caa20708bc88150eb86ca43aa87ec38b21f944d610890b4a1131d0c84450ad8ca642b2833c37d20cd41ce0309072a0fb0dfc83e429d86d20a72221c52308850996117826484d308bc1344267845e099a279c51f09e510161c4840485df0d9c17742f386ce0bca17ac36705e9119e1c5846686570d94195432586ca0c92191c36506450936116824c84d708bc1355033814a40ca237c38b08dd11a61c58468876f0e1c1db44b98a4212e225bc521096d12d629084b485db0d9c17642f186ce0bc2161c231058509b6117826c87730e1c1dc43b5870e0ed21d8c38707610ece1c383b288db0e2c23644b18a4212c2259c52109650dee1b1837a89f7147c27d44f78a3e13da27ac51f09e913e628f84f8a24b0e1c89250f7871643da86ec22f21b9418e2909062a0d70d9c835511d856642cc09647918f220782726d11d1c9a123479a486980720e523dfc8690f7d44ce03181fca26344b4331512f8cc60e54896c7ed10c544ae14880a504d144a63c18862a24f164c2c586a48bd317942f4855680bf017c03583e4a24b01ac2ca83b8a247035c0698024872b0df41ca512186ce1a140a482f0a23f11d4247848b1ced11ae1c5846aa23b123c2458e48a237052c883511989063faa88bc2071062069c3c6c7e30f19423e35e8324834b02d484781a4a22b0984192439d80820e72889c36702920bb2888c28f04cd443e73f84771fe144367468ff70902402a885c7150e3a1bf2884c37d007204ac85f839488d7194c2354a47a1e2295c1978a46a20f148434583a9096d11ae08e846aa20b27d419789e6a2070e242eb8556a203010c82e432786ca0c9a87fd0f3042a07b40e950fd822611b287dcc3708e230ca87cc2c3004a097c0c78328a1ef147c2908466a1eb164c2c7872e856708ac15950f3842a05aa878c33506762b7a877ca7115ea0cc458d50ed8716044c23550eb8d7a0c9a0ecc74703b143a63a4837aa1cf0e2c23550e58afa01442d3807721c7211c3b4c8250ed141561b1821d06a20dea3d8c6190ebf41543d8463b818e0a322c0c5810c760b8429c823f0ebe20f2194c365065143861b286bd0651437e0c381d4a1bb175c056826aa1b715742d350d98c1218142ab439186fa0e4286bd02d07c943564df80b512a5434e0b281611b2543461e6855d0729433e6a081611c9d433638e87130d55432e0a584b4a19300d486250c783c607b40b650c58ac60e5a3f6c8250fd9430e0f181ed02e51e0e41287828c5b18b4310872ea1830df40ce9067210242fe3f787858faa1e126bdcd7b1b0611fc6b746c98a8a151c36450bd8e921c0a85dc5f906c2031c14550b990e621d442950b78bf2177c30b50b58e7e14a2859c7bb0ef942c684887450e5d42be0b281611cbd1eee43687ba82eb05d42b485651ff905d677c85611df505c60b881e502e942b608e846ea1571d8c3f3508986b64222854c02f0725429e25d84c1142d4296290903d004a060c0fe50a38fae428643e87b0a13f14a40d2909d90521e1e43a8786a137087484cc14b02e5425e39f85f7086e425630c9093a0aa201a848c6b90d6e155a847c1df01cd42361099089211714a43ef882d905e20b2844c21306e5421e02187a5004942160a4821d02e5420e1b286c503b317fc39741d783ae078c0ec5081892e0404096507f8abe08ca83ec58300b20e9283dc07520f31e6c3b1c86f0ec51ab635e872e8d531ab438a86a8a0ef1d1c37e50758df60d5a839c5410a760f641da5071842a05ba837c0c1035e06ec0fe484b90ce212a836c1c101e203023acc75910c21992835c68f02aa0bc23fdc7fb10da1f92834c16902ce07f2833c5670072125c1cb50658906040c09650638d1e055425a50618f3e1e064278780a0bf1a7c350872ea0bb0284060505381420a3c13447a5821e04340fe40078afe001c2d390530f49416e291860b0885416613b8eb68e0f3acc13b8ee68e0b1c1438987068f5705240b5475f8ebe1eaa82bc7a90fef20943fb505590fa21423f8c86d0ff51d563aa87f0800f001c000857f0479414e436883e8f5b21b43d650518fe61ff2420c14b03f91f263af87c890271d6440947578eae2102827c5a70a6a19723f9c7570fe541363ff88671021412e1c2839ca09300bc0168029004e41246d68db7070a0f741ce48038e6618623adc75b100541266d685711b6d411e43687a4a08b1e9443687c0a08715fc2d3504181d640fe415877790ae1dda81ec14f02a6009281dc151029a009281cc147028a009281bc0c701d140d63e5887d10e10dc61ad837081c302d40705033845a0a6413250318996132425d8a1ca05f266c25f8994a05b0edc22283b8a05707940f681d4a053079c0f781d4a04f124423c8fc0a04b1c6c3898187064d408e031806703f9408623984851d09407e1be848d0721407680d901d005200b46c5501da03634640198d02a03700ac01880371a09) (ReplayFast.packedGroup 6 0x46ea931c6b30db946fe06791bea4c302f410b81d4a4bf00b42b4925d80ee496e83c8232a4b3013c017807721560e4292bd14b06e5495639a85010a51476e10891daa4a70d0412d919ea4a3143c0d4524f8cae0b4a926d03b004a0ae4178524b8bee185a843c0a1045e421a33dc2fb02860b9633d82e4a49349247e486992031492634a869b1f9548de91b8a15098e280291fd23d247d491e26a84d3137d48f626a923ca48b177c37052438a022702920c6b1218948fe91f8b3d09ae27f291fc4bf0982280291ec4d3097a287291dc11b022e07f291cc4d509962cd291bc4d3099227ea57cc6b30d622be291ac1870692073a919c365030e07f2918c18706510fee0c483fb09f148be10c90e8a45b090414e514984261f5c8a4512da25a1972915c18522a703548a9522984b6459a913c5bf04ad4896188922306e11ad6109825b065e1ad40c091490622488e3e687d8a3d747ac1c952218ba209a2851d0a30515487e1099148a32314548c8521d830e43aa90dd1fd032645a419451b5907246d290cc0c9040646968d2903fa07e039a8ebc73f0422475a90bc81308c5472e8e580e6a42b00f4060510fa21e068a909c5d504d5484610391a4a41f1ac436e520d807e023a905c14d05d944de063913711014826404882aa40f216430b520582aa12da901c14b096d4806285914ca18b1cd486251ff84b642ea8fec3fd23f7064427c51d18bee1dcc3bc880710b247428fcc7330406177c8fbc0b521192bee35986b115f51e363c681a8a29b177c8a651f5808603028f9c2af05e147c60f784f8a3df1d5c41a475b886e10d42be875b07e147b63b887eea3d7169c8f4c7570fcd479e3918702a37b0d948de51e5807e42a401251e3867647728f0c591076d455635d9154a3bf1e1c0d4516984d209942eb9168a3bb0dc40d4878b0fbd476e06480e6a3b3460c1ca51d78bee032484651d58ebe185a8e9c183030a00928e8c437078618628e7c18903a9473632390eca3971ddc3c951c9900e46d642886168f7317e4063880d100e1dec3dc88512369471e2fc80c7104e20ac850877710aa46d685d91b501cd471638a871d0e05470e39b833322dd4706343872ea37f17f421a51bd8d820c9c8ddc64d0e5d46e62fe828aa36f086486f51b584f2185a8d9c5a723631d5c3cd475b8eb61e528d7c6c5065146b606385f92119457619f915ca35744bc07351a9818e039a8d3c7250539469628791a38e6a14a28d0c33f22ed467e0bc86b3062146762e88266a33715dc82548418a4221028ccc737232f0dc436e88610fb1465609b81310049464e12d8310a3231aec8c7c18922a94636109908aa317084c196908aa31317e48b65187816a46028b6c74122d9461611991838f461fba8c0c0c704b6039c85d917fa1421dca8bec0cf086d45ee2ef908ca2f3143c84e5177840a143c84551758d8e13ea84ec207016a44d484e882b03be1ddc07351458bee45128b9c0c9086e0f1c30c5171818e45be1b8914b01cd45b68a8916ba27e185a8b4c19309f11e463c387908f1b1e3443c516783021ad4188516583521e2407342c185820bb28b1c14905e5458612c828aa18b4314294515fa2960dc28aec73706e1456e0c484f8a2b317dc21a51578b2a0eda8aac3f509f14276103909ca2a70fe4057514d8e66453489a513d8d6622042fc825b10a242843e5913d05151c2e1fa861b83261b1c27c46158c361c2c30a5151840a453a8a6c8291056218442a914ca29f1d041b8514d8dba1c3430b514b8ef21f7a8a4c74306e1451e05883e70855427689a909d0351422e3a1908b06e145160648434a287215430c514182f206a21d0c5f7074210da89fc7e110b544f60ef8310a27714a489cc82d10b144de84080e8a25f201c3b951158bfa0a32888d0810c31443e07587898eee1e2287cc8130fd5439635884eaa1a307d40b950c58dba218441450c1a26a40fc07450b7817a0742854c05b00ba07f2820d0412269427e0f0883aa11b039c30b90818ef6216a83fc567225d41be06480e8a0db08c487c41a584060692829c04320dd413e2ad904e8b03089c2c0502d878e439280fc207213d220e88f910e91031ccc85b487f86b64232070c20301c121f61b4911490f700bc86841d98d72076243ac22d222118ee1b0863a90e70df4862486f86fa42a2436c0392181219e112907e90af00f4836482f80724202158c22f20a508ae11582b086e70d6c1b9428b86c20a2a12ec22904b90fce1c083f2904b083c81b43a586fe0e92172c35f05c908fe113823e8477089c11d423d844e08f211cc22704710a361b0828c87df0e041f74233844a08ca15ac22b05690dbe1ad836e86db0d6c1b6481b870e40b21c9c37d07251f8e01c901e871f0df41c7439786fa0e5a230c38308c10e8e1bf83a288bf0e0c22f478f8fc61e3a3f0c7e30fc11f4e3f187d28f731f8c3dc477b8fc61dea0f0c82f03c11e2e417878a901720bc40547d5905e206a3bcc82f0ef1003e3ea800e8f471f543d147718faa1dc23b5c7d50ed52056412881490ab215c42a480990ae20223dac8570f69218643a88728f9b21d43e647af90ea1eba41cc87d10711d7643e875c900f21f440347cb90fa1f2a427c84f10c1208e4278822902f213c40b47c5909e1f12410c86710411ffe43387fe8f8721bc3e1483390da20ca3a9c86d0ea5)) (q (ReplayFast.packedGroup 6 0x30544318be1058a09dc6104863a53a30c423f863517fa218c33286cb06ca0d8c36886cf1842327e9578c3498d70f5c2df4c0597fa218a5d1c15f17452fbe823823c97470f348844531971214c42b38c248a632e2494e836506ce3094621864905860b2407f8c3117c2120401c855d0ac614bc2988b9d044e0d941b386490586006c61c8bb3187e307497b8c1525521df4407846109321054616809b0ea6013c02c8b8d185216241ed83b697132e242b585690aca2f0c6628cc1058e4bdc96d4b9988ee4aa25c4cb9918d62e245d18bef091a4bea5fec7ed20cd2fbe6028bfd17de327c13e8c0897fb4a741638bfd0076303423f9184974731ac5d180f9175d2e8e5ce92fd01be2e6401d8b89253a08cc3d0876919de4bfc97d848101e62e8a981c36706c64c0617d82fd15714bfe5ce803b01be08cc3d0876919de2f6412a8b86a5fb03e45de4cbd8b1232d2312c56d0c492e666358b89197a2f0c5f9929901be00dc5ce8c8704661e843b48cef01e62e62677c04f02be01c264fc36906c6189c1564c6ba5ae15341628cef1786327c963826f18d54ace9598864a58f0d941b492c699df4a741648cef25f700ec8c24cef891611cc6774cb58c5e16fa628c04f00ed2e2665a803b17120b24433879b0eae2e742bf859907923142668c6970cc52e2665a929d19a22ff45d78b8908f2107c6004b8980760df497d8b8910f7324c43d52fb80762e742bf83c9072a1f9c3ab92fd0b494ae601d88670f421fb495c4cd1996a00ec43387a10fda334424b92b987920e52668c03b10ce1e843f6878306fa4a741b2836719a22f3c5ef81030902192443d839502560b0c5c383bb02b2339600a801b24e5334601d88670f421fb494e8cd1072e124c20f8ce499a31e843f68481072d32d65e18cb510ce00dc5f99295058a4b6a65acbc306d20d8c3d0879b0f061d5c95c8b99196a183c97d4cb5a53a32d45ce857f06ca0d9c2d285a30776334466282c90c922fcc1618037003e006c081803d01e6023c0ac8125032e485297ec60f06d20d8c97dc0f305594bde1b283690ba24b1a95cc06f25714b1607c927aa573166493ecb9d046a095a668c697190d31ce04984df07e12ed61e392ce973b2e7493e8bb525be334495c827104fe106463952b9976a4b7c93e8bb904e610645ee4cd188362e765da8b9d19a24bdc5da92df24fa09c49624cd1a4fa2e745da92df25d64ae42af92fd19a14bae5e1827118d5460e34d85a6973b2ed41278b9c9927460c4334b9da5d64bec5da927d2572157c6498b9d07264bf63f787a325d649f443392b8a5f72ed496f927d25f331ac139842119814bde1278b86a5d72ed4127927d005a00cc01d8b9908362e1a95cd2b925ee4bac2108cfaa5d749f495c8bb504e64baa97bd2b917b249f495c8bb504e24bae96f8c70a5b3024c1f74cd1a4fa00b46688392a4fb2ed412792d924fa2e340148bb2a5b34b6493e92eb25ed4bd697a802f00522f0a97acb99006a2e1a93ed2f524fa4bde20d8c2497972ee49608bcaa5eb4bd45d98c3f25ee09e460a52f7a5be2ed297ad27d08323092979c011209549f695c8c390aba2ed4649824f173a0e4c3f387571852307434d927c99a34ae45da8c93079a0f0466852f18c8e439a92fc16524bd4bbe11992eda3060e4a975c03b005e2e32974c6470aad2ad655a82fb16114b9e2a6826ca5cb040408192e398324a7461852e1a1560e52312c6250b7d2e761df83cd17394b7e1b2836706d230461338c1104c9314662890daa5bb0b5496b82cea5b731ac1378c9ea5b3093c5da52d786ca0d9c96ac11105854b4e934875f0c754b462408497092630c46218c350c8e15cc37a8676a59700ec9658232a59f014403b52cd806e057c92e51b1a362168a965c79b0eae49f28ecd1d904654b26028815f00ed4b1e050826ca58b093c5c952c38c1e316a960c36506d2175c056826ca57f13142d351efa3de169a95ed1b10b494aee2e28832a57309445da4ccd8b920fba5fbcbc717ee06746664c9b8ab6326a8d9c55f2366219a945c0cf03c1251e4a382f9129133fe080928a993718dc9514c9386ce0da4630c59500d60932628cc510d361a6467f4c5199261a5464d4c47806e057c9454c118a8a00641264bb598224ae45da8c4718a209fc20c8c60a573311c20d8c50a56f0da41b1862b18b703e41564c47988e316c2428c11256b00ec2b59185a30a0e5a959c7a304654ac60b28076a527126c5b0527180c20eda627c09b0b920fc2623cc1106ca0d8c9499271189e311c139827118c22ed437d92af839a0d5a956c57725570f7c1ce52a982c604aa953c1cd06ca0d8c952c6f906ad4a8e34a848f0cc54a863cf884f0cbd49c66089295252249c294fc6470ced4a761b283672537047432982c2a527304413e826f25252aee59282fb15754a661b48363252f18bc156529586ca0da4946529398c2311c948c36506d24672894c12b2252198a947c3c907254a360508264a51704ac8308866a5130f1c2be805107494a1e2bb839ca50b02340b95283806e4a06095927fa0c208ca93ec3bf0afa436a93dc36906c60ab293cc589076d49de320810b08c149d612a86aaa4e703ec047527198c209fc5da526d87c249b2937c6370cc549b62b8839ca4d7191c87e52698bf2185a933c74122df083c8b75265807600dc72951bb8ca2) (ReplayFast.packedGroup 6 0x1fac83384a48b8f040c2e380310a3e049c88e819719521bec28e50978b8e148428f846901fe108c0958cbf0f021fac83345c7892e12962118cbe87db33f41f68035083232fa1f6d32d08324c8c6808cbf0922159c1cb87e5101e1fc43b88cdd012618d426f8c7307da118c2e381090ee2337426f8d01197e12441f58b850a3e129425e8b30894b147c228845316ca265c39f82110192129484b532da1924c62995d2ff180d321e64387eea653147c539850316d14c9e28f8523080b02b42eb8404a3730f448dc44a78df21472252c4a7094a10c4217909ea64b006406053198e321c9c3559318a6474bfc67440cd882e32fa065c0cb019a1d4a98cc3eb0a4240c498c532190c21b62988c51f26214c76290851f25ed4c6625f8a14a6270bc417982bb144b09242ab49bb9376140c2878a24a623284428189b6a373126c6694a75819e46e2495c5eb08a90fae1f5892b14e943260fc81eb02dd29d667987210e32148428f931709fe14345b98a752192106c2108cbf0e064c440e38c06a193148467984ff0a3e143453a81eb03e6074497f847119d124ae1f58417262632fa1f5c92b07d632fc20b892b8a3e14845ae87210e3207ac0f98cf3262e140c5b98a6b0ee2337426f8ce921ee4bfc32381d108421bf23b8c40d08164c645ed43eb87d6102466e43eb89fa147c2908b5d0a462d2c49583eb263a2d7c2fb841d083e33f45ed90c9006a1fbc3b8930b0e7e02dc98fc20726134c24294531d8a4213f420e841f19fa2f6c140918d05522c5298dd18d16294c4e9899311180d4c4e97f9312a6334c1c67e53178a42147c280850b16b92dce290851f16c613fc5b94c3b807630ea98ad0bf024d428e06785fd21454c4e2398ce8a623125c2408d01261f4bf4674530d8e8217dc1079143a2860dca985c73f226a4c2689c8618a60f09fc61d5143a2861f72982c52300ee01c41dd80df08a94c0e5e892ff8a42147c97d52fd8c8e43da97dc11308d14bde1c590aca5b72f248928bb6a5af01841d952d194e64b1e2808a6ca5831b1c0c98328a32f1cdc3589196a56f18fc35982b4a2af01ac8ab5243869643aa4ddd24313754abe3a586aa8d5b1d1c35645a5a3d21692951c55b254508f602c823ca55309c46a552a78a6e118a952c589076949fe18990dc8cbb1a5432e51dd88c2002c1d251c3862609aa88ec19b20c943e634a85a0a16715fc027823ca0eb024c662c5c307dd32e635e86fe993f15f41e385a6990f1e140954c79806600b46864c5ba1f20e5a556caad05962f02600c7430a512fce2b5803b04652ac65588c0117e530662b4863704660acc3dd879897e72f0c2988c7918b62fcc1b28363091e12246628c191971316e5f98b9d03ee07a41b38c8702de0b6462d4c01956204142988b9d03ee07a41b38c0117762ebc5de82d902de123462dc16313ad30363ae87d698034ad424292b5091a3004953848b181930b610291dc983307349524b8986d20d8c3178c5a957b15ac95c4ab9a4fe04b2559c10b0c82118a558c53105992ab6137827d17724a445ee486b85b20c0a431c16100ed197e01d856b04661e843f6848d072d0d663f0886a86171cf41b941058a6230940828c1c812b218c0964053844e0254029800e820b2ecc082830b06b20d941b1865f17c2124c64f465f86ca0d8c0e3835686170d6460c8b9d05b20d941b3836318424a5460a830b155a0cf4559435986b230645ce82d906ca0d9c1b1865f18420b341678ab90ce230c45588abd08f20cc461a81c914792ae66108c1906ca0d9c16682cf0ce22ac45c4830b25ee305232fc6cb185a30c41aa865f05962ae232fc35918322e7416c8c4305a2159c31b865f0086044c432813f0f9205641814c2d88fe11e462186f918690d6655c835918322e7416c8c2d0916310a616cb8908e630c2602c53d17fb153433b4b89987e1c8c38d81f10226191c236841f186a13e49608c1517120b2c3814b8986ca0d9c1658c210daa0c2c5594ab997c2125c2498c43186a2ae437c82cc95730d941b192af05990d66349835925a22f821acc36506c60d646218491186a072483a82ce86b30d64618847925510d662b986470cee1bd42428c34820b30645ce82d91766041429785630ace30fc1ac8c42955f42cc1594359a5ee30541b2836306b20c2c61086f706ae0b2c0cb8be1020200e488e435986ca0d9c557410598322e7416c8bb306ca0d9c1b18b8917c204140ac8ab9155e0bf45668359059619c46108333159d0d6660c8b9d05b2010c62182cf0c6e198c0e3885d027e1eec07f82b2820b2e7416c8bb317fa041c08280f906b20d9c1b48363150e2ae44b880c7041e472a5fecbe1176603e45ce82d906ca0d9c1b4836317fa310c31b82b30f7621743328a8712e22ae455780c7041e470a5fec36506ce0d8c55c89d7155e0b2c09c8c21066228ea5c4cc19020200e40b1812b10c71e043f583968a632e245d9853118860b1c95b8c21252a305413b8c3e8a632e2461285311766218c96b8be100720d941b382c301fe4a74618847f0c6a301433190670fde1e1409593031839218e94e8c3108fe18d42a692c7182a218c61f8bfd0852105461a8c2d0136172426f8463209a0fc25fec863187e4a74618847f0c6a00149728be1058a30845fe87eb109e199436992a9885230d25fecc3108fe0e5a431c54d258e))) (q (q (ReplayFast.packedGroup 6 0x115c5fc41a1819606841f4863d08b64bfc38c87270a3e1a8c33d84df08e22d9a33dc7210e32147c678848716ce14045b784190df9116e0d080cb07d218f497f85210a3e19ec678847108b519ee34a805288bb1a5422e463d80a6338c33d86950c7919ee38c87270d4518f667192ff19b211ec02992ff19b218f459a83cf07862e8422b8cc88c7b14841e892931991171e29085230afe15f462b9125199114de29b853323b9149e29085230afe15f4270cc53224a32c21f4c1a10196014c38c87270d460fa46598cc70d2a121c24e84df093f4bfc65b449d8a3e2d9a1f4c72701961c6435181a100a6127434a83e8893b014c39387190d460fa422ec69b1939116e26f84bf16b91166290852318c6449466b43e987d2338c24292ff0a3e33c426f8b6687d300d42ae851f09220e5c3f5884f16ce140433341a1819606840198c36834333e497f8ce70c6a014c084855b19b6024c1c087190a421c9c28f81a119ee170c35184750d2a2d845b3893308b6126c3cb845d001d06860d084191975068622c92ff19ce18d4084855b19b6024c1c0847f072e1f94407883303422acc6408c3704f60b1465341a1a5fe339c1c085210a4612741f48b4a82131484291857f0afa31748928cce8197014c97e87d3021206846738cbb08e6032a22ec45d199d032e02987d30212032c0d08cbb006a157497e8ce701260e5c3f2880f09c22acc24f44e188b24bf46738381093a1384085849e89c3203c97e8ce708c2190424fc2c91901127622d875308ba126c667445d809614842919125076631741ec804f174d11661128c368343068423892fd0867121465b41a1816210ac06592fd0342137c2b98c3304f609c46528c6d0dee18ac1f6c5d10bdd0686058842b0ae6032c04992fd034232dc2ae8035072e1f943f587f110460fc42e083ed0a261b2c1f541a1816207ac0f9851f08660b2c0ea8ca1034229b2219c51f0162032c0f581f30aba00d41cb87e50fe231cc1f68a6d059607521f6c0cb0b9202c421592fd032e068428793290dee308c1f68c6881974bf466c8cdb1966157401a8479072e1f94407845901962acc1648c7e8197336c97e8cd908f2338401a855d072e1f9497e8cd919b613841c18b830a42148c280845d16c624dc5a9845b0196127c24d85270f1e2034219445d8dee328c13d8c2e88b302c42ed842a8213014c2bb804720960eec20c83df07a2114c22881090cf63382084d2fd08b21174238810888bb33b45d28ccb0ab200a4028857d093a1fd422e83a4893b1ffc2e3445d8eca210c95f93048213148428f852309be2d345ae899716ca084406485f70e7e126c5c08cd5086e170c24f849d101a2024639878f0e222004084863d242d1166049838125fa14846738cf7174e333c2ac85c3005201442be849b074a1fe43fa87f30fee1ffc1f88459124e1e5422e800e88b3339c22c8835044a43ea3e9d2fd016207ac0f9851f18062fec0e88bff09be1f4c2388a6c8fa72fec60192fd17fe137c28f81a117e21f4c2878b690dee2066605827f17c51f4e97e877188e22ffa3acc4df156519ee13f8c2e8b8f170c639827f18650fb6019855f04f60fb46508ca7194a328c26f83970fca203c55982c918ed0fb62e885730dee0fae31585ee819b135c29084c116c1014e0668cf307d6301c02985c7197e15dc023904b25fa33a48dc805325fa33a423885c7197e148428f8b5d09be0fb21f5c0530b8e32fc2bb83eb02c24aac5d540cd819a171e02992fd19d211cc2e343a380b2160c1d145c787d61c6429087270982135c3558b6089d71304597420189ae2d52029c053197e1d6410083ed880e3372100c201082e33ca100c3eb09be33a497f8c0702c63252029cd010b8e30ec1f584d700a5015602a875280a7340402986350ace050e898839680a70fb46808567072e1fac42787e50f761fbc1f58b850a42147c674838b215a320c99586370f0a159c1be882f02021994331820102f64adc15a82b30a1213ac19c8143103220743df87d30f1e19ec029919e8eb30fac38c85210e4e147c35184d709822dc21f6c5210a3e317c5ae43eb8ee233741f685c307d632fc3ac8cf3195233a426f847900062f6c680863508c6003400283f10ff621ca5edcca919d21d64679877119ba137c1f58cbf08f20fb40018ab319062f6c1648c068007170c40888130ffe1fac1f8800310e52f6e1f58cbf0eb233cc6548ce908f20fb401c810317b532a63ac8cf307da0fac65f85210a3e0e2c8568c8325fe301c01c849302022f6e64388728eb3107c5ed930707d9171e24b847f2646301a1f5c4170b8e33a41f58d0107da176c3b88cdd0e421c6428f8cf30dfa11ec26f86cf16d1171e97f931903f214840f5851f08d243dc00a853f20960f7c0b643eba61e15dc98c83eb03f207ac24d8cd308ae05b402383d12095115e290852308ad12963ac87ea87db0fb45ed842119f90fb667e877119ba0fb420e8cf3083232fc97e8ce909be11e428f83eb0e321c9c25f86ab16cd115e03083d507650fb63b88cdd012633f468083ed19e6129497f8ce908ae108c65f847f006a159c1cb85c70fc9115e97f8ce907d6115c22d8c5f8a3e1c6439386a3097e2d9a2e3c5230a420fac24d8cd3224a317c113877119ba0e0498c87530096013c1d9808d175512966808c070062425c67485c70f02) (ReplayFast.packedGroup 6 0x22bc2ab420b840a083c10589449023137c3ac8513104220425fdc5f701921f7c3ee8779101621548b980e897f3180c2ab4bcd818e40fc89a4bb7840e1d0c8f1487f8e8621fa5d5c5df0e66185a5d0c0c90bee10da5c8c6490ced2dfe050826a96971c5c38f86fc96731d14351499584320dea43dc5f726150e0e0bd83828c73081c0d34383840e06a202bc057082e015c31c838317aa30dc33dc27f10f50e0e1c1863900ae16644ca8471093613f429081eb03e62ce453581d10242032c33d84df080e2f3259cc5030cf5265631c92fd0b322f44065899502c6323a4cac63903d613f40f9859925fa2f44065812103a22eac0fc816f262119ee290851f093611c45ae46398836015e2cc863903424bfc1c18057073e26542cc80cb0cf60e0a55cc49b24ed265612783e48cf71c9c2cc87190d560f0c290851f0cf61a6c6478bbf0936103420f8b39191a137c648467b8a422cf425d8b348c7318e412780568c732eac1c183c3073e14842cc83e509d604840f581f902da0e0c1cf859907ca2eac1e189fa8a6f00dc55c44e9838e4402273c57308c317445f2442f81420a3c13243a589be4a9c6394057870607e40f585990786015c1d28c53085e04845d58bf9172205b433d442f8196301a1d2c383078603342cc855d074a10bc0d08c13044a2e841bf849b08e60e543f28755101e14dc41986350c82318c1648c4a885f0e942ae805707060f0c2908bab072a1fac427842f18b2126c597442f8a42147c21743a58076304a02bcc0318a615745fd8c5707060f0c290851f00ae2edc20f8c5d090a0e3c3f5884f074a316424d84df16b90e96290851f0b320e2c85692ff25fa312c1d281a080af300c629855d070616645fd8c5707862dfc06685210a3e148c0658031251e2eac3f287eb0eaa203c427805718b210be1c590ad25fa312c1d2cc9b18c5015e081849b16ba2d2c1d2846108a6114427484e7086210bc02b8639132a2d7c108873f213d300e6018c0788362eda601c1f903d607cc2cc80b1019604845d5841718ba07441ef819d172205b40b089b697f74c9c624840d176e09c46094bf980822eac1c183c30e321c9c2cc919b0d462cd434a8c6297572eac5f8cbf1091a123c6634bf188ee2eac97e848d196d2fa63fb87a097572eac97e8417091211dc6734bb180564b225d5c489091e105c67c487b883233da1c1c38308b119ee0b089fa88b31484291867a8707166422c81a107064bfc5f4440f805a219a1c1c38308b216640658b81081e106c270440f88b2103c5d88bab005a21ea2e3c0f922011386290852309c1103e2cc80cb17020684290852325fe2fa42e39125081e32c423c841f199d103e2cc840e8b8f16640d092ff17d2032c5c085c718a611e420f8c5c8b8f10942388c5c88b32ec45d5802d0abe058422c8cff0b8e4c745f4810325012fae2af8c4700164b3222cc48f08ee11625d8ca1d17612f9637b85ee9733071c8fa4a1d87b22a0a432c037046521760818b988e23120c33145c78a42148c5f5445988b24bf45f445278ec61dfa207c0cb08362e02084c7e91096178a066c57d0afe166450e80cb17022fc45f480cd08e211cc08484250a4d03362bf857d17e22fa45d28599143a1c440d080cb1702010c34d87270e321aac29585352572149c20785c7019a11645f2885d10ca203c3d18233000a118c26f8425021103360fc81eb0aee412c066928514292fc62cc8a1d25fe06825f5cc7d224a312a50ec1f903d604840b7857d0afe2e940b187270b321c64355869b0a42287425d8a1497d314842918c59224a332a5f2c52b0a6a33425edca17066e27825d8c24f18a92eae2908523173e44945c84ba58a42148c645912518992e8697f8c589703148429192da96f3411c3b04b6780764762388c5210a461c425aac0a104d12a0e290852325ad1e5689282568c7b1dac3fc43e9805a013c92e41a181962ec40d08421181506860658bb116aa014c31e81a107d22fd231ecbe3044a2e045b38c0f1506014c31e855f07021e543f68b7917ea2e2e01d839296f3032c20d8bb096cf2f8c0658bb100a62d9c5bc855f00764bb44334b858fda0e4a5c1c03b25dd2de60d08b790aee2fd25c0c5c30b8a2fec9938be896f30eec0d08bf516e301148254b6788362fd25aac40d17f52a0e290851f0c6a18dc5ff92f717d524ce499838e926f0844820481d8452156495d4819903a2a0a404c2ab0bdd032e065840b10322024065932704f2305a499d1e921b5249e1e491ea906b47a41c94819901231020d0c1a1077e2fe2404c0cb264e202440c481d8a062de240cc27f04e231d2404c40b01951d961e6886e893b105c61340cb9012032c24e8819082e014c661881d1882324c3b244a78396147c253449d8196105c13f828100a61564065849d103220d2421ca71016a266a41ad2ff00a6147c6138c331846072c28e86cb0df231143b2869508fe18d48964819882e00cc40c482f8546099a40ec55f0aba309a40cc035184d202620e80ca8fa71744135479785b2314a3b2d28f00a51c462bf857d0cf7304c8928c2a893b032c20e88188343148429183bb079a0ecc0308b8a819702c40f581f30196068460181d1093918f629085230afe15f45f2912517f1115e22b8b66893b303c02987190e4e1a8c34a848708b7127422bc50314e10fa61e783c31716)) (q (ReplayFast.packedGroup 6 0x18d4332539186624e42984c73f26114ec63388b38a6c303ec2299360a75f341c1398d0493ab0be44ea53ad84e23e0a954cd15255234da9d5c04f20f54d8615093732756410410d9360a7570aac150937308924d1c12b53a9809e4ea29b9c7170e4a4dca9d4c56520f700b483d8232a74f3be47ba826f1fa14e9681c8172a13f21bc017909e9fdf4e947fe84751fdd4e96239848b20214e8e028804f1e6d41fe01c849720fd4d8e3299362a74300dc690539f8aca08ca9cec2cd0df20b429cdc56302e9324e6b28fdd1dda3f440178c930ec935066a082731a554e667a882731da54e5e9ca8a4b066a2b529cac33b065e29029c9c2cb02e14e460bc8c2c956f0bec55b537d86960ca251ecfc904fe3b724d7c9af147943de87b84d726f94e3e702827f1dd5381e7038f6d04e23bb29c6d23b08d1291619d832f148926be17e89aea717096c53a53898b3e18629c3ce8508fe39e2845c56b21154e16464850312790dce3a08372a70712dc91f5139a27218529c0c111027d4dfe1e08e16a6fb13244f7537ba0622c6c26b89eea6f30bf417c88a0a6c34d840b9537796c2130450a53758afe46ca9b9c6710d4d4dc63a0861326df44fc8a7536d89ae132499a5313a60e4c4a512d30702aa46e495c8a24a623423c98890eaa6d71d0430b536989ae26ca1c2c387070a0f9251eca3d05ee26fa569ca2b05ee2b4a9b3c4fd21bd4d960f681f5015e40e29acc059047d44ce1d384b895b71ac456d46d790c21b5a395c72d0e564d64899824c81c71e240715363823a11b29b0c14926b14d7e09c90f2a66704841684973856e4ccc193496d807a023a4a3c973128e0bf417d896c92e726144a982f712e54d760f282f2935f26c417c89aea6b7044c09f4ad18a062c8a4ecc9d905f227ca55dcad115754d660339338a6af084c103820d13614d56603924ca6a74d4c1e483cf1ab94d4e7e783cb1ac54d46281850d16614d3e625923ea69b15bc97b534b8b1a0ec200ec01d00320044123903b00d94aae95f92aa952b134c25f8a94a69315b497b53478e5a1c7c395871718924bdc29e860ca6731cb438f872b0e2e4ce29a2c09f013a07f29a1c04501814d0620c83e4a67f01941da533d8ba609a299dc0a903f94ce687a824ca66f085409c90ff03a6020c03e8183030a009411882cca66b12fc507533383da0bc2998c01f027d4cbe1178231121242b4478532d80320ed2995c14105e94c9e2e98266a64b01740ab532386920afc6685319803a0ed298bc5470a9a183265fc325197e0c9a988c18f04d14c3e2e585eea60f08b411882eea60b174c5aa52f78b0a16fa5fcc60717f14bbe15f8326a5db090c03652d384824b4a96dc043027d4b4e15d82eea5971c5c392866b0d494b2625a84b102a60ed295fc38b070e12c295dc2310716194c2ab52b985760bc295bcefd07823bda955d03d096d4a9e0c4846ca52706240e8528f81ba07f24acc20712b14a2e28a84f8a48312dc92084b0a50b029413452818312145c27c45198a32456a93bc31304cd49760aa82f4a4b71c5c39286a4a4a3057c69c5117a22e14a231ec051251218f403a524599fa08f2568c2fd05ee2b42920c14f08d948e60f682f4a283081c19a9140a46f13e4279818d21cd48be1e683c71de1486e92d8070a42f15f48d9520589822d7a8f1c03b072d1b5616882bd06ad1b4636a86d11f8d47760c9818b08d9476623684b4a3730554179519f8036023a8cdcf831eea0efc7bd518f9b0a3fe41e09000847b160c11e478d82f61e349075179a2f235e41de8d72a2f30f2c1e28fe4835b0c4c16841ab8356076c0d6517389f614728b8c31306ad2b065838ac105ee27fa8aecb6b16320be4565515585b23b0a8a8cf111a6e0f3477c513d9f92356c1e68fb099ff027c67f512d8082023a88ec05d097143ee28a86fca0cf419c51384cb16d543de4fa84cb163542b60c9832aa13f42ac03d509789ae2542845c04f19ad419e26b84c91425415626a84d71689410663c92369a0300449924cff836a030267ec7a90fee41f267cccf91a5e0ef46984cf9878a0f2c7784cc98026332267bc3c119ad33ce38b87250ce616d43524ce9805634ba673c31904d5338e1e383cd1fc9338600f80c099bb09041794cdb8482458a66bc02f19ad33661ed80612549335e03a8cd3a15621ba668c187064d332600c808e998701841da45a58b4a0e4a65fc0a904d10a6e14d8266924f15744934ba38aba2e8a408c479102132ce2809240995300dc67f4ca78bf24b4a64ec55d2595326e3999244992b081c9284c918d8e486a646c3372279320e1079170989b122c6264c3b8b0a30ea5e6c21117990e0e2818382990303cc90a4be58ae62f92356c3650d5931fe01a839696e74c5c5b94c7d86c24a2a63cc4d7247131d61a0917898db08448454b8b8ad62e2a603c151180d31a619d915098c700ec63c43fb8a2e0fea62fc34f245d3176102915c98b314548aa4c578a2e463a43ec6c510f931563a490548ecb15743b24c4d8ace0f2c1ca4c4b8d1e4812624c5850b0e1cba232c6bf08c9311e03483b2988307b40f281d088cb0624232851709ed30ee2e5856d0aad30be28b846c982f16341da4c1380ca07f2603c24705e5252e4a584c709aa2532601c4c709aa28124a5c94b09962622457c8af166e132c50148af898e135450b48ad915a) (q (ReplayFast.packedGroup 6 0x1d3410c837b068a278414f8c8d139542361a78c5f142e1cc410c94310e9e284c14f908d139544e689c9134a95709e47af53678552284a846d4ab0bf2177c0638211191a42348e3852913c202c49b354ab854e253295bc51b256d4cee13280a5267552a633886a8a94f1a1435551878406461a9dcc4ed08cd39a69dc8e688c83093c8dc410b821619025d9c5af0b6a155a556caad176537766dc826f1bb947b68f680b6a94b51fc16754a3850236a2a3cd36324d60b3aa0bc56b0abe3eba9e2c55d27894ece239848b1c494be62a2853d0b7d4bae11794169eeb16e49574ccf8d0a0bc215cc2b905d933068e981ce997702340b84c259baa3dd477c82711c252f0e6128cbb17864a5497c4cbb984a02c413f92eb2522330261bd04704712f56079896c974f19c4a3c42b38afe0b642d3883f208e1eec11f800b0565024611480910ea519ee33d8c369507148429183d3291919ee541867b170632ea541c67b19760eec5ea8ba71506333c1df825500a52f561dd85210a460f341e08053291a333a33dc41b0cf62f52959c56925664ecaa50c0a1293f071ca4ec0f923e9526e2b686270bdd50de39b85df286e04a2a4cc1030906118e31a8462a92f0d1c87554958d0612c2a49c3690c121cbaa48c2cb02dd523e163906aa91b16241d8547b8a2a47f20c8c19128f5519601e9464a1e7052c879487990f21b62a45d473071213e2a44d06b26c6418a200d4730aae100427c5485832645d42359484a90f064ca42c6c7064d520e10e837a90f321e43f08370a9031624938547f8a86155433b546b8ade19da1c4c3890ae651aaa3ed4470c8e190c0fb84b4a8f7063401254798e8a1a9aa3bc03f26b545d60c99174a8eb0d441bd54738d7e1b0c2ab5471808e412aa37c017004604fa998c01326611a1e2c386870aad51b62e685cf09e551ae2e785568c3f187c3975469803604faa33c1c923e95196051802481e3027c9a2906901e225b2a31c7f1103d518608980248c831904159545f8d360f3c2d5545d8d0e480aa2dc5c307e151660148074a63f17dc286931ea8af19a43378bf8a8ab0d9c342872ea8a701aca2a52b786aa1c12811d02304993dbe7b78f73078e3512917d453245e4adaa2ac5950769514e69a8d2f077e34c2a28c68b096d484e18d9212a89f193c325872ea89b11ec779544b88fe3c1281ad0350621512681a86daa88f1914321872ea88b080c1a080b50351510e1079441867a0dc28fbc20323ed50fe09a813d224550f6107832f06e144560679114a87715b42df54398d0219fc2ab54378e1a1b62a1ac74d286117a63a585e90cfe19a43525257841e495aa19c4fd10fd495e92b80e8a8630d3c4ca542f8b5a50ba201c403088550be2d99090a85b1d1437e542b895601a41db407b8d0612da03cc07b000201e2918c349246150a62b8904aa84f04f405f81d6a84b14ec29f92c9248211b400d83b4a8470ec49a594218b221cbaa0fcc490b7d507686381d0a83717dc2fc8a90a83315d4825500f88f212448074137826e04c41b4912303fa06148ca5417845a0a72a0ad0dd0539504e10793dca5db01f497651a7a34e0bd21d9c06507654e262fc9388a82331040b7540f841e0dc25fdc20f0e822fec1b853898e724e22a06d25701cd502e01b823320c20492913c22d0a96150c9134bfd8ae62ff42f754098a8e16fa98cc54b2631501e2fb93dca2bf457c07554058192499aa01c6490585500629d85450bdd4ffe13b8eea8f1b080c1a080b50f194ff62e685eea7f7093c0b55225865e096c3a085f927f60a2c0ee81df24494fee3d990a10f9a1f5c18881db229d45ae53a91bf10161eda097c05700a504a63a0916b06dd0016097800502514c7e39f931ea7f31cfc39a8b2694a7143427f8a5299df00ac67753bd8ad64ef29dbc1c9276d4e6e2ed939aa6fb1af49be53498c3a4d2295cc68925714b4e34492d2a2fb17f48be429b8ba60a6a626c02f18994c8e36093228a331aec28c51b98d1e46e21fdc6c307f548761a6921ca1af0e1486b511d80c2447259ed3f927f612ec59e5377859a1bdc168533584fe3aaa818d03126ee135c99a4e07a7ea381a9fdc4c927f32cd425f8b2e9bab375413f82791d5d37566ea82731b594fd69fb93f4a75b3c449d68e2ca7ef0a0413b827d1b494fd69f08dab04e6374a9f0c27f27c1305e0308c16a7e7161430653f1874e312a441c883223e12342398e88a7df3bac70282711ed54fb65278503162d20862ba839c8fd320843f44b838ad62e0a9f5cda304ea3a529e9d3d304de09ec6ea5205a40a284c25d8a1aa40b132c902513b8e7e44ec30b536ba6d60dca9f4cedd04e63d6a9f3c27b1bb94f96028907aa7c73b7c6fd82711eb94f8613c82811d594ebe9d7827904fe349a9efc58d087a18329eed36b229d4f6e2488396a7b3343c1df8d12a6d744fc9b553d7813633329eac4770912402a742c48f090e11d474253d39d5e09d46d653d184f609bc6de4d0784de341a6bfc49108f235fa9e7c21f279b0d4487453cb84ea349a9e4cf051c7e120c78753c788e63c229e2c5671e253a7e02780511d3d39a672f8e6908fe39829e1c2d527020b3a9e0c55f20314efe2408536a77b158c2ae8f10a777157c2b2856b1ff14ee69dc849709023f029dccfb309063eaa332c6370cc94ede021935aa76b1f943f883f0a767) (ReplayFast.packedGroup 6 0x32541aa833911a602f444480b111c61cdca2187df0ef2476c46b844706720ab2a84c3390426234a8a0c38311ba549c46891410a1a236264ad509192a176c470833911a618ac46f844911ae54de2fb953584264f72a84cc950672541e31582aca72303e406052c3855603026f4c8e10672234c39b936711ba549c468850f27213256470822f1c0e0ce4961822f11c2381c058833911a6237c1558889243e1f7c3bc91db088e235a470c33911a60cbc19e88d12a12238a46dc0b12721233e284951e90ef16f412b44d182720b3219cc33909a118e611885430aa208bc16682a91da23d3ca9c82730bde3e9219cc877119e0ce41188021045a005c3a682a7111218e44ca88b9018202d46e18ded05b2378a31cc2a7111208b415488df10ee233c11885430042154400b863906a250d447185ef117203042ef80b51b9a0b646f446398552237c153854300421544117801706a250d447185ef0182541a268c8e10c72134444f48778c72227c118822d24ba236ca8d84c511c118e619c86392a6a234462a953b11c622e43598179054e222464a878b10ee54dca9ec7330bbe1b6264ac0b5192954ee1188139069e0b3219cc32d2a6a234411882cf059a54e44718339117250d4a3f553998be3154a3746398462195c31c832d059d18e631c88b90cae08c41a782ce8c73195c118863911c60d441674639aa6a23440bc86570462236428882d1024218e43c588772a1654de15488deaa171ccca855535846208bc1a1832303c60c94389837a89a3134446c55278326549aa84c231045e0d2c8474e618c0a0a72370c6e108e611dc72f46e19cc212347d546df8dc21c2436f4b858e3a1c541a19509064d1ea61e08567005e0b649ac8b850f5154ce19383232a6317545aa4533842617dc79441098a660422a97d15729d554b62bf855f0b4d4c5601c9314aa571a042cb5315a62a0e52494c4c7097a24a27f5c48b08ea3faaa94c487090a11c47f85527846208bc363832aaa4b0814101888ea2870e140fa80d501b205cc075816e9e531d048a14d3b9a763cac1e08f28a9ff08448d64d419a82356a9d7c44308a94aa69d792a88f871f0c3cd54dd8e3e1c029f5c3cd1ef14f463a6874b05594ece1a48217017a437a81ac68505e51e460638791288924ee1a28994926b00bc6694915868e0ab236bc71d0e01076e0ed90348a9f4f449f545498e4a110a1c3c6d710510e161c383848a83408473c84771fd50e162a785410a9212ec25e83851229153e2a7893a925b11c473b49178b72095a456d4dd091611cc7e04549870a1522455c215039e154e0f6816e8a9f12ec25f89348a9324b426389168a83154c2a0854f0a9222ac49684cb1159495e39b9256a57f1d0430c4385811a0e1288bc7870fb2487a49dc92d099224ea455c4bb098222aa706d3b31c1a11d470a48b582f6445a1c3c387257e53fc26584c9116953fe1c394ff1155548e34286a6aa433b847af82711bf9547e35887370db5547605a8c2c872342fc1c84c5b83e61cba3acc03b0ad6316c3ac551b8d0a0bbaa8cc1870645025e081940a80ab025c02a40e38356080c07143f3801e20141f954af856e0bbc176871d295d3dd63428f7499a7334c03b55178e3a1c4c353551589be313a9acc58326b14ed604d85c92769544e38e86feaa23031ca87c21101cd40fe108903f0a5154362fc913a8f131e241c1550b8bbe498aa84c1e306f5541e2ef93e29a0f342c6838d0487170adc16743858b7a0e121c3c3870716052c25952bf8d064afaa82c1ed03ca074a82cd0591fb63da41398ee8a0b3541482c8f0caa0b09bc13e8f80aa07096ca80d1db22fe29d2a7fc4d7098253fc49a8683125953fe26092bf1259416e06d905aa9fb085409c81d2a9f7140443f54f9854609a2a7bc183026a074aa7ac219069e074aa79c1ad05a948ce10a9232a527085494954f189a6131c58d54ef829605baa76c6730d5153ae0a482f30b221a3c9385117840e140c88b54e98666498aa73c50f040e431260bc5910d0649c21f7c42d07dd18063008c16a5d30e1c1d492e9299953962e585cd0e5d4a3e9a2928ea9c71c4c32a4f059e0a3bd2a70c48d16cd537e323846ca77b1c9438b86aaa7774eec9de8ef90ab23bda337c6690cde155aa53c74d294d32e63a48cb8a9bb3eac23a8fb2a9b739fc2438e78a9b309a413285d5064d3c1623984851e0a044c71f54d79cf6123c7fd4b9197220b3215ac637056953562ae857f0b49534e76e86951dc153460aa83b893df32444f74b678ad62d9aa67c14b299b1a0c25a54cb840e140c2944613a172184a159c63705654976347925ca9573f2ca558dfca30715fc8c154c982ca4b3a958c04f2561531e2ca906b0499531600c801324e5530e07f849908dd02b605685d704d15306a27846ca97f14f465a54bd8a8e14fc2df54bb8ade32d2093c00b024d52e63429162a2bf083c19d80b522bd452e8a580e48f6317e43d890baa9071d34a4154b78b7a412aa5ac49118fd52ce12a8172a38314848e054b1a3760b0a894c635020644a218ac3150585518655d8a2681d700fca3040e581ca077407554af83da0c9a9b3c73702f61424616508d88421c0a648d367054e253484689b7016a0a7c4e58c75179a285c8c389e109fa140c1a38c9114214bbe36092eea95b1af485e508da6ce317c50b908d142a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c647b58f611ec60efc4818c831121076e35788b70356142c47b41ab8d5e233c46e81ab231a23c20d5c1ab119e02cc117825b1ed2076c20e8f6c83b708bc46780b304b63ab41188f47032e22dc2aa802327ea17840e48e51020210946178f61277e3d9a0d5c6af119e22dc46e80b3004208bc00b81ab117e22f412d86b3244a23240ed92c327e9076e359873729d2076c8cc41ab8d5e233c45b88dd016606ac478825b02f21e420d5c6af119e22dc059822f18ba1f7c3eb878b21421f2c929844f0dbe09e49fa827303563ba421288f70f6b123477146df816622dc62e87d721421f643e59253089e21843ef878b040a1abc46787cf0f6a225436f47cf919e22dc77482710dbd1ed645b88cf23321c3435785430aa208bc15585ef11fa381c9b880f30b321094649444f8d5e233c05985430aa208bc53a88f5089e3db422385ee889f1abc45b8021045e005c2ef93f511fa113c0604791a4a61f443e787cb0f161ed443894452a16223c485844f14ea2412357c231045e0c8c0c39527116e1abc36ec50f0f211abe118822f0646061c40480b1118e1b7445b83250d5e549c467892305562362491c2132331202640488c7846208bc1918187119e150c0108551002e03041f58e068f23140446346dd846208bc1918177030e24f4a9388cf116e23740598361004208b400b890911ce22fc28486dd111e0304a9280b50f22370c16f8de28dbb2374118822f0646061c45f88b72a4e2424284893d11ce0c9435788cf045a20242108923119e22dc46e822f0dba3db42ef82ab12151b7646e80b3119e22dc1b0823105120aac48587330bbe1b747c590e510e1202646785430aa208bc4048e06919f22dc46e8231045e0cf41a088cf2a3222fa45bc8dd046208bc48788b7065e0cec4809519119922de118822f016622dc12d89010646061c606889b0046005c166813f010e430a45bc8dd121e08c4116822f1e363d1c7a782d911de37a4889894305fa22da606c231181a23bc6f494a4981b02cc46e822f121e3034480832f04b608c47a3822d1e360b647a74c0d91ba243c10780b3018e037c1b08231004208b41178017064624f40c3817711de0304466833b016a370c6f182d905be30341b6511791ca37a447f463b8fae42843ef8361018e083c31d82e303c1444639b940f18ba221a459c2f705f222ca872c2e110711b7e11881ab0dbe04849274de9846208b4a8d4dd58cf24caa309c7330c2524f6118822d045e0c94191871d2471248e78d8e9b04e63cba483c0b3045a08bc12d83371e35237611882cf111251fa46bc231045a0bbc17688cb8e2a229e0f2837a8c27184c907489d8432473a44ac8bd016a22320d3c21d21d102ce0d382a101652226a1a8231290651bc16647e9913a135c46545dd829601ea19cc73f0bee44448ed40b3920e084c49e81a706720a8c22a83bb0166224c2fb8889111a0cbc8c693dd0bbe177444d8895112e1fa447188868fd308bc0cb8519081a101c6ea84850a261fa41c7489589fe2252444c1a704624392059c0b311ae069c19c85df124a222490f87dd10aa1cfc46e80c325d617c430c85991bd202349de88a709ae248a6f4c22d04ad23760d38339045e45bc05a93e106aa230a46bc1a70166222490f87dd10aa1f7c3bc8213045a08bc9ee85f1053a1854061859901d22316037825691130ce41968889118902ce1dd836b034e08bc059940523ae0cb4197833d11ae09dc13e93f71112240428d841b1d6e3abc24288f6816717dc109873f045a08bc05988dd0bba0a0413f8279243e3a543ef87dd0ef2202c42a906f1742186492284bf098240b246ec0b106d6069c118822d045e4f749b588dd065a0cbc46b854f04ea09ec27e8889205240ac75491a705b22392483c1a706720a8c22a829f1bd2132c4834de9834e0a7c452808d222e37a44865117845a21da6f4c1a7053e1324483493d834e0a8c44c81a71bd20a8c118829f1216445ca938889127a0cb48c693850a0248744a0511792161d0c10880c911fa22e4a1e918d22de1f7c27e80b1016a1de4464906f00de450488b88b0a283085409c941ca22f132c49850e5aa4e222444b832d231a140c2808887243a226a6f4c33905462482470c8e10a5132562858894985b0d54a7e49398e6e510a497d18d0a1a24c2471c50d11292386285890691bf4634285893091b7242c3a1894111fa150c2a885ef045e0d5c4648e070a1e236a46ec2132275236646c88c912824d9c49e48d98e82177c466893f02f630b246bc32d1112235445f833511e12356197833b1179234e107837291a303248fc48cf921e0cdc47848c5865e23d245cc90b065e23f244fc92f118a241c49c80b526cd2226118822f06460c940f7871f25d51f560fa829c8a0b083ca03433981b6182c97541a7834e141446a41a7834e22e4470833911a6114446f8453088a222446b80b52809141626388d8834f32541aa81a7222e141446e851711b2132c44f81392525141647187d50a0a23623eac8e30672234c39b88e12a120dc43ec88610fbe1f540d38c952a3e233c1a488d0919f238c0c090e508ea23620d3c8e3192a0ce445c83572a4e0ce446988e111ba05ec28495090aaa008c11788d908da31746f491970fbe1f6413c827f0f16218475a81a70906233a88bc8e10672234c88b9539117202c44709140aa73) (ReplayFast.packedGroup 6 0x320c90f87df0ef2209401487d72142202c8c685fd237e45f453a91150126003c27187f2801f0f140288381020e0cb490f87e10e86084405980c706c2088c41e84a120fa1fe43fa800f0ffe313c0be84ff051218ec47448fd820e0cb40598905121e0d34478825b22d629d41f387b30a321f34914890891c302cc083832d0e6a238490f918d19061f7c3eb850b0a021de440590a1104a00a448f87f3a37e45f453a9115078a313c40287fd0ed61fcc96784c120f923861088107065a02cc48288e111e2549c48492551966209c41590a10eee29d413c91da91c31cd410888e10166209c850938a91bf24bc464810711be0d3c48548df924223f44a08107065a237a47ec107065a02cc1a9834d121623f490f825b214524be44c8921020e0cb47b389411f1624bc4854f8b820e02cc1a388fd016a540a7b3c0b524313d961de8e169ec73234446416d917205b26eac517031237527a3c56d0bdd304e0348c128b6716cc2d685568f1b14243c64eb3816a45ba6f1cbb703a1375610b90b69ba7085486381ce9b7b03640124cfd8676463267bc51f0a2a417c885872e99831be432391dd21d5317610890c080030004005812a8b5733f49ac45a98b5614ac2d448638056218a2c6c58d2841316e82b823c8cdf094414e4385870a19ba075c38501d52ece1c28bb298770e14a454c2f870a5192200c385080130361c294728d0f0e143434191870a06425fcc38519812ede1c291d2944b0e14a1745e9870a17a24d7c385287124f61c2943e826f0e1409b4923870a515a488c3852749241e1c2936492070e1498948ff870a289200ec385003923ee1c2935491f30e1499b48f7870a2fe2479c385187523b61c2924c91cb0e148ca48dd870a421a46dc38521b123661c291e491af0e1483648d5870a42c2467c3852149231e1c29090917b0e1481d48b9870a40e245bc385207900961c280248aaf0e142ab48b38d0653bc16586a69147143c98548a1846208b4889489584e609fc6de48919b4609e474a488b8a062eda444cf1f04e23732442c8a1098223aa438c0351b69204634192ae901307c462d47e9866e542a3e7c4871fd51d6623c87588f2317e495f472b80d6531a36fc52128f91b7606b92ec8db3193c9dc431582320c52366c6bb25151abe2b394b48c7b15ac9e246398abe21922fdc74d28e90ae60a682b88bc31d0c9fc458f8142484a2a7c385050e02cc89143f386d626ba170c3c70c7908de24793d482ff163c3954107845e02cc31c825b020e05fc317862b1ed6381c05880f908a2111c20d93191ec23d8c1df88912a0224420bfc22f020e02cc31c825b1d5a08b478d85e101be05fc05e8e070892114c20c80fb26323d846a18f630ad6013c67b410785c202cc12d83f301be05fc116822f017a4fd42a782370892114c205841926324f4c083827b0ad6375c07d8d0707824eaa083c17f020e146c9308189032e1b2c2aa8231004608bc7548eb31d6e2044227c46d1d690b86059844f0bf20fcc0bf8231045e041c8478361045a02f428d926127ea153c0c4844908a61cfc47d88f511e6185c067885910a2202c85091bf074229d447c826f04ea49746d38db511ca138c17091b4889f0fcc118822f020e423c22782a71171113e15583f38c720cbc2fd83f3089e229426b890c8c7308c41178107211e18e422788fe8c7308c41178107211e135c1f988a28bf70aa42f0c10702fe317c0d544d18e7e53fa227c107046219c416743f382fe08c426843eba6f222cc47643118bf24f72144c0b306c208c41168743243e1f7c3eb81e11baa20e20bfc17f046208bc083908f01660084116801704b622f418883eb04e209cc1f980c1111a381c6e180c7051218ac47e873f23ed0fce1558231045e041c84788bd046208bc083908f07e602cc118822f020e423c8c488fc87d70c44059825b004208b400b8e9b05124e441f543f3854e23c21f5c231045e041c84788bd27ea381c6d588950bd623f4153916d11e10c46118822f020e423c059825b117a0cec4788c551112228c26b88fe835702cc14382ac82ff08c41178107211e02cc0d5831111e223540bf921f0fae428453a844911e90c46118822f020e423c0598021002e0a9c060888d27ea076c15488fc835706ac15383eb035603e411782ab01664fd4188890b0bf21cfc224890523aa29d2188c22f066a4fd41038179243e1f5c3e583110e1a1124059921f0fae428453a82ab27ba24821f5c1ab020e0fac19793cf117d0fae11782311e8e08b478d8023002e3d3c16c88bb059a444c09f41ab820e008400b80c102fe06ac45f8c5511121fa211bc22f27ce3aea0edc5f90e7e475485d41ab846208b411783351e363d1c6e980b5111e235c44582d90c7105fe00b8021018208c41178107211e02cc143836b11aa541c7034107816608c40108223045e005c46e88b7119e1abc0d581db07d603049fa86dd089e178426e87372222096c48386b30fae1f647a38ead1ba642843e58861006629d492983110db2221446181df020e05fc60c83f5051608dc7b285fb07e50fae0ed81ab0d5e22dc05985e104b60aac1f545e18a1e22f2227c50f117d0fae0ed86af119e22dc46e85430aa208bc2f78f6d0bbe236a0edc5430aa20fac11788cf0166076c12d81ab116e23741438e071eda02c405e86cd055a1144223862f0836)) (q (ReplayFast.packedGroup 6 0xc27e87210e32147c29187fd26521c042f5832d0ff207845348a6d14de138c27285f72a6a4fb41a38a4306ba148c53485f70e7e148453581f90e4e185c8da88510cfa1f2c51d91f3061d0786390871909fa000c3fe93290e020cb42f585db0a42147c2918503040e2d745a68b650e7e17dc9ee93ed068e2bc41ae8179054a10c490384a303c10a9628f8523169a20e442c880b174245f44cb82a5153d20e628f8523169a17dc39f86168ff3000c3fe87f926511ff6001851f0a1e4b1a3fcc5eb0bb6148428f85230ffa140c5ae8b4d16ca1fe44cb8453097a4d423fec5eb0bb6000c290852314de29ac53487f912ba114c25e8a5c8ff317dc39f91c922891dc606485f722f5000e3fc87fd25fa000c244877080071ff400181f903d65244290851f107214045ae84c1142120e63fe800303f207aca4883550a4220968538b62904700dc8d9481f8ace44c48f148018a42134c59e47fd83d61fe40fc87190a421c9c0b787f28ff3000c09c82cb0feb1c6429087270fe71a9c81847cd897e2dba001c7cd16e612ec0f984fd03d607540e987cd16e6000c3f9850103e653f485347f38e32147c5b4833d28622c5a001d2ff0a3e329420d840d084232846518cad08f2137c0018b6915661b3c63b82c9195d1f464cb850b134d1f3627e81eb03e60754390871921191ee63b488628f6f18d431b8cb7263a31ea301c7250e2e181c30185070d4d1ece5c2897305e21c4c45346298e9a229c667461f8c52187a3c4ce310eb709c47c246b58bce17b44d745078ce619ac2ab44a5894a272c26b8aa2894b132426589ce8403080450584bf140d0806260820085bf4bcc1da42dd82be44a2144c56709221b3c252887283571a541e4838f01c31fac3f3884f0eae413a007c0e10512003c44d40e181c2003e08383510166003c14381a9888e0ab2070c289020e03841078203121e0d3c46640e1851202cc143810703562404a93834906860ab449f88cd02f602d448780b3018e041c19682dd01c201bc16f87df0f1606a216fc107065a08b4a07873d122e250a16ec93f119a05ec05a8107065a1dd43c381a98352141c44f41ab8512003c08382dd02f223341a7844703550b76059825b018e1ad40598361046208b40f0814105ba0bb447742dd845a08bc16e82db05be3c6235ac0b304b6041c19687b70fa20c36145870d23250b76083832d01660d84118822d045e0c3478b87d103c20b747a2463f811a113e09c81708513003c222800f020e0cb40598447089e22642fc82890c77084c2ef93dc889f084405980c7020e0a1c22785c511920d3c15645c5816a4692227c5430aa21b2c2f78733016608c41178c8d0bbe22048d68ca710b221440588779214240dc85d806f04e24f8c9138ecd05b21a4c6f4844f222d16ae2dc86a88b031aec87d45558d061a9a250c2791e29113e0598287020e02d4156834511750bd610180b522c90b8e84d868324e9088e39f861882fb031c62e400f820e0cb4059800f0bf205f406382e30446504c933921f0fae428413c90ba85c7084439f87b88447003c31d817d0f1245145d0822309ba05f4108800f0e7e02cc2aa8023045e471c29484e309ca137c2c082e304fe09e422742e3873e02cc2fc8361046208b46538617236a216433c84a118fa050417182f5096e23aa2c0c2110166031c39f85f906c2476c8e5877323a2128c8508839051a0b8c2d5422382fa003c31d87891742451410880b3018e1cfc2fc86b50f6e216485d828d24d218642bf85590446313c40087fd238e208c3ab83c30a52144c26485a6844702cc06385f90f6e0a345d080592176451404d873f10b249a41c08197016617e439f88590c3215642e287b7051a0d8411880210446005c13c827301821d6c6d3863f0b0220ea3c4c107016624944828353068e230c8c388f48d6b084405980c7020e1de407386b5124a24141a980b511851ad610880c70ef2039c074873f105a14a41b091451742024c1e286b5094612ec0f081990a26207c3f8945b189e076a35ac0c70bf21ad442890a121760a34627905120f91ad62fc92690c32516c828928882fb18ec083889b02fa0d44447417d8c76224c059800f020e0cb490f87d7214229d40be825b111918ee0078107065a18ec1448c9523190a26059888f0512221c908882b10aa220231dc211001e1cfc05985df235a031c2fc861710b21de4074806f016244ec2858ca70d96183c2a18551045a08bc2f7845504ae4f8c1dd83dd02ca49646124289820e02cc1a28f6282fb183c08380b3050e245444d400f816618ec0638289001e237c083832d02fa084435a88c3117e487c3ef8779101603a48be8451078a230235ac211020e0cb405986b5016a46a43bb882b0fba484490f890f11e21af499747098f0e511235ac211020e0cb405980b50f1246a231dc289001e041c443888d2a4e225c2818343020e0cb48c6888e85130a240078107065a02cc4438893040e05e412d8a750f6e1ecc41687cd23261c244718528851302cc063800f11be041c19682a90512230c48287431d650a26083832d0166096ca808a75016a42848a488be801f003c0bec2a911bd003e083832d0166003c449888f243e46343ef880b237e0f9c0be8c95113505f608380b3069a146444686b5112d003e47088fd020e003c1aa8924801f02cc083832d0e86) (q (ReplayFast.packedGroup 6 0x22fe0d781f2917722ec45f8e89092239da45fc47908f639fa45dd3871d19226635e83470e01223e05481f290bf1a14352483d8432061c1a281ce90471a0c3554815902a05940b08e36902b34ac0b18d18900319dc3fc86430c8a148a3fcd4090ced000e0018c128b1b000c2c6461f8006187a3fbc003251d1fd600194e48fe7000ca6047bd800648ca3dbc00326751e9600194b08eff000ca4940f1800603c2397c00327191c9e001941e826f000c09b472180064d1238cc003289d1b6e00194468d5b000ca1146a38006408a33dc00328a9199600190688c5b000c6244523800618b2290c0030d59147e00191ba89cb000c46e44e1800648ea253c00311b1127e00191bc893b000c85444718006414a0ecc00303b1117600190f488b7000c46a44598006417a187c003210507f600187a483f3000c39741f3800607f20f5c2152821068625d89f0825f4a6c203861a819b26bc35340cb8006304c1da4089800608b437186eb0bce43d42ab4057806600c471b4053a48619da001c08900060ef402b8053025e0f8c25d8521167a07ac4474053861e000c02b849b00a60684065930280a7022400183bd00ae126c0f980cd00a607e4622869508b507e60448003077a2d9a066d2fd019a30ca001c0890006014c1e4845903f203346154459943a04ba066cb670111000e09780030cf6148c66c830f179210740668cd4861f000c20f867a83f302241c6849f08e622fa066c12f0a46336413f8c2a80af1484066903101120ef42908b3d02b202241de812f000619ec20f83e300a615740f9838f0fca1fac3aa881720fa136c02b845c83e702241c6849f08e62fc497e830e819b03340f58089077a04bc38c85210e4e07cc5978a0f041a07e41f186a283f31484001867b0a3e195c338851d16c650d492a87350d622c544148861067a1b6a0f9c089071a000c33d849f08e62fc497e8bff094e32940f98c8e819b148428f81eb019a28620f5c0030cf607e40f587270a3e2e9c28e8425827205ba066c5210a3e132c5ae4089907a033424f8cc70f6e04bc03780030e3214843938523084a014c351855b0d2a1394818866316a22cf442f80890eae40bc3fc80c918b91096066812f07c61094066849f198e1c64290872719121a9c34c8431897a2d82212c7190a421c9c3538b3c8217160c41940cd800619ec41e80cd083e2f12066d2fd107a32dc0978523019a2fd40658cd919620b240858c7b0f7a094c3fb881518a62ae426384e283e71c640f580030cf6129c1bd87210a4207cc21284cb13e20b243388327143e0ccc4f144258e3207ac001867b094e0dec0fc85210e4e2c5450782c905ee0bc456440cd907a4bf465b812f0a42148c0908bf1019a3364658849b219232240b18a0e819b20f4097852100a613940669031011a2cf2066c83d00a6139406686931046309a097c12f1002116441e8b83173504be3938719025e1a9c21844238016502a097c49d0cca11642388165025e000c33d92fd005a2e0c27084251506108c3bf92b129922e0413f8cd48eff11c422c802d0ece1d8c3c0879b273e302c42e8cec89c332dc270889917e91276332845908e20594097856f03f207ac0b980030cf61484393851f094e40c45d3851d03922e0c24e8bc504f63282270d2b12992138224ec1f903d605cc001867b0a3e1c9c2909031174e147409e94b688b311c4001867b0e4207e429081eb03e61c9c5c7817302ca11645f188bb0efe129c8188c23174e0b241938bdb08e612723bfc1f903d605cc3fa4459971e00ac332847102ca07e40f581730a421fcc619847710ba1dfc3b192b108b2283a22dc45b20fd22fe97e8cca900320f440048bb98664bfc5f1449f97e2127c6638c0f08e64bfc678449f97e2122c23a849f17e9229e01691b2913f12ec26589fc91272c0c26089ea911f13044fd4665800619ec1e28417112511c60fc87190a4207ac3938b97111e04840b58471077648fc1e286ab0cca322a238c1eb03f2223c090816b172e307c238802d113e1d9c3c087f3191e040c23b812a8fe71c64290872725fa1fca44fc02d111a4b3c5d2488f913e2fb2097c053025e223c207489f800619ec60f81f90e3214840f5872702e640c435384a7190a000c33d827b04fa2efc2148c98913716c42ab48998ece1e0442e48019002224a44bc5bd2061224e1dd84e500a619945cf83cb196113961dd83c909c9223e83c888d805a3142443c29f04c921ce00f826a907b000c20b867a88b330cc24d845890770b649ac4797820204aa1d2c7f1101e0e92085cc8918f6094c3cb810a8fc7058c01c8c870fc520e60b1910890030f141de8b9a8ffb078450147f9819a43e2332c5210a465232272c3c30a42148c65883cf25ae2e6a1c8c039072204b2271c49b20f9118ea2d800d08c5128e2b4866488b718d431b8c33263a306a152c55d00720e5a0f0c4c109aa2cfa001c1e1000610c42909031011a20020f0c2a50ce20782218c1f90a4207ac0b99030800710c4001845a88e305840b18b96886729ac25f8a70886311c40f092fd0866078497e857709122ffc023904b07ba106c187c0cb17a1078638c872109fa0a940f086fc854b000c15287fd26510a9627f851f0a1a142c53f41e183c210c415292ff090e303c249830e886311ec23c830f8832331a152ccf10922106465b41e18bb6) (ReplayFast.packedGroup 6 0x362a345c68b0b2d423e0578bb7031e0d5a83ccf511bde09c47694f6ba11e09f484782731ed5352e6a58d369e3700b490d4e07838e381a478c8f126a2299a68dc2731a3529fe27f8a7e877301a40a583b895d32ba47534e959d2a09cc13e8f1a9a9741e46a550a79e9e3b441398fa49113222475350a586ae0adc19550a380765352848c27304fe376a693d0911a4e09dc696509184e609f46a1508fa7fe3ae2846c1fd25b5382e4a081871569381e1628e0a9bbb381c6ee827504f63aea843c27f05023b92841c8ef06ad37c676a827f1be141fe29d85470ced408e811891085bb00ac16e507984de359204dc09b28b53a5674a82771d3541c67ae826f1f492ba678f826f1e5d296645c802503fa05ba524c5d504cd28fe5748a49147e0cdc52c506d9a1234ac13f8d5aa0d309ec6fd505f84fa09fc6f6505784fe3ec282acdb704f23ae26e8d3e31ba209e499a4dd19b5209cc6e84ad582961a42065ce1b15aa0d942c68ad50632032a829d22f173609fc65b50518b0e1a42524c32f067a2922574c33b06820cd45704ad584ce09942a2932c956b2ad4585833715a92b0e3a386fe956b0cf41978ae893a72ad450089d305f227aa328c651059d2ad655a82f705fa2b0a827ca8f14ea2c32642c16302ca346a63bcc8518ed4136023941899cf02a4673458b843a0d8c84290c30b15410e00f8264a07b12a40fc503b815209aa81cc56d1ec5408e02181709fd7159c2b5939b1e293f562b786e70e4d3e7e19586c1191d3a366198e8c8b17162c35144618ba20fb423089af0de21a9a7c5c56d2876500437886e90e4d3e1615b835694f71a0c5d348199032143c2808a7a9ef71c9438b86a69ee71b043628bb29edf1624a284f178e3a3c5a5f7cbef0f6d3d9e34b8f729ecb173c0574f638fea17ba795d1270d4a1a141264e1b8baa386a78bc5d90d113bc682a8a2709a627fa751c6c721593a8634b8ebc9d131d344114e77a0ba02841a482649c370c6c1334e198e32439a705c32b06ad375e29d86a290bf1d3442f4dc780060eda6a3c21703a1340e22e86a299e305846ad4ceda5be079c94285450d45338e2af940a99ab1a240fc4cb7996e4f641e6937e999f151c8734ccb8d0a4ec2663c7450cf532de7058e11078e3432658c493117532be45d8497221925c64c1894d05ee25c2656c5cd0d82155a3c6c78d1691329e8e0868b0aad1e3626b8a028e631cc43c64ca5994a382c1e18e10994b0f247b24b15962a3bc41e18ef6962b0f241de8efc834306844f784c116292afe55f8b288343132c0d04ca39306266c17c8970994312ac0f947d18fa213fc280899c993308344a44c958a164312647c6c50aad322e04991ec9913386c70a83c11a2d321e0b281631a45321686981631a0531f670a86971c2131ee27090e698ef434c6844c5d8d2a37e2629c319036a0d5a565cb1914260bdc5654c5196de143c5384c498a162a12622c4d7133530ce246848f09123fda615c58d07691a2634686890aad309e2bf8dc6984736146a482731a69307e6068c1b832213e2609c26b181f15341614c0b879e0f0c6874bff8ba2155a5faced31db6124c71b4bf1863202a43e94bef863207ca5f6c6e90de207e25f1c34113ed2f6e0f381f511c205aa5e8cd531f3a0f047cf4bc99a1237bc1e08df0978b4d8498748eb80d223aa5dfcd5307963e7256ec0a501b9295652a833515b92e9634b8fd2973f2e7c7e783c31f992e7e1de83c91fa92e6e8c78ce31ae60efc6bc4b979ede2e5c9f58d46972f0efc1e08d48971f4d4452e4b81935e1a925b9c0b5149525d64ba8337130d0ace34b855b05652d86729815f1ea12cfe559871d27612cbe050953304c92b2604f80c0957f2afc17d89f6958f27642f74abb9cce12247e24ab9846a2e740f988bd0d452ace33887450dfd2a0e7e58fc5092a399a536c1ef03ce074a50ec71d0e261a924a0ca1d1282292a50ec33d0676299a0e1c1c3036e07ca50cca19067a0cec5394a19963a0d045274a079d3a3a8c23c8ea08a571d842958bee82af055c0f949fd8afe3caa4f1c49716cd27664d7845a8f7b00f44b6921511721ef24d3c6eb0db5038634a848b01c231324b7c95b068226424a1c49920f925061a08b0a8b4b15742d2493fa62e23ca497d2af0d5215cc4d749259b6e1a5c6dd4921976e07ca48fc111004903b607b80ed03e5245e48b8db90ab236da48bc55f0aca38b248ac8b920e124364b7898f05f225fa473d17105a10fae1f5890d114a0bec473490f815e0092485cabb13b2518247ecb1105ee2b1a41bc72309f1204e2b488648fff00cc119452d89be14b42978c73209a117a3bec8b7096502ae2e89276814f02ac05386648ac323f42b08e1904e23dea2b0c27304fe375a278c4f1101114e660684f8874b0c84136412d8206067401883a50efa04b2231c5610b860e0426f8635106e14e43ff881308c524260c883fd015d24163a686a6920336a476d819d1c6d23f66d78eff04f23ac247aceb71b6a09e478648f18a1e140453048ef831e062c01248eb895e4782474c367029207ca068c0d501a21152471d2c126c504de1b4814b042a04dc420816b01062eda470c1330276153a3d9c2b706861eca46fc8db11bb153c14e48d9851e02b246ac06700c607ca466c3cd16cd232624489b69187156c82148c1a37211aa434c56710d1)))) (q (q (ReplayFast.packedGroup 6 0x18bc12b535589a6291a51cca3905f2299245dc51d11754d1634c869b1c5d171610885c4a67746344fe446587f611942ab5337a5361b1c9b15335918e1bfa997c68922c54cb61ab82c51d45223e052888ea6572f6c14e532997862e0c0824ce1802a3382942d28517dd466605f80bb11712f8e39091f48417082c8cc49c197c627044d84be386762f8a16ec6970ab60b72963c3b71b8e00640ca47d58faa40d2566cacd05ee2c6a5cdcb9b172e09cc9174e698d024b1a5b9d0e71cd1073e0e9841f039d27f65b9897e8da715f44fe46d18da23f2c3698fc49a972c2c50182f7158921e639b887893830cf44e04d279a4e352a62dc0ad085519463288d568747316c1d14a37816a0bee1f98a3713620bec52b4f69a7d23f2256bc1f51ed125f615180ac92eb25d419e8987065e25f22d2c337067a2b5a084c39302121692990c211040e2512853d3991f6141c67d68b831db537b66f69071214d4c767688b831f3927c619e88ae9127224c26a84bd13e14b56228904093d327a44fb833713b9444688882d4a2db1c64233502f8db651aa4d0c9a1205d355e16792d505a9227e6ab916d1aa913ae44f84ea9343132425d89a098f703740fe47c3860e1f0c1194a3d947a37e2256c4ad18f50ec6a2983b0a47b46e491e5319879e35a2989c3b907c91d3e10e874f06f54c0e4758442a5ff087448852fd8b12110a979c22f20d2141a976c1e925d707dc0b94471845e010c0509295117211c2974c3771c3607e2868c1e721a13ad62c48dc6916b1cfc45a4db39d6a36cc13c8f06a5cf098c14e52df8c16416c06d9414a5af18b42ab43b1a3720ec4623859105e54afe30592be8457040411552c78d060eda961c2ef11d60bb295fc0db053948ce130923293d30cf419789e8919712c446584b2a51f07e42c68690a5170044a344ebd8d120bba250cdbb09423af2039c02f00e541c613b827d1d5541a62e985d508b11186460929a821b08bc23040eda5b64cc4087810d01da47d26f6d0711dbd199e3338ded20d23b7a93acab30e3a2e9a933c9ff0bbe280a819c37706ea386c6089327206607e41758beea4c336a492ec2751d55492e2ef9204a0bf011ca1446679bda417ca5146618cce14bc33045278a4e0012849d24b21262e8292ac7dd10aa48ea62ecc5d1bf9494e26489eea3572e8406491aaa49f0a4c99e524d8e1a4c826abc3cb077a355a91dc5df0c290e0e05a8382a043177c4574e8d8e9a26526f6cded1da209fc7d2421f843e1d341bd4b5da7da29fe286850b14fd24b600393748a8340842a08489125928465ae8a1098673a346194b5d89822d72716c27b1c593f769c78fdca473384477b827f1ff1450e2a69142a29345241db4b4389fe142c5a152338a9e3982914c4bb0996287a913c569203137769fa8ddca44b1d541d15223a446459a90dd01904fe38ba23acefb08ea3bca907ca5511ad1ed63da8e38a2931b242c64cd58dd61b8c66a4b5d96c614045ae458b83da162a0e2c1c5037207ca78bc19109f532c60e081b503e532be3928f1694ab04548a44a45948a295245dccaf11761254658520789822a728fcc7290e361a928f9c5730fea1b8c2f7481d8c6e20728f6c4f1224d4796840924a89d713ac4fd51e38dce28727dac74d0aa93ebe8f18faf077a3ed28f1c3c307923ea28e0c03b23814786386919897031d145c051d58e8a1c0266ac36719a9243e5db890ea3a749048184be997d241f28e8c31d25ce0b0a8e7c5071ef53e1616a8f8505a14726286850b14cd42a601a90a8a38300cc01b8d96a37f19c438251bd869208828ddc7250e3e195447b51b18a1e26da884c7452211469e53584c1136d450e29f85eea26311742ab458b83ca073a129c2530b1503861e680e09d6700b411940898bda0222676c3c529912fe619d8eb285bb120c16e4bc583ce450a02ac37f00a903c604e80f0927f041c5fc4299853233b247fc2ab17891b0630e893e8cdf182c337468f8d1e23fa160c6c1226105360a682c0a34b05249af48998e92226236ec1470db90f6e1ed9480a32b0f7c41051938a7e11b28c7c0850102022c007802488bb08d422e5189a5d201ea8bec33d286d03c600c80f0a2f70ceca8e48eda60e23b2746c4851d1930ce61994da9d1b122c746517185a20c5416a4ff1898e227a658c47d19623fc28b6c3c51f5145ae17e82f913b545961c286a6a29304640f95131857e0c92894c13302dd4466a788b0909922c02886c8b7096932be8868caf223222ea218cb3d098e134c218512789c21fca1c3c735070e14a2601cc0313f2132c59551238d064ec2653cca703f1445e3a38702a2230b441a582c2a21326bc5c086e303f143e60c7884095871af456150f58e3e1c0a2f4c5e9167d439609a813d00490dbe39e836ea1b304ec0998024a1072edc84145e98bd21a049d8445d973a1172869c58d1b8d2b6656c8335149d3ade08381d503ae00fc5db43a987520eac60f483783e220da6a1c2711a8536d66da82751d6d432613d826f1bb1431652993ec825b11f409650c1863e467285bcdff1dc609c47b04f6983da02bc45e4bc1a5222f027a7c46b1105380e6f68ed104e23d3a633cf691c0609c47744aad955a2ac25e0cc21178209c463348358a1e29722d0c55d106a1682858d1b110cd28465088501142d42b60fe813e82af12740ab50a98072) (ReplayFast.packedGroup 6 0x2ccc6468b36a88b0b1c7cf5443820e231c8ea4c138152295418e8c1289734dfc25c51e78e36479aa20d39721d62502a1fcd7304e63512039c073005e4b82855c02f072e42ac038543d820e15cc164840b120e4c441f654398ac20ef46124cb7a55230941e08560972f48bc5cb8271196d50de69783cf1ded4d2e8ab829d257e4d2a8f9c71d0e2647ca6ebcdd704ad50be82a92a9078e1582a11ceb52843455c12b4a85867a0cec5424c0f8626303c93b465d8ab619729d6c55f0ab6156478a5091850236da82ad3ad21224152698c3cf078634c2848d0912759489e119939f244d43e694e90f925352b465688a569933084c64c4ddf84e6377a7b0c2731ec11cc658d8b1d13062c5c3988a4e9933084464c53798fea4de2a0fc4512285294652b84bf14a1507604e80dca82b02d454252db99c24b6a346c68d0efd27564ea89ec815f430c86880aea57307d495c54119c5601eaa04c385135e1dfa22ec45d0499501e08f81e302dd249e34d8926a79711cc71e4fed9336135c4a64d7f9fda35fa470c1e703ea23840b74b9197220b5298ec41d081613d2497c627125d14de081847d0a6d4b9e71584b2a4571da40058076a2ab455474e4c7b8b7a1aa255bd33118f604fa47ecab711f91dc63998770a3a302a48e84eb38ad23aca8dbc0bb2455181e1a291b683f7181c0fd52d18e6e510290cc0d325cd32e61a38cb8853307bc14c466f81b619ba847c3dd20bd247e118891e97ff08bc5ff48b1801e0aac4584919801e0aac48c4931801e0aac49850298032423a3dec00f0f7933de3a28cf69fab1bbc7ea4ab9845a2ae2231c47b08c520062b788008fc712343f14839891a20e261dc573187517a608385e894ff29fc96847d18fa24b4428180b5169a48645b44fe7a49e50426dad19d11320fb25dbc56d1135243e42786609207108420c841d0776003c487829f05aa0b3c0888903228636d49989221176e0f5c8188c4b11c6232a6dad431043246dc38a8db51aad249650284d716a1243e156841d059e243c2b685b107ae094449285e709de4aec2589030924b387c16a82cf0222450c1f693fd053a07bc19490c90585243e16782ad08421064222841d0776176c007890f2786021412b9407048a0a3c47183251fce179c2f6855705822494a044fe7a286355c9608fe6921f0b541678111055a1084205841d001e509c814902b121e095c1ec918f030a097c98e84ef096e40c298ed1431aae43269fb90309fcf319c4928a7c9207179c2f6890296f7186c35d91fd0fa529f65bd8a850a0229f2036c3d700d936d6a1388fb180e02ec0ea4ab785fa2ada5dbcc6718a224964928b83176e41e2481d0e903ca1d241b188990dae13bc48187a498cf43246da8c669c5707b40fa8fe694870cbc5214e1f8dae4c3a6cdcd9b1c56120c70f48df857e237a930c8e30ba24aea92ecaa315ea2dbc6468b6a98fb4f2c6964bb7974a09ec63e4925924a498498e41d5976e07527d9c2450539337666e81f524593d1e92781f8921f0a3c121890e96f7143c2818b7a9d43173c7a34ad7a04e3eca178cad705e135ee701827b24b92e965d28fce924b249475082751af63bba750cea11d71504e82d82aca78f122c9e341ab8ab6122c0d553118ba24c448ce44af895e07caa08c87303f1502658d8b6b13362d445238504a6430834990540784ae4ffe12082aca7f337bc5b38da8a193432463353f7848246e29fac69711854dfe38a937ea7d70f5c2214959842225626bdc6971dd532b66568328947728ec53882f9149d35b66b68d7aa7d309449f3c05f04991a260a4868912053f0e7e386951f854f8e12891b8a6274c4c0b953e1920e05ca9efc3dd04ad06160c280aea48b491452f84c113654f66089877c9e0b121478253d58d064aaa9c3c1bd036212728cfc015233d18f69c3863d1df6156c77b4c35986a06745f049338aba24ca9e9c2191d6d4f3e0c893669943138465053c5857a463a343c68724054efe7b7807b2875019603280dca7731b8c3758726a75f04f445b81b28a4f149c03b53ab8e1a44ea628cc511893143462444ed8e3213b268cc02f007234623e7c7cf166d0b4e235900f05a54e9606c824ca73706cc9455399a1da4bec2a38538932f2d344cb8b170a0a2d92922c4d5097a26e281eca2b0a1e26fa6dec73b0e6a1cfc5be46d981aa36f236bc71729b91a2e52a87a489df1c5436b41fb875a1a2a0dfc6d903f6434c277872e836706fc0d981f289db43f4276903d201d47b60f98fe7815e22da79acfe7248a3cd2650cca10e4a12a470c4ca18fea4f7c70c91ed19414e3e463870094d329bc527895d0a0a29a20cdc19b1c4d4e1e31e85690abe3fea803cb1d16da2d4c282899c88f3401c23c9386a01f1c648764feda01e3fb2192d52906494e1ea268efa9fdb3fb423d8ffaa00f3c3ca258ef49aff40547f9847f200d35b66bf8d6d08f635d2805d10708c91f3e2808b308c9f1c549c34323a5824d8c19143258f9e3fdc239900a86470c94191864f23b94e360c484f4a717102c9d748df857a237a9c3c71d0e4a329a23cc49108f23c229c2cee727ae3ab26d8cdb1189e36929bfc71d0e4a1ca465348e391c64a6a9bcc58d0aad4dc67748e39033a36aa3e6c7cd16c54dae1a1948290e7175418f88730f494d9e60684fa99a700bc0278cd283f707bc0fd90d2a6cb)) (q (ReplayFast.packedGroup 6 0x5cc0b893f703fe4c4c30d90fd064a28644cb8731200e1f448cb531386ae355a650c4450aea15b4650808d0f2a0f92973c9a1016a10ca650c62b088a102c20e80ab0ae615b435480d9188e15d429f85db12060a7c6504d4584e23d6a650c32d06ae186c233820b864a082a63bc9bb09ae29f206ed4d30d361a6478940ab8c56311c15685730ada1aa429d85752626240c1ba927b088a102c06c84210a8603741ec8081010a2adc63b903105a202ac9b192e698ef102c20e85730a86064498e8c1b05a24cdc625846a81bb18ac62382ad0ae615b4354853b0aea4c4c481837706ea49ec222841d0776036421083e504ae3184892806b20d6418c0558ca101ba4cc46198c91102a31dc5c1827116c32d846a25313811a42149f48256988f114c623509785d20932623c5730ada1aa46234feda1ce0c9206cc5730ada036402984531d6f1aa48204b978f9e3e22303d0c30d4503662b9856d0c563fb4210841d01b20a7c303853d04ce1aa42a18b97088a46dc820936903d52e5e10c845501020d3c75b4549a12e26a206cc62b1fda317c210841d0c0e102c10c83630ae615b435485750a7a14ec12b829f10ea036422a9313069e240a06cc5430a7e11148db9423172e03642a4818909f24e340e887130e3e403a2a4c467064a511a06cc5430a76312c126801101b215249555423a2ae10fc1d788cf279704f40244fed8bda3fb2894d2df05593fb631585730a8614ec210840b055a0a1c7f6824f02524b5c22a905b01b64afc9388137011e332409e94f30fa504a6315841d0ae615b435485750bb60eec22283d9011a240c196812922524f1e8dc9030a253251c485912924022afc28284c916b544a687b8f358a0a2492094d07121ee40c48338129093217dc4928487090a3cd27f6c40b083a15cc2b686a90aea150c29d85db04ae0a3c14b8243052a090489483bb088a0f9486b839f026e240c19693c72a4241c487b9067090e3fb29e3c94712161cfc84988fd141a4804502512984ae090c2a19129026e41027f6c741124a424c7f652d781024b5a9b4c07d11c94b5e030905b08a93bce779848d27953bce77984771c7517963a3856f0dc6179430e89a725ad0e961d88c4a86431edc19083a50ba632fa952c4c71921415e1eb92a49e8f15fc2314d9f9da6415c6f74d8fa4263d1a6c5cd8f1b3e09cc6c550a9a38242a2975d36f0f2144fe3c8913f243d45963a286b50bce45923fcc56f0ff143d638b90f4a25311542218e53a4f250824ecc56d13b250ea6dac49325691bee729862b0dee1bec6da92911ca608bc69d8bed0d6a11142184db58c1636d422482ac9ca7111c1f648c19182238a6bbc62b24f5350e2458b669a0f016c06e4b2b87962caa293c02b0a4d29a61388e528417265c803820b14d1256e531895b14b614145254b2b877a35da358cb3316022cac282898884171cc428486b1041529165228a4698fb341c63e827b1a8524a669889291a6943069b48a64a11f43742154f878a361c1203ac07521c6327a668c71529c5175613482650baa33427a7c5d504d1380681590df0f6d29162cf8a44936726cc19f89ea85c312641704dd7970634b2656d40107da32b26a6c6cf166d2a165428b290682295a69dc6f10dd2179c6534cb7803e0af43e94c89a0aa0f3c954463b8bee18ea623c05320812f460298bc988a64102170c56120aa0b849544b3d878a4002494c3c51df9241e3418b3890131b34a008538810f12a42c8864b0d21014e043844f00a5164e0a2912884370a1c059952b2432141a086cf4f05a1014e07d805304364baa029c0fb01f205c4029908f04364264861810d07ae508a086c053054e086c1508173218605c41558453021a0b249c9813b287a2cf44949440821b1124229805304360a842cc8173213205c4155813b021a041c16785930ada1074205890707da43048ea84308b27086c84c82a71012164c494ccf9122709f48bc410d82e204ec224845300a6166410d9099218643440b982ab065a20242b68f8b083a102c0869517120e13e439783251252244a404c2a7054205640ba880919f245e4631827f04662f24644879f196e1a643e280ad060e10ac27e918c9013056415580df28aa02b421584fd231a20245804b3d82e2086c16582c904a2426459e8cf922f22f4469d8d4d18c64e7c16c879904fe411c9ac8e00967b041c59e85af0a0e41a46ee4593967a151e93a894080a703e40b8821b02e6052484c90c30542114c2a380530892311a2a3c21b1bae51c2029c45304360a840b981492132430c15582570d46164c0299401174e10c2029c2570a8a086c15081730292430c0b88f8705960b2402990cd197e4f1a029c5470a76095c02993c7982237727c3c21b21321aa47c34475a78e11d298fc58d076d414e1e583c91a693e2643f8b009f0f414c59e4073809e01ca404cf8715fd0e9605488090baa0e927c3ca4b263e2c1a45acb3314ba22d45984d4d9f0e35341e08f88a8e711ac168546f8a9a4442a34c36506ae4b72567cb1d159e0be45b74feb96922c2c17c8ac482eb3fac0ba4f719dea09cc7b854658ce217b4a21422d845a01ac01254619eb23b6c1398fc4a8af15dca384cad820e32b2a2ad2a9184a3fac84f544f8ada0aac15085af0d822b1a675cceb04fe30c2a26c2811a59512e9548c25079a4152a23ca9315c6) (q (ReplayFast.packedGroup 6 0x39166f48e4491ff1bdc47f42a589260a9272dc021254137360f78dcc8ba7174c98148a1805e396a344c8a10d11328606d8ca090e71c4c43944ad83ca12b2238c05308e103c607a80f089cb03d42724f4f9e9e45a26f5c0411bd5036639280d8a1530d1ca564403871a42a206ac0d50805046608c91d0a257174489552198c0a4862044c2ab0111030602180c1117f06ec07a88be92b3084c9ab805312b1483e1b4920ea053004c81441098ab2042246fc23111bd0bc698382f0a4870d8c97449098032242267bc6bb19ed2dee28a8b7a9e13189c9df4be381ea2f8a439c71f10e512b60fa84ac81db03d40764cd58ae63352722c68511f538961f3915a9b37223c13441d5820e08540ea489b8b6e226a6cccd9b1b32349423e8e249b3311ec24a8d989c7b4f2471e8e4508fa3c2271ec47b092a38f28cec6e90ca136de2f687270c5a459265bc01f196e490c3e94ce781560fb2623c70b11e1022662383ed19ce0a848ce86bd0112014c229841d23aa4102673c5d1054e339c0448053054209a48ce92770026007c9218349027e239a4d3c5d125224a12044c0fb011123fe94889a70c920a4c988408989ce15cc2e8822f0112526c94886e30dd618b42ab864905424c42044c8ff0ae60fb494889a70112095a47fc57311fd18366db8eb904ea4fba2e5c5cb0c1935166a28edc876b12d4259859107694b16a76904aa10303a48408222a52b1cec3a18b08a3cf142c5805039804e030480e4f5f84e63d7a816c2d5204f43649064e938ae617ba73fd0cd277a17626d0c2d129e64a6a493c57f124d34967498da11cfe0f2c1e48d249d2739146d08b831cfd368672284191d26106c13f8da09fff1a6c0b2902c9d231df48184d259a4a09547484fbd88d60b646a84fa78812416a7d0c01301464f3a7ccc1ef03ce07421d9d157257e0ecc9a543c19fea36041e08ffe9c0f4bdc97e85be82a305441764ad79c0e2b5c7e34e079c0e3ef423f8fac9c0f409c23d8faa98e35014492472d8796158c49a46df83921c12213c1f70e5240c482083d5096d03d696280b10dbe03d4213853081eb1b7c94a80f50e4607c41b18f99059d1b7e36f80b10e5a106c298472d81ea0b3a36fd29501ea1c8c38d81f106c6381c20f86fc81eb03d436f85b925891b7e16580f503ee07a4a59810703ee1cb438d81f10e5240c436f84b51ede51ac93593b71876479a07ac0f508a24b1207acb9d046a095ca2b80f501624ca207acbc30162041494a83c918e203d46bb827319f51b463688fa71f421b3c7d24095892600e404a45e58ae617949dc461d8e5a1c5c392861d2071510602982ab24cd50f612a8170a847085409c816f271a48d2a10d18d16014fce7d786e1172d4e36029800f23314da6029800f094e244299ac05321a202946835333855a4c4e1478256a6070a4c9f94dcd83da07c45f744af895e07e26e1cdcd04fe09f46e14191832211b26e6cf2f04f6373296bc6370d2a122c40f5109a77a4422177c2c505dd4a862ab88db243149c65fe8ddca3db1d34a914cc78d661cd4280944922cd1c4631a8710863f332c18f8cc6a32f2ecc50e464f8c9e12c27cdc1e703ea05ba4c5c98f097e262a7ccc5eb1c0d243e00f801304be2372434c90f0fd5125e24b88689f271cac8ab4f8d87962d9a767c171136d37ae03083d5011d35467678deb0f421fb48f68f9317163e341e58d509f1b37ac3d087ed1d9e47b47c98b8b04aa0f247cc4e5b87964ac26f5cecf1cb637ac13f8f9b083249c27a6c1651269396e76780f908363e4c2b591971f1a10847cd82731e9a02845cc88651cb549c65f98f92a32f3b3c13e9196a3db3b3c20d8deb04fe10647cd413180a604c4670519788423e6a830d0610009361e8cb8d87079235d28cbc3cb079e3fea8a9cca7263d452e8a588d2a21f52248185083820e1d142d785b52669401e3348bb29ee31c54a89469d8e7a1a72650d34b20b5090e12182ac97e33dc47fa48b59e3a09cc79947d1855a181e14a82568a871bf418f8a1d0df90c7e35c86b71765063e2b492a1046503660fa9302815718ac0558c4708aa15cc2b68421031e150c623862b01561154205818f055a416c06d927b0bda03642b9853f0a764b5c1279271257e46e418f8cc9011e1f4c01f94f2863f020c18f8bf10cca239a18fcd57059e0af418f88d68a870ab4354854304ae090c1479041218605c48a990d88aeb49c4a10418f831e02ac2b9856d1d6d13e625b84b30e2a1c7427c87f2831f0a7c3158c4724f615b429d821d031e095c8428606831f0a7c3158c4724f602ac20585ed08aa10742b9856d0d5203642ba85430a7e093c041807d031e22d410e85930db2110c38b871f06f6306c1a187d0916b087431580ab188e102c22a841d01b215d42b985430a7e164c36c84430e4a1c5c38f916306f6306c1a182c3266622d20c7c21d08aa1aa42a1853f0a7649c421f94eb0296210452c816f021e06440c781210fa222d629f8d5708da0cb419284d311691f46236832524b91cc601f816e815717b4055420b895a07ca094c203016a443a055c62b088a102c20e80ab06d215cc2b686a901b2311c21085750a8614fc2ed8ca10e62240c196812907ca095c14f93f707560a3c14a82212626186c3e8804921fa082a3e8d08323d904a662380ab050e0a7c12781288e6302340a586a92136) (ReplayFast.packedGroup 6 0x244c9174a039a960cf42a08b0093af2d542a280a104ca54c49278319069203dc33d80f927a103de048824d0d4603dc68049d584ae0e2c9a993e9049a3184033807b09d516962d28aed065e2c4a2ddc5230142301498982688a470244117852320d21a845d986db05262d52291c09128d6191432185bb0a461fe22ddd46b0ade301447e85bb01222dfc977932303c607bc8468b908b7702442dd946b0c86191460280a116fe09a414983430ea207e2209c51d08263c5a493ca7f0a0614342878b6892433fd45c18f0c91fb08bc47e8425842a466421248fd80a60284880921502e120de01e902290430efc2b047f5a51a316a3b3cb7f211d09b6048888f04d91d860a494b922421d8410e9483058a4fea3b0cf752972014c9ff46118122085439086108c0b18148e747298cda19d42ab47238122223c52c471b812208544904711891612346924611842a24fa1c2c0910ada1a8434f85af0fea0e147b1452da88a0d5a262c4c5078a0ef46ae44c59f9a0f2c6af44279c72131473584271ce2106c13f8d94898b131468f824f098a347c29686111c7200ec72384271ce2158c72e8393084e39c42b187e70eae460a308c4c51a3e0f24296c2551cdd131671c802f084e39c42b1852d1cde0f3413f82731ca21d943f287ef0fce1d5482387c90ed61d5c2628e6d0c22391c85192f72166223406390bb041245fc0734611884e39c41478c6105ae39740b2869b28be0c1403b80790c2203148b7452d8796109c73885631cba05941288cd31c8d109e71c852d0776109c5c18e6a884f109c8ca8d1e8a5b109c68f88211cd638e45c18e6b0a5a0f247374427883214b47378e6b079a109a262d289176a131464f452d883209541288e6b1a3e391c1e58e390ad6347c027893502ca3972213ce3917161fbc3d1840e8717041c34294af071625cc12486730cd6323a0d4c44903510d8e1b184271dde09fc7ef442784f60a0478a43639b7638c413e8e0885f302446cd41f780fa05aa0f8c07d010623ba036c3e300d90416082930113ae0be44f74105959a2852048c091082e04120f4c6971a4904160fb810501222e7411a87230e36095c020928728321bf40f481f10272109a0f8c105012207dc5ce823504ae0e7429f928706c651a20f4c52d020a02440fb8b9d046a095c1ce92870e361c8c02094190dfa14fc0f481f106c60744a3445318f3e213c388452d883602421f7d247218107de0488b8907de4a642038449083207c43b085311a8e20dc3b3805301be04140fb8729096a4914a468c3517ee09fc675849b19ea302466f8be108ee14b241bd29d0ec202442b88105106d1d9e3b08b89012215c40828767179e4a7441bd04b080e005441b94df124d1d9e5c487670a622eba3b3cb890ec22f4c1f78b872532037c5ce802b11fa11f45de8cef02be1d9c3c0812a924f14c416848fd8202040c5dd929d179d1d8620b80908a63041482f809088ff057c0ce800487df49b4048436991fa275450543678aca0fa20a1c6cb231a142c508410588a2114c93d40f580fa020c0124091812204140a18ab101ea2f620a1c091020a30e423f80910ec204141b38ba8820b04141b48105183a050c13f8c96828704143b083ee820b04145e18035124e2e72082cb9d0afe2f0c2988143020a2ac401d886701ea1e645ef8bbb208e0b6494249a78aba47aa3b0c09100de49f223fc27f19f50fbe1b38b9486d32ac407a8bbc86cf03ec6bb4365a33e04fa199c4dd21f9050e6f18aac81230fbc5e18b9d06ce0d8c60e8255171a024497688a107961d844e98755208e0f5c614935909c60b64971409186d216f41f78255171a30740488c211786269c01a814306ca0d8c33881650796277c4f583331405050e3498c43059e4b742b3929d0c6630c423f8142934f04141f7c09123f20fbc5568531059d1ea6080812487df47e4048827f04f62f04655436980a64a62048c0911786095494c80df06d22e341f782cb18850fbe5ce804f0ace0f2c66b4369a532037c12a91f917862e744d3836904fe2f9c5d64369a5ea2f0c5ce871b03d20da45568bdf177a14c45ee8b8717763acc9d4827305b21ea43cc83bb17722f2c60c8bc70fe2170c00683ef0195269e12a91f92532037c5e181f703d20da44d3841d17262ab45ef8bd309224ad25c9cb9d04e22e4c5f3c3cb211502465e18b9d03ee07a41b48255156202442b5827f04e24a6406f8be1134e10745f38b9318ca31bc027815f092642aa5f0cb9d175a302464b804f02be3c6a048c25517862e745f08b8d183a013c0af80910e5a30fa048cb9d04aa2e340278c1d17c24b9455891f925ea2f0c1be81f703d20da44d39299182a037c048876119dd47e60588de381ea2ac2011c023003604d46f14427a8ae47e421350e38d2e327a809d01304fa09bc72c50139c8609dc7194eaf9d5e4e9a702cd81079e404a461c04f079e1a54a2c90e31185067e1ca87e70eae1fac42786630a6a436a0cdc19b033e0674702419b83363f621e3cdbd0a5101d61e3805100e9042e1bf810aa5ef013c1e68cd69ec309f47204eaf9d5e09f47b04eaf9d5e09dc7715243a64e490a974cd05289a34da950c0ad0f6e292499380d903f14a462fc828ca37f51948df52859832002c11f522b8afa0f0c2d351d18aae231c3fa8702a2d300dc409928324561e82484c0211211)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb49af4bc38a362f0c16481d69787103405f80bb0a324714338823111f24d8c88690308c3f329c37b86f50842075c815861f0dee041c2b986e30dd61bd432390ed17865144609461f994e1bdc37a84210c3e19c481584b50861187e37b86e30dd6329c30f8453195626541564cab8dc61bac65381f90ae619b446d4ca78ce21bdc08385730bce4dfc81886f70dea23e264bc6b503f1236e14380b311b5323e149932698d7146c8e2471ba1fe541438d4c5b8cda19d447b4be586aa23e22a1c7450a852cae02e920c93b31aec8fe45eb8bce17ac2c489d88dbf071c36f4adb840e4cec67e8b0b12fe48442e2882903be477a56ac737154b2fe40ef917a906b472441a8b3695472bb41ab4aa18ade1b6c2ab4119838e041c08c4a9f8ade16246354a6d91e615bca1d8a6d0aad2a761a890bc953715cc37585e70b1a155a549c63103f115465f28551070a4be2547c5730dd6179c3718be09513193ca4a8c04950f0f242ae839494db173422c4a2f80ba016c45f465d8d9619720cfc567033d272e01a85630725258e3598ada9273099c92187b70a8a15340a48ad490ef1ad49d8475d89aa12f450747318d9e121c251471b94da0db20e9c187068a074a31dc69721611776107940c8b7309f4137919a89e339cc1e18e7a86db014c007808300fa1c6a1afc053001e10fc030871a86b74e8c03b419983320f24595419983320f141e18d7083334c647f1415b86be272c551815b03322a3c17b8a870d0a0d6c5d38aa486b70db42cc835b1542310c4b18199151e10f692a893886db0664547835b15421d040ad835f13960bdc5438c4312c608245518ccb154a0cf449c85df06da1f649ee865724990db63548aa286b706645478aa306be272c0ad82f71eea2a1a0ccc35b06be272c55184d503322a4a1adc2a906b650d4551435b945e2a945508c4318ea258a0adc35f1396316c551815b151e1d341af89cb0b7a13044118a9c833319c463d415b86be272c903835f1396310c4b184d51526082421e836d0fbe202c3bc87d715461a0c8c6815b088a2a6a0adc4fd06b6310c4b1835f1396082455180c923b641bc0ad875d0b7a4ec40cc8aa5255e4334517850115422a7c7129144887b0cb4551833d065e2a9454486710d7a50cc8ea435f8b72310c1568c4312c60d7c54985b915422a8c31d874529060d4c1968a2f213a140c54f84bd08aa2a7462c85dd299e1a0c21e84f08c772a945518c4312c616e45508c75145e508c544863b286a2a3a31dcc4312c60844552833718ea28bc2ef8cb3153e0fec55180b30c76315c35f8703976643322dcc35f15262a8c2dc84bd255e1a0c54e467d8296085438d8731213119e6046887686bf2a8c1af8aa50ec2114462180b30b7a4ec434086b5011a19e412b841727cd19e69d8871d0e8a1d8438190c304ae0ab41ba891286bf1144550873f1886258c5518761150e0d7c63a85df145e508c54486b3088a2a6c2fb9093236a0e7c33c867d24062a72637c41b07c92a8e551845118dd2a8e5518c4305592a8e252821d18de2a8c0469099097e2a72637caa309a62a4a31dcaa515360cf431d4c438542310a521c33b148531968d88a1698b713545494c439886114c5494c4380a613544e54c3f8bbe44ea61ccdc31b4530d637b81070bc9165e8e28597182530c614b82ac846f08dc7428d24946f28dc4a34c2b9b1609e413f8e329853219c9134c219d1e390413f8d9c983b3b5c76c84df1db5306615686091f65305666e82ac812302446db4c1381224742604c091254112be04884ae97ef02448564bef81224da25f6c0912211179604885e4814f02440534be781224e1a105c09104150c860488320911f02444474be18122454a27cc09109f1193e048864e97bf02448194bdd8122363a5ecc0911a752f4e0488e0093b302444ec4bcf81224c7a5e5c091289d2f1e0488c12978702449bc4ab781222ada5e0c0911fcd2ef604893ae837f02440df4bbb8122403a5dcc09127350b4e04882d289db024427641b3812206ca345c0910d152ed6048916c975f02448174bad81224b1a0e1c091038521ce0488872895b02442564ba9812245225cec091251d2e560488e189727024475a4b8d81224bca5c4c09120d129560488a54838b02440e24b8781223d8a5b4c09123e52bb60488cb0959b02448934ac781222fb2558c091194d2ab60488bee82af02440ab4a7f8122434a52cc09114b128460488fd4940702446e349d781223e2a4eac0911855244e0488d0291ab024456348cf81222352400c0911001222e0488cf680070244001458d8122163230fc0910c3d1fde04887f68fe702443f947b781221eda3d2c0910f491cbe048872e8e4f0244393472181221c8238cc0910e311b6e04886da8d5b024435646a381221a8a420c0911081199604886648c5b0244316451f8122147a270c09109c1129e04884a6893b024424e41d98122076222dc09108b5175604888ce88b3024422c41fd812207f20fcc09103f107ce04881f28b7705ec4454523931202d452e438b87ea416a08cc091035e43940dd800280cf148c47e80a10b764c4c12b826513ae0e2c0338b550a8a03b407b81190599019e04888fd0a4616ec98980a104ca2d542a2825713ae0e2c630841b049a2754056801b00ce01ec978917527d20a6491094350baa070c16493f31406) (ReplayFast.packedGroup 6 0x6c60d881bd03e52d3620383e4967300ec68c4ad9807200dc6744aa38a8a52fa547c62d1969287e25e8a1e950730ac6c58e4304e239620e8d0e503a1046e08d92a688f711ec80884951d0d290e5218ad894472da437586db153527e604690c292e30ab41288e6091ff395471f82731d1523b697791af113522567cf8aa2817302e4050809d18312026670905d11b919ee18b83568a27252426b89848a1328ac4e78c8d13cd089e1089080825f2254444412d825a04bc20d8da8825f105c20d812f0e4e04b46fb8df508fa14249568808825f1c9c09683df049e49b48ca92871012089c289879f109e106c6fb84950d9e128c6f0936308d646e40974513806e30a2113d195083637ea096c3df01f649b48ca8727250e202420b812d04fe2a0c0188fc91f8a219c33d819d0f420f0c3c18fb7000a05646f5412d882e465476f8407025a0f7c9438809016203ec3938edb12023b5c24a86cf01260e7429f8227233e11b426e945b28c6144a113c3df250e02c4936919503d629cc52e910b1672134c538412da55a04b4127926d1012105c20388ed04fe3b6c76e8e991dae089c7a348ed84fe3b62096c727232a3efc20b84071f8a04b47dd480990123b823dcd2830f42002c3dc4809883637f4a90827f01523f2a393c8091b26107c39343bf877e5352393c7271b26202671b827f1012399a393c8ed1cca106c3938e3691db398c20d8e5f090a0f2471b841b16ce397a393c72704aa3472404c2710152393a393c7270796397a393cb831cbd074e10c81d28d6b00d4017803b1a090fae1f587270ce2202400787450d6a1a9a404c7270bda179c1f5867110122e042248bca90130d5408347278a360fac37dc6710ddb1d1488586a687d7146c1f58355284e1bb460388ed13b2443a37ac3df27bd1bb68e28ca709dd1b9637286ed03f10546123815087d7317c1f58687a5aa242a1f5cc5f21ee317c1f59031020a410426584c91792251c30783550d0e146c2228f8714162f0c33a921d220a31b4a0284ff0162288c815900a8d0f187c481430d82f2096c18645539ee6433224fc08d0b7a19e486190cd12250c7638693dc831742e464d414d83c6154a054c14d0c5617440548157815617ba054d2210152022431582ad0ba2099c3a4831d292d053631585d1011208bc1478293015617bc0a682570dea16f45db88ff0e4e18ac2e880ab0bde08bc147814d04ae1bd45db88ff07ae11142de83bb08162dec210841d053e106404485db19764cbc34390c304ae16649cc8325185a055c6518a3b22ba02d489c83390a062d320abd2e727f10536055840b0c5617442f7828f05260a7c895822f04aa2fb40ab890f029a01f404181f1196e00920a6c14d0c56174405585ef0526102c12a822f011224ac82d8061151e3ada0a6c28f052618ac895829f0156102c2e885ef045e09545f68157121e02248c7808d010a02040c5814d0df6240c378849e8df71af489580890dee187c47f90eb0442483a0abc5d1015617bc044822f0fa640ec00f86fb011a1c9c5b486eb0c3e3354558822102ad1c9e4818bd920611bee3e980190ba240ec0558089045e3324332892b20b61bec54782d48deb0a4c04485d1045e526c2f5840b20b624aa24fc6bd052607e4147841d0ba208bc0558ab1093e1bd412b862d15420d2c38046f58ba208bc4d78cdc893f0a4c055862b0d7a08bc2e881f9135e107418e80890e4e4c4c24f87010df624aa24fd21d0d7a022411786f7064e4ddc0f8928b24190c7635e862b011217441178313063a1bd4156828f0526243c0fc849f083a1c042b9940919aa102c5588b9d196e416c8289313231e24aa37ac3130d7a1bd43fac41d0e011bd6189837b03ca0c7435e862b0ba208bc37a85730c92102c5ff8809153618b49b184b9034e08bc43b90308f7b156c8b4467b8d2a00dc40991b30f3e14d442792a28b973e9c22a42df88920aac2e982df01f2161415085cb1bb90b7e15382510cf60cb407c8585055609543de8f7b0b6a11242e992a91ba219c416381652a361fd41e583c5184a0b7c2b047f580a60aac56089f913d6499ca9b47bd85420aac22493468cf71c5c39282ab0aa21a9c9a4446fa92a191c920430f9b2a0aa46bb841b0c5635c420f844708a218bc2d58623061e54ac20682ab001e363a187c74b0db619c431582ab016209640508cdf054653e468387f52a623d3c3de830f284619ec00d868319f611bc9f985411932056c4b880c72a1e1dcc3bb90a10fba413c53a92d116a536566bb93649b1f39fc283406380c650726bbc62f0d52093c315862f081a0aac007867100ce4abc73f86810a0d35c6228844728a64d9466c92af182e4d926afcd5f07960f246c24d5f9ff20f3c6b94d4ba0a650da69dd2870d51302e6058e17078a344a68fcd151a0a09f46854d1b8ad2204c119802d1a36348a681c05b088533ee6648b2b241a016c0604cf782d21c8a678c16319e133d601693a08a1300dc284447b88f611f4692450990261e843c18799101e4acca4c850920c925b6664803d12da33fc42b849c99df159c9ed4ceb8cce37b466fc0a1242933069b18cc0924319bc86e905a87830f044904ae99d2a2ba266ec08d2061113604583e501fa03bc226800329a207ca66bd2bf03511a363468e5a99970d545e14cb185220992655d3f12081304e31181f886db)) (q (ReplayFast.packedGroup 6 0x337602982ab1de1333e1ba82ac9997107470f4cc99a4a057c6c44cb1853e056a468c99b16d62d445b788d114e1329e4d786aa8e3719745418493184905b6029800f017602fc0b641cf827206de10a871b036e073a455c1391155325e09c81ea985b09d414081da985731bc22a4c1d8b7a417a5f7c57f000e269a5efcb831d5d23d600f93d88cbb23d432e827304fe3762313c213042226122a8c325209a08da0fbc6270aa1051e0a381f6804700540114b2b8ab6438a517c02117dd24261478bde903f004c4844117822e2caa2a5c013103d100e1a68a2e8063100c018424b8a96092a052c0a51961187e30f8cca978f00ec67a462183c637322e9c6210ba5192e0f78bc6895b192c25648b1801e014c458432183c60c8255bd28b156d301e010902897eb003c8134bef80323e82105c64b04152f1e0f18bc6978b0adc1764b7997ce4a2a59fd2bd0c71168677185a11dd52cae2558ccf28551c268f093dc8b8b171490881df0e1220a2561c0b5228a2a1e89791da840f0d04103850f0bbe30fc38694e6945f48746658ac2920305843934871a55237440af8a8290db0a7c126485782e249b435448339a3e4ba413f827b1ac9207e00f80a111b90d6e7998fe51ae608f45bc835a901f123439341318176245410a81af02622fba274c03d19be13a451788e48eb3157454346b58a16463230cc5f90ee61de48508859252208d412b85990c31197671482711f01092e29d854504963af231ac6850b6a116a316ccb90592525a2dfc4871a9915ee35a8c631a5e00a46d640a7814e43622b3c5671c1e00cc77a4567807621c226fc745192d128e0b38b2a8937100c018901d24da126c20180311a76407224dc40300620f7c80e4031a38236b40188e3a861b42843e5830c88bf0d0c8de4391a0824f54275437da1e610c2118cb99001e485401e891512d908a61148d1d0836197c6aa42299a82356c13e94a11aa506ae0fc90cd171a1a9a085c0190022215c0798cff0939025602b80a90ccd015e59f8d7b00ae02541659520812b374402b841920f22cfc5e2809504e23d6435787e50fe2042c6a282290b82173c7aa809303560fc2114c6af0fce1d5c3f5884f092209c431580ab25ae0f2434a83910bde3d14a9686e90de208c48988f188217102c7aa86af0fd6213c3f2880f0fe21244315810b1eae31cc26f87590c6a170422f8f452936126c11886e90de202441eb8f52821708a42e0810b0c6e0b147a242298ada526c36586e90de2128c31692bb1e89042e2b6856b044a0df431588330af6207c34985bf07ae09447a9810b1e3102566e88057083241e41be8bc5167e3aac76d840b1dae172404a82cb2a42159c24886af0fca1fac427865d1d5608a41628ebf0c6e20cc2bd886d0d2649ba436c62b0b7e0f5c1288ed502163a6232eced71d561abc3f287f1189e35140d5c50103550e46319865d2285025676b8bc51db62cfc6e8841920f23aac29f85732a421abc3f287f1189e137487e8c1c80af374420c87271ba22f1459f907900ae15ac1388f59092631fc3f787a3012a204ca9040958e4e09c47ac8493033a18ac16380951e89015e6e8862b178a2cfc02b82c717ea240476d90790e4e3afc04ac101012a0e442ae83bb0aa2351202bd079167e2f1476d8eab00ae1c9c6e8952119de21b43f28ebf0fe2102c76b8c4f09ba4d8c60e4bc5883a374259fcdd11b52107420c8df71bde00ec2b5848523092cbe05f8048923f420c59f460da7de1834137827b1bb5206640c88f10b3e29f2472c107220202840d781bb123e0094597829103f90bc665782f08ed7023450a41d587be07521b2d3bd2a55075694382d500825064943810703aa106c3b5836502d2059c03e9027111e37723b5c0532785075608381d5037606bc05e80bb093a239467d41d580821dac03e841703a91dae943926d1d6d14c6298881283e31dac626414da90608740f88f9b029a29664208430906f3f7441b8e2d1e2120de13e90908877109c7b08e8e83e31d3c0298455043a0dec38b87152906069c08381f1185a05cc603843b19aa30ac86580eb178a223c87c8ca6887708746168173007e1d3c0298455020e10ec1fc807d14b107c63a7805308aa08741bd8717020e103441b919903e120de10e883700a605cc0788cd5199233840124cd580c2340a664c0bb11c920de0098836996f11541fc844283e308741bd87150e9e520c0d38053020e30ac865814b213212dc0b78be3049e01f407594eb0226223c0f8929b194f49c41674c9b84220a2e2fc80c7206e45fc1454c2d829630aea41843083e308741bd8713020e05bc0b981f10cca129c0528328985305c408388ab007a2452450c16325051ef60b0848f079e1ef23b5c7ef0ed62282479c697033d1b067b38f768bd717b400786eb0dee111420585eb0d8223dc22181e706f51b062f685e7001e19a4323864f086117ae20594128bcb17ac2f281a70e92003c14f85bd0b621b0448185e7154117ae2f290e903ce07940d38749001e16f42d889030bd61c944798647226640c22f5d3eb0b9e2a822f2d0e903ce003c20e85eb070a17922f5c00f0dae17ac9c54a878792460c8f48a86980f4214127916297ff20d44c48c6d16012f66174845c979716bc8df4bc9943a1b0c35f85b2978715947d84bb7877649e444f4b9d8796350a1c5c38b08a9) (q (ReplayFast.packedGroup 6 0x68e4f789e1066226da0c4c1a30186062421a84370e6a32c406385f90e7e0dac4f78c7523ee461c41285db09822bbc3388cb88e6b030c0c4843506d627bc0d184370d06202c26a8ba718ea2cda21bc36b13de469c40584d514b9068e21a895d086e068c4ce44df868e1af43388ab309a3107444c443786a219c400792751a0617b466584de886b062421b8434893f4794837443781863a341a2835306d627bc14f880b02b613044128c8d15dd10d6683836b031227bc3a6829f12761354a234189886a317c09c942329060cb410e800f018610dc57b89790bbe08448a6850109fa2bc49498189016246643b884d103e6283c5754437886a317c14f80c302b6096c646815b0186267464d806f089d10d621a9483043a1d3414f8761093e297425e88b314d510d60d180c3053e31540ad899d230e4dac57b427980362eb20f5cf7b0d4e545c26f910a8347081c061c0c316da068c33880c316da068c53d8b5f097a31ec59941a38346030e0618a6f130617144cc41a396d6030c5378983133202d4101893116da419c62a8b1906761cf4a0787df105a1e2c3bc81eb23b62d945a786bb04f213f462c91fd02ee063407a81a30242431a13cc9831332030c53782030a5108162da94ec83d720b4061820514dd030e0618a131306266413c8b19041e07ac3c88b6c8187030c3fe427984f250d45b542798186134c59941eb81862ccc4c18d0709a62daa061c983086e260c4cc8767142608440f584fd02721cd42948827105220ac3e588610eee20c458c851701862d9441e8af3066e498c8b3827923b610d2418c98313321d9c50982110f2307ac27e87350a5220c43f092d08ecf1d9c0ac9067101648123b3c15909ae2dac3c89204886f1d9c5b640c3886e2db439a81eb09fa260c4cc8931016246640e180c3207d07ae09c89fb03d5283e06d815a886f260c21b49fb817602fc49889149307014c50984530ff9241e19e918c91530c343eb488b8d762a723c8c63f142616f48918b6d0d522c643c88acb02c641aca47833d0592109a3c8c5bd0d52448c4458b6d126253ec5b28791073604f40428b2e911716f4a76480b8b7a3a223c8c5bd0a2e0fec8c488b7219a47f23b3c4371426419c90287fd0ce216f44834437926204e4227807d011a3e6c33e8d07086110d62228b4e874333cc46d40cf80a6310c50280cf13f60aac50985990f22216440583a1141e1a0c42890a114ea09642fc8437073e10d41f388a901f203f4109807b28224c240f68153002613f45d381d118c90f8e1f1898300a627bc2298a1e87c718bc58c85990ece0f8c2228b0d10f60ce427e80b10b7a02d487b9141149d1d9e50f89ef04aa1d9c2278a4e8ecf095450f89ef0c5e037c22a8b190b32065c68e815b0cde02a42e28b1d0ece4274196927522311d9e22a860b09fa4fb41c5870b11160f4c55187669a3b065c2fc930b27da143c8618c591639287e26a8b008ffb135459941e18ffa078450f4d198246109a477c8ef0651206640c860c934f15fc4d34cbda6aa4e5a1e9c57107a632f2683c671001e146c681835523a9340e35c86b7232d328e71e827f1b312876338862f0c56146c50e9076993b04e48794aa195421a84a5d4c69928220d456d887f1495047e0a2811e986b08749f04c018e9a329a536c37903f128ee7af8fca8f0b03cc66f40058f0a123400241f783ee18bc2d885bd08a6003c5fe85e70e510e1651b890b128e0ce41b441f78c5e0e140fb8a3b0b5e41fa51dc6250cd629b20fbc1f7020d0e163178c350dee041c1c2423f85b208fc49fd04506051ee62b281610f724e7a47cc40d0885171628785c4840b08142818c008e0704140298ca30e0601bc03e808311f231a43a1915f147604e410a81eb127e320e27e918a98d30414381808d223123e60828703011a02c447c91188e0704140298ca3028e4574151815b0c5e095c11a8703042231a451d80b523521dcc8509115161a112c88c4c69889e0412381c8f9020a014c65180b50e0523e60a3915d0e8604140298ca304220a8c0ad91a919061ddc196833b105628ec29484fd11f11c0e2278a3a828f04140298ca3001e1c0c5678a3b027208540a38f9b197619f42184acf8e82083c05a8c6906761f7c3c5877901ce457c0ef806f034604840b84703820a014c6518b1b193a28ec63a8acf0e06446264ec105027232ec88c4703888a2c3438180b5149e29e61aa851b11f11c0e34d8338834b04840d246c3899212ec53c46bf8d7e1b0c381475ba5e251ca271c03b087f128413f8dde811f023c66a8454832302b499e8cd4811707cc2708190807700ec20b803b24da406464e83c3200603ec6f5815909c638c478a90170116349431c8489033a4182045c03b24da406464e83c32006022c3ad843f20e651c23adc08b007649b480c8c9d01f60f0c80184a31bd605a4007806109c638c478a80410e461d6a64ecf1509c638c4019803b24da4064924824f26ea3d0a271c41b00773ff401d83c909c500ee78a8ffd007605d41c987e70eae09541278fcb2032460c7a1408b9e2a023404584e384aa4062045c08b1ffa16641ec9249193a400a045cfcb01160eec6f583e12492400c80c8cf5245620fc3aa9047049e3d0c83e84e326b212647de901099eb15949e04cef820e4e3a3e9c0190fa60eca674c5890c4913be277841d1ee1) (ReplayFast.packedGroup 6 0xeec12a80bd0c5e2a7c128873d086a3c8c7d4802d17d208ca0d1c02d06ce0fa42b59297050e0d6a082c95d1e6501ce22983388057190c03680bd06160ce4015807308a64a5c2d881070c5e2a7c2b781050392010c20681af0a7249ac05d8e90820b07dc1858643017a18bc0368ddd0cce0a4c1f58751175d01ce19c845300560ce41858107017a18bc54f8459017a18bc1288643252e48648fa81f706162a7c0368599059240c443e91b90cce24841c2402b86720f740fb83bb0616095405e862f153e094401581051a5a3a7c3da8ee31dda109c431802f0ac64b82015c33907ba07dc1dd864304aa02f43178a9f04a2166439e872702c200ac7698e991dbe3b544078563072a01cc06183e30fca4c3491241058616095440a82fd059a01b418580bd0ade2e441f5833907ba041c321862f153e0944082854126c62304230861b0bae1162082c105295e068a17ec06d061602f42b78b9107d60ce41ee864304a24e7428991b9295e11ac77982fc8a271c0c779851526c50bf61f190ef05fa068a19cc0bd00da4102185c0bd0c5e1a7c229859900da02f43178643065a0c2c8c685130d42111443d86be861701b405e862f20ce166403680bd0c5e190c0fb83dd04a2191c8dc86b91932195c19c85130a663ca4387830b088a264a19cc06d04aa166405e862f0c8607dc1ee82510c8e46e435c873d1932195c222852501620ce494b86bf1e521c3c2f8830b0a96282c5cc89008a4b149427e806d0b3202f4317864303ee0f74128864723721ae464c8657088a10ac1f388990d7e3ca4387830b1416132c49246bf93da135c58846b99216251c39f844506d221ec064833909fa451c41846a193e6135c592469f94222002321c647054e18bc321800f017a2a7c2b789e08c9f15343228649197d190e32181f7017a18bc54f86470c9e0d4487488cb03ca4a6c25b91c50a2a1e42327c3472152232c28a8cc08c8f02f403690308c8702f4128806d278d180e263870288b302f4036856f1136191c327903085bf4a7c33b8643096906ae01080a1013e027444a41a98d7651ea05ec62f0b5e1a840d4800f0356141c05e82df286204d409e92970a9e25c216fc2cb03ee01b496d8ddc817b02f412a81f70b7a1ae433881ab0352003c12884550c06335c22c94350d7e1474493816311fd06ae0d4800f171216bc350869f239e06aa0d4c5af05be07dc0d482cb0d85140695481651ba10b7e2de869f0d420b7c0d541a9817a16bc12a81f701f22e3443840bd8b5e16f4036856f0b3206a415382a10a0202f433893571382200c89f89b70ff1200e4fb8207136102f62b7806d0b7a16bc0d482a70b320a842808671017a27dc45289c5191a27747b982df08b102f633888af120e084c10b84fd089202f440188b1865a437c4f44501916227fc4f98923137a19c4514833d231a140425e8a2108ca286a491ccfd0a1a260a45cc4c70185116e28589ee844722e44e341a9801e16bc2de869f00da15bc32b845508b6248c1118a2912a227340d485c5137a3a341a2832d13ca096c6638a210d7e315a111c22300da16f44a548b9898e056a111c5bd08aa248c94b856f0d3e16bc007845b04aa16f40fb86a100da166445c8223065a274474689b7840e26b2491c5af0d3e1a84337860b035522e62b7869f0b5e003c22d82550b7a07dc350806d0cae166494b822313a2081c45c89ad13860d14746445b9246116a45cd23b0d66214e42988612a79088e108873f0bf2031c98482230c322144a8890a1016242ec12c825b1bba22e495289de917313f449d83470e1626ea401c73706e21f7442a92eb100617dc4e447f994524bac4e846c381f23772113c5f9018e089a35cc9010e791a76285850f09aa26da219c0db27d501b6317856f00da10cc2c48cb504aa43448618053001e1ae4a678b93043a1a7428346b98ade10cc0368589196a09540b890d100a6003c32391cd1766426c34ecb8912e110cea1e806d0d3a18bc2199373269910ce036869d0d720b2421946b995461ae422c44338d3a095431790c300da014c007900714220534219469d84aa4344861806d00a618bc12887f90d3a1b0c38f85af0592003c1658327252e323c73085068d87095431787f90b5e4344029800f15422e344b881710d3b0b2c0a64433a1d6115449081a880db0f742198cbb00da095484d91cd13f216c414f81f70272014c007856f220202b49b3842b02720b2c0d3851c886732ec03685bd04aa27e42d881f70ade10cc84d90d1239a04e4029800f0d3a0b2c09d92ff20b21474517881e88673154036c4330cda32ec09d813304aa4344029800f1136094494b9219117201b4012443399760b2c2b78cbb0b7a27e409c84330d3b13f433b929f0c8a13dc4934433997616f4219825104aa07dc1dd81590d3a32ec2de89f90b6204e4029856f253e003c28e840926cd1a766b08f2d1fb60d9c774443393f204e42b7867725de28fa1acc6c308650c2e34e83590615278694f8a8892f325e44aa49999a5e09f46b9497989ae26aa4aed39f0f421da41b392cf1e6124c6809842691673b4495a8f9c91330324418c5f7212a45623fecad91c751e4693582cc8e7b07dc39e8d5a845334ac114906c8e7b34ac39e876784fe342239ec1f7045234aa39ac41f1ab110de20d841920d910d62b58bc286633fb419281131865)))) (q (q (ReplayFast.packedGroup 6 0x22405e84530892041c067833d2a6e26d426a8a5a820f041c4e084d51281041ea9b8a0d09aa2cb2067c50f067e1c2205ec0531006114c05e820709aa2c2a05ec4d51495022601080cf05560084044409380420aac05e80cf0113041c0448453168d0226155808908a6024a083c2ab08a62c1a067c0cf09aa0222067c0530556135451440bd817a0eec06740bd8bbe114c0108941161620d48c64093867a463426a850f14c5022602982ab138226f48bb89f280430a84049805301120fac010821701f2107409381068127085c07c802100a602241f5841d024e176c05e809280430084029808907d6050c2299441055622bc2ef88b882870084029808907d60aac22988af0bbe132c0614021828613f4010820d09960aac061950d1885050e10b80f9024e0084029808907d60a84083c4cb0556135422994468043041c010814309fa0a8405e41438542014c04483eb054e024c155818313e627144fb85f9110230fc42881dd21ee42842a981428307014c15581e0828745849184107828613f4029808907d603e4077821701260d2491a8107177a0a8402982ab03060786109918d067a28a4a8689d083070a9c02981a081270a9c02982ab13d24634150809313e5050e029808907d60a9c07c82171162049c15080bd04ca46347c089c504b62772093c34921bd02f6029808907d60aac05e8a290a16030a05ec053042e02241f582a701f222c405e89c513ee32349d989dc817b014c10983112a6e11244e44089811203e402b4089854202f401580f9054e022400980fb015a114c95b842b0cce145c01583490396099c13280170a9a006400f93e316e62edc5cb40bd8112065c00980fb01be03e415080ad017a3ec47e48dfb227a3eec01a855d19160e4a05ec0f90112199c15080ef042e0d541a48aad0542099c2a28621002603ec12b8c1102aa113405e40b7865e488a039d45304ad005e16894f32086303a009c2a700a6114c2248073074a13ac20c80fb0836004c8368dd1002e0f141e78a3d0cc637c2039c2a10026005c20d841908a603ec05b86cb024e515c393906d02c201cca2083cf1479049e2298013002e177c66e86cb0542106420d8dd1082e1b4435486210ae251c46a388e6816f03ec20c841b0026374400b8453016e515c393906d012a03f403981610c42386c51e8257079e244c3779440816f106420d80131ba208bc20b845300a602dc2a19040816f114c02988ae802702dc153845300a60aac0098ac1098e260a009c0130056105c5e884192a2e50b42298017019f014c810401381f60a9c05b80170836112422980530026274c12b9453181609fc494401381f60a8405b841b08a61aa4866857728ae095c80e844908a6514c00b841b083203ec06f904b0022004c126845d0a8a1d1413482e1017902de09380b7054e114c22483a500a6224c27584c709aa033a093c0b70d0a114c22483a5002e4ec405ec0530556492c0f040b788a6014c03ac44907624d3a00bcbd1002e105c20d845300a61aa41539457295201d46a381d7188237540c1832d115e537ca668143112501d607d8075054e014c9ab8453002e1aa4a2b84490832105ca5482a1190e0aac4578223180617f405b89ff13d626cc9ee40b78d3a3812049c9c513ee32344ee4017854e014c05b9031016e0a84128802b00ea105c20d841908a603eca14905f002e321c0f59517017a351c0eb8c410c420cb481a8092817b114ca14801500a6417c20b8407138202f43ad84f2817b00ac07e80ef124e02f48c683e2816f09442299429002a417c15091b900560b54168832d181e024e229905f00ea106c20c844901f6014c1558093158221c4a0d953513d5024e02982ab1172166430a885b0fc2135490f84c713dd01d603a869317a101d620b841b080e106422980fb00ea515c06f8d5b1f7637ec7e28727012600a40ce80b70ede1db43c08763157633c4093807080eb03ec20c8d5b083637ec7e5844908a6037c03a8fc91dbe15a41388f5d0cc63edc1e293e48cc7106c20c844908a6523482b8589267e0a840a980fd155a199a03ac0290ab6230c03a8f2728a63eda323d229104911be341846e8c8705d403993ba8ba33fbc706827f08e904be444812f1121161651484cb16d913a609c83ea83130a9c0c440f381e613a22b7c571196915ae24387028a6b161c2c28ac7280114ce337933e8a4b41fc126451385ae0bfa24cc25f21b205c223bd145241244d222cc7111c76123c77d443587b241021fbc88706ad0e56333869b106d0e168c9904a86cf157c45385350cc50d6e0078c5b144617aa19cc2d505a20d0c94d430b8e4e11dc2478fc0843f01f40b38169007e014c12782ad08aa014c00780db0e464afa0f5c74503d507de2e8892f07d9068e318875080db473423582ce803700ac2da874d020e006c2a680cc803701b410f85bd0c5e11542da802b03ee1d341bd81e7020e1d342aa82fd21ce006c0d142fd910606220fbc02b18f618bc10f84550056520c746874d06f6079c94581070b6a068e7bd86a7019a39a4082c3f7088502f6397823680db307432182d4805702f43178251153e0954321830b06720eec0fb83dd005601cc0368b83020a26646ae4105805a0412036c0bd0056190c03682550e7a0bf47c6848510fe43da082c1650346041217ec647093200ac19c83dd03ee) (ReplayFast.packedGroup 6 0x444c2068caf0af20b1c0db8131049e0edc315862f055200840a4903504ea53ac58a85b9173d06de1548131055603c401e862f004218ac0db92151592028c18782750372107c7579059079212147b592b51e2106e618782ab19c2107c0dc83b50d9a0a821dac30f0556107c0dc8ce106ae186c150c70329be15020dccc330e0506de1db81b7021600f41558cff0546111c10a82ab001e46643fb41b780420aa4317830f05420aac07882cd0c5604c475782ab0c5603c438188e3079210ec7b58481201904c601e82ab20ba02842024021804200f415583b700fa003c0db8747088e04c490a8ce103520c3c311843102961fcc1da41b7804200f415581b7076e0aa4007862b0262485466f8357061e0efc363841f18d206e4a3043bf861e18ac20f91fd28c223c40dcc4d314f906de1db8021055603c431581b719d500861df82a90546111c31586670c5e0f841db8621015a4cd40dc86650d9a04b40108d9f1f5e13f44078f88837318bc1f081b9076e0aac6348357063219940968fae87c318bc1f083ff982e4aba1f0c2a907fe18ac1f0812d147a0f246cf41b9877e109429e839d037110961db9423105d06e63158667077e0edc10a8139055615142ff85d707f610ac223862f0c6213f40dc8cc3093a0a8c1548add159a3ebc3708f88880b0edc09c82ab001e24521ffc3b700fa0f847cd82ab001e10c433e83bf055618ac0968c690c820a8c00b8667015a1be421543f9888e27521f0c3b70556128c0b480f107c201841df888f17e90f8615580f1076e05a415584a3007e003c1df888f01ea23d421843bf8c5637421dbd0410c5e20441d2cff10eba13aa1b2c62b06ca41521c3c03f19ed0d96315860f184a15841df812e867f41541e18560802f005c16a4333984a0f2482a4327984a41540978a83063f12343ac40f181e233ea188c00f1836456c68040f18272128c078921485ef0a3c608405380a6003c17b8a630676463427e850f168e19c40f542f782720854a778b3b0976030a153c01312fd0a8600982e104ea0ab2131ca4b0a222c2a059c0b3054e085c9fb923f042e09040a48cdb178a1c9417b932b04c609ac551825684c7085c66d872505ee2f6c13a82a127ee00641318cb685ef085c12082b904ea336c39282a127ee020ca9780f50a9e32da170c21727ee10c2153ca97054b13240ad427584ea0a941518a95152d0a961539295042e0a940a482750c1e246406382e1041e2fe4188806f00fa020c81b87770fba0dc419682f70272184448a4311854e4a540638275054a085c0a482e117f24d7c17bca65097e297a170cb09097e2c0a153c2750556262a152d23f04eb085c22383a484c7455c1db859122c508be9ca8ae7131e2a5c532921f018e22a210bc2172232274c1178a79147108be11789d300a6243488c9295154908be10b911913a613f41318be51471085e88c8feb042e28e411785110e0508be7f589d300a6243488c821715aa28e210bd11913a608bc10b4269840e292a131c50d0e0508be4e9822380a6003c21242179156320c64b41e18ae618ac37b84e7280214b20eec57d0afe3cc20cec0c701922a420c1c2cf05a243941ab41738abe42c20a1c72b2249049e43c870d27ba2be201ac0351d9600ac6a880351d9610647618ebf04aa34a40f882511d2d00d60a18421006a107476486cb1d7e369c09386f71aa21a5c24888690d5d049e6d38ec104ea049a01ac0351aa2106420e81731d861244764417382e618ac8a180351aa2156c20c841d081610840548ec31d923b146d38ea918fe17243f287f118e6313c1998ec682e700d4168414388323b0a093c0a91d5100d62b9862b1d7e106420e840b08423b0c7648ec51b4e157401a81270776507c1c983ed0fca1fac75487f1102e313ca8a84dd1d8e49ac71a819d09261a6c0b184db29864c52093c0130c56115421684191d8610846d3840b1d8a107476485730c560fb475493d70fe21f9413a82a51d820b2c71a40fb820e011c0778169043a014c007813307ba106c203825704860ab40129313015d03be0778cbb01de011c09380fb011a014c007909912222d341fc879481f7014c0778127008e03ec00785710b5a0f84868909912220ff41ff872f135e16cc2838cd10d4d049e07785bd008e03bc029800f0d5211141659483024e141c0ea8053001e05cc48883b918de02bc13182ac824f03bc35480470596014c00790cd01f615141ef891121860c9c1e8841b06ca21d405740fb81de03ec1648c7a820f417ca76947081fb15a429840fb90ae4ab40b840f98ad233d2077c0ef0d52515c2bb839d02e103be2b8947102e249b469d40df883e186a05ec7111aea123c69040938e22535a044d1b908d6482c8734075a7560e1a010c42b080a015a009c013045e114c0298089004229ec820402188a6008402982a7011248fc44992450ce233f427e81ea8027004c07c845300a6015c820841d0bb602243388ba709de0cb404985990e8a15549b080bd08a6008402982a726ae0aac4498075019e2b0425e8a1a819f4dbc30a40758e8a155417b888503d5004e07e80ef01f202249b0801301f6037c03a8bd124ea1d143388093174e0d2c2aa868b04a219fc168864321da04bc9548c250a02174402790aa80eb114c044936100a601d405ecde9063d024ea548089854e024c010805326ae)) (q (ReplayFast.packedGroup 6 0x67615681d3251905ee20d84191a1609fc6b24073894210fc3c44065883e114431784470c46106c032807328a6005c12b40738c56445c35d8747054618bca9886b7238a050418782ab001e06741278597284a10c2032c62b0c5e106c0a0806520ee163c00b8b9b0c5e005c223807280cb18ac311841b02821d1c22382a305561b9c0bd8403017607040da826500ca00840ce40658d5a0194257419d8c5e18ac5cd417b8dce0aac3a38d0113aa005c0a0862f033105ae09c837c8283111c0a0817b051a0dac13a82ab02d621fc285898882d70a8c146836b02f609d40a086cb070e1cdc317862b033a495c2ee806f0162410409c8215234a095c6e8923518210506315816b0e2a1c74117814106aa31aa117c17b051a0dac13a82ab18d218ac43f84fd222e1bf41659041002e05c20b5c17b051a0dac13a82ab02d631a41468747054605ec1b58275055621fc311852103f208bc35d81d989922e3a0b5c2a302f60a341b582750c5605040ec840306aa099c6f6414182f60a341b582750c5e2d243c69089027208543ed80170f5605ac3df8257158a050411a82e4870f0aac634428d855244640bdc28d02f60aa41c382f5906a0bd21c3c021089e0a340bd83bf070e27c48c643bf8c5e1d2c30789190b5619cc1fd8ca685eb25048c6428d82f60aa458591e705560aa44bf8211077e18bc2238aff0bfa031c58591a3104e20ac8508777051a41bc11a88c482f70aa450e8405084a2c045828a53149605ec1df82ab055225fc0638a1d149618bc21d82f4884b2874202862f084a297453084ff08764632212c405084910ee19685e8884b4d4467e44058c561d2c1ffc6710b010efe15482a3151a0efc54c8a1d145a0fe467e43bf8c1e0aa41518a8d067a463402982a3077e2a6450e8a2d07f314340ad43bf80a60a8c285815a80a7030c1df83f90186014c17184bb16750b8e3a682e280a70fe40298b0687f3030c2648b44877f132c4ff434da43a0d3430f8704876f18ac9c543b58056095a13dc27d04f6384a1c3cb430f9d0a8615084191dd90a861da81d51a5a0a84213804728ae50a40b983cf082e3bbc2ed83bf1dd10a861da82a11dde123c090841708363ba40eb9371070d0a861db857716e204840ea8d2d09fa0a821dfc7050b7d0ede20b8ee8876b0754696841b1b5600a41ee81730ab20f447728fff1da10e1e2ed86570d9e1c1453942a1a6e2075c2138ee900de12240b08ece847f186c7a78a4923f5066e427873082e73e8c0cd8fcf02e6109c246819b047e3f3a107c20f019d066e0ea8d6302e605c4213815f0836109c20b8fd90336075c46441b782ca1cb20b9c1b702e60a8420d8fce85430e349a982a082e70e1c41b8173070f07547e7801305420eec078436585ae30da150cb831dd508fe95a8eea836f20dc0b9c0a90c1904c602188e481d7003c01e905d11dd016600784a3070d0086228801782e618ac317813101d60ffc00b82a1049e3a942c180590d2606dc01083b702b208fc17c82c70d5103ae1da80ea85f33b2c6f3827f1f2d03ae01082a90c0609d200bc3f9077e0d940988021076e0aa403e82a3076a005c155800f0c56128c0b4888f05f21c0c075853d28e217421fcc3bf004218bc09883f9055209d431583b50666105c2b5865c87f30d94098862b09c50f8626e8db0877f16ac1b2c1b7059606dc163862f06ca04c424d83ff0d260edc127808300420564315860f02e64b1458a93bb0b52211c42487ed0f920e4c8aa830286cb0efc0db82a900420f8413a82cb0262126c943836487c304c4315862f250e0cca1b2c131049e18bc1ff8364877f18bc0db82a31c360aa40108275076a0b2c0b992870e062c547798601010e2a4a0b9c1b7077e0b2c0b943bf877e0ed4098862b07f20f8454143f9804204c431783b70556003c31584a302d204cc35482a901ea09d4447833f06660e742239072877f0ed4098862f0c5604841df905502e60f861518016877f093c31583bf04fe09c401b8121076a0084307855f07c200ec34b863b01fa15fc79d8da11e3d0f860908172877f04841da8131049e18bc010862b077e372c09781730242373c6d0869701fa37221dfc62b0c5e04c448b802110ca1e6c3ab860f077e15fc34d85a2877f18ac3178131122e008443287a10f0600dc09083b5036e41541df817305a10efe09082c71b4221747104173836e0b1c098824f0c5e00841db81590c5605cc01b83bf091a4a1c9dd88650f3e1f14202827f07c23ccc1fc8ff8880b37147088de507f31a6c43541738c56183c0b989171b1a36446ce857f05b21a6c18185a30f8a21120b9c62b0c1e09fc0198e4b02e63a3a1dfc62b006e0efc13f83e1195204047a088a102560b642978aae87c318ac3078f2102e63e5a1dfc0370c56183c48b9283020236fc6f381738afe1a6c0b943b5849e0edc0a49035237210c2150cefd1c2e09fc80041b9843a24e20dbc131049e18bc01083b70e9e06dc0a4903529d609d40ea862b037106de0db83b70e9e00840ea82a104ea18ac0988ddd00fa18c431781b9059a21cc1fc42a182620edc455862b006218bc9dd88370e9e093c307869307fe06e42a384270da62cfc2d041b9906e0f241e18ca5210e3f920dbc62b026237741db82ab001e128c0b4888f026603d2098c41b0262093c31783b70556003c31581b722c6) (q (ReplayFast.packedGroup 6 0x34bc77d8ef51c763b4c34b815f207914d6242870286b716f439841f7883a0d6c2b6862b03ee14d42ff89d70e46450c750923683ef0d6c2b68251005610743158e1f0b9a006c2d786410bfe510c0fb85cf23e21f822e6c56d0c562a8c2f785e511250d6e20e862b0d3a17341ad914328021f6c20e874d06f6078c30186a88fb7107434e85cd06b618ac8a1841d17fa102c91b87130e3e0dec16981e309e90d6e31586bb0e921c041ad870e8b9b1a741a88157883a18ac8a181570b9a173c91b41578c56055a34ec62b055a022c12b91570715190e86180ab0d3918963158ce6815302a402b4593926615f461343b78116189412b430b8c56176c18580c321ee3cd4434416f8832435a082c66f0fb503661bb86d2811718ac1db940104aa450c0828455083a465420580ab112a4c3c1ba837706860d3c66a8b8701b220642c9949102de1aa401f86c30c86022c493829f064a221c92e4819903222543158c91031231e240cc40b0c5611541db80ab261e33543ae8105112a0ddc5c39195083a30cc5fe868307491cde5bc875c876f18ac22a8819020a1ba437885e70bda0edc30580610e6d206640c862b18aa0ab240cc1050c561bc437480910dee3ada3acc62b08a9041608285e70bda09543ac8895029a4102200c62b03ce036c87482ac820b18aca00914304aa226422a841d084202ac05481d7020a07bc0f380db08020ab4633837b0e9a2062082c62b015617bc054845511360534820862b261e0414450c74d170d226e156824f1cc1226601f862b081602ac987862b011e053444ac24f112718ac22a80a919ad224654c84eb18ea28b2208c41122e522269a28c5c910f3f0c34d86992029221680f81df207d1b162738b1d0a0a2d4a334c62b076e4e943df45eb8c5619a437187910bd518262c181f2801f182400743b78c16036c1db42a185423b8a11fc0ad047d16ce34185b28c8b1914362854290fb05c407d83e483d307a4393487b9e4a3eb492c8d588f1f360c7fb92591e7d0d861b080c70f1d21a643485588ffb087404690988c0b2ce45e387fc833b26d44d894050899003e00786048027004c0ce43b780260eda098c013026103ae00980ea80b3004c02c487780263062188c0130621060e007818283c3003c0f04549802615220fbc00f03ed0d6e009835a90eb004c4bc48698026311224cc00f09310bf600982fc90c7003c60040f5801e03d242ec0132259215e0078c3483d7003c0f54851801e340a421c0131a0d189e00986269063004c615482f801e23d2045c00f0115148e00985228e53003c394482780262342412c013199d023e009808e85e3003c1784817802625ba31ac00f0c6908c60098230814f003c0534391801e0e4222fc01308bd20460098cb6819b003c06641d1801e0742404c00f1791200e0098bfe8ff3004c42147f7802620223f5c00f11d91f8600989708bd7004c2f545e5802617922e5c0130b950e2e009838a8fb7004c94b40f1802603c23e8c01312d91f3e0098e7680c7004c03147bf80264e2a3dac01315b5128e00984a28f57004c51b479b802630c23cac00f15111e460078a9a8f1b003c43b478980263052296c00f0a59104e00784128f03003c872477d801e226a048c00f0121030600980c08edf004c81c476d80264ffa3b1c01312b51d76009920c8eb7004c007902c8eb3003c5f6474f80264d0a3a5c0130fa11d1e00790d88e7b004c6f54737801e2f82398c00f170112e600784b88487004c121472d802644a2358c0130d611c8e00791648e1f004c495470d801e46ea384c01319311bf60098ab68ddf003c71546e7801e306a370c00f1d791b660078f168da7004c48146d1801e4f3a361c00f0db11afe00989968d73003c9bf46b780263382357c01317c51ab6009932088cb003c23246a1802627f234fc00f1f3d1a7600793668d0b004c680467d801e1df2331c00f15610ea600783a88a73003c29c4643801e307a09bc00f026d190600788d48c77004c5644623802625d2283c00f0a0d184600993d08c1b003c5d94603801e30ea300c00f185d100600784008bff003c60645fd8026519a1c4c00f071117a60078a248bbb003c4d745d5801e24f22dfc00f122116e600989468b67003c95545ab801e23ea2d4c00f11ed168e0098cfe894f003c25345a1802643522cbc00f0ba9164600788c68b1f004c82e4583801e22f22aec00f116d0ab600982ac88ab004c22a4221802608822acc0131299155e0098950804b003c0124553802625ea2a3c01312ed150e00785568a83004c4ab4531802625aa297c0131301148600989548a1f004c4c444f180262642277c013131913ae009896089cf004c4ce44e38026266a26dc0131341130e009899e8943004c4c7449380262592247c01312d111ae009895288a7004c4d5444d80262512224c01312bd10fe00989a88877004c4b3442580262522202c0131309100e00989a287f7004c4c343bf802626921c3c013129d003e009800e86fb010c9e1434594763b82172c345204a24ea155d45702590a3627883bd07923a0213ac9f509862c8201cc48d00721d62082c013001e26bc60b810484cf115c11acb1b19fa29c20bdc17b106602a463e422f8bbe014a0bdc17b083635749a98dd683a7004c999417b9a5a074c0bd8d5c83a700ac6b38d2d09164ad2029c14100a5) (ReplayFast.packedGroup 6 0x15cc16f406b812a049c055808b0b2a514c03580910c56046c156824d213632aa08dc0d30c5617bc6748091053e10743a88b870952154408d4127812a33a40458256823718ac061802301a651b40fb409581a602443158683299a025435486a70ada09447b783ed0bde18442998e60812b0244341808b005619ac355874d04ae034c315857307da00ac01185950832025429680d7a3ba0d5a04ac08b0046034c1918a3f26a6200c17a82630f6a292a011c0d30c56008c1a48187015632b2011c62b00460ab41a789950e261c5410c80d32286024404a8415085202fc05d831129ee15748ec409581a618ac8a18023055a0d3c4ca87150432024420e94f7205622748ec4023883a02ac069862501ae049c31584212286024401190630186025463d8d57069e051c02b402381a618aca00809108ca11148a1842101a618ac2ed80c308da43f408d802303ae53d40ff832d0d7e32cc362412781a618aca00809108ca17bc21084190776450c0cb812708da43f408d80ff1f3253d43f0816f17061234782416f883205bc77a84891c7505be210841900ae0614244816302dd06165348d9682df39e46718ff2824f10640698091064a02562108419081618ac8a186770f2a53341ec80950ddd035e06986250c565004048808b01ae0a5c14a840b084211543df9141030a0ebc3c081d7065a0d3c12880ab08ca3adc32b816f0e12034c31585db115e049c4b18c9482df1c24069862b0bb622bc0938cb3162d035e95f875881a718ac0b7809101a61af42f385ed0d1e1ae415680d7233905be2f380910bda1ae431580d3055a035c0b787450de206a436990cb223609020d4c1e7011605bc3a285e7012217b435c8201096233a412b84210e2e18ac06982ad052a02442f385ed0d721d1412292c90f7e150c31986f1051e0b0412880d7059e0444a38808b0d1e1074365857b035208b48db82d31ada35fc56b8479042e0f345228fd3174a063a169c703148622ca0d4c5e70bda18ac06982ad048a150c378828f05820944a38808b0e8a024435c80d70d1e107409e8551035108060b786f10bce02442f686b90c56034c15680d704020914120d2bb059d0806069889283531c0c0d48a43177d079e0b786f10bce02442f686b90c56034c15680d705a905be31580d3055a179c2f680910cc6107435c80d70e0218ac06982ad05261e6c30593730e1e0d540b783d907ae095a0b7c4210122179c2f680d30d1e1ae4315920300ae055e100890a81af1bac371877f0e51034e1a890e903ce18ac2f2878d18aa1d242f6841d0122034c67786d70da61efc1d6845481a702442f385ed0d720d4487481e308161b3431585e50f1a19b462a86e30f22474a048c0910c56450c048862b01a6035c2b68ea107da0954210815702e204ec42b415782de225c06bc0d702de055c23386a901a602440ab862b083a106419280c3048207da15cc1f701850906315834f0c7e1b4a0fbc6a9124e221c5388b6f18ea138a06bc0910c5605bca00815708ce034c01585730cee50d4a53851d124e07441ec862b2802529c0e8824f03121a4c1dd84190842159c06b8b83140e269c78541d184ae0a7c20c93e682df055c23380d3012218ac045816f005615cc33b93bd10c6529c2a2825722ae19a422a416f8862034c04881570c5650d40c4851d0aa1034e31582ad01a60244315840b08aa189465040d79dea3fcc90b8fe081a718ac06980d70486093c04885bd280205ba06bc0d318f602443159143280215cc74983ed1cb639840f781e701ae0244315857307da055c20e842103a2249c0f08c6681a70244315875103ee034c8a19401005615cc5b488db07da2e1c3488241057248b4346918f0c0d07de31581f722ae0a5414b87be83ef02443159401076d034e048862b0ea2450ca00862505a60d6c38e87250d220a7415c80d303ed0d6e31580ab170d0b4e048862b2802093c128824302dd07de31594012286463c12b856d293618745c387e12656237434881ef0da60e6c8528095817e4f2a048c0950dd21bc4048862b06a20d2c15680db0c1611143df87d3179d025604884450122025421841a9966a148c4444095880217b42f3841d0c5617ac39894430dae16242d687be812318ac0fb8091005619b45b487910832115404683e4812317b42f381f70d1202440d3841d0352055c31584190842115465d92fb064a1c0c04a42018bb616e43d591d706d107de20e85e70bda024481881a98ce22f2c39840918c560cb41a8835501221e344ac81a905a607da0d4c32d06a20d540ab81a9040214bc5268b0f0a064272100c1570bb617dc862913a83530cb41aa80910f1a176ca9b820109b62b3c1ac4091865a0d441aa85e70dee17b4048835b0c5606a40fb895905a718ac3a183710fbe20b40ab82d3150212fc53b42d385a6532c1df42d3816a2fe406485bb16ad07de59284bf163d06a6196835106aa16644ac85e70dee17b4048835b02ae176c30a80cf10b24dec528878b0ef232ec86281a509b5024631586e90de202420abc41d03ee055c0d48389081618aca009143246e1c4c38f88090da60b4c0468642871310740fb8157035218aca00914316d20e2491b41a98bce06a4315840b0d9a2dec0f181ef031a43a443b918f0e5246fc86186d282af07dc20581570dee179c2f686cd06b627e481845cd9dee))))) (q (q (q (ReplayFast.packedGroup 6 0x1594317832704fe37e40068d9d10ca1e843c18037064209f40b982a31c360f9c0cb80212502344c0af80970f5238849b18de6801b0c84317827d02e60a8c70d800d004206f41a493650f6e30441758090801b18bc19385c30c1e09fc13e8173064218ac6fc82a306620aa416282f9059638bc2b283570612009c3cc879d0f761fc442582b50bc60034367945b1c4e137428e402784fe18bc13e8173059638bc15182a9273e3acc0138323002e112c04682aa86630b2c71786210aca183c36584e90696178c13280a5109a4cc433287a31d66344a193c62f064e05cc13e862f064e05cc31590050c5618bc4be826f1f050c9e31783270c560cc48024327864e0cc64be840d06410c9e2b2862f1f7209fc1398e1d1efa0aa41518065251a52846298b5506120c4c74185451f2a21943cc87bb04560b5c16c8f3901ee070435143239a6a09fc68943218c5e18ac82a40319ba200c4193430d9262058c6f6430b81424f1494642ab84421bf20d5c0bb0f01052e34a917c825b514c99f829c81e705c44fc814b01e60f9422887510272044c27690cb0a3a1c7427d4113829605c409c8023085652740118113058a0b2c2bc81aa8227008c0898eaf0a6a37b2089c02320b103ce1e88417080e053c27c40a992b2113c38440418026095417a401380660bd400984210151004e76994171f62367c853827d007a03cc05087851f3a107c3938197004207040858fad0026009414884e10a6e3eaa019c40705ea49b41ef82ab0d52105c20d8033008203746d48ee11db61b3c2438b6f02aa1fe2020c2f507be04b420b8033083649b415586a9049e0104112830b111237e46e08dfd1be637dc2bf86cf090e118c6fa81d502261cdc5b7838513b203d2185c27f00670bd48ca812d083637ec1ef84171f8a515c093926d0d524924243803302721fe2019d26d232a3f241278f270afe04b41ef945724923b7c20d8dfb00661cf47db83c323650bd617a84371aa90bd617a80231ab50bd61858d2b05ea09f40bd42f585ea176ca508d4086171d9c69542f5871a1c9c2ed8d551a5641b46da873485bf41d46b542d380e619742488c2485831c0c10b82c10332280c08b907f06490b06a5e880106610ae62d786810d550a5e01181ff285a17a48f1416d827208540b64263950e2e820f5c6710e8a43ea00ac0150e8a008c338858103fe0cb453d8f7b03d62ed427e841f0ba212f498d4015877619c43a294a90ae2417ca1480152a4651bc066424185460e2a116c455080e416a100cca308f63a2c8048483202d07fe3388745123e21443fa41e78e9621da0a2c145280d079605a873f1109078625d84cb1371075e2818c6c83130aa40c441d195da071421541c38076332207dc1ed01f506a664290ce832300640c84185827230a20bbc1391ba505be2688cb882af182c219415580464ada0a7c015105d051e01186de806b00d476641278076362208dc023069903ee310832081b30cd418640d78b5a4332069c5af0c6902ae1dd860b08a902569c681c2812318c4609408b81a2204203dc0fb0add01ae1bb81f8804718ac048806b03ea01ec069940101560fb42f7808b0832008a045c02b196a3ed43f0402381a618ac05585ef0b9e4ff498783ed00f602440359401011605540a981f503ca07b40118257049a0a7c20e84210f7e14e437784af124e012404a875080f71084069862b2802024403581550296054c0a781ed0046176c03d855d073602ac9fe918f01ae0ab4126880b03a20ed42cc86d306ee2e1c256931d0822249c1929067227221a206bc09100d601ec2ae839b0c5607d40a780d301560fb42f7918f00924ff498781e503da008c14f87e107ca107425584af09ee1d4449380958d520b2c633407b81a601ac05581f503da18ac1f68f650bdd01ae21080d300d6024403d83ab012a189465d874708160f64057409580d6024403d83a701a618ac8a180230bb6035c07680d9095243f49ad9477073602ac1f68b87012a4cb4191841d147e05ec701811b024e0594502953713dd049e6338485216d046e20e802301a618ac0618c670b0a059428889bc81b3024431594cd20ce034c3158419015617bc20e946d01a601ac3158091299a2ff403d8023064a0f5c0fb40d780d6024403d83a701a618ac8a1802301ae418ca6684b517fa1c7406c83d519b245c4441841109ee0ae206cc0d900d6024406b906300f60eac883829f049a095c03583d700f5036604880d7299a01ac31580d317fa1b4c196906300f60e9c01181570615035e03d80d30c5601ac8a18023012212a40558b87012a1d442de86a901b2035c0f040d981a618ac035809100f612a405583ed261e1e2488392610599025631580951016036204ac62b228615cc450867680f7034c315806b0122008c03d84b3189612dc5fe8725012a093c04686d328ee0ce436a82ad06ae243c8c7409580d64d04048807b0c5602ac12880d30bde173c1f684b70e4a2ff42598023083a025415687e1265607bc36984f902261b5204ac06b084210749a0809100f618ac055859901a617bc2e783ed096e1c945fe8c4b0966176c14f83392136044c27c817720ce015c30a885910b620b404a886902b63244104815d06c1025601180d30d5a132462890b480d70244045806b28a2312c78484b70e4a1d64334825680d7034c048809500d6) (ReplayFast.packedGroup 6 0x8c85e86ff02de187c90e416f8d7a0d1c0b78685005603ac14f90e903c654cc870930516aa1b9412b8545212d0aa619182b505520d3448382b0869b0d34061838b098e202c029434d869a030a191c2b50552142c06142b581860e1c28684ff0646111c15a438781860d340ff832d231a0d44158434d89920d321c0d2690ebe47fa0f5c46b070210940f58155089a46848c684630a4107ae0f5838702aa140c22643818ab20e040aa844d040e14841a881ff08f107ae23d86bb0ab2008c0f5847888f705542268381040e14820aac47b084a0554290833d0d6a15620aac1550ce211aa23dd43508d711ac264855888f313242354477838e0b3a239c4cd018511b6866802b2a2d119e25d80c2888f111c28c446580fe0bd2231c32d03fd115e42f87a488a3194437f422384461d1a1c7ce311b72384c5ce8d1486174d8c835872f2572119a13cd4c50769064e2c68279179d04369b194df05a103e60738b29080a03e42e28a5681f3039c5948405064e2c6c28591351056215407c85f7175503e6202832701ce2ca458d850b226a20a4430851716221c2c3f48ade81cf189c20283270a2a03e452b91910a322c441f380c9228a20343bd80e720de02c4037914121ed03e62028327021a0c9c202819321e203e484e410d8d9a31641f38b1108ee03e62868b1a81d317e445140dd957e45ac5694099800e037435482d507be1164271832d004601bc2228b510192084407487770fba487c58d834f08a1001e03f83bb000e0f7c34c869b01262d9c7fd400787be026469282d1004603e41dd810d000e2d9c73d400780460eec55e8e7d049e39249ba91c1000e09cc143830b24c90436011857905a2447c0868085049e46e423083391b42237c1564099877600dc04c83df01264dd41278e4c813301fc0b186a90ed501fe22b807f00de010404c8563011a0eec1278255071e3a6476e87e50fce15fc1ec87550eae436c76a894326d9115e03f806f00820eec5b3409980fe01bc020802307762d9c76f407f80de01041c680230132122c24284571f9622b47708fc708c601fc0b481670e8e223c39094aa88c74edc13f8dfc88af01bc0208473090a026401183bb011a0b2c0378041071a199c8388b83276e3b62080c1011071115615580b5061d114627180c314e21fe42e2893716de13f444584568897318412b4447881a0d5418b80231bb90c5e28d811b21b9050e15680a1017602e41ab869f062e0afc46d8142837b19b40de422f845e05b221fca170bbe030a111c011003201f42df417d850e0ab20b6c8af09e2014c0b6806f044605f454c843f28460a7c5858ab5231910fe278816d00de014c1118937016a299a111c835034b13f41118c9682db069421f816d106910fe0d284fd228220d20d2c4f10422014c85a882b0eee20a43c3844f02e20694533443b8e2a16aa055c4c90a1d003600680aa83a700340e94437801a226a0f3c00d03cd0b0600682c080f7003403d4433801a21f2116c00d045903be00680ee885300342a4421f801a087a17ec00d05f9030e00680c2883b00344184419801a209a20ac00d1049023e006808e8117003404540b9801a02e2208c00d0b951006006879a878f00341e343ed801a1db21eac00d0ec50f460068e06879f00343a54243801a090a1e1c00d0e590efe00686b0876f0034a5e43af801a49721d6c00d1b79034600680d0875700342f043a7801a419a1c5c00d24090e260069316855b00341564385801a11521c0c00d0aad0dc60068afc86c300344e6435b801a2d621a6c00d144d0cc600684c2864f00345924323801a26f2190c00d154d0c3e006843e85d7003421d42db801a2dd215bc00d14610ad60068a20856300344f942af801a29da155c00d15010aa60068a28854700345934297801a2dda13bc00d155108ae0068b7c805300a47ff4225a82a114a0dec591028717642a141418b060bb206fd2fb28ba43f204cc80f008101c67728eb104ee3bfa033caed0d09005e34a8a14801b1144038800d0c5e18ac0a080171a62066420d806680e301c4223845128a64d92048c3cf106501c61ec801680cf302c1e783c304fe35e2032c671052d015613d8dac804f103406f40219a2e049c13f8d38801b1144223800d002e4d92006d453049e183c029800d0c5e24a2006c0210c5e00343158d8526ca183c223845100a6514c59e400d8c5e159413e817304e600340138197004202ec05f81c7036a07049b282a3119e009407f806500aa3d6a032c0bf01760ac42a28ab9088e018a02acd491cae057ca0540278042003403282730c5e09f40b982a9004e019c7ad40278c5618bc13e8173001a0194154807104e6009c02a94a1058a3d2a02ac62b0c5e09f40b9800d00ca0aa4038802706ae0a8c9b2868504e601547a582b70cf618c422e40719846019ea50805580ce239a013c2af001a0194317827d02e60aa41ab8309061e0a8c9b2868504e600b49cf87990f421eec3b4802700aa5284223814319da3de202ace5700ce0b42013c2af024208ac16882d70a49003630783270b8618bc13e817304fe15941c082250c560c845eb8df905520a8c0068d9d006e21943cc87a10f3a1eec3c187691096178c365802711ce0d5c163830905f2040411582d705b20b6c6e5824f18c2344c70b815f00a201543d4875300e2080c04c91ca804f)) (q (ReplayFast.packedGroup 6 0x6a41398c871706429a022c1c1103602fc022406386ae19d40de4051805e005c163804d0836005c015824f07ca165414f805f0e56435a026c017084200ac127804d051e074c001928c809b093c00b802b030e013473f82050a0e218c0f3404d849e005c01782cb02e24102017c02f000610bc00b802f00d60b34324824f0056106c01193bb00060dac7578ded1262349c026815f10de1fbc3e48005032e1adc28982c2805f106c00b802b055a093c1478421005e01366938eaf079a3dac0b98f8304de4542017c0170836093c156828f0842018c0ac8d271bda00ac9dd8eaf048a181c1f684010162061c84f893510de002402887e50fde1fc43d18095009a00bc5f98ee5270a3ab4773842d0176313a017cd2700564eec757886f0fde1e8c3f287f102b224d40288009213e00bc365807117e6026a038c02b192501360c380170056093c156828f083610840318d2702b24eec757909f126a002443787e50fe21eb40268051018a00bc14380b1170601c4365809b187a3c0c75d85c9189e09740c080a92395026e7b587070212098c6624071855a0a3c00b841b049e1084693802b27763abc0318159126a01446f68b8300e2061c1f68607213e002443787e50fe202543d68287048a100404d8707198a516c21680bb89ba44940b880f324d6533a04dcf031d7617249eb825d085a0c241dc836d147d0256058821700a608440ff822f02da1dc404d8e0b12820254a7e409b9fae33347b64063855a0a3c00b824f0486106c6938eaf1bda00ac9dd8165079624d400580631262019e0d580ec80c70f2c41c40458176165a00bc41b002e0b5403582ad051e09141278251079e0fb41218043030e011435480230af23abc6f68d270796059410b90d707ca107c1d4870520b2044c4dd404585aa06ec0fe8044802f093c1288063055a090c1f683cf051e019c0e381cd15da0b4408a8016808b02fc04d401782e2008c0228c33002d0116022809b81760092033c41b00ce008c021863b04a2527c03182ad051e093c1f681870af2050c20f86cb00461aa404d870305ea0d147b480e1214d026e011809b17e2121c77d809f9ffa09cc7bb409b890a122c7878d871705019e12781710046018c156828f049e09441f68187083e1adc1688017186608dc022810d266e0c4200bc6a90e06350439383451ed2058400b4063853e019c0318441069e01ac168829f06ee0dd403381ef01360ba40fc824904a2027435b874f279a027c01185790bfe1474075409f804615e42ff810d1175026e001817f069e1adc3d2406780d60b441ba837700060a7c03381f305ce05fc3454067883e06d403582d106ea2954001809f032a137414f825106ee07b40338f2b0e9e093c3b790c7030e067c38f933909e60b5c3298351084215e42d48187084201ac001829f251a0dac1278251070a0eec61981f70136082c6b98ff91cfa2fac77c420ba56a3c444798f1483ef35048538f69119a1d9476b93b51d55026e31e809b0b9a09cc5b086c10a120aa204dc393256a1f943f787f10f920bfc18081f71e02026c75c41f791e649440f4419f80d60b44001868b04920ba40fc85ff084215e20c3c40b081a061c46c8409080e1c6c6128dd1049e21c49548a8304a24154a2593bb126a002c5d1418788162364206825120aa37446ee840708120b2c03982d30d2e093c82a8c25289615ec0cf40f79b72369440e8da681d30fd41c240d58e9a496c22b406b8086061c31d858f27220274051806d059603b410e88e9108219940fb806b0a7603542db843081ab095c14f80f680d7061c021858f2722028c03682cb01da027431d866503ee0874420835100d61c4c38f8bbb08360a7c38f809d043a2104474815900461a1400180e904a603dc63086c901aa1072074c17504ae03a415883bb24f2022a074c47502b61664074406b830e010c2c79391014601b416580ed013a18ec33281f7043a21044748351058a1a1435b820b00d61c5c14f891304ae106c54783bb049a107c37342b1970650fc5c183e9116903a606187cd06b203a426d424d8be2056428e892708d20c9443d878f0e1a1a6420c420b830e010c2c79391014601b416580ed013a18ec33281f7043a2104474835100461a1438a820b053e244c20984f504ae249c20d8a8f064a0f5c06183c10bbe1f320fbc023120a08147bd95170bb217720f1c5df085101b602181872722028c04e80230b1e18ec34280ed043a069c420837b00da1c4c20986d9124e41620c3c043000608641a78e8d132a04e40d781350e2a0a7c0c381f5013a1b0c25385ab0232018c1da8d5708ee153429f8653097240c20c3c1af0272010c0f980bb0aba40c20c2c7330bbe424a0b7c60b01b623e2001c343000503ae0fb80c281af0dd4390400381ae061c49d8713065202840c2829f16aa153405687151d1a086407581c90262456c00191d281d7035c14f818712761c4c1948b551d1a05bc60282d481af035ca4e85c7013e0ca4389837b043a03b206bc1e30e9a520c16a802b053e1a143d9867301ae095c236845c81af03ac5ea80d70c89078e16a829f004605bc0f187130d8e54c41bd821d18ee107c82c41e3853e1a1401580eb03c6093412b871517b22e120f1c68501d600ac0b7832903c6095c1bd871512e61492126c68516aa095c2a28973049905be3a483470d7a) (q (ReplayFast.packedGroup 6 0xa2002c02f004a50d4421800b04ae0ab4143822f032e008c002804502b20854a7780ef277601344968e8f1ff2502c04b89e301fe4034978803a809b008c0058e4b29c23cca022c005004a00bc421800b04ae0d2411780230fa2126c022921710ce4dd43d08f370fda1cf45c58f32808b5314011905504d614f41ce802997063fe2002c025005e50d4421800b04ae08bc0118ea71e22390c2bf80050fa2126c01440059e22065c0ac821501de4eec77c85a7000a2122014c0231dbe002c75382ad050e00a401d8673073a0c7c77c4029a7ea20fc42390470fda08f424b8eff0e7a3be2012c02f009a19c40b6822f0cae0114037805300c600a414f8891004a0e12014c05312b20142012c16d00a600a444080250315018e0b6805312820d0440b829f145a084489b405180a2017e18e887880a309a4029404d808a0954354802e808b00bc0248045053e006c20a85fb00a622441a1802902d90116024802f0b6a00ac011800b008a07fc16a822f128251c47d28f2f1fbe05ec0f88fd0808b0ab4024802f0b6a00ac02284fd0046002c196804d28e2014411787450d4e1554066867f243243b42fe85d1284101462da804d28e20ab40158023001601443a286a70aaa033433f921921da17f47f78523071d01462da9471065a00ac27e802300a20414a50838f231a1a82028c16d00a6081c1ea404d855a00ac005804d11ce011a026c02b05a20ab43a28851001e05c42aa80d30a3e088418a8a7f0821012e0f88ef88093002c12b4047a57e0e12022c02f0016095c011859900561bb411780450036250441a8fda808b08bc029832d008a0a7c44885f9008e08fc41a802300163c346c08f3d1f8a405c32e804f0ad201ac96688fe808f05b4117805311e2184c5308c7509dd0116029822f0046002c1ab803711e23c346c08f3d202e013c2b4913920f500de074861a805f2cd401b802f09420844029873f226a471c54b829f09420844029873f226a471c58480b310fd00de2508211123a246c029822f02da142c89c8c3f00ea17d42f9855b0cb247ba017c4ff0a1a2d0453286bb18ae0e12014c053191a081c520402589fa311a00bcafb005d002e005804d0046005c6e8869b04a24152005c24f006e005c026802300522a0c6e88045004a0dd41b58187255221c480e83070f821f1c3e287f10f061da43cf8047176201dc03c85610016012c2ca812510da02d418584dd1b62204c433807300564152023c251009a008c00b8c88806f00dc00b804d004600a45418dd1004a0dac02383070f8e1f143c1879f0092093c80d40498256040c6d9939f1efe09c47114037802e01340118029150600dc039802b009230942408db31706093ca254049802e0134011803700e600ac82a802915063744012836b008e0c1c3e2879f0c7236cc23e84170cb900de00b804d004600a45418dd1004a0dac2418db3006e15a43e18047805201340118017049e21c2012c025009a008c00b8dd104a2415402480730d2e093c954802915060b74168901d055a0a541f68045030e007c60391110d9618cc329818f1b650096011804d002e00a4128824f0092374482a807325522a0c16e80250f7a36ca012c023009a005c0148251049e01246e8905500e61a5c43882d1048604740b886a9008e0092024c017009a008c0148a831ba2093c43892a904a2012461293bb289624d400587e280930ab41228401009a008c0c38577037a100402486db0cd6068a024c2ad048a15dc2a1804d004609440c38e7f0ced011e0248c8907362802014c045065a01340118017030e0b2c6e880730052090c1f68251049e415434b86a90a02011c4fa85b90ad631b2023c0af0e8d00a601482d706d6005c022804d00460b2c0398dd1058a061c128824f053e4154954869706021f1c3e287ed108a1d945958c250ac2011c7c9839905e100a600b8045009a008c16580731ba20b14128824f053e41549548c610d2e4eb42b0942f193e0dfc2be883f114e00a407b4045808a013602882f7009a0a3c156802300be0b34a4382cf05ca2e1432780630e9203ec3164063802e061c01182510a3a10ac2bb86770c221aaa02fc051051e3184011801704a2013441b8667049e0ab41b5805f05920d8c34b93ad106602440b283070f8e1f143f6879f108a21bc207922b054236bc1408efe80bf014417b828f0046005c02682ad030e20f402f871506f6087403181ff0d0606241c594850c8e14740f0850d0682177c7ed4063851e0ab4026871506f608740288299030e31843928443002e0bdc41e824f004620cc333825104b20e540b289cf141607ac2d0950080ab01546ff405f80a20a3c156804d05aa192c02f83790e9a1d2483f86a280bf21cc147845d00322f02028c04d051e0ab402882cd05ce0ba43d9829b0f6e29245364051851e013412882ad00a2217c164862880a30b5c0118017051e09440268837049e20cc33382ad06d609640288091072a059418282a903d6273c3e3873f018e18640ed87ed2a2209fc4e58c2d054101461478247055a052410e888f0e8d013614782ad06862422022c023002e3772017c8531755005e017841b002e00ac0c38421009a0eec02f8051055a10041278295051e09141f2839f008a018c22282c71d464e4c0548421065a02c41658071055207ac8d5819d13da075c5044071902a) (ReplayFast.packedGroup 6 0x18c3549287004f008c013404780360954014803d081a011ca4193bd011d011e206803d04aa0ab403893bd00f2023a00dc0050046011c034801b10660f2c013c27b00aa0a0477c401b80d2011c014800b0036009c15683b51ef60b3c16a854b0222010c2a7811911f20e12013c029008e01a4746801b8016009c00d8256804f07fc20f800b147e286401383b5059e4d8c192406988360014011809100d220da023c0050046011c20d809102e601a6015857128e20b52023c17b005200140059353098a00ac00d85891ef60b54156804700b24afc0964059852201642e3404787960132014c029055a002c0238011208205c48688471001600a40088257076e41040b88087055a01a404a844f2186008c1c28c5904ce43f42e8408780160ed2034c0110016095c01482ad002241040028095010e01a400580970dba13141ab838509324afa04bc02b00520ab4008904102e202540d190d1010e008c00583850872182c95f8471085613f427685d104690256005825707a608b2043d0410022113a034d041002200a403490410022113c0148087064e1cfc20280f9208200440058a4714ae2b4405a88850242431c9be83b529e5021e19d80112082113c00284c714e101a61968a8526be4e340bb4059837622fc03484e480a30d6c2ef8b5a803308a41e58d9e8027002c8dc83b31ca600648e181508023014402c80290022021c1ab8319055a0a4400987d1298a09540028221034612740f98bdd10ba23ac7d78ca5269e1eaa043c38500520144009800b069610d41e140598052005e156800b008d004e0088029055a00140058083002600343fb401384aa00140118013066600a403e82ad05220164009801100a2095401480050016005c04a80970626444c04340978046423a043c2ad02b20c4c18d825f01ea03fc0a2834b055a0a4c01193bb034607e40438ca5162a0a3422a8225040e502a04ac2ad0526002c37c8357058e0c6c12f911301ea068c0a281f9010e104200bc01300220144014802300160b4493f8313085613f423088830469004e12a802900de0ab4005838d002608b41c294eb257e105c943821f004636841008702802300a4156801100fa005c04a8c97070a104428d80db0a2e068c09b8ba8812b020c1568079870a182c06d88f9271a0d7a00bc34900a100460288029000a005c00883490fa25314672825500de008c03c8095008301041e48a3c812b0ab400583eb012a4afc13585450a7a15342ba91b9058619dc0c14095873e0ec434380dd0b7206141b44079801601e200bc0510fa25314672832d04aa00a403782ad000a008c00592730a9e018402e8be7038a025416881410cae0cfc909835506920f0c86e915b012e1a1c06e83690bee005a04bc041071a3eba04ad27300a202541a4806100a21f44a628ce5065a00a4002800b05860f0c94d854d0c9a4474135827500ae1a1c2dc8bfb06d10256939805d00a200a41568ce50a9e018400582f30e4a0a74189807987860e12028c029055a014403881cf208101c607882cd05aa192401e800b19021adc34287f7298a1c9438f916311ad014602880231bba095441b8029055a001400583c900c62a14523825f04c20e14820843103f601f4394875a80c70754026405191564102026c023054237fc13f8fd0805f008c048883680530a7c0028029005e01342248051043a13540f54051840e4f34229404d805e0014014804d00a21cfc10891c718a214a2028c005005e013401484c70046084439f91c70a5213f48548af50ff24602026c0291466081c26a8aab139e069c025c32d07f24272017c005009641040148c5f009a04e4028802f15162aac19b9201075d00be063873f005d01362478453009a323409c855300a3000c41e404b80964102026c4d502a9012e05888ab027220f40dc8139192e008c005816b04aa105c0184029861e0c84063802918be0eb426a82a9027200bc058883d098e0eba017c1a5207d00a618780c708aa0aaca8785c50ee608ac06c8371068e069c012c4d5055100160178025108650d41568287045e065c011800b000a00ac12a802905a20b541a48045009608a479387271f96013c07e88131f7e1e641b2929a809700940cb802f108608bc002802b04aa00a401182d506920114a1a82ad050e002c02581271e86070c02783e90a562232025c025032e00bc421822f000a00ac12a802900460b541a4804505a2002c0258d2301fa11846be404b8ad2008c0058eb30f421da40258e4b02be108c966404b805a4ac2022c2d10046002c69b8ea71dbe390c78a804f02be149c24184611e0d00a62da82550056210c1178023001600a469b8ea71dbe3c5409e904b009500a62da802b108650d4156822f0046002c09e8135209600a419681cb0692071c022908f11b9011615680230526182c16983be805316d409e904b286a0ab40268023008a199c12a804500510136011829317bd011609e8139286a0ab4005854b02320e42014c0230016370c015802310660d8c027925e800b00bc0128843286a0ab4143816d045e008c0058257000a128c07885d5036606c441b80291b86157c496402980463bb4786833d23cd00160178025286a210c0058257055a0a1c1178023000a0b54339839d277600a47538f1117de3be2014c02327760a1c0058029125a2e0c79940298046)))) (q (q (ReplayFast.packedGroup 6 0x1c0c889923c802f008c00c4013802a00143498aa3052600ac1db825505a20c4c135801f0586004c045400d802a0014349800d154600ac00b94a1035a2dfa00bc00d0cde0e12006c015001e002c0248231001a152a00ac005003a00dc20d8005003a005401b803d008e49cc03080f1001e008c58a8b9f04fa00942cf80171ff1011e00a8005003a00dc038803d00f100de0118394804b0054007803d00e201e401b8004802b00740078025002a4d4a01bc4d90551005601180151abd00be34383eb0053177c06e4025801e007420d802e803b0014011802b003a199c34c8362803b0014007829f04aa0094148802b05aa1a4c05085c7026201642fe80c1037606bc0a38153003a106c160889e804b008c6ee8d270796106c75740218046486c789401584fa352a007c29f000a1a4c170800f00520cf40b680050d26008465e801503b221fa010ca792081005628a8036801f0094002869305c2002c00a8047070a4afc12c800f0042292a007c385000a146c8c8811b001d011e00a802500a605b49008b00802b0014012804702da002c1c292bf002a03a418b81d918d90056002869305c200540118fbb00a6001434982e1004a234c3ec87af002a002c1c292bf04b20a143ee88550c2a167439c86170be6141496c88050f460172023c01500a6001434982e1008d017614287ff0505011e19e836f0fba21543ec886102961852012c0ab00090056002869305c2014c005822f070a4afc12c8015004a146c8c8811b008e0a9c2778547042602dc1b94047845e046c0298005097e003c014914b09ae0cbc03789df193a2b92014c0050d264462007c2110d26446402983730fae13243e5800e804b001401284c914b9009600286930156008419d9118804300140298693213a14345808acf208100561178005002a02c428d8c97003700143499040802b1324291400f9662459c5714005808e00a400a8159055a0a1c00d832d000a008c005800f11c20a740128599005609542d78171015201ec162847102ea15ec02e83cb0042122c1f180c3231a033c95a82890c6e34a202ec57b0046002c6cf809100ba08cc3cf87c510d6371413f8f3280bb34bc74e804f05b224fc11c4025808e0ab40058029002a003c470829d02b20a1c00d80050046095c3548083250e0b1c47e849b2776009491c8d9f0122131c02e40638046365c73e827f1c750176061859b00ba018c724409180463e446f2827f1d85018e654805d1d39009601183c905f200942468397217e1e5a012c0231841005e788865f1d1d005600b80290ce200140129021008e0ab400a800b04ae4a1c1d2806300361f4401188af0cae1c241c28439085613f403a4063848211ba00bc0150d5200a200ac017005600a4023846d002a106c00d809506260b14156800b045a105c04d80631882029200ac01b012a49fc189802b0052011c2d7846d000a02441e582c5055a0a442cc8023001642bc1c281eb05524b7c00a806303a250ac4578883087a0f8a04ac02b0052011c00280910796166400d832d0046002ca8d82d12942412404b81751b3e05940f582a9002a02543e1820f087a09fc4ed8dc505b2379204ac005008e00a400a82a90046408477c40918122011c15680290b5e00ac00d800b012a025c1628313045a026ca1580a5a06a368204dc02908da011c156822d082e018c62094cd0749025e014802b0b6a51c416840958046011c12a802b012200841568291005211b42da85af003600142bd809521ba49fc2eb910308be0c642ee86330caa07cca15840919f245e40c7827f0d9e344204ac02b004605d40238255012215ec01082f5055a0a44014846d1ef616d400d8097012a0b141c2842b0886072c110806304c20c6430685dd03e6045c32a40978af634146998d2f1a6e0e142e1848b072e10b43fd92d88123011c12a82f5005211b401582ad0036008c048841b02ea181404a88151a6e107c154942d2041025605e802304661e7c42792b51aea35cc690866102c6177c15440918016527c7bd854a810700a400d82cb0d51005e023801680d304141c24063808e00a400d802306ae08843a283ff14f6064a02ec2d90606411411d404780ba011c03580290e9a00140118063184a01a4041855528720f2c1ed92a881070014023806b00ba018c0348023184a00a43a686a52896415460b882080d3008c015833280c7006c014874d06ea0a7c1c283431811017602381070051011e00d837500521d34023805d05a20c4c0528c8f23da1a2a02ec05d010d011e02e804700360dd4014800b076a106c077836b00464aa46e88871150601cc2038307082e17eca1a87c10f8e1f1432e87f10f061e7c24a89bb08fe346c1f0405d80360dd4014804701de0014011825510ba1cf43e8805d00b60a7c556833e808f018c01480470ce200ac00d83430ce650d40c4806901060244011871b0216180473f886281230a7c00d837500521d34047cc090709020e011801f0d6e0fdc38d4069808e00a4a1a801b058e0d0c031867100560dd43a6800500461474034801f19ca063408f86b707ee0b8c0df833e80d300a4a1a80470ce2147400d834300c600ac011800b00d209e43e883f7006101a6339874d00fa020c17180f525e20ff415c86d080c7021c023c02923da00a419c82fc8037008c00d8255008e20dc01480050792) (ReplayFast.packedGroup 6 0xd0c132803080370d0c06a4019803a002c12b81970032026c00e8059003602d401585bd004616dc1dd804700a201c40b882d1065a1adc20f83d7186640c40488c4b00060a7c1bb82c307121e92038c06b0086527c31d80a3028501460ba800b05aa171c5748d271bda3abc0278f4c8033026c05a801d00b2006c00580230406065c038829f002e00648d487732142095c1da86f50a0216f41c7825914ea135c0284071855a0eec005802304ae0ed437a85bd0b6e015402581a311ce0d5c16285d304c21b843be87191c1a1c0c9fc401d803a01bc02c801b016a080c07285c50eee20ac03883c70a1a0a7c00c84d716dd01c600d808d003a006c02c80230b7a529c349819710160a7c00b8019277a01c435b8c8100e64c9406b407180de02d40728773214217141dd83df07b201c4260829680e301bc05a800b21762f3411382590a1a164c612401d80de016400d80b50406065c046807f075603942e2915f0ee61ddc4fb82a3100e111449b8b1309fa2d740ae801c80b3006c05a800b0046065c02c8071055a01ec196808b00de0234042825518f60264090812901ca077c3ba877701c61e1c3ee84fd16961fdc1ef80748137111400d408b80f60164011808b0136012402380a50696423a052c0470095026e005825700f601c4156801b0016026c95f81570696437204dc0590116006c05a804700f61bcc27e832d0096174c1eb85150136383484e80c281374d8c3f98bb5029e0b42045c0590046022c04ac41f1695022e0cb807b00e20ab402c801b016a002c3fb808b073631ec12b8171083e0cb461980918186111463883e280f7016400d80b50046065c382807b083e0152045c00b0a96527202ac363001630e441982570cce011c0f8805480f7023404293c280e30164011874919720d4437f82d500d6377414f8a4880bb1df412b405980ba016437c832d0ce200ac00d80b50016095c0378071011a03941ef87750eee1e1c3ee807580ea135c90f838301ce2c8a03ac01b0046080c154842b088a453c1f38ac313d901c61a8805880bb0164015800b032e095c1a887851902027405c84370e51016600d8071032e0174015800b0046107c87a805904ae01ce005803d0f0a1fdc186806b05590166011805d032e006c20f90f5001601cc01e87f700b101ce154805d003600ac2228671016a080c20e839f2356282c2648a0480bb006c02e8071811a021a02ec023003602d40158917001630e41dd805d00e236ac1568287106e00dc49640718ce20cec87b4065853e005a02ec02b0016095c101829f00de008c6ee82590ce2005c14583a6803701740108351004201740d3801a80bb001439d800d002e02d410191a900ba1de442c938908e50176006801700a608bc8d64059855a015e00c8c550032008c15481eb06d6005c02c873f238e44d427e90a900ca494c15481eb002e279c12d918723020e044df80b1050209fc10c835317a63ab200cc01900ae0dac02e9253145501760f582a9002e1cfc02c91c7226a0dac22d40578032202c02b880b0c8e07ac154832d06d648044f740578e9a26541b5805703c227ba02bc2a903d631d432340198032015c31f87fd00ba0aac25f82ae80bb015c3fe805d045612fc14b405d8ffa017423382da80bb1ff42e284bf0661015e00b80570ffa136c31f8c7506b1015e39f87fd0c7e015c10891c7226a01746248b6e80bb12fc2648b6280af100c25f84528097008c005805700e604bc95481f11849005e1568071002d00662de8761011a112c2194017812201ec0458121055a012c02e80590d963a3403a80951016056c00b84cb00310256012805c8117012c03d82ad02b6016402e8e8d00ea025463a808a812b0aa41a08d1880eb017434982b70bbe001463d815b0cae142c03a407b80960174a4182ac80970244156804b012a137c74694830e7e14c451a89d1016a056c28681231109012e152804a80e30d0c03d404b809601c2048c07b055901c6152807080f701ec048809b18aa0292041c00b0d26020a052cc5f004607ac1b089ad094a0cd484e84fd0df5026e03d80910136029431f834f029902960f5836113a208442ef815b0d660cdc64a409b80f6026c0f5836113a231d44d6409b80160a94002867900e1025e03990550d2e001204ac69304ee19c463d8004812302441528a8a81231a4c03d89c30016020e33c800480e30174555404b855a0c84252808300e2069c0258a3280bb0174041c48f01060ab2045c2eb040e1502041c4d3097e135c27584930ffa07aa02ec2a500ba01c44e7807b8996056a038c63f0009017602e8a33056e08440ad865b0a16177c03a405d854a31d41904059842208340f5404787ba0e14203905f24da05c42b880050d260f4c2b783d10b0e07d49c140418d262a8c93b40258d260012010c00d0559007e16a9403059900761fd80c9228a0f9c30d8ae106ba05e43c9401983d60aa44dd81e4802f4b040569484802b4b2c1d04013804634bc13f8d72801f092c0a092d31cb50036009800d001e008c005825700de0104002800d0026002c14f8257001e133400a80230d361a64010801724724ad41638005001613343498b1525861c0a00bc0050d361a6494380208027003400280230056004c03986991ba1004e002800f099a003c006829f04aa004c00a80050d260b1482f80170016)) (q (ReplayFast.packedGroup 6 0x3a6a017c0011dc100b60008efe8053000469b401b80023c52007c0011ddd003600082a08013012400482ad011a093c3548657277a52a404283d9043616cc00d400980920214127808d055a01fc1dd8009001a0b141658579004e003c00e400da77601fc1dd8099058e0034864801d8b72007401782fa804f0004788803b006a0acc753401380521a1a006c001006a3be40808e4280130f7c02440078b72006417d400387b2416a000c0010842000a000c007001a002400983bb170635cc00083d7006d00061dd8b83001a001c0008d4f00060f94128802b083e00c46ba8d6f03361e9a009c0070092000c000802b059e0b44a50806b00d1000e0118007006e011c6318251005605d41198799208e000c00983d70061004e00183bb1705000e0018007006e011c631802b02ea08cc3d087ed0f321fc40068385005a004c0038037008e318c015817504661e7c3e28251001a0bd400092b5099e122c2668d5110d634fa001c037008e09440038c63005605d41198799208e00c40068b83004e09fc0014031800e003417a80011a7a353c41d8d68805b001c2168439171635cc16f8d0c801b008c006802d0002002401b8251005605d411987a10f3e1fb43e2803117160034000802d02ea08cc3cf87c5079600c67d88f911e6600c47fe40278002001c8bc8b831f623e447f2883b1e6500360068b83001200b49cf879f0f8a009c000803704a200ac167827f04e600cca50803c801b0024013803f006e00ac1dd800d00020b3c1dd8007055a105403583770686012c60480ca807f0024016939f0f32411c000800703320104143825107960f1401f40418012001c0cc83bb004e000401582ad059e01ac1ba83770686023ca1c403f9e623ea47c7804f05b208e201ec0011eee3c747a480311ea100ce0008e151b8a37bc6f280318d3205944354027800e000404382d080030004004c047006d000600080370056002400683bb0062008c00382d50b7a014403685b10b6e113c01340318046007c6a18362804f0004004800d07760b54088800b000e00c4019813d004e0afc919805c804f002400683bb004600046ab929b0a9a009c0e48b7f064a1c0c6f640338046001c02886670f560152018c001001200341dd82d500160aec0448e5b004e0df402181bb035e175430440278046007c2e88b66801300241648001000e0ab4036802318c605d411987a10fda001c1b18833189a007e013804c802343a47b8935c8013000416a8007010d000e01f8d0c80030b1416380030012001c00080b1065a007c5c18010803f001c0b881eb0552008c0ba844500160ac4a79846111062814a0289ee80070024000802302ea001c30282330f421fb41c980030041004685782f502c63482004c3bb004605d400380010012000c95a803d0179000e001829f251a008c00290a70d32027a004c3bb00410006000801f07760162000c023003e0eec003860502ea08cc3d087830ed200c4857888d00ee00041288008800339340008e488013001c85781750c0a08cc3d08769077601dc004879f109e1e0c3cc87f10af20f9401982570b2a01040008010808330cc441840926c64aec26e85c107e239d43de8fe8803f008c00f8041079601663888b66807b001c30282330f421fb495a87650126094401e4041800e02f495a403f877a343a00fc01f006d00f64418461068653cc0344037800e0122019c0070c0a024c7fc87b91cf500c600380138026343200fc00d000a010461240119a4a07a41b3400780220234003801100de007c0199195008e05a40b3813928ae0e7429e86af004205341a1829f04da025a00fc011011a001c0088021004631540b3816902721abc03e8223014e223c21580d1103e1472008c01107be001c00f806b00220204018834f1d1a4f4c28b947907b2232c81840318022007c14f800700d60eec5c18023007e04fc9989381021e111437e837529b2309200fc01107be007a012cc7b277a086a00fc0110102001c033800700220eec5c182ad00de11940118081003e1e04222802507b20e9c87b9031189609ec01785b90a0a0da2012c24f04aa31ec9de83d90435007e003801107762e0c1568023007e04fc11081fd05223092008c0070eba0184078825500de008c008803328ae0e141168191012d004601180070eba018402d80f10946531401f8b79177210ac07494790cfa0e92003c00707be004200dc7090c8e0e2c0d0833d0bbe017a003c011011a004404283bb17060954011806f08ca093c1ec8007053e015c00d81dd02c61a6c73e91b304fa09cc03184270f9e4992003c01107b21114003806f08ca1c2481883a721ee312c3a085b906d2006424f802f07e5001e0088255277a52a404283bb1706008c003824f07b2007c15680570996062200fc69327760a1c10d85b30716191c2ef8ff9125a3cca00dc1631cf50046008841b00224a1c01082550022006c69d829f00de00cc01182d5068606e404b401ba50e339416a82d100364102008c011003e00940a68083043a00f41a785a31902027452c4025803e0044156824f007a0e1466b80790b1d007e00882550042093c14f814d070a0874011837706863024018401199ca5314008803d19022f543e88061004a000ca18843b003d0096156816f0709004601294c5049e0954010829f00b200dc00840598046) (q (ReplayFast.packedGroup 5 0x7ac2658868800f00040328003000e135c26984c9008a143a003c001000a011426580c309ce177c00080050776002c011825700fe058c01a803d007e001c2bf806b12661bd400f4007807e0b2c16280268007000403280190006001c02284d70996002462f8a708013000402284cb09ae08240ac800b04ae01bc1d3913716dd001e000800300320194002821109a6001c62f8c5507dd001e029816d009201bc89b400380020064041874d286a062441181e08003008c0038047000205640be802b04aa09440ba8171027604cc00180210b6e16c40078009001a0b3c7b891630e0601c495d806725350036003802b008e000c011800102b2094412a817102ea008400782c522261c0c03880090696430c00690dd07ae1b3406f400d8002001c12a802304a2011c015800902fa01a404a804a8013008c0008159000e094412a8171008e00ac0ba8021001e16c42db80030266113c861817d03460024162835722261a7c02a831b0e0601643318b9500e10026000844f2186001c0068a3f0fd60154977877c800f0004010808d0091000e0008021011a0052000c02100021194001817d0016095c1da8033008e00bc0268c4d0fca411c11e83d7009d000601180170042000c0be800b003a00ac00083eb0012001a000c047003616c42db83bb00260174000807305aa0f5c0128051037606bc02180610c110096419801f00be06da00dc035005200ec0f8801a800316c42db8047077601743be807300020bbc162871d02a20bb40c181ed00aa0caa000cf8500ea018c0cb8349087e000200ec00b0006095a00bc021000600562de80488007000c010802300fe0eec127806f02fa1c2400a85b90d0e007439f8035093e0e8c1ec802c802b000c0be800980da40c2001c17d049e0954010808500fe008c0048c7b002a0204001801707b2009200bc17d0f0232041108ddd00822fda001c7090cd652a42368023001201fc037817d059a005c02d811d057a0454a6689e90c460c3486e80030b4a41bc3bc8859071617dc5d58646802b52a400a8e452a3640d402b94af01420b242c58a3f002d003e1dd8465009a334c019400d82f6003c00681f10061005e2138173001a00e401840038006005a02bc7d5002d005600a8016808b0a1c02b4025804a005a000c001008901d6000845880e7396c00b4071800211d2036d3f7002d01a6995801680cf48cc00b406380022052030c5d5002d017e0008e9e80bb4b4c00b405b91ae005a02cc293002d01561308016809f000476a404d80023b4a020c291002d00fe0008e42807b0004788403b80023be201bc0011dbd00d60008ea68067000474c40318002) (ReplayFast.packedGroup 2 0x2008c03280030b32011c015825504a2001c004800d075a001402281590016078c43a4005800a134c117400d803600da005c00100460564031806b0a0209643d883a680131a4c2de8004800f00041a88749002232e422840038002000c00394a918aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33990 : (runProg 6 (evenMask 217) (s33990,get4 s33990 0) p33990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,Z7794,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z5019,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,Z6154,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6983,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3885,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 Z1096 22),Z5190,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2145,Z6436,Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z7142,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4510,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5710 u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u48 Z2351 48),Z6708,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3226,(R Z7269 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z634 15),Z4851,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5918,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6879,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3417,Z7484,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3745,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u112 112),Z5048,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6190 u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u88 Z2892 88),Z7024,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5491 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2197 44),Z6496,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3108,(R Z7182 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z459,Z4638,Z459,Z459⟩,⟨Z1493,Z5741,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6738,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7330,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,Z4892,Z691,Z691⟩,⟨Z1770,Z6000,Z1770,Z1770⟩,⟨Z2668,Z6900,Z2668,Z2668⟩,⟨Z3495,(R Z7639 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),Z5128,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2013 104),(R Z6228 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2932 49),(R Z7050 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4150,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1273,Z5614,Z1273,Z1273⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6562,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u127 Z3163 127),(R Z7216 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4726,Z512,Z512⟩,⟨(R u22 Z1520 22),Z5781,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2528 113),(R Z6781 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z7395,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z711,Z4920,Z711,Z711⟩,⟨Z1822,Z6058,Z1822,Z1822⟩,⟨Z2700,(R Z6920 u92 92),Z2700,Z2700⟩,⟨Z3581,(R Z7677 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,Z5152,Z1064,Z1064⟩,⟨Z2107,Z6286,Z2107,Z2107⟩,⟨(R Z2988 u26 26),(R Z7112 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z374 u24 24),Z4362,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1356,Z5662,Z1356,Z1356⟩,⟨Z2302,Z6624,Z2302,Z2302⟩,⟨Z3203,(R (R Z7237 u82 82) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u44 Z580 44),Z4803,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5841 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6835,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z7434,Z3351,Z3351⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4995 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1860,(R Z6102 u82 82),Z1860,Z1860⟩,⟨(R u22 Z2771 22),(R Z6959 u92 92),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3619,Z7737,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7838,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z5031,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6162,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2850 127),Z6991,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z185,Z3990,Z185,Z185⟩,⟨Z1142,(R Z5447 u106 106),Z1142,Z1142⟩,⟨(R u44 Z2149 44),(R Z6456 u92 92),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3057 127),Z7162,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4534,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,Z5715,Z1447,Z1447⟩,⟨Z2358,(R Z6719 u92 92),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z7282 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4861 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6883,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,Z7579,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5055,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1970 102),(R Z6198 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u88 Z2900 88),Z7032,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4094 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5507,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,Z6524,Z2229,Z2229⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7189 u82 82),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4650 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1497,Z5752,Z1497,Z1497⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6751 u82 82),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3259 127),Z7343,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z4901,Z695,Z695⟩,⟨Z1799,Z6018,Z1799,Z1799⟩,⟨(R Z2672 u20 20),(R (R Z6905 u82 82) u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3505,(R Z7643 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3800,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u84 Z952 84),Z5137,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6236,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2947 113),Z7058,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4178,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),(R Z5632 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6572,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3175,(R Z7223 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),Z4740,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1532 90),Z5788,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2532 113),Z6790,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),Z7413,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z715,Z4958,Z715,Z715⟩,⟨(R u44 Z1832 44),Z6068,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2719 49),Z6926,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3587,(R Z7685 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R Z5165 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2131 u106 106),Z6308,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,(R Z7117 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4442 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1382,Z5671,Z1382,Z1382⟩,⟨Z2313,Z6664,Z2313,Z2313⟩,⟨Z3212,(R Z7244 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z602,Z4811,Z602,Z602⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6839,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),Z5001,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1885,Z6112,Z1885,Z1885⟩,⟨Z2790,Z6969,Z2790,Z2790⟩,⟨Z3635,Z7747,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,Z7842,(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5037 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1958 102),(R Z6170 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2870,Z6998,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z200 1),Z4010,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z5465,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2153,(R Z6480 u92 92),Z2153,Z2153⟩,⟨Z3068,Z7171,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4558,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z5730,Z1471,Z1471⟩,⟨Z2367,Z6727,Z2367,Z2367⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7290 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4867,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1734 u38 38),Z5968,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2634 113),Z6888,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,Z7595,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5099,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,(R Z6210 u82 82),Z1990,Z1990⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7036,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z247,Z4110,Z247,Z247⟩,⟨(R Z1256 u26 26),Z5596,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2236 u108 108),Z6536,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7193 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z486,(R Z4662 u106 106),Z486,Z486⟩,⟨Z1503,(R Z5769 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2512 49),(R Z6755 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3265 63),Z7353,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,Z4910,Z703,Z703⟩,⟨Z1812,Z6032,Z1812,Z1812⟩,⟨(R u84 Z2683 84),(R Z6909 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3536,(R Z7650 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5142,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6254,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2956 113),Z7071,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4322,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5650,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u44 Z2258 44),Z6590,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3195,(R (R Z7227 u82 82) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),Z4748,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1539 90),(R Z5821 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2536 113),Z6817,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u112 112),(R Z7424 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z719,Z4965,Z719,Z719⟩,⟨(R u104 Z1845 104),Z6080,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2733 113),(R Z6934 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,Z7695,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3873,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u22 Z1082 22),(R Z5176 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u44 Z2137 44),Z6338,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z3004 90),Z7126,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z390,Z4470,Z390,Z390⟩,⟨(R Z1390 u92 92),(R Z5688 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2340,Z6672,Z2340,Z2340⟩,⟨Z3218,(R Z7248 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4831 u106 106),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1630 u24 24),Z5855,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z6845,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,Z7449,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),Z5006,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),Z6128,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,(R Z6973 u92 92),Z2806,Z2806⟩,⟨Z3642,Z7758,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,Z7852,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z5042,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6182 u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7007,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1167,Z5472,Z1167,Z1167⟩,⟨Z2189,(R Z6488 u92 92),Z2189,Z2189⟩,⟨(R u44 Z3087 44),(R (R Z7176 u82 82) u92 92),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4578,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z5735 u106 106),Z1481,Z1481⟩,⟨Z2384,(R Z6731 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z7295 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z680,(R Z4886 u106 106),Z680,Z680⟩,⟨(R u102 Z1750 102),Z5990,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2647,Z6895,Z2647,Z2647⟩,⟨Z3488,Z7631,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z5117,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2004 104),(R Z6222 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2926 49),(R Z7042 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4130,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1264 90),(R Z5601 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2241,Z6554,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7199 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4670 u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1510,Z5774,Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R Z6763 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7374,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z707,Z4915,Z707,Z707⟩,⟨Z1817,Z6042,Z1817,Z1817⟩,⟨(R u84 Z2691 84),(R Z6915 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3543,(R Z7664 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z5147,Z1023,Z1023⟩,⟨Z2089,Z6272,Z2089,Z2089⟩,⟨Z2971,Z7080,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z344 79),(R Z4342 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R Z5656 u106 106),Z1343,Z1343⟩,⟨(R u44 Z2262 44),Z6608,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3199,(R (R Z7232 u82 82) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z565,Z4757,Z565,Z565⟩,⟨Z1553,Z5835,Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R Z6825 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z7430 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z723,Z4988,Z723,Z723⟩,⟨(R u104 Z1851 104),Z6090,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2750,Z6942,Z2750,Z2750⟩,⟨Z3615,Z7727,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3879,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u22 Z1086 22),Z5181,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2141,Z6410,Z2141,Z2141⟩,⟨Z3018,Z7133,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4490,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1401,Z5699,Z1401,Z1401⟩,⟨Z2345,Z6700,Z2345,Z2345⟩,⟨Z3222,(R Z7255 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z621 15),(R Z4842 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1652 88),Z5867,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2593 u82 82),Z6854,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3397,Z7458,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z753 79),Z5013,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1901 102),Z6136,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2815 63),(R Z6979 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3651,Z7766,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7796,(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z5020,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z6156,Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6988,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3886,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u22 Z1098 22) u24 24),Z5191,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2146,Z6440,Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z7149,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4514,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5711,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u48 Z2352 48),Z6713,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3227,(R Z7270 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z645 79),(R Z4852 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5922,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6880,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,Z7486,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z5049,Z811,Z811⟩,⟨(R u102 Z1967 102),(R Z6192 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7025,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5492 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2198 44),Z6504,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3118 u108 108),(R Z7184 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z472,Z4642,Z472,Z472⟩,⟨Z1494,Z5745,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6746,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7333 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,Z4893,Z692,Z692⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨(R Z2669 u20 20),(R Z6901 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3496,(R Z7640 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z949 84),(R Z5131 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2029,(R Z6230 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z7051 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4158,Z300,Z300⟩,⟨Z1287,Z5615,Z1287,Z1287⟩,⟨(R u44 Z2251 44),Z6564,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3164 127),(R Z7217 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4730,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1527 90),Z5782,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2529 113),Z6782,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7397,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z712,Z4954,Z712,Z712⟩,⟨(R u44 Z1826 44),Z6062,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2706 49),Z6921,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3582,(R Z7682 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z5154,Z1065,Z1065⟩,⟨Z2108,Z6292,Z2108,Z2108⟩,⟨(R Z2989 u26 26),(R Z7114 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z375 u40 40),Z4366,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1361,(R Z5665 u106 106),Z1361,Z1361⟩,⟨Z2303,Z6628,Z2303,Z2303⟩,⟨Z3208,(R Z7238 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u44 Z581 44),(R Z4806 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z6836,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z7435,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),Z4996,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1863 104),(R Z6104 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2774 u38 38),Z6960,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,Z7738,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z7839,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),Z5034,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6164,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2852 127),Z6992,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3998,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1153 u24 24),Z5452,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2150 44),(R Z6460 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3061 127),Z7168,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4542,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z5716,Z1452,Z1452⟩,⟨(R u48 Z2360 48),Z6720,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3234 63),(R Z7287 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4862,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6884 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z7586,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5056,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1975 102),(R Z6200 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7033,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4096 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5508,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,Z6526,Z2230,Z2230⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z7190 u82 82) u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4651 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1499,(R Z5761 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z7344,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,Z4903,Z696,Z696⟩,⟨Z1800,Z6020,Z1800,Z1800⟩,⟨(R Z2673 u20 20),(R Z6906 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3506,(R Z7646 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z961,Z5138,Z961,Z961⟩,⟨(R u104 Z2062 104),Z6244,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2952 113),Z7066,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4182,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1333 90),(R Z5635 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6580,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3177,(R Z7224 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),Z4741,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1533 90),(R Z5817 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2533 113),Z6791,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),Z7420,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z716,(R Z4959 u106 106),Z716,Z716⟩,⟨(R u44 Z1833 44),Z6070,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2727 113),Z6929,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R Z7687 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R Z5172 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2133 u106 106),Z6310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u90 Z2995 90),Z7118,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4446,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1387,(R Z5680 u106 106),Z1387,Z1387⟩,⟨(R Z2318 u47 47),Z6666,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3214,(R Z7245 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z612 u92 92),Z4812,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1606,(R Z5850 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2551 49),Z6840,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,Z7441,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),Z5002,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1886,Z6120,Z1886,Z1886⟩,⟨(R u102 Z2793 102),Z6970,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3637,Z7755,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z7849,(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5039 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1959 102),(R Z6172 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2881 u24 24),Z6999,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),Z4018,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z5466 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2154,(R Z6482 u92 92),Z2154,Z2154⟩,⟨Z3071,Z7172,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R Z4562 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,Z5731,Z1478,Z1478⟩,⟨(R Z2373 u38 38),Z6728,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3248 127),(R Z7291 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4881,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u38 38),Z5970,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6889 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z7596,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5100,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6212 u82 82),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2912,(R Z7038 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z259 22),Z4114,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R Z1259 u26 26),Z5597,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2237 u108 108),Z6540,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7194 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4665 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1504,(R Z5771 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2514 49),(R Z6756 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),Z7360,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,Z4911,Z704,Z704⟩,⟨Z1813,(R Z6034 u82 82),Z1813,Z1813⟩,⟨Z2687,(R Z6911 u82 82),Z2687,Z2687⟩,⟨Z3538,(R Z7651 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1006 84),Z5143,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6256,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2958 113),Z7072,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4326,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5652,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u48 (R u44 Z2259 44) 48),Z6592,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3196,(R (R Z7228 u82 82) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4749,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1542,(R Z5822 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2537 113),(R Z6818 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7425 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z720,Z4981,Z720,Z720⟩,⟨Z1847,Z6086,Z1847,Z1847⟩,⟨(R u113 Z2739 113),Z6935,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,Z7696,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3874,Z163,Z163⟩,⟨(R u22 Z1083 22),(R Z5177 u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u44 Z2138 44),Z6342,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z3006 90),Z7128,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u88 Z391 88),Z4474,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1392 u92 92),(R Z5690 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2342,Z6692,Z2342,Z2342⟩,⟨Z3219,(R Z7251 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4836,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1631 u24 24),Z5856,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2572 113),Z6846,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,Z7450,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),Z5009,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,Z6130,Z1897,Z1897⟩,⟨(R u63 Z2808 63),(R Z6974 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,Z7763,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),Z5044,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6184 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7008,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R Z5481 u106 106),Z1168,Z1168⟩,⟨(R u44 Z2191 44),(R Z6490 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3091 44),(R Z7177 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4581,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R Z5736 u106 106),Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z6733,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3252 127),Z7296,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,(R Z4887 u106 106),Z688,Z688⟩,⟨(R u102 Z1751 102),Z5992,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2653,Z6897,Z2653,Z2653⟩,⟨Z3489,Z7632,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z939 u20 20),(R Z5120 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z2007 104),(R Z6224 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2927 49),(R Z7043 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4138,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1265 90),Z5605,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6556,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u127 Z3153 127),(R Z7200 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4688,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u22 Z1514 22),Z5776,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2525 113),Z6768,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7386,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z708,Z4916,Z708,Z708⟩,⟨Z1818,Z6050,Z1818,Z1818⟩,⟨(R u84 Z2692 84),(R Z6916 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3553,(R Z7665 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1025 22),Z5149,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2096,Z6278,Z2096,Z2096⟩,⟨Z2977,Z7106,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),Z4346,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1344,Z5658,Z1344,Z1344⟩,⟨(R u44 Z2266 44),Z6616,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3200,(R (R Z7234 u82 82) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u44 Z574 44),Z4758,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5837,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6827 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7431 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),Z4990,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1854,Z6092,Z1854,Z1854⟩,⟨Z2753,Z6943,Z2753,Z2753⟩,⟨Z3616,Z7728,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3880,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u22 Z1093 22),Z5184,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2142,Z6412,Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z7134,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4494,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1404,Z5700,Z1404,Z1404⟩,⟨Z2347,Z6702,Z2347,Z2347⟩,⟨Z3223,(R Z7256 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z622 15),Z4847,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u92 92),Z5868,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,⟨Z3399,Z7459,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z754 79),(R Z5014 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1905 102),Z6140,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2821 63),(R Z6980 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3661,Z7767,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7815,(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z5029 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z6158,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6989,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3903,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5192,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u44 Z2147 44),(R Z6452 u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3051 127),Z7159,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4522,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1419 u20 20),Z5712,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2354,(R Z6714 u82 82),Z2354,Z2354⟩,⟨Z3228,(R Z7279 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z646 79),Z4857,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5942,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6881,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z7488,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5050,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1968 102),(R Z6194 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 Z2897 104),Z7026,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z232 65),Z4078,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1216 88),(R Z5493 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2203,Z6512,Z2203,Z2203⟩,⟨(R Z3119 u92 92),(R Z7185 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z480 u26 26),Z4646,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1495,Z5750,Z1495,Z1495⟩,⟨(R u48 (R u44 Z2466 44) 48),Z6747,(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,⟨(R u127 Z3257 127),(R Z7339 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,Z4895,Z693,Z693⟩,⟨Z1789,Z6008,Z1789,Z1789⟩,⟨(R Z2670 u20 20),(R Z6902 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3498,(R Z7641 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3797,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z5135,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6232 u82 82),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2943 113),(R Z7052 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4162 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1320 90),Z5616,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2252 44),Z6566,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),(R Z7219 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4733,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1529,Z5786,Z1529,Z1529⟩,⟨(R u113 Z2530 113),Z6783,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7411 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z713,Z4955,Z713,Z713⟩,⟨(R u44 Z1827 44),Z6064,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2707 49),Z6922,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3585,(R Z7683 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),Z5155,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,(R Z6302 u92 92),Z2121,Z2121⟩,⟨(R Z2990 u26 26),(R Z7115 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4422,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,Z5666,Z1366,Z1366⟩,⟨Z2304,Z6658,Z2304,Z2304⟩,⟨Z3209,(R Z7239 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u44 Z585 44),Z4807,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6837,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,Z7436,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z743 79),Z4999,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1868 u108 108),Z6108,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2781,Z6961,Z2781,Z2781⟩,⟨Z3632,Z7739,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7840,(R u1 Z12 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5035,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6166,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2855,Z6995,Z2855,Z2855⟩⟩,⟨⟨(R u84 Z187 84),Z4002,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1154 u24 24),Z5454,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2151 44),(R Z6464 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3062 127),Z7169,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,(R Z5725 u106 106),Z1468,Z1468⟩,⟨(R u48 Z2361 48),Z6721,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3238 63),(R Z7288 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4863,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z5962 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6885,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,Z7587,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5092,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z6202 u82 82),Z1977,Z1977⟩,⟨(R u88 Z2903 88),Z7034,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4098,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5587,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2231,Z6528,Z2231,Z2231⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7191 u82 82),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4652 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1500,Z5767,Z1500,Z1500⟩,⟨(R u49 Z2510 49),(R Z6753 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z7349,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,Z4906,Z697,Z697⟩,⟨Z1808,Z6022,Z1808,Z1808⟩,⟨Z2681,(R Z6907 u82 82),Z2681,Z2681⟩,⟨Z3517,(R Z7648 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z5140,Z969,Z969⟩,⟨(R u104 Z2063 104),(R Z6248 u92 92),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2953 113),Z7067,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4186,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5636 u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u44 Z2256 44),Z6586,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3191,(R Z7225 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z550 79),(R Z4744 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,(R Z5818 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z6807,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),Z7422,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z717,Z4963,Z717,Z717⟩,⟨Z1834,Z6072,Z1834,Z1834⟩,⟨(R u113 Z2731 113),Z6930,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,Z7688,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1075,(R Z5173 u106 106),Z1075,Z1075⟩,⟨(R Z2134 u106 106),Z6328,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u90 Z2998 90),Z7119,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u88 Z382 88),Z4462,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1388 u92 92),Z5686,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2327,Z6668,Z2327,Z2327⟩,⟨Z3215,(R Z7246 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R Z613 u108 108),Z4827,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1627 u24 24),(R Z5851 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2568 113),Z6842,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3373,Z7442,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z747 79),Z5004,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R Z6124 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),(R Z6971 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3639,Z7756,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,Z7850,(R u65 Z21 65)⟩,⟨(R u79 Z785 79),(R Z5040 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1960 102),(R Z6174 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7000,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4022 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),Z5467,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2155,(R Z6484 u92 92),Z2155,Z2155⟩,⟨(R u44 Z3085 44),(R Z7173 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4564 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R Z5732 u106 106),Z1479,Z1479⟩,⟨(R u102 Z2382 102),Z6729,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R Z7292 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R Z4883 u106 106),Z669,Z669⟩,⟨Z1736,(R Z5982 u92 92),Z1736,Z1736⟩,⟨(R u113 Z2636 113),Z6890,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7609,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5101,Z917,Z917⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6218 u82 82),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u49 Z2920 49),(R Z7040 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z261 22),Z4116,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1260 u26 26),Z5598,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2238 u108 108),Z6546,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7196 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4668 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u22 Z1508 22),(R Z5772 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2515 49),(R Z6761 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7361,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z705,Z4913,Z705,Z705⟩,⟨Z1814,Z6038,Z1814,Z1814⟩,⟨(R u84 Z2688 84),(R Z6913 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3540,(R Z7657 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5145,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6260,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2961,Z7078,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),Z4330,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5653,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u48 (R u44 Z2260 44) 48),Z6596,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3197,(R (R Z7229 u82 82) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4750,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),Z5826,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2538 113),(R Z6819 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7426 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z721,Z4983,Z721,Z721⟩,⟨Z1848,Z6088,Z1848,Z1848⟩,⟨(R u113 Z2744 113),Z6936,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,Z7702,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3875,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z1084 22),Z5178,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u44 Z2139 44),Z6344,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u90 Z3009 90),Z7129,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u104 Z392 104),Z4482,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1393,(R Z5691 u106 106),Z1393,Z1393⟩,⟨Z2343,Z6694,Z2343,Z2343⟩,⟨Z3220,(R Z7253 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4838,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u88 Z1646 88),Z5860,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2573 113),Z6847,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,Z7451,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z751 79),Z5010,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),Z6132,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2811 63),(R Z6976 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3645,Z7764,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z790 79),Z5045,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6186 u82 82) u92 92),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2886,Z7013,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R Z5488 u106 106),Z1181,Z1181⟩,⟨(R u44 Z2192 44),(R Z6492 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3093,(R Z7178 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),Z4583,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R Z5737 u106 106),Z1490,Z1490⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6736 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3253 127),Z7297,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R Z4888 u106 106),Z689,Z689⟩,⟨(R Z1762 u106 106),Z5994,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6898,Z2658,Z2658⟩,⟨Z3491,(R Z7633 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5125,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2009 104),(R Z6225 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2929 49),(R Z7047 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4142,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1267 90),Z5606,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 (R u44 Z2247 44) 48),Z6558,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨(R u127 Z3154 127),(R Z7201 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4698,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u22 Z1515 22),Z5777,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2526 113),Z6769,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7393,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z709,Z4918,Z709,Z709⟩,⟨(R u44 Z1820 44),(R Z6054 u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2693 84),Z6917,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3560,(R Z7674 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1049,(R Z5150 u106 106),Z1049,Z1049⟩,⟨Z2102,Z6280,Z2102,Z2102⟩,⟨Z2986,(R Z7107 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z349,Z4350,Z349,Z349⟩,⟨Z1349,Z5660,Z1349,Z1349⟩,⟨Z2295,Z6620,Z2295,Z2295⟩,⟨Z3201,(R (R Z7235 u82 82) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u44 Z575 44),(R Z4761 u106 106),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6829,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7432 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4991,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1856 104),Z6094,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u22 Z2766 22),Z6944,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3617,Z7730,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3881,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u22 Z1094 22),Z5185,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2143,Z6416,Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z7135,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4502,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1413,Z5705,Z1413,Z1413⟩,⟨Z2348,Z6704,Z2348,Z2348⟩,⟨Z3224,(R Z7262 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z631 15),Z4848,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5872,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6872,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z7465,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z757 79),Z5015,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1906 102),Z6146,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2826 63),(R Z6981 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3663,Z7768,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,Z7837,(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z5030,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6160,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2849 127),Z6990,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3978,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1129,(R Z5436 u106 106),Z1129,Z1129⟩,⟨(R u44 Z2148 44),(R Z6454 u92 92),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3056 127),Z7161,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4526 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5714,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2355,Z6716,Z2355,Z2355⟩,⟨Z3229,(R Z7281 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z647 79),Z4858,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6882,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7578,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z5054,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1969 102),(R Z6196 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u88 Z2898 88),Z7031,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4090,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5506,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2204,Z6520,Z2204,Z2204⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7186 u82 82),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z481,(R Z4649 u106 106),Z481,Z481⟩,⟨Z1496,Z5751,Z1496,Z1496⟩,⟨(R u48 (R u44 Z2467 44) 48),(R Z6749 u82 82),(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨(R u127 Z3258 127),(R Z7341 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z4897,Z694,Z694⟩,⟨Z1796,Z6016,Z1796,Z1796⟩,⟨(R Z2671 u20 20),(R Z6904 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3503,(R Z7642 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z951 84),Z5136,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6234,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2946 113),Z7057,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4170,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1321 90),Z5630,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u48 (R u44 Z2253 44) 48),Z6568,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨(R u127 Z3166 127),(R Z7221 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4738,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1530,Z5787,Z1530,Z1530⟩,⟨(R u113 Z2531 113),Z6784,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7412,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z714,Z4956,Z714,Z714⟩,⟨Z1828,Z6066,Z1828,Z1828⟩,⟨(R u49 Z2717 49),Z6923,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3586,(R Z7684 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),Z5156,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2130 u106 106),Z6306,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2991 u26 26),(R Z7116 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4426,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1381,Z5670,Z1381,Z1381⟩,⟨Z2312,Z6660,Z2312,Z2312⟩,⟨Z3210,(R Z7240 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z593,Z4810,Z593,Z593⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5845 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6838,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,Z7438,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z744 79),Z5000,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R u102 Z2787 102),Z6968,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3633,Z7740,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,Z7841,(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z5036 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1957 102),Z6168,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2859,Z6997,Z2859,Z2859⟩⟩,⟨⟨Z189,Z4006,Z189,Z189⟩,⟨(R u88 Z1156 88),(R Z5457 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2152 44),(R Z6472 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3063 127),Z7170,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4550,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z5727,Z1470,Z1470⟩,⟨(R u48 Z2364 48),Z6722,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3241 63),(R Z7289 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4866,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1733 u38 38),(R Z5964 u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2633 113),Z6886,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7588,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5095 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,(R Z6204 u82 82),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7035,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z244,Z4100,Z244,Z244⟩,⟨Z1235,(R Z5591 u106 106),Z1235,Z1235⟩,⟨Z2235,Z6532,Z2235,Z2235⟩,⟨Z3124,(R Z7192 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z485 u26 26),(R Z4654 u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u22 Z1502 22),(R Z5768 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2511 49),(R Z6754 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z7351,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4908,Z702,Z702⟩,⟨Z1809,Z6030,Z1809,Z1809⟩,⟨(R u84 Z2682 84),(R Z6908 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3528,(R Z7649 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5141 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2066 104),Z6250,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2955 113),(R Z7070 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4318,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5637 u106 106),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u44 Z2257 44),Z6588,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3194,(R Z7226 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4746,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1538 90),(R Z5820 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2535 113),Z6808,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),(R Z7423 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z718,Z4964,Z718,Z718⟩,⟨(R u44 Z1838 44),Z6078,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2732 113),Z6931,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3594,Z7694,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u22 Z1081 22),(R Z5175 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2135,Z6334,Z2135,Z2135⟩,⟨Z3002,Z7125,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4466,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1389 u92 92),(R Z5687 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2328,Z6670,Z2328,Z2328⟩,⟨Z3216,(R Z7247 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4828,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1628 u24 24),(R Z5852 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2569 113),Z6844,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3376,Z7444,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),(R Z5005 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),Z6126,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2801 u86 86),(R Z6972 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3641,Z7757,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z7851,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z5041 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6176 u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7006,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z207 1),Z4030,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1162 88),Z5471,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2156,(R Z6486 u92 92),Z2156,Z2156⟩,⟨Z3086,(R Z7175 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4568,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R Z5733 u106 106),Z1480,Z1480⟩,⟨(R u102 Z2383 102),Z6730,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),Z7294,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R Z4884 u106 106),Z671,Z671⟩,⟨(R Z1737 u38 38),(R Z5984 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,Z6891,Z2645,Z2645⟩,⟨Z3467,Z7630,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z5116,Z934,Z934⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6220 u82 82),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2921 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4118,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1262 90),Z5600,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2240 u108 108),Z6548,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7198 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z496,(R Z4669 u106 106),Z496,Z496⟩,⟨(R u22 Z1509 22),(R Z5773 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2518 49),(R Z6762 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z7368,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,(R Z4914 u106 106),Z706,Z706⟩,⟨Z1815,Z6040,Z1815,Z1815⟩,⟨(R u84 Z2689 84),(R Z6914 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3542,(R Z7658 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5146,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2087,Z6264,Z2087,Z2087⟩,⟨Z2965,Z7079,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z4338,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z5655,Z1341,Z1341⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6600,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3198,(R (R Z7230 u82 82) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z562,Z4753,Z562,Z562⟩,⟨(R Z1550 u86 86),Z5829,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2540 113),(R Z6820 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z7428 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z722,(R Z4984 u106 106),Z722,Z722⟩,⟨(R u104 Z1850 104),Z6089,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2745 113),Z6937,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,Z7710,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3878,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z1085 22),Z5180,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u44 Z2140 44),Z6408,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3012 u106 106),Z7131,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4486 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1400,(R Z5692 u106 106),Z1400,Z1400⟩,⟨Z2344,Z6696,Z2344,Z2344⟩,⟨Z3221,(R Z7254 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z618,Z4839,Z618,Z618⟩,⟨(R u88 Z1647 88),Z5861,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2575 113),Z6853,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,Z7452,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z752 79),Z5011,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1900 102),Z6134,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2814 63),(R Z6978 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,Z7765,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3742,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z5046,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6188 u82 82) u92 92),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u88 Z2889 88),Z7023,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5489 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2193 44),Z6494,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3099,(R Z7179 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z455,(R Z4622 u106 106),Z455,Z455⟩,⟨Z1491,Z5740,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6737,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7305,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,Z4891,Z690,Z690⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨Z2664,Z6899,Z2664,Z2664⟩,⟨Z3493,(R Z7634 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),Z5127,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2010 104),(R Z6226 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2930 49),(R Z7049 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4146,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1268 90),Z5607,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6560,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u127 Z3162 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4706,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1516,Z5778,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6778,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7394,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z710,Z4919,Z710,Z710⟩,⟨Z1821,(R Z6056 u92 92),Z1821,Z1821⟩,⟨Z2694,Z6919,Z2694,Z2694⟩,⟨Z3575,(R Z7676 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,Z5151,Z1063,Z1063⟩,⟨Z2104,Z6284,Z2104,Z2104⟩,⟨(R Z2987 u26 26),(R Z7108 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z353,Z4358,Z353,Z353⟩,⟨Z1355,Z5661,Z1355,Z1355⟩,⟨Z2300,Z6622,Z2300,Z2300⟩,⟨Z3202,(R (R Z7236 u82 82) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z579,Z4766,Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6830,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z7433 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),Z4992,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1857 104),Z6098,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u22 Z2768 22),Z6945,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3618,Z7732,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z176,Z3884,Z176,Z176⟩,⟨(R u22 Z1095 22),Z5186,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2144,Z6420,Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z7136,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4506,Z406,Z406⟩,⟨(R (R Z1415 u20 20) u26 26),Z5709,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u48 Z2349 48),Z6706,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3225,(R Z7263 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z632 15),Z4849,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5890,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6873,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3413,Z7477,Z3413,Z3413⟩⟩,⟨⟨Z758,Z5018,Z758,Z758⟩,⟨(R u102 Z1907 102),Z6148,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2834 127),Z6982,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3665,Z7792,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33990 ok33990)
