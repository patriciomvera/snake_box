import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s20973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150449830861283524624) (lf 57349) (lf 57349)) (node (lf 11289920815357025861650) (lf 1099000914021089292) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843421) (lf 7969795174040592597034) (lf 1843421) (lf 1843421)) (lf 3375385)) (node (node (lf 82209907429036952849072140) (lf 1080981565829988376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12953559197) (lf 12818448432) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 134148203872304) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 51131384569877) (lf 7084369475098456277038) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893197963) (lf 1004423676470984774) (lf 13893197963) (lf 13893197963)) (node (lf 16443662547) (lf 8707854098070271393852) (lf 16443662547) (lf 16443662547)) (lf 107214597963800)) (node (node (lf 100616656707719) (lf 8855401031261475225664) (lf 100616656707719) (lf 100616656707719)) (node (lf 16443482329) (lf 972854491232010252) (lf 16443482329) (lf 16443482329)) (lf 16980599003) (lf 1008923977362178134))) (node (node (node (lf 4630683653) (lf 819740897712504856) (lf 4630683653) (lf 4630683653)) (node (lf 2007189) (lf 1004418175557320724) (lf 2007189) (lf 2007189)) (node (lf 1827031) (lf 8707709972986590625834) (lf 1827031) (lf 1827031)) (lf 3506479)) (node (node (lf 14161207443) (lf 8264925057125391384604) (lf 14161207443) (lf 14161207443)) (node (lf 35737953509409) (lf 972882534818578482) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040960235) (lf 972880879511109688) (lf 16040960235) (lf 16040960235)) (lf 3441009)) (node (node (lf 270351) (lf 9150449847353957941294) (lf 270351) (lf 270351)) (node (lf 129757137682572) (lf 1044957723190165586) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980582645) (lf 1044946171204337738) (lf 16980582645) (lf 16980582645)) (lf 981891931620196380)) (node (node (lf 7181033515) (lf 9150548944137946316878) (lf 7181033515) (lf 7181033515)) (node (lf 65426915254355) (lf 8560262104693537964044) (lf 65426915254355) (lf 65426915254355)) (lf 114852675792889672658288700) (lf 837748699420622864))) (node (node (node (lf 5033517067) (lf 819750793317302296) (lf 5033517067) (lf 5033517067)) (node (lf 35737953443865) (lf 122606687223846) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 972875381952888880) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 3691192343) (lf 9150449837458353291292) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 134153237332024) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 1062964968028782648) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 8191210140627507527822) (lf 9298276001523035996206) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6510223439) (lf 1099008066416705644) (lf 6510223439) (lf 6510223439)) (lf 16577880247) (lf 1116999921649516590)) (node (node (lf 7315365901) (lf 9150666042126304673878) (lf 7315365901) (lf 7315365901)) (node (lf 53332287348761) (lf 1062930883168108564) (lf 53332287348761) (lf 53332287348761)) (lf 2056439) (lf 8264898028930557345808))) (node (node (node (lf 85771571798154) (lf 864793387331960856) (lf 85771571798154) (lf 85771571798154)) (node (lf 9224227823600260169882) (lf 1004421475568648234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 1062952873400696880) (lf 7852564549) (lf 7852564549)) (lf 3359055)) (node (node (lf 3959660571) (lf 8264925063722461151272) (lf 3959660571) (lf 3959660571)) (node (lf 5973270597) (lf 122608700489796) (lf 5973270597) (lf 5973270597)) (node (lf 62129722695729) (lf 8117477222917199183932) (lf 62129722695729) (lf 62129722695729)) (lf 878294295977984016)) (node (node (lf 15100813457) (lf 8855446061760190873654) (lf 15100813457) (lf 15100813457)) (node (lf 14430134419) (lf 9002776796880513089548) (lf 14430134419) (lf 14430134419)) (lf 136905641238745) (lf 927848738507571264)) (node (node (lf 35737416622121) (lf 1004396184787566604) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675210) (lf 1062940778772758566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658034753) (lf 7600878292670588829712)))) (node (node (node (node (lf 155655) (lf 9150512881256066826256) (lf 155655) (lf 155655)) (node (lf 12550824083) (lf 1004396185324437524) (lf 12550824083) (lf 12550824083)) (node (lf 139103322218653) (lf 972870983906426922) (lf 139103322218653) (lf 139103322218653)) (lf 3391773)) (node (node (lf 10805715085) (lf 1117012562409111576) (lf 10805715085) (lf 10805715085)) (node (lf 1135012671898730652) (lf 120959097602096) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9076870068535266164902) (lf 1062968266563715120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 103914386186381) (lf 9297978763947629002798) (lf 103914386186381) (lf 103914386186381)) (node (lf 14832722117) (lf 972888583004946506) (lf 14832722117) (lf 14832722117)) (node (lf 68727597867109) (lf 9003074060844199149628) (lf 68727597867109) (lf 68727597867109)) (lf 117660831105048)) (node (node (lf 1035927981128999046) (lf 8855419045659984740416) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16443449493) (lf 1098955282677432332) (lf 16443449493) (lf 16443449493)) (lf 16846250203) (lf 1117012567442522202))) (node (node (node (lf 1368199) (lf 963856087935844376) (lf 1368199) (lf 1368199)) (node (lf 93696104730989123407757334) (lf 1044957719029415956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095537232) (lf 891806190077001770) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3309875)) (node (node (lf 7748434236364146507923) (lf 7084369465202851627036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96718788228421268288176160) (lf 122608163455032) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943787) (lf 1098981670956531768) (lf 16040943787) (lf 16040943787)) (lf 3539313)) (node (node (lf 1319055) (lf 9298086850338686091310) (lf 1319055) (lf 1319055)) (node (lf 44535523139655) (lf 1044953873624399960) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549861) (lf 1044956066809086032) (lf 16980549861) (lf 16980549861)) (lf 878297596123529256)) (node (node (lf 128654538793098) (lf 8855446074954330406990) (lf 128654538793098) (lf 128654538793098)) (node (lf 103367511432038939215052822) (lf 765693303735009300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067180253) (lf 1116971880478343184))) (node (node (node (lf 13624254603) (lf 963865983540641816) (lf 13624254603) (lf 13624254603)) (node (lf 11511308765289750265880) (lf 1062954526560845862) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925351) (lf 5369167920) (lf 1925351) (lf 1925351)) (lf 3473729)) (node (node (lf 14429642899) (lf 8855364982673246896156) (lf 14429642899) (lf 14429642899)) (node (lf 1876165) (lf 122608163618876) (lf 1876165) (lf 1876165)) (node (lf 16175194347) (lf 1062977062656868408) (lf 16175194347) (lf 16175194347)) (lf 3416479)) (node (node (lf 4362346525) (lf 9297996782744185028662) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 666609716033650700) (lf 53331750412305) (lf 53331750412305)) (lf 9150697582724241866934) (lf 963877534855512118)) (node (node (lf 91277957943850287122169894) (lf 9298167939321234718810) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8120967257) (lf 7748479269057321205780) (lf 8120967257) (lf 8120967257)) (lf 2023663) (lf 6715398548333900709904))) (node (node (node (lf 5301985295) (lf 963875879145439256) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 1044957720505810986) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 972885277557686320) (lf 15906676933) (lf 15906676933)) (lf 3539279)) (node (node (lf 10537361547) (lf 8855256902879259574312) (lf 10537361547) (lf 10537361547)) (node (lf 7047159879) (lf 1004423676336767044) (lf 7047159879) (lf 7047159879)) (node (lf 111225898279995991999184944) (lf 990895278289190972) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 837748700024881168)) (node (node (lf 417827) (lf 9298276005921082507318) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 76971183046668) (lf 133605092909203) (lf 133605092909203)) (lf 136905708339416) (lf 1008913531800387648)) (node (node (lf 62125695688721) (lf 860290892316508172) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956382669815962) (lf 8707709970787567370278) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371) (lf 9297978747454954586128)))) (node (node (node (node (lf 1204359) (lf 9298140877041540218896) (lf 1204359) (lf 1204359)) (node (lf 133603213598867) (lf 122605479067668) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353181) (lf 7231970447087142141994) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 5570207763) (lf 1135030259721961496) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 129757338239024) (lf 516151) (lf 516151)) (node (lf 136905372803303) (lf 1062977062656868400) (lf 136905372803303) (lf 136905372803303)) (lf 3195235)) (node (node (lf 121508719730829) (lf 8855274920576303972398) (lf 121508719730829) (lf 121508719730829)) (node (lf 15906463885) (lf 122609640030288) (lf 15906463885) (lf 15906463885)) (node (lf 1675407238955417700) (lf 8117513256112264724548) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 136352529055768)) (node (node (lf 57727649128487) (lf 9150593972437638709312) (lf 57727649128487) (lf 57727649128487)) (node (lf 1098999269854691524) (lf 7969840193544191967244) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 68727732084829) (lf 1135030264486920288))) (node (node (node (lf 13356032135) (lf 1116978477548142616) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220062870) (lf 105014500917286) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106390194929471083827036192) (lf 7969939289228668715050) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3506487)) (node (node (lf 1243006692703223812) (lf 7084387479601361141788) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953567392) (lf 12818448440) (lf 12953567392) (lf 12953567392)) (node (lf 1941613) (lf 1044942872669356088) (lf 1941613) (lf 1941613)) (lf 3309941)) (node (node (lf 1269903) (lf 9150548926545760272430) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929465358) (lf 1098997069152944216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 8707908156658962727000) (lf 8121147479) (lf 8121147479)) (lf 1080971124227833896)) (node (node (lf 3288686605) (lf 9298239990318203011150) (lf 3288686605) (lf 3288686605)) (node (lf 9076798002144061571270) (lf 81367618945044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703836) (lf 6715317483540607893520))) (node (node (node (lf 7453250302387237781643) (lf 1135002771930857496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550665754) (lf 105014769418282) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 127550328602672) (lf 1925315) (lf 1925315)) (lf 3178821)) (node (node (lf 963870385950048390) (lf 8855419025868775440412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834057990151) (lf 1004423675799896124) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 7969876248729490063420) (lf 16040943823) (lf 16040943823)) (lf 3383707)) (node (node (lf 6509830169) (lf 8265006136212335362102) (lf 6509830169) (lf 6509830169)) (node (lf 7583965201) (lf 765688906225369100) (lf 7583965201) (lf 7583965201)) (lf 66528306077785) (lf 1116999922186387510)) (node (node (lf 855780147877691534) (lf 9298240000213807661152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272279) (lf 1044916484390387732) (lf 15101272279) (lf 15101272279)) (lf 1958079) (lf 7895990169053459496976))) (node (node (node (lf 13892722831) (lf 1116998268757737496) (lf 13892722831) (lf 13892722831)) (node (lf 4362575901) (lf 105015306240048) (lf 4362575901) (lf 4362575901)) (node (lf 1876165) (lf 1044943972181000240) (lf 1876165) (lf 1876165)) (lf 3293523)) (node (node (lf 14698111123) (lf 8855301938875533361192) (lf 14698111123) (lf 14698111123)) (node (lf 7047159889) (lf 1062972120760156228) (lf 7047159889) (lf 7047159889)) (node (lf 16175186156) (lf 7969939299124273365052) (lf 16175186156) (lf 16175186156)) (lf 981891930814890000)) (node (node (lf 56628540203047) (lf 9298023806540972556346) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443449555) (lf 1044912086343614476) (lf 16443449555) (lf 16443449555)) (lf 8389615723) (lf 1116999922857476160)) (node (node (lf 4362477585) (lf 1004411577950584844) (lf 4362477585) (lf 4362477585)) (node (lf 68725718605853) (lf 8707908129171172032550) (lf 68725718605853) (lf 68725718605853)) (lf 3285391) (lf 8855274904083629555728)))) (node (node (node (node (lf 1597587) (lf 9150666003643397701648) (lf 1597587) (lf 1597587)) (node (lf 1466517) (lf 1004410478975811604) (lf 1466517) (lf 1466517)) (node (lf 778327) (lf 7748479281151949111338) (lf 778327) (lf 778327)) (lf 3260711)) (node (node (lf 10403094675) (lf 7084306414808068325404) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 1004406082942500914) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 7969876243231931924530) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3211625)) (node (node (lf 8117414157133615939724) (lf 7896071250339426730030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906611341) (lf 129757338239056) (lf 15906611341) (lf 15906611341)) (node (lf 16980549875) (lf 1098987168514834502) (lf 16980549875) (lf 16980549875)) (lf 878304192388087836)) (node (node (lf 15637749927) (lf 9298276011418640646208) (lf 15637749927) (lf 15637749927)) (node (lf 1098999269451923604) (lf 8707745985290935238668) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 68727329235005) (lf 702640708586242064))) (node (node (node (lf 1376390) (lf 981877083783626776) (lf 1376390) (lf 1376390)) (node (lf 66524816023607) (lf 860290894061338662) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709958062240) (lf 9003001993354556440618) (lf 123709958062240) (lf 123709958062240)) (lf 3359035)) (node (node (lf 10537312403) (lf 7896071240443822080028) (lf 10537312403) (lf 10537312403)) (node (lf 614467) (lf 122610311200824) (lf 614467) (lf 614467)) (node (lf 16175177957) (lf 1062960569982206008) (lf 16175177957) (lf 16175177957)) (lf 3424633)) (node (node (lf 1564823) (lf 9150593962542034059310) (lf 1564823) (lf 1564823)) (node (lf 999912930287337614) (lf 1099000919389798492) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712130791) (lf 927848737299611694)) (node (node (lf 7315218445) (lf 9150566962934502342742) (lf 7315218445) (lf 7315218445)) (node (lf 9076798001593970114710) (lf 990873288056373268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139544861982818492) (lf 8855139796094808195088))) (node (node (node (lf 86321394720907) (lf 1008906378532012056) (lf 86321394720907) (lf 86321394720907)) (node (lf 7010609527555859234970) (lf 1004410480452206634) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 103359462211632) (lf 7852597349) (lf 7852597349)) (lf 3375433)) (node (node (lf 84628054252200188107210772) (lf 9150666010240467468316) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1035941177349128326) (lf 1098983325056270396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 891816085681651772) (lf 16040714415) (lf 16040714415)) (lf 3506559)) (node (node (lf 10805813393) (lf 8265069186607118663734) (lf 10805813393) (lf 10805813393)) (node (lf 12470512451469747699730) (lf 7969759128750899150860) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 113643749955258445950812216) (lf 981891933633462330)) (node (node (lf 3288719401) (lf 127558314950719) (lf 3288719401) (lf 3288719401)) (node (lf 136354476007638) (lf 6936741474914936373286) (lf 136354476007638) (lf 136354476007638)) (lf 8658067553) (lf 9150368766067990708240))) (node (node (node (lf 13892706439) (lf 1080977167783411736) (lf 13892706439) (lf 13892706439)) (node (lf 12953559227) (lf 122608163455024) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 118753162035248) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 8043618171440365453450) (lf 8855446054063609479208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 122608834707526) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 8560262131081817030716) (lf 7852679251) (lf 7852679251)) (lf 1135014318145765392)) (node (node (lf 88859811120682653817520134) (lf 8855365002464456196160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832787605) (lf 882782497342423052) (lf 14832787605) (lf 14832787605)) (lf 8255266875) (lf 1080977173353726030)) (node (node (lf 62126769446929) (lf 1004423672578670604) (lf 62126769446929) (lf 62126769446929)) (node (lf 1810651) (lf 972870983906361386) (lf 1810651) (lf 1810651)) (lf 3178773) (lf 7896071233846752313360))))) (node (node (node (node (node (lf 90117) (lf 9298023783451228373008) (lf 90117) (lf 90117)) (node (lf 12550856883) (lf 860278798225293332) (lf 12550856883) (lf 12550856883)) (node (lf 15101304989) (lf 846770192461004842) (lf 15101304989) (lf 15101304989)) (lf 3424537)) (node (node (lf 10035389090458612408334) (lf 1117010363385823256) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16980123837) (lf 14965932080) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 972892974139195440) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 51131384569869) (lf 8264961095818015064110) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698504331) (lf 1044957722384859206) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 9003002003250161090620) (lf 16309182643) (lf 16309182643)) (lf 107214866432024)) (node (node (lf 127005875314855) (lf 9150548936441364922432) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832836757) (lf 990868890009927692) (lf 14832836757) (lf 14832836757)) (lf 16980598971) (lf 1135024766928781398))) (node (node (node (lf 4765048839) (lf 837755296490422296) (lf 4765048839) (lf 4765048839)) (node (lf 134153036513428) (lf 972882532805312532) (lf 134153036513428) (lf 134153036513428)) (node (lf 1827023) (lf 9002857878166480322602) (lf 1827023) (lf 1827023)) (lf 3162419)) (node (node (lf 12013756563) (lf 8855220867485170778140) (lf 12013756563) (lf 12013756563)) (node (lf 70922862534705) (lf 1004421476105519154) (lf 70922862534705) (lf 70922862534705)) (node (lf 16846266603) (lf 990895278289027128) (lf 16846266603) (lf 16846266603)) (lf 3457393)) (node (node (lf 86441664369572614215221262) (lf 9298023799943902789678) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1062970471896088716) (lf 1062972121699680338) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16712114405) (lf 1044950569250865232) (lf 16712114405) (lf 16712114405)) (lf 1008913529384468508)) (node (node (lf 102816082649227) (lf 9298122896727891165262) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426781003847) (lf 8707836057283482812428) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672121417788) (lf 864770297587499024))) (node (node (node (lf 9597722763) (lf 837765192095219736) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023593) (lf 1004421475300212774) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 103358120001584) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 5838675991) (lf 9298023790048298139676) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 134155384815672) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 1044953867785797688) (lf 7584211023) (lf 7584211023)) (lf 3219847)) (node (node (lf 1318945) (lf 7084387493895012302902) (lf 1318945) (lf 1318945)) (node (lf 7583965263) (lf 6272559594774731063308) (lf 7583965263) (lf 7583965263)) (lf 16577781975) (lf 1135014320159031342)) (node (node (lf 1433647) (lf 9298239994716249522262) (lf 1433647) (lf 1433647)) (node (lf 8120901719) (lf 7305757411287486660628) (lf 8120901719) (lf 8120901719)) (lf 2056431) (lf 8855193839290336739344))) (node (node (node (lf 1171471) (lf 1116994970222805016) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 990896932791222314) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1098981670956531760) (lf 15906709733) (lf 15906709733)) (lf 3440975)) (node (node (lf 6107144219) (lf 8855220874082240544808) (lf 6107144219) (lf 6107144219)) (node (lf 7047012421) (lf 1004418178778546244) (lf 7047012421) (lf 7047012421)) (node (lf 62129722499121) (lf 8707773033276978577468) (lf 62129722499121) (lf 62129722499121)) (lf 878297594512916496)) (node (node (lf 15101075617) (lf 9150593966940080570422) (lf 15101075617) (lf 15101075617)) (node (lf 16309248211) (lf 76969572433932) (lf 16309248211) (lf 16309248211)) (lf 1121531563521933528) (lf 963875879145463872)) (node (node (lf 62125695688745) (lf 105012756086796) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191345281055680184474) (lf 7969840207837843128358) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8657969249) (lf 8264961079325340647440)))) (node (node (node (node (lf 155659) (lf 9298086833846011674640) (lf 155659) (lf 155659)) (node (lf 16308986035) (lf 105013292957716) (lf 16308986035) (lf 16308986035)) (node (lf 2072797) (lf 990885382684344362) (lf 2072797) (lf 2072797)) (lf 3490077)) (node (node (lf 87970662170764) (lf 1135026961187029016) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564735) (lf 122610311200816) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1098997064119550000) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 103914654638221) (lf 7084387489496965791790) (lf 103914654638221) (lf 103914654638221)) (node (lf 15906463941) (lf 1004421477716131914) (lf 15906463941) (lf 15906463941)) (node (lf 13724936103172250681444) (lf 7969885260326791331908) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 119859854393368)) (node (node (lf 1035927981531652230) (lf 9150566950839874437184) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16443482309) (lf 7231970430594467725324) (lf 16443482309) (lf 16443482309)) (lf 16846250171) (lf 1135026965952036954))) (node (node (node (lf 1630343) (lf 981870486713761816) (lf 1630343) (lf 1630343)) (node (lf 855784546461073558) (lf 1062972117538930708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106389051217826615441096736) (lf 7969885246033140170794) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3326259)) (node (node (lf 1220629) (lf 8855256896282189807644) (lf 1220629) (lf 1220629)) (node (lf 96718788228421268019740704) (lf 107764957872184) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 891820483057057848) (lf 16846250155) (lf 16846250155)) (lf 3178869)) (node (node (lf 1564833) (lf 8043744282121173909550) (lf 1564833) (lf 1564833)) (node (lf 61028331806791) (lf 1044957723592818776) (lf 61028331806791) (lf 61028331806791)) (node (lf 2072821) (lf 1062977062656868432) (lf 2072821) (lf 2072821)) (lf 878301994170105896)) (node (node (lf 128655344099466) (lf 9150593980134220103758) (lf 128655344099466) (lf 128655344099466)) (node (lf 119311441748167) (lf 6936741465019331723284) (lf 119311441748167) (lf 119311441748167)) (lf 139105067180221) (lf 1134986279256260624))) (node (node (node (lf 11476787339) (lf 1008901980485435416) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 1098983323579875366) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 115454224302128) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 12282159239) (lf 8043744272225569259548) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 945860937725395004) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 1099008059235991608) (lf 16175194343) (lf 16175194343)) (lf 3506557)) (node (node (lf 6509830173) (lf 7600923349557583544374) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 6272640659568023879692) (lf 62127843434513) (lf 62127843434513)) (lf 2039929) (lf 981891933365026870)) (node (node (lf 91277957943850287122169870) (lf 9298239996915272777818) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510288921) (lf 8117414150532183326740) (lf 6510288921) (lf 6510288921)) (lf 2023647) (lf 6862972500923845558288))) (node (node (node (lf 9731956875) (lf 981890277923356696) (lf 9731956875) (lf 9731956875)) (node (lf 4094124061) (lf 1062954526829281322) (lf 4094124061) (lf 4094124061)) (node (lf 1941733) (lf 1044942872669356080) (lf 1941733) (lf 1941733)) (lf 3162451)) (node (node (lf 12550643867) (lf 9150404808059149271080) (lf 12550643867) (lf 12550643867)) (node (lf 5973352517) (lf 1044942878508122180) (lf 5973352517) (lf 5973352517)) (node (lf 111225898279995991998988336) (lf 1044938474622943292) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 878304191582781456)) (node (node (lf 1876137) (lf 8265006138411358617658) (lf 1876137) (lf 1876137)) (node (lf 8929206034056095482002) (lf 945832893065068556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905574121688) (lf 1080969471201902627)) (node (node (lf 4362477609) (lf 1004406080392364044) (lf 4362477609) (lf 4362477609)) (node (lf 1810525) (lf 7969876236634862157862) (lf 1810525) (lf 1810525)) (lf 3195139) (lf 7084387473004291375120)))) (node (node (node (node (lf 1597575) (lf 8855446040869469945872) (lf 1597575) (lf 1597575)) (node (lf 1089973376620322962) (lf 846758098034458644) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1826911) (lf 7305757423382114566186) (lf 1826911) (lf 1826911)) (lf 3522847)) (node (node (lf 3422773267) (lf 1117024657037197336) (lf 3422773267) (lf 3422773267)) (node (lf 516143) (lf 134153237332016) (lf 516143) (lf 516143)) (node (lf 136905372803301) (lf 1099005860212703280) (lf 136905372803301) (lf 136905372803301)) (lf 3228003)) (node (node (lf 6936696433977169445004) (lf 9150422825756193669166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906611397) (lf 122610042732624) (lf 15906611397) (lf 15906611397)) (node (lf 1675407239156768868) (lf 8560262135479863541828) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 138551552344088)) (node (node (lf 57728185999399) (lf 9298167925027583557696) (lf 57728185999399) (lf 57728185999399)) (node (lf 990910679371776148) (lf 8560136003903971360780) (lf 990910679371776148) (lf 990910679371776148)) (lf 70926889558125) (lf 1117024662070427760))) (node (node (node (lf 11342585991) (lf 1134992876326060056) (lf 11342585991) (lf 11342585991)) (node (lf 9076653868811560468630) (lf 860285396503117862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095064) (lf 8707836073776157229098) (lf 123709958095064) (lf 123709958095064)) (lf 3522871)) (node (node (lf 1243008891726479364) (lf 9150422815860589019164) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1597507) (lf 14965932088) (lf 1597507) (lf 1597507)) (node (lf 8389533805) (lf 108857020432440) (lf 8389533805) (lf 8389533805)) (lf 3342709)) (node (node (lf 1564827) (lf 8265123225404600696878) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929432590) (lf 1099000919121363032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 9003056061838852423768) (lf 8121147447) (lf 8121147447)) (lf 1116999921246863400)) (node (node (lf 7315267627) (lf 9298276019115222040654) (lf 7315267627) (lf 7315267627)) (node (lf 8191327264458147414166) (lf 846758097833033748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054703804) (lf 7084252365015470014480))) (node (node (node (lf 1155085) (lf 864791188308672536) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550600218) (lf 860290894329774122) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 129749620293680) (lf 1990851) (lf 1990851)) (lf 3260741)) (node (node (lf 31337759301653) (lf 9150566931048665137180) (lf 31337759301653) (lf 31337759301653)) (node (lf 127008023109831) (lf 1044940129527726140) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 8117450201319434911804) (lf 16040943791) (lf 16040943791)) (lf 3408255)) (node (node (lf 4362346513) (lf 8855301946572114755638) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192721) (lf 6936741460621285212172) (lf 62128917192721) (lf 62128917192721)) (lf 66528306077753) (lf 1135014320695902262)) (node (node (lf 1071961176664260774) (lf 9298276029010826690656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711885015) (lf 1062930883168305172) (lf 16711885015) (lf 16711885015)) (lf 1126035162746568894) (lf 8043564121643404345360))) (node (node (node (lf 11745222795) (lf 1135012667535654936) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 12818251824) (lf 8389140541) (lf 8389140541)) (node (lf 7047274567) (lf 111056043720752) (lf 7047274567) (lf 7047274567)) (lf 3342675)) (node (node (lf 12550627467) (lf 9150449844055423057960) (lf 12550627467) (lf 12550627467)) (node (lf 1477237858288402502) (lf 1098986074036666436) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 16175186152) (lf 8117513251714218213436) (lf 16175186152) (lf 16175186152)) (lf 1008913528579162128)) (node (node (lf 56628540137479) (lf 8855446063959214129210) (lf 56628540137479) (lf 56628540137479)) (node (lf 14564352149) (lf 1062926485121531916) (lf 14564352149) (lf 14564352149)) (lf 8389615707) (lf 1135014321366990912)) (node (node (lf 7583834161) (lf 122604942393356) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057693) (lf 93462246850602) (lf 68725987057693) (lf 68725987057693)) (lf 3375377) (lf 9150422809263519252496)))) (node (node (node (node (lf 106662426919046) (lf 9298239956233342550032) (lf 106662426919046) (lf 106662426919046)) (node (lf 2007219) (lf 1004411578487455764) (lf 2007219) (lf 2007219)) (node (lf 778319) (lf 7969840210036866383914) (lf 778319) (lf 778319)) (lf 3309863)) (node (node (lf 12013707411) (lf 6715398554930970476572) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 882810542271004722) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 8707836078174203740210) (lf 7315742795) (lf 7315742795)) (lf 3260777)) (node (node (lf 8117414155484147122316) (lf 8043645202929371578414) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129757137682628) (lf 134155384815696) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980549875) (lf 8560262136579375169606) (lf 16980549875) (lf 16980549875)) (lf 878307490923020316)) (node (node (lf 1908905) (lf 8043744299713359953998) (lf 1908905) (lf 1908905)) (node (lf 1098999269854576788) (lf 990868890010124300) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 68726792364093) (lf 756683904919994384))) (node (node (node (lf 1376400) (lf 1008898681950502936) (lf 1376400) (lf 1376400)) (node (lf 31339772715033) (lf 1004410480183771174) (lf 31339772715033) (lf 31339772715033)) (node (lf 942181) (lf 8707908131370195288106) (lf 942181) (lf 942181)) (lf 3391803)) (node (node (lf 1220755) (lf 8043645193033766928412) (lf 1220755) (lf 1220755)) (node (lf 680003) (lf 127556167467064) (lf 680003) (lf 680003)) (node (lf 16980517101) (lf 118753162035256) (lf 16980517101) (lf 16980517101)) (lf 3449251)) (node (node (lf 1826967) (lf 9298167915131978907694) (lf 1826967) (lf 1826967)) (node (lf 1071978770998050958) (lf 1062977070374420584) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130775) (lf 981891932828155950)) (node (node (lf 4094042125) (lf 8855446079352376918102) (lf 4094042125) (lf 4094042125)) (node (lf 1777753) (lf 1062930883168043028) (lf 1777753) (lf 1777753)) (lf 1056887) (lf 9150287701274697891856))) (node (node (node (lf 9731940491) (lf 1080963973643681816) (lf 9731940491) (lf 9731940491)) (node (lf 9224227824150620029098) (lf 945860936517435434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 972880879511109680) (lf 7047258181) (lf 7047258181)) (lf 3457353)) (node (node (lf 10330573028833030774806) (lf 9298239962830412316700) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1035945575395639430) (lf 1099000917242314812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855513644349823500462) (lf 8560181066288524214332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539327)) (node (node (lf 12953329821) (lf 8855364996966898057270) (lf 12953329821) (lf 12953329821)) (node (lf 12470512453668770955282) (lf 8117333081340843999244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 113643491687329514818043960) (lf 1008913531397734458)) (node (node (lf 4362477615) (lf 860268902083624972) (lf 4362477615) (lf 4362477615)) (node (lf 51133398278219) (lf 7969759143044550311974) (lf 51133398278219) (lf 51133398278219)) (lf 8658067521) (lf 9297942718657935556624))) (node (node (node (lf 13892968591) (lf 1117005965339246616) (lf 13892968591) (lf 13892968591)) (node (lf 12685107357) (lf 107764957872176) (lf 12685107357) (lf 12685107357)) (node (lf 16040927463) (lf 120952453726256) (lf 16040927463) (lf 16040927463)) (lf 3539287)) (node (node (lf 1286173) (lf 9150666016837537234984) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 1004418178912763974) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 8707836083671761879100) (lf 7852679219) (lf 7852679219)) (lf 107212852920344)) (node (node (lf 100617059377319) (lf 9150512907644345892928) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443400389) (lf 909804095509299212) (lf 16443400389) (lf 16443400389)) (lf 8255135803) (lf 1117005970372755534)) (node (node (lf 1466419) (lf 1044957718492545036) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 1044928579018031146) (lf 16980353243) (lf 16980353243)) (lf 3277077) (lf 8043645186436697161744))))) (node (node (node (node (node (lf 155653) (lf 8265069165716397735952) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 1004393986301149204) (lf 12282388627) (lf 12282388627)) (node (lf 16980386013) (lf 882798990016839722) (lf 16980386013) (lf 16980386013)) (lf 3473689)) (node (node (lf 10035389090458612408332) (lf 1008926169741606936) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 139101174472861) (lf 115461539381296) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781927) (lf 990910671452045360) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 85837127663781805736280084) (lf 8855256906177794457646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15772246155) (lf 1062972120894373958) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 8707908141265799938108) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107215269134360)) (node (node (lf 819750800968704134) (lf 9298122889031309770816) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16443449541) (lf 1044912086343680012) (lf 16443449541) (lf 16443449541)) (lf 16846315739) (lf 1008926176385433690))) (node (node (node (lf 1171591) (lf 864776894657298456) (lf 1171591) (lf 1171591)) (node (lf 31339772796967) (lf 1004421474092253204) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 882798990822244394) (lf 1843297) (lf 1843297)) (lf 3195187)) (node (node (lf 14161240211) (lf 9150368772665060474908) (lf 14161240211) (lf 14161240211)) (node (lf 96716463925156082222497824) (lf 1062972119552196658) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726091) (lf 1044938474622779448) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 1319067) (lf 8265069182209072152622) (lf 1319067) (lf 1319067)) (node (lf 129757137633420) (lf 1099000918718709842) (lf 129757137633420) (lf 129757137633420)) (node (lf 16712114405) (lf 1044953867785797712) (lf 16712114405) (lf 16712114405)) (lf 1116999920441557020)) (node (node (lf 102266259726474) (lf 8855419053356566134862) (lf 102266259726474) (lf 102266259726474)) (node (lf 47834326425623) (lf 9002983962463372509196) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792886373586534460) (lf 1008885487810838544))) (node (node (node (lf 10403029131) (lf 864786790262095896) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023577) (lf 1044940128051331110) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 107756703383600) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 5838921751) (lf 8043708243428550230044) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 882810542942093372) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 1062968266563715128) (lf 7584210991) (lf 7584210991)) (lf 3375485)) (node (node (lf 2214830105) (lf 8855274924974350483510) (lf 2214830105) (lf 2214830105)) (node (lf 5436465169) (lf 666609713886167052) (lf 5436465169) (lf 5436465169)) (lf 16577781943) (lf 878307492667850806)) (node (node (lf 26941189349415) (lf 8855446081551400173658) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973401625) (lf 7453331363877431509012) (lf 5973401625) (lf 5973401625)) (lf 2056415) (lf 9150341744470226436112))) (node (node (node (lf 3154255887) (lf 1135009369000722456) (lf 3154255887) (lf 3154255887)) (node (lf 4362575931) (lf 1004423674591936554) (lf 4362575931) (lf 4362575931)) (node (lf 1908965) (lf 891820483057057840) (lf 1908965) (lf 1908965)) (lf 3457359)) (node (node (lf 6107389979) (lf 9150368779262130241576) (lf 6107389979) (lf 6107389979)) (node (lf 5973352519) (lf 1004421477313478724) (lf 5973352519) (lf 5973352519)) (node (lf 62129454063665) (lf 945859281344397372) (lf 62129454063665) (lf 62129454063665)) (lf 878301992559493136)) (node (node (lf 319523) (lf 9150666024534118629430) (lf 319523) (lf 319523)) (node (lf 14698569875) (lf 846753699786522636) (lf 14698569875) (lf 14698569875)) (lf 136905708437736) (lf 963877535526600768)) (node (node (lf 35737416622097) (lf 1004400582834143244) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029675162) (lf 8117414160427787976742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969217) (lf 8855256889685120040976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855401004873196158992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308920467) (lf 122605479002132) (lf 16308920467) (lf 16308920467)) (node (lf 1810589) (lf 1044928579018096682) (lf 1810589) (lf 1810589)) (lf 3522845)) (node (node (lf 1204243) (lf 1080987063388209176) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 127556167467056) (lf 532543) (lf 532543)) (node (lf 8121098345) (lf 1062970465587003440) (lf 8121098345) (lf 8121098345)) (lf 3539297)) (node (node (lf 103914386137229) (lf 7600896323561772761134) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713357) (lf 1044957722653294666) (lf 13624713357) (lf 13624713357)) (node (lf 1675407239156768882) (lf 8117459212916736180292) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 123158389325848)) (node (node (lf 1384489) (lf 9298140903429819285568) (lf 1384489) (lf 1384489)) (node (lf 14832672917) (lf 7305757406889440149516) (lf 14832672917) (lf 14832672917)) (lf 16846119099) (lf 1080987068958376032))) (node (node (node (lf 13355835527) (lf 1008892084880637976) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161190) (lf 1099000914557960212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106390194929471084095537184) (lf 1044928579018293290) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3359031)) (node (node (lf 15944596496403) (lf 9150404801462079504412) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953567420) (lf 122608700391480) (lf 12953567420) (lf 12953567420)) (node (lf 15772246187) (lf 107757508788280) (lf 15772246187) (lf 15772246187)) (lf 3195253)) (node (node (lf 1826977) (lf 8265105211006091182126) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 1062968272133914712) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007269) (lf 8560262143176444936274) (lf 2007269) (lf 2007269)) (lf 878307491728326696)) (node (node (lf 1053944579064422538) (lf 9298167932724164952142) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 135804250415315) (lf 8117333085738890510356) (lf 135804250415315) (lf 135804250415315)) (lf 139104664527037) (lf 6198808649475800924176))) (node (node (node (lf 11476885643) (lf 1080959575597105176) (lf 11476885643) (lf 11476885643)) (node (lf 33539064487979) (lf 105014769352746) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 118753161838640) (lf 1892547) (lf 1892547)) (lf 3522881)) (node (node (lf 14429642887) (lf 8265105201110486532124) (lf 14429642887) (lf 14429642887)) (node (lf 5839118407) (lf 972882535489667132) (lf 5839118407) (lf 5839118407)) (node (lf 16175194319) (lf 7305793462074738245692) (lf 16175194319) (lf 16175194319)) (lf 3539325)) (node (node (lf 2214797329) (lf 7896071254737473241142) (lf 2214797329) (lf 2214797329)) (node (lf 7584096337) (lf 765688905688498188) (lf 7584096337) (lf 7584096337)) (lf 66528440393833) (lf 1008913531129298998)) (node (node (lf 91277957943849737030778894) (lf 9298276025712291807322) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769369) (lf 8707709960891962720276) (lf 66526963769369) (lf 66526963769369)) (lf 2023615) (lf 7084333429808762830864))) (node (node (node (lf 9731956871) (lf 1008911876090232856) (lf 9731956871) (lf 9731956871)) (node (lf 8389107771) (lf 1098983323848310826) (lf 8389107771) (lf 8389107771)) (node (lf 16443547845) (lf 108857020432432) (lf 16443547845) (lf 16443547845)) (lf 3227987)) (node (node (lf 14698127515) (lf 7084387486198430908456) (lf 14698127515) (lf 14698127515)) (node (lf 7047094341) (lf 1044957722250641476) (lf 7047094341) (lf 7047094341)) (node (lf 132507124990184) (lf 1062952873400860732) (lf 132507124990184) (lf 132507124990184)) (lf 878307490117713936)) (node (node (lf 1867944) (lf 8855301948771138011194) (lf 1867944) (lf 1867944)) (node (lf 14832836819) (lf 972854491231944716) (lf 14832836819) (lf 14832836819)) (lf 2056315) (lf 1080969471201927232)) (node (node (lf 3288670225) (lf 882810539720867852) (lf 3288670225) (lf 3288670225)) (node (lf 68725987057755) (lf 8560262118987189125158) (lf 68725987057755) (lf 68725987057755)) (lf 3219847) (lf 7600896307069098344464)))) (node (node (node (node (lf 1204363) (lf 9150593946049359642640) (lf 1204363) (lf 1204363)) (node (lf 1548467) (lf 860290892853379092) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 7453331375972059414570) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 5570453523) (lf 1135039055815114776) (lf 5570453523) (lf 5570453523)) (node (lf 1581247) (lf 134155384815664) (lf 1581247) (lf 1581247)) (node (lf 136904835899561) (lf 1099008059235991600) (lf 136904835899561) (lf 136904835899561)) (lf 3260771)) (node (node (lf 8117288054694580748428) (lf 9297996778346138517550) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14832672909) (lf 122610311200848) (lf 14832672909) (lf 14832672909)) (node (lf 16712114419) (lf 972886377069412422) (lf 16712114419) (lf 16712114419)) (lf 878297595318222876)) (node (node (lf 57728186064937) (lf 9150666030031676768320) (lf 57728186064937) (lf 57728186064937)) (node (lf 1098999269854691476) (lf 8707709956493916209164) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 68727329366109) (lf 1135039060579942512))) (node (node (node (lf 11275468934) (lf 819747494782369816) (lf 11275468934) (lf 11275468934)) (node (lf 35737953558569) (lf 105014500982822) (lf 35737953558569) (lf 35737953558569)) (node (lf 1013431976714764448) (lf 8560280135584721895466) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178809)) (node (node (lf 1243008891927830532) (lf 9297996768450533867548) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 565315) (lf 118760074313784) (lf 565315) (lf 565315)) (node (lf 16175177963) (lf 972886377069330488) (lf 16175177963) (lf 16175177963)) (lf 3252619)) (node (node (lf 1826971) (lf 8855419035764380090414) (lf 1826971) (lf 1826971)) (node (lf 131405532717255) (lf 1044957723861254236) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 9003074076237361938520) (lf 7986667575) (lf 7986667575)) (lf 878301994572759086)) (node (node (lf 4093992973) (lf 8265123247394833252438) (lf 4093992973) (lf 4093992973)) (node (lf 9076798002144061571222) (lf 81369229557780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1139548161054572732) (lf 7600761199080276983824))) (node (node (node (lf 1140957189) (lf 927841584031383576) (lf 1140957189) (lf 1140957189)) (node (lf 103916399583387) (lf 1004406082405629994) (lf 103916399583387) (lf 103916399583387)) (node (lf 1089999768121016514) (lf 134148203675696) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3293509)) (node (node (lf 48932092846101) (lf 8855446047466539712540) (lf 48932092846101) (lf 48932092846101)) (node (lf 1035945575865442498) (lf 1062954528037240892) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911055) (lf 8560172059089269456956) (lf 16040911055) (lf 16040911055)) (lf 3441023)) (node (node (lf 6509830161) (lf 9150449851752004452406) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 7231889365801174908940) (lf 1728595) (lf 1728595)) (lf 66528305946681) (lf 878307492936286266)) (node (node (lf 1071961176664260750) (lf 9298276037806919712880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136904298930391) (lf 8117513229723985657876) (lf 136904298930391) (lf 136904298930391)) (lf 8658067577) (lf 8264925050528321617936))) (node (node (node (lf 13892706443) (lf 963883575726948376) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311901) (lf 14965735472) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 972888576092618800) (lf 7047274535) (lf 7047274535)) (lf 3359063)) (node (node (lf 14698111115) (lf 9298023796645367906344) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 1099000917779185732) (lf 1663051) (lf 1663051)) (node (lf 16175169768) (lf 8707809062073997606972) (lf 16175169768) (lf 16175169768)) (lf 1080971122617221136)) (node (node (lf 88859811120685952419553314) (lf 9298276008120105762874) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832787653) (lf 1098955282677366796) (lf 14832787653) (lf 14832787653)) (lf 8389615675) (lf 981897981551394894)) (node (node (lf 7583703057) (lf 945860934504169484) (lf 7583703057) (lf 7583703057)) (node (lf 15101305051) (lf 846770192460939306) (lf 15101305051) (lf 15101305051)) (lf 3457297) (lf 9297996761853464100880)))) (node (node (node (node (lf 1409392645) (lf 9298275985030361579536) (lf 1409392645) (lf 1409392645)) (node (lf 1548437) (lf 1004413777510744084) (lf 1548437) (lf 1548437)) (node (lf 1843423) (lf 8117414162626811232298) (lf 1843423) (lf 1843423)) (lf 3359023)) (node (node (lf 14161191059) (lf 7084333436405832597532) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 1004410480989077554) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 882808885621522488) (lf 7315742763) (lf 7315742763)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 8265006131814288850990) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120959836651660) (lf 972892981051457618) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007283) (lf 8707908146763358076998) (lf 2007283) (lf 2007283)) (lf 927848736091652124)) (node (node (lf 1400875) (lf 8265105228598277226574) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 1044912086343876620) (lf 1761367) (lf 1761367)) (lf 114852675792889672658419804) (lf 783705503086870544))) (node (node (node (lf 5033271307) (lf 1080956277062172696) (lf 5033271307) (lf 5033271307)) (node (lf 66524279136297) (lf 1004411579695415334) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 97860293378096) (lf 942187) (lf 942187)) (lf 3506491)) (node (node (lf 1286293) (lf 8265006121918684200988) (lf 1286293) (lf 1286293)) (node (lf 1614019) (lf 127558314950712) (lf 1614019) (lf 1614019)) (node (lf 16980484325) (lf 127550328799288) (lf 16980484325) (lf 16980484325)) (lf 3506553)) (node (node (lf 1564815) (lf 9150666020136072118318) (lf 1564815) (lf 1564815)) (node (lf 1071978770998018190) (lf 1099005867393450088) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130743) (lf 1008913530592428078)) (node (node (lf 7315365937) (lf 9150593984532266614870) (lf 7315365937) (lf 7315365937)) (node (lf 6510288983) (lf 8117369114535909539860) (lf 6510288983) (lf 6510288983)) (lf 1007735) (lf 6420223621556246741008))) (node (node (node (lf 10537246859) (lf 1116992771199516696) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150620029082) (lf 1004418177033715754) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 990895278289027120) (lf 7852630117) (lf 7852630117)) (lf 3162443)) (node (node (lf 1269787) (lf 9298275991627431346204) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 1004411581708681284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 8707755018878469062716) (lf 1974385) (lf 1974385)) (lf 107212047581200)) (node (node (lf 15100813469) (lf 9150512902146787754038) (lf 15100813469) (lf 15100813469)) (node (lf 14698602707) (lf 8560054939110678544396) (lf 14698602707) (lf 14698602707)) (lf 113643749955258445145505848) (lf 1116999922454822970)) (node (node (lf 3288719377) (lf 1004384090159480844) (lf 3288719377) (lf 3288719377)) (node (lf 67626072694859) (lf 91264834207782) (lf 67626072694859) (lf 67626072694859)) (lf 8658034801) (lf 6863008529720864587792))) (node (node (node (lf 1187857) (lf 1135020364117164056) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 122608700391472) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 127550328799280) (lf 15638257863) (lf 15638257863)) (lf 3490139)) (node (node (lf 33537050976269) (lf 9298239969427482083368) (lf 33537050976269) (lf 33537050976269)) (node (lf 14698537163) (lf 972886383981690950) (lf 14698537163) (lf 14698537163)) (node (lf 8255332403) (lf 9002983988851651575868) (lf 8255332403) (lf 8255332403)) (lf 107213658325016)) (node (node (lf 96218610196615) (lf 9298086860234290741312) (lf 96218610196615) (lf 96218610196615)) (node (lf 14161584277) (lf 76971183112204) (lf 14161584277) (lf 14161584277)) (lf 16980599027) (lf 1135020368882270286)) (node (node (lf 11289668611578869858322) (lf 1062954524816015372) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14832853149) (lf 1062942977795948586) (lf 14832853149) (lf 14832853149)) (lf 3293461) (lf 8265006115321614434320))))) (node (node (node (node (node (lf 286725) (lf 8855364976076177129488) (lf 286725) (lf 286725)) (node (lf 16308953267) (lf 860280997248581652) (lf 16308953267) (lf 16308953267)) (node (lf 15101304989) (lf 93463857528874) (lf 15101304989) (lf 15101304989)) (lf 3490073)) (node (node (lf 9731956877) (lf 1080983764853276696) (lf 9731956877) (lf 9731956877)) (node (lf 16980091037) (lf 118760074313776) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 1044953867785797680) (lf 15503777959) (lf 15503777959)) (lf 3473761)) (node (node (lf 85837127663781805736280076) (lf 9150404811357684154414) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8634058124478159274122) (lf 1099000917913403462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 9003056046445689634876) (lf 2007157) (lf 2007157)) (lf 113262784528408)) (node (node (lf 1035923583082487942) (lf 8265123235300205346880) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564237461) (lf 1062926485121597452) (lf 14564237461) (lf 14564237461)) (lf 16846315707) (lf 1080983770423492698))) (node (node (node (lf 1237127) (lf 927827290380009496) (lf 1237127) (lf 1237127)) (node (lf 93696104730989123407855638) (lf 1004423673115541524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555800657) (lf 8707746001783609655338) (lf 53332555800657) (lf 53332555800657)) (lf 3277107)) (node (node (lf 14161436819) (lf 9297942725255005323292) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268288241696) (lf 105015977410616) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 1062952873400696888) (lf 15906726059) (lf 15906726059)) (lf 3506545)) (node (node (lf 1319063) (lf 9150512897748741242926) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 1004423677678944344) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 1062968266563715152) (lf 2040053) (lf 2040053)) (lf 1135014318951071772)) (node (node (lf 128655344124075) (lf 9150566958536455831630) (lf 128655344124075) (lf 128655344124075)) (node (lf 103367511432038939215151126) (lf 8707908114877520871436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105067245805) (lf 1080943082922508304))) (node (node (node (lf 11476770955) (lf 927837185984806936) (lf 11476770955) (lf 11476770955)) (node (lf 66524279021593) (lf 1044957720237375526) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 111055640920112) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 12282159251) (lf 8265069172313467502620) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 1004410481660166204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 1062970465587003448) (lf 7449731119) (lf 7449731119)) (lf 3391869)) (node (node (lf 2214830097) (lf 9150422830154240180278) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 666609714423037964) (lf 62128917192783) (lf 62128917192783)) (lf 16577650871) (lf 927848737836482614)) (node (node (lf 26941189316623) (lf 9150593986731289870426) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526426882073) (lf 846758099175309332) (lf 66526426882073) (lf 66526426882073)) (lf 2056383) (lf 9297915697060171284496))) (node (node (node (lf 5301739535) (lf 927847081589604376) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026781) (lf 1044940128319766570) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 107757508788272) (lf 16443613413) (lf 16443613413)) (lf 3490127)) (node (node (lf 10537361555) (lf 7084369471799921393704) (lf 10537361555) (lf 10537361555)) (node (lf 7047094343) (lf 990899676335603775) (lf 7047094343) (lf 7047094343)) (node (lf 111225898279995991999184976) (lf 972880879511273532) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 837748699420712976)) (node (node (lf 352291) (lf 9298239977124063477814) (lf 352291) (lf 352291)) (node (lf 16309182611) (lf 909804095509233676) (lf 16309182611) (lf 16309182611)) (lf 136905708437720) (lf 981891934036115520)) (node (node (lf 62126769446959) (lf 122604942196748) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029609626) (lf 8560136018197622521894) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8657838145) (lf 9150404794865009737744)))) (node (node (node (node (lf 1138823) (lf 9150548910053085855760) (lf 1138823) (lf 1138823)) (node (lf 133603213631667) (lf 1004400583371014164) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353181) (lf 1062942977796014122) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 3422724115) (lf 1117015860944044056) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 129755190755376) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820840) (lf 1098999263142838320) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162467)) (node (node (lf 121506572181645) (lf 8264979110216524578862) (lf 121506572181645) (lf 121506572181645)) (node (lf 14832722061) (lf 1062972121162809418) (lf 14832722061) (lf 14832722061)) (node (lf 1675405039932162148) (lf 7969939303522319876164) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 131954482479128)) (node (node (lf 31339370061863) (lf 8855446067257749012544) (lf 31339370061863) (lf 31339370061863)) (node (lf 16443285653) (lf 846753701128798220) (lf 16443285653) (lf 16443285653)) (lf 2072701) (lf 1117015865977405536))) (node (node (node (lf 13355901063) (lf 1080949679992307736) (lf 13355901063) (lf 13355901063)) (node (lf 1107989974220161174) (lf 860280998456541222) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106390194929471084095471648) (lf 1062942977796210730) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424567)) (node (node (lf 1243008891927830546) (lf 9297978754052024352796) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 106115624304800) (lf 122608834625592) (lf 106115624304800) (lf 106115624304800)) (node (lf 9224444023324234301610) (lf 972885277557686328) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277173)) (node (node (lf 1269911) (lf 8855401021365870575662) (lf 1269911) (lf 1269911)) (node (lf 43435743043599) (lf 1062972122102333528) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 8707836095766389784658) (lf 2023543) (lf 2023543)) (lf 927848736896958504)) (node (node (lf 4094042155) (lf 9150666037728258162766) (lf 4094042155) (lf 4094042155)) (node (lf 119311441649815) (lf 8707628896098669903892) (lf 119311441649815) (lf 119311441649815)) (lf 139104127525053) (lf 6420169578360718196752))) (node (node (node (lf 13624500363) (lf 1116988373152940056) (lf 13624500363) (lf 13624500363)) (node (lf 94902964506261946789871642) (lf 122606955397162) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 120952453529648) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 14429905047) (lf 9150548916650155622428) (lf 14429905047) (lf 14429905047)) (node (lf 5302181895) (lf 990896933999181884) (lf 5302181895) (lf 5302181895)) (node (lf 16175194287) (lf 882808886426894396) (lf 16175194287) (lf 16175194287)) (lf 3359103)) (node (node (lf 4362346521) (lf 8043645207327418089526) (lf 4362346521) (lf 4362346521)) (node (lf 6510223377) (lf 6567806579146423091212) (lf 6510223377) (lf 6510223377)) (lf 66528440393785) (lf 1080971125167358006)) (node (node (lf 131403384971431) (lf 9150666047623862812768) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120901657) (lf 990873288056635412) (lf 8120901657) (lf 8120901657)) (lf 1958111) (lf 7600842263873569800208))) (node (node (node (lf 11745239183) (lf 1080969471201902616) (lf 11745239183) (lf 11745239183)) (node (lf 68723570860061) (lf 1099000916034355242) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007269) (lf 972886377069330480) (lf 2007269) (lf 2007269)) (lf 3277139)) (node (node (lf 12550627475) (lf 8265006128515753967656) (lf 12550627475) (lf 12550627475)) (node (lf 7047159877) (lf 1062957277017636932) (lf 7047159877) (lf 7047159877)) (node (lf 132507124990184) (lf 1098981670956695612) (lf 132507124990184) (lf 132507124990184)) (lf 927848735286345744)) (node (node (lf 1368103) (lf 9150449853951027707962) (lf 1368103) (lf 1368103)) (node (lf 14564352197) (lf 990868890009862156) (lf 14564352197) (lf 14564352197)) (lf 8389615731) (lf 1080971125838446656)) (node (node (lf 7583703081) (lf 1004410478438940684) (lf 7583703081) (lf 7583703081)) (node (lf 53332555816989) (lf 8707836071577133973542) (lf 53332555816989) (lf 53332555816989)) (lf 3260675) (lf 8264979093723850162192)))) (node (node (node (node (lf 1597579) (lf 9298167898639304491024) (lf 1597579) (lf 1597579)) (node (lf 16443220147) (lf 1004406080929234964) (lf 16443220147) (lf 16443220147)) (node (lf 778331) (lf 846770193803214890) (lf 778331) (lf 778331)) (lf 3211559)) (node (node (lf 10134659219) (lf 1135043453861691416) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 105015306289202) (lf 1564859) (lf 1564859)) (node (lf 136905372803241) (lf 7969840214434912895026) (lf 136905372803241) (lf 136905372803241)) (lf 3342691)) (node (node (lf 8117414157133615939732) (lf 7600923345159537033262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906414733) (lf 127558314950736) (lf 15906414733) (lf 15906414733)) (node (lf 16712114419) (lf 990900775847329862) (lf 16712114419) (lf 16712114419)) (lf 878301993364799516)) (node (node (lf 1384615) (lf 9298239982621621616704) (lf 1384615) (lf 1384615)) (node (lf 1098997070428668052) (lf 9002857861673805905932) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 68727329366077) (lf 1135043458626453624))) (node (node (node (lf 1179782) (lf 864783491727163416) (lf 1179782) (lf 1179782)) (node (lf 35737953558553) (lf 122606687027238) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709958095008) (lf 8707854088174666743850) (lf 123709958095008) (lf 123709958095008)) (lf 3309881)) (node (node (lf 10537312403) (lf 7600923335263932383260) (lf 10537312403) (lf 10537312403)) (node (lf 581699) (lf 122610042732600) (lf 581699) (lf 581699)) (node (lf 16980484331) (lf 1044943972181000248) (lf 16980484331) (lf 16980484331)) (lf 3375481)) (node (node (lf 1237135) (lf 8855446057362144362542) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 1062972122370768988) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130803) (lf 9003074085033454960744) (lf 16712130803) (lf 16712130803)) (lf 878307492130979886)) (node (node (lf 7315365931) (lf 8855419057754612645974) (lf 7315365931) (lf 7315365931)) (node (lf 9076798002144061472918) (lf 972858889278455828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1139548160517701820) (lf 8264843985735028801552))) (node (node (node (lf 1946296333) (lf 981884780365135896) (lf 1946296333) (lf 1946296333)) (node (lf 138001394393259) (lf 882810541734133802) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 891816085010481200) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 10330573015638421454868) (lf 9150593952646429409308) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 963883583311200390) (lf 1062972120223285308) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911023) (lf 8707746011679214305340) (lf 16040911023) (lf 16040911023)) (lf 3473791)) (node (node (lf 6510092321) (lf 9298023804341949300790) (lf 6510092321) (lf 6510092321)) (node (lf 50033618214931) (lf 765688907835981836) (lf 50033618214931) (lf 50033618214931)) (lf 66527500640313) (lf 963877535123947578)) (node (node (lf 1071961176664227982) (lf 118760074371160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950553) (lf 8707908119275567382548) (lf 16711950553) (lf 16711950553)) (lf 8658067569) (lf 8855220860888101011472))) (node (node (node (lf 11745222791) (lf 1008919572671741976) (lf 11745222791) (lf 11745222791)) (node (lf 8389107741) (lf 105015977410608) (lf 8389107741) (lf 8389107741)) (node (lf 7449927719) (lf 115454224498736) (lf 7449927719) (lf 7449927719)) (lf 3424599)) (node (node (lf 14698373275) (lf 8855364989270316662824) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 1004413780866187334) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 8117540273311982485564) (lf 1990771) (lf 1990771)) (lf 1116999919636250640)) (node (node (lf 88859811084653856798556166) (lf 8265069192104676802624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16443482323) (lf 846753699786588172) (lf 16443482323) (lf 16443482323)) (lf 8255332411) (lf 1008919579315667022)) (node (node (lf 62126769446953) (lf 972882532268441612) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218715) (lf 93463857463338) (lf 139103322218715) (lf 139103322218715)) (lf 3490065) (lf 7600923328666862616592)))) (node (node (node (node (lf 4630618117) (lf 783712100156669976) (lf 4630618117) (lf 4630618117)) (node (lf 2007229) (lf 122605479264276) (lf 2007229) (lf 2007229)) (node (lf 1827035) (lf 8560136020396645777450) (lf 1827035) (lf 1827035)) (lf 3408175)) (node (node (lf 12013723795) (lf 7600842270470639566876) (lf 12013723795) (lf 12013723795)) (node (lf 35738222010417) (lf 1004411580500721714) (lf 35738222010417) (lf 35738222010417)) (node (lf 7181262891) (lf 103359462211640) (lf 7181262891) (lf 7181262891)) (lf 3375473)) (node (node (lf 270363) (lf 8855301942174068244526) (lf 270363) (lf 270363)) (node (lf 129755929673868) (lf 1004421478253002834) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980582645) (lf 990902974870585418) (lf 16980582645) (lf 16980582645)) (lf 963877533110681628)) (node (node (lf 3959808043) (lf 8855401038958056620110) (lf 3959808043) (lf 3959808043)) (node (lf 48934106587207) (lf 1062926485121794060) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658419772) (lf 819734300642705424))) (node (node (node (lf 5033385995) (lf 1116985074618007576) (lf 5033385995) (lf 5033385995)) (node (lf 66524279136281) (lf 105014501179430) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 97861903990832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)) (node (node (lf 1237015) (lf 8855301932278463594524) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 129757338239032) (lf 1630403) (lf 1630403)) (node (lf 1135039063399416036) (lf 129749620490296) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539321)) (node (node (lf 1826959) (lf 9298239972726016966702) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 1099008064269221996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880279) (lf 1080971124630487086)) (node (node (lf 7315267597) (lf 9298167937122211463254) (lf 7315267597) (lf 7315267597)) (node (lf 66526963769431) (lf 846758097833099284) (lf 66526963769431) (lf 66526963769431)) (lf 115457138689183988937637950) (lf 7084306408210998558736))) (node (node (node (lf 10537279629) (lf 1135007169977434136) (lf 10537279629) (lf 10537279629)) (node (lf 9224227824150619963546) (lf 972882534281707562) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 1044938474622779440) (lf 7315693637) (lf 7315693637)) (lf 3244363)) (node (node (lf 1946378259) (lf 7084333443002902364200) (lf 1946378259) (lf 1946378259)) (node (lf 5436399685) (lf 1004413780731969604) (lf 5436399685) (lf 5436399685)) (node (lf 62129722695761) (lf 909830484191166524) (lf 62129722695761) (lf 62129722695761)) (lf 878287698908119056)) (node (node (lf 12953329809) (lf 8855401025763917086774) (lf 12953329809) (lf 12953329809)) (node (lf 16309215443) (lf 8707628891700623392780) (lf 16309215443) (lf 16309215443)) (lf 113643749955257345633878072) (lf 1135014320964337722)) (node (node (lf 7583703087) (lf 860278797688422412) (lf 7583703087) (lf 7583703087)) (node (lf 104576584825608357357961242) (lf 972868784883105830) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034785) (lf 7084369458605781860368))) (node (node (node (lf 10035389081661512728588) (lf 1008923970718318616) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 139100906021021) (lf 111063492804656) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 129749620490288) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 51129237020685) (lf 6863008546213539004462) (lf 51129237020685) (lf 51129237020685)) (node (lf 15772278987) (lf 1004421477447696454) (lf 15772278987) (lf 15772278987)) (node (lf 7718199347) (lf 8560280145480326545468) (lf 7718199347) (lf 7718199347)) (lf 107214061027352)) (node (node (lf 127005338443943) (lf 8265105220901695832128) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832836805) (lf 945832893065134092) (lf 14832836805) (lf 14832836805)) (lf 16980599019) (lf 981902379597906006)) (node (node (lf 11289920813158002606098) (lf 1098983321835044876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353243) (lf 1098971775351783466) (lf 16980353243) (lf 16980353243)) (lf 3326229) (lf 8855301925681393827856))))))
set_option maxRecDepth 524288 in
private def p20973 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x371e0b084369b7b36f42184dc58c0e192a6e1c2cd05e537062178dbd8d121a9a6d6c4cf03a9368626c81d49b1319ac6de4d818b4635ee3578682823b0a5408e4d5b880e10da6acc6930d0135560ad82b09a730094013814096bf02e400d473382461a5a36dc4cd06791b6634e843e8daf019c04146d587e610b2368cb71192206e45fd46c981861b02363c2530c7f18fc34646c1882a356a35dc29b1b111ad60b48d7a8d4b0f1c6ac468b83762d7a33fc1eb1b5908f66d08732847708f411d467d851a3602163c2b5058d193e0958d5483fb05a40fe42ab851a0aaa0e5c293039510be20a842e84530a44114417982ca05e20bac16502e905de0b2817685f30ae417c41cd852607320e4c293039108060b4820086b30a3469c42a7851a0a9a152c28d05490aee15d83588663106c198460f8c9e183a326c64f0c9918fe327863e8c67193c31941238d16048a305c68b0c15199e34586668c831a2c33e45f78d1617da303c68b0c0d18ae320862a8ce319fc33846a38d4a1a8a332c6a50cc9196e352865a8cef1aec33b46af8d921b1a31dc6c90c751a4e36886928bdf1b442f746758da219d2330c6d10cc118e636886388c5b1b44316469d8d3a1aba32fc6b50cbd184e36086128bd31b042f4466b8d8219aa2dfc6d70b7d1b4e36d85be8d9f1b4c2df46978db216fa34ac6d50b7d1a4e36785be887f1a5421f46918d2610fa347c691087d184e347843e8c231a5c21f41238c22048a307c613024517be3078122801b17bc00645eb8bd600322f4c5e90019093e147824e84a30a3c1284253851e094a1efc41707bd0e9e20c83a6875310641d4433388360cca17dc2b905f50d6e15d835a885b10542164429882a10a2215c415085536c60ab8db09b27065c6c94da3852e368a6a7c41f1a9d23ae0cb88ea9b1f0a5c6c74d4380be350a6bfc1551afd10d62f384349aef140c6bb4d5f856a357a201c15d080535ce20f8d729aa30a6c6a841d38536074a19fc423067d0f8620f83e0860f0b04183433988460ce219bc423066d0cf6211833c845b0a641164231853208c2119c2990465098614b826084b70a5c12d4259852e09621b5c2c306d50b6e15f82da877310841dc43b788420eda1dac421076908ae14c822a845f0a6411742d9857e0b6216ac2bf05a90b5e15f82d6876310841d843b388420eca156c29505590fa620f83e887cb107c1f243e3883e0f8a1f3c41f07cd10ce20e8432886f107421b42dd857e0b726dfc46b02d9358e14c8d629b7b1aac2874dbb8d0a180e35d8602806b01bc01a46798d1619e2317c6bb0c5d36e628786550d6136de2fe86b085bb00c424382dc9b6b01dc039801a9b67111c0b64db1882a179c2164daf9772317407e8b6e9b5b07b40f787fe9b570a6c0378d509b27364c220816c9b5305241338da781c20412306c64f0c19366e0ab8d9a9b4b07c40f987c29b47160c12d4431882a10c2473c4cb0992115241ac6850d731aec35c423d847a239c41b82391069239e122823f11cd08f6123823d0486214a6d0cda10dfa09143964da1848e090c3824d9f88e205b241fc5c10b6108ee11d883e872f0b0c15e839691673644460826511653676438826510c51cce399877104821c426cdc4150bce10b46cccd710551365e16084ad08a9097614b825c91d700a401a423b8476090411b88ea847723cc11d8954907f217441f823510e136562428d9380520622242c4850902174a0ffc16903fd3646135827112dd363e2c1825c9b1b0afc23e82d89a87056413f84111a85097e14b825e9b170a5c2c1825e9a8703ac08c4b73895a013c0d541d78536075a5a9c2951a852d365a68b5f16a606cc5ca4b5f9a7606bc5af4b4d969a2d940db8b72984306ec6104d8983a6361e26b84d308a9361600f82c788be0b1a32ac67f0ca917f633f85fc8bff19042ff433b883a01c419d4d83898a0a4c0f48065039536062ed82a69aff10542f18353085d35f60af82ae9af713ec04780b103fe188c2fc4d798afa174a311c6c10c4510e620e8163087135de053836a844f0a441134435851a10d26bac46502d91876368861c8c131a0c2bfc6c90c1115f62bf857d08a90ac614a82b08d87108c03d86c29ae716141b183e49ae3192c344c68b0d1110d60ab82aa8807107420184349adf147c2da411d82c60ac208dc11b024a04726b6c6750da218026b5c2b5058d35a61718cae9acf042c04480609acb165c2884d638a8e033c1174d61801e00da6afc46100420b1a6aec0910165356e0a58123085a183c36886808bf71a742fd4d59818614c406d855d1aaf181c34586bc9aab04a409381d70b9208c26a9c4a708aa005c0d54d51899e075a6a7c58107c91a6602380608133107421c4007800e001434c40978132025c0a04d4d8c461b0435546c389b20cea0eac29b03a91a6627d81fe8cdf108c19d465d8d8219722f8c5f10cdd17b62f686988c4f17c431346178c2e1b0c3124d4b8d86185a0e8c29b03a1185636086149a931a1c2fac6a50be9351e06480cd0035351606580c700350abe14a82ae9a87056c1574d418c721b4436242a9851a0aa269fc033003530860df81b1184107e627284e3199107960f2876f0dda07a439b41e583f21cfc0f286f49a7b34f427184df18bd34f663084e51a0907e60f381f90dc534ee0e081bd036e2d3269cc157054d) (ReplayFast.packedGroup 6 0x359432a86b093eb27d45658a49150a06bc52d49fd842a086c4ff8ad9149229b22fdc21b167e3acc2fd89fd042a2b545248a6b035e2a3a2fdceaf0bf5299e2b28553116517ee74d8507145e0a5c2e682951b7e086410a8ad3140e296c5288a53004217ec6ae819b0aca299c2a98d908bf717ec3298d5e95a72b4c55381af14e52b4e6df8eb714ee001c0e285070532173414d829503361594569855312423a744834eb79b7e141c14b85cd052a06bc5058a85004213e4048819b0aca2a342a98d910a1e36dc0594eb5835e29ea757ceaf08c21174759caef042a3a6c53d8ac51d6306bc52b4eaf9d5e117c10d8b3f967e085474d8ad914db2a4c0d78a6c9d5f086c579413d827a04ac04546558caa357a6b2c4f91ac93ab611c824510813aae2a9850e9d5313dc2874ea7807a0f6c17d4ea583ba07c448f4ea18ffe076c3eb4007800e065c0c24e9f8186398c6abcd5701b13a6634e850e9b3b0e242b441ad895a013c0d64a4b8cf21a5a522c3cd136928fe1e089c69473106c03481228f3f1e7c11c87a28317121c018818a946b00ac16d41118b5e04441444a338caa35aa518c901047e2112517c2970532084e05385030425280e4ab823f10e5277e4ca823f12a5001e75189df149228bc51a82970532173414a8a45000e280c1108219043a292c2b28a331472154c126894712de08dc6ce4007946a28fc003821f1d3e28e2003ca3f148a28d42e68a4b0aca11642a98a35053628c414f8a39042a28cc27d8e990a1e1aac31180071d3b08dc0ed884e947f29144ef8a49145e28d42e885cd052a28c40d78a39043e28fc2798a4b0aca13942a9899494930a5c14d8e9493bf28d414b85cd05360a544ef8e9d043e292c7508ea3148a15942a9896f1242067c5178e9b149206fc5184ea3833635d2750c9df1d3a0874501801d043e292c10a8a33146a3a6422e8a491d3628bc0d88a309d3b277c74e8a389d3f0a7c5184e9d838206d45248a2f1d370a5c14d8d509d3313ec0478e9903fe18a431185fd0d5602c4122850e9d3308e411b8e97816236dc2874e95808e0692749c4ff012a0aea0c2c299053600a40c24e3f898a38fa740c3c71d013a4614785750d253a3e22582d906d20ee2746c5750b4514a628c85291b0d38f60aa80671c7a10c208cc05f02b20462745c0f70b1a0f9271dc5d91c7501b6035806d00350946070857504a13a260b184369d0f15141194e858bce3a1270ec15506923872742c155069e10c2702c277033e3812741c3f3020d3a060618531074d16fe27386a30b7d39fe31f842c8c6718cc3464e7d9a8a006c102822e9cf709e46ff4e798412097273bc371077139461a68e5091930d341a088c89ceb0d344e54dcd8296038c1f78dcd085934ae2598d2a814b08fc05246c78aea03843634229847e030429982289a6f39d466485551a6d39d62a88557199539ce4de888f078621fa4dec3c5079e26f2715c5731c5539a61e58e689ce312cc2d24d69998635a465a4e6f819e0ee26ddc1511b7520ce1f688329cdb15cc6c04e6b82a2036a734c3c911070ef44414e638a621562052c0c11cc5028605280a10281399e05e81129ccb003c01c4e638bbe05441e68dba9cc30a0c6be4e5f82be0ac272ec28305592d7e2068119022e01745af4e5b852e03ac0a04e5981d6097a72bce57068a0d444d74e5790320d0c4044897912e0fb44444e21835213447104e55868626aa729c9cf1ca30d044d74e4f9c9e273c40c8349135d393e7278353069626aa727c815068e2022726c4d900f60cf2718c0c51c61392e0238e49894e06a270ac27f1c2937460ab8dd09c8f391440a8345135539161a78341101135266a480809c6713647194e43895606aa720c5730b4538fe0f484ea8c63036c30386309c7b0cc4332c6650d0d02e607380b90229187e357861e9c7710b46bd85a09c7305f46ff4d818bb2360271bcdb503ad38d616182c107c538ce03d81d69c6314d41134e2f8d862dcc6d04e2d860603d41f34e039c06198a334c60f0cd1183630681069c57038c1ef4e2982620f9a713c17b03a607442e4813704613896243803105b5368603d8da082bb057421b4df99bf20aaa711cd7b08593886256866e9bc716046f14e1f8cee1a1270ec0670101386e07380e91a7d094e07082529c33039c074801a84a709bc1294e178182036a70ac0eb1b15383e26280650d021a1c30e85f50d46360c70780809c2712ec2db4e118a7e174a0e5c4c70395383e0dc84ea9c1b192c34484309c1700ac01b4e0984ea176c1544e0787e617642174e0581c2094e2ba82529aa3129c0d34199899e01bc0cc84f28cb7196c343419983323542701c677075136f66de84ea9b7710c46dd80da9c0310146e34dff83a2075c26981aa9bfb18742f94dfb854e37e66e280da9bef35141184df580d20cca6f9c58d07d137c61de82cd0a6a37be06283a89bab0aa46ea80808423161c077821104c11b3626281e71bb61aa4275460d8c1a1b326f6c1a904c136066c0842e9bd737541544de98186036a6f3c15d081210da6f2c405086d356e0ae8d5a9bc70bf41f34de180be05646eb4ddf80e2377602f808a9bb705246ecc5e50551375e038808a9bab17dc3254dd380de07526e8c5e70551373e25e85290b61373630481069b5b01bc6d64dcb81c2041a6e4c4c3059a0cca354c64d0d51)) (q (ReplayFast.packedGroup 6 0xfbc4e8409d813a209c12189b513720e0c59782ef071a2bc24fdc21d15ad26e64dc8507013a209c1bc85c5026a172c10e846b02da086412e850513f628a40dd81b5149d28a653c81b114a927ee2e7813f094e069c6a9817f03ad26e604e8827136a27ec4dc49fd843a2b6a4fdc9d90626088457a49d99196090a4dcc221168126d641381bf0382087453c49a7894e06aa465c2e305da23164158af8813b027441342f785ee0b8c50c48898842108c23a8473140a0b7450d48278486287c17382f79056286a04ec8c51196027417b8827070e0df412185cb0ac6269c1be888907b60ba44158afa934f107420f8423163e0f6c4e389a706822c4a413c8cb118a027417b837d04860e1c4138551048626ae415889195fe21d61738b12904f1074210841f16662c941ed83c9078626d21abc9ab1666155c56142f784860bdc1c38b0a85ef0ba44158af685a30d5c16885e8813b2314448809c858f107421082c6801b0ae443a80950019027646588c50486172c2b1809d15be2bd45728551104e28ec17b8ae511131074210841f1372271c1e0888885ef11d40b2855108b20ae41ed8ae313b20bdc27b8a5a904f2b94210842305ba0ba456e409d918a090c413809d1357154c2a88ab6934310842118a4305ba2bfa413c8270485027604e882785de2cca17bc41d0842108c17b89ab13420f0441349d98842107c6bb409d803e116c6b586530d3a02741c849b787da144a04ec45b0842107c04e8ea906d5232e4db88ca939310744dfc42107b126de1218387164e0ba44cdc82b1601233625384be9197014c18e48c58442087c50b81bb141921d61ed89fc848721d41218b2b112f1074210852707b120ee08080b28487090c41d8aec848721d42e7838b06f60e1459a8b21165620ac581839f04860c3418b8b0d09da2c5c1ed899a848721d41bd8b21070a2cac121838f145220ac581839f07162cd420e8421025a04d44fd811501fe0f2c466441389f2104c6ae4875967a173c2e2841d083e225c5768875118a2cac18a8b3506de2c8458b830d062e2c3459d85b109da0f6c2ca8e751391231643a889715da2cf42e2841d0842231418b8315136d23161e2824290eb225c5768243118a2cac1e28b3d112e2bb44628b2b0b96158c43a88cb161a171420e842106120c2c4dbcb35162e2cec2d884270b2a26fa465c82b1606090c4658b3506ea2c841cf89b706522c5a4dbc421084626f44d048cb84860f6c590837d1452035455e48c590562c0c4fd8421025a04d420f842306fe0dbc1c38b35164228a408a80ff136e2c341ed88c5059a232a4dbc3a5061629a40dc8b3a801b17c4006489790762cac448c41d0842172c50a4835906a1572442cdb91ad521d6121841d0842172c20f8b2b0ac621d451f89b890eb1074210841f078e2912336c41d0842143c163c54b07b1000e24d866d0be2197c32982fb00060b1a41dc82b1075215e04780b090770b8458145b7843a16da1d2c41f08460dde02784ad060d090e121837716560e0c1bf836d070228a45768b21167a02441d1c021136e357a196c3a507460cbc19687329073003c030437790ea0ef41bb85cb0776158c43a841d0786223a1bbc24310ea0ddc590839f160620ae2108423167d209e20e842310ee0efc43d48238842107c6b245bf8842107c21182d505ae11240078306882736dc2884243966a17142e5841f157a22142b2882b0b6216d414382831076090c44483ef1061090e59a8abd0b9622142b2882b0b8a16c42da8287050620ec13e8b3d13b204ec20f85df0a9e104c385886b0472090c42b88911071104e258841308460fbc41388230af612ec2df882e9077171409d841d0b961c34447886d0472090c42c883b1123373c25b888b845e08c4103818308a916fe26183470b7d20ae59a841d0b9622142b28b3d157a1084448882b1116223a415c41d083e20ac096813508460fb444b887d0bbe02f408a811700a6017c13182810f5621cc1a4815500ce07c46ea4891883a107c2e588850aca2cf455e84211112222e2aa8e6e910b2cd420e841f1d3a14ac415c82b112222141f9888a91230fbc1f888909d3b2af459a812d026a3a7405e81169d3b04ec2e5841f050e085c140822f1d3a215c43582390a4e222274ec41d083e3a7443688590472149c4474e9d87da21cc42f82390a4e225a737c3d9165528562b283d8936f285432b41cb80d2072a4cec99d068626ea4cfc341133d266e20e8421083e108c4da89b7068e266a43fc5cf09e521d62e784f30846108443a841d10fe22041a38b16937b152c20e8421079a26f26c8c029007135de04e836a8d371a7434d4d65858635da4f8c42108460b8c4f88b3f80560b5a2d2c5d90b492b6606185e1048a37e256ac60301b5080627e8575040120ce13e8d8e905720ac419882c82ef008c0bb443d887a0d6a569c9fd0ce319c43144acb81fa3572536c58107c129ae01e849b05f117ae6a585ea94b73a6421f4a158bfe02c2503c5471cdd276e4ed855882230a5c14a811093ff38242f7864293fb025427f835a93eb28e434b49e99492295a4edc64d0d7d1846100862b0c2119561ed835a8bf727f410a85fb04323abc517865513da2b145248eb514ad195632a89db142a292450381af141519564fa89ff0caa27a24ffca4913fe294c0de8a4c93ff19540d98a768cab) (q (ReplayFast.packedGroup 6 0x6540c88a3f181d1eb62e185b3055a111c2e885cf03e607d40ef81ef11da1eb43df88df01d639640ac806f04ba068c0a0809f004e006a52cc48b0b9215941568d09194e154c0ca816b149d29564ca81db1279293e47d81f311e506460c8819517c1291e0ac811291db07cc3d68b5311ea09b44764a4580560b62521c2ed171523f647e827311e128fe2218441147d1eb60f981f511320abc0af87c704ee1eb244cc8f504ee2262520c08f06e128fe0e78187001e06a251eca3d037a06bc6174a3d99da06cc60b4a3b80be36945a988f1147307d43df400d82d2003251bc3c71d3d28b60fa8e0e945711647554a2787862b62512c3ed1cd928861a48e3c943b175c7384a1982963a0a50bc14d1c2d1b362f286cc830b06146ca446388f6118a46dc14b11b507a60aa81e88b6f0fbc2db4a11803a2b2a507c293147128361a18dc89343032c4d0488f84e2223a128c26f04a128260a48e08940b052c7034a0187fe378a4fec2b51b090d662f38358813b02ac04e49fb87ae100a36dc0710db527e62138a4693e30494098808a93df14cc1134043808e010c0ea43e581da0f924f3c5c90b86141447349e1889a111c24c49dd805e0b5a4e5c01101923a3a4dcc9b913960d141a889a8939726e440283431025118e250846308a926e61a7834d0682201a4dac47f05b126860c0823091ef108c038814091b70fbc21647098e121152280c3bf0a011346268845487eb0fd417e8437024a04a41f385c30cdd07a60f4806506a635246bf48cb8966175c275488f83e6376a444c0470355220e2e185b08d370584045468f84ba04bc11546558a4e15aa2dbc0e30b6d16fe0a581048b6f052c083450b847208dc44745018bbe398a1b8c4fb03fd0d5e1ab82e906e221d41ab449f812219521d2c50106d50dc61b883850749115e2ef8dcc887b0f6c21e8ea6884f0d5c1738a40874b0d5c1738ae086e30b8c1abc82b147a0c8e014819700710bde47c834111ed0b76245816705ee11cc23a89a105ba03542e5848b0ad2155c20e888f0842220a17bc41d0842172c245889714290b762108423155e0b7451b4199808e06a20b3c09d104d0436287869b091d027604e810d0632090c086809d1196173c2768315048610742e5842315e22ab457084df0442159457a85531ca50276086809d13ba090c1c689f113dd04362e28167033216dc0cc8167021a088417b8b411672166c4fe42f785ee16542cc89fa85ef2cdc2cb821d15a104360cc81670b9e13bc121841d0b96107c11085650646043454a8a750aa6274c4e683ef017a2372086c12d056204342708b41157e154c0f98998821b0c8c09682b10b9e04fc20e841f139627544cb82f706ae076c1b98387127e04341d281d486472cdc5458b39157213842a989d485ef26d446d410d825a0c8c17b810d00be1384157881b03e2265a17bcb0f07b62c8a0ccca2702ce28ac0cc8a2d0b2a17142d8809d13ba0bdc1b883ef084e017c51582430b9e04b450684ef09c2206c0f882b1132d109e51582430b9e283427784e111b50dc651582430b9e107c50684ef05f313844e542f79456090c2e7841d141a13bc27089d0858f26e446d419982ce28ac10f8a17037a28320b3c167143e088458a821d0486171409681350b9616d410c8ac916362acc12e82af0aca16642a9897504ca26620b3c09d058e27741888dbf143a06340cc8a0905ee0be4020816685f328b412185c5025a04d42e58215022e285c12f8a11055e299a0b3c243145a1164504849f02ce0ae4444813b083a10842e58423141e13ec348868f0cbe17b417c832914360b745028233142215942a98225091e0d344b142f7813a27741888a1d0332282424f81670572090c44485c5025a04d410d821f141e098408b8a1714220abc126837114420c5c17b845b14310dc61b88527144a155c45942f7812a13fc30841999b7e11ac2e28135094e011c0d582f704ba086c0cc42f7894e011c0d585cf04fa0bda0ccc0471c92129c2e2812d026a045c2da8699033212fa163c46b0b9e171410e82c7094e08842da82f789e612fa163c42705ee0b1c22b449d93a20d044d842c7843a04d42e2825f0486172c11082190aca16d418b89e113d628044f282c713cd115e18b89f8884f0bb412142f7843a04d42e2825f0486172c52c8ae9158e088410c8af50aca16d454e8aad058f1664126855312e90276121809d074a0b1c18582f7084e232c52c44278616090c465821d036a2b1a163c5bf058e02741d281b914110b1e2df809d074a109c24e82430b7e027421382c705de0de422b850b07062c7a285c4f904420e0c5994457874a115c24ec1b914b1115e1d2850b056a115c0b3849d07063614328861308ea11cc4d0450b87062982163c4270486115c1d282c70372299452c82b5147e29841b98a5d1b0a194c34e8a3b09f2142a51dc3a5147528fe1778a5894770884537450b8b2a142a163c427058e0e941218a3b0aa206e45304a3b947608845994a3b848608841778af4884f090c2e5838f071a0e1c2b18a3b16660d5c59c82430b9e10742768b1b09be109c4e74a3b871e0e1c029824306ae172c1c783870ac617141c685b10486173c277813f083a04b4211808b1c9e2c54541859509c227522dfc2430b7e0272514c4f90a1d16fe51585bf160a0ba41718b2f070e2bc24dcc9cb136b) (ReplayFast.packedGroup 6 0x17246c389cb1a7d376e07588328d6f1adc5c44dd58d7203142838e629b9f140c1194dcb8b920ec26e4c5c30b920d7c28e85049b8705ec0678a450466365450343b182f60ec26ddc3630a090ec6103822c819b0d7c1da83b1019a0b626dcc2c3057e0ec26d2c2070406361c00b8dfe9b2b0b0c28184549b1b014c18f4d7b855a0ac409381291af60ee4161835f08a936162ba80e10e65193e158817b0c9d35ee16c800f02fa39ea333c207045d145e3338a0c874f172428b8564818b14d406285c30b9219dc31783a68d6f14c433a86b70ab9157e6a383b6874f0e9c718835503f614122adc55f0b76156a6bbc5291adb102c4414d5784f20ab26a9cd1d03ba24726a4c04b03510b3e06282ce91cb030c29889f491c309cc53a41d991c2076447248e1923a07ac47040298052119625c846509e919f613982450cf932ce7118e8c91e7212c0ed886c91cb076c47742cf859a14d416746118c2207ac0ec89208c2323940ed88f28ae315c40b8861097cf32f45f38cb29a6b0dbc1dc4d2781c22a5268cc2630c8e0a9a292c0c3059a34642a9854f0a4934763fe81db0fa9332e3ce81db0f4533266ab8558997f0f342ef843082c7058c6f245a5828a17541f983cd1c46169264ecc9d11f11e6e0f781f50f35296e1a683c914b52c063f2895b12ce251458088aa95ab030456a4cad83da02943f24c9d83da204a3e0c1f50f811f160f787c48c13182421648fb91f607b440c4b419026077449b4b278f7207744514a5b891a296a47ec02b067122660ef81f50fb118c60ef81f50f9118161a68b268bd707d40ef87d4866305646ee42cf9c060cca0bbc5c90ac9024e1e583cf139d01fe122823712c90156122889911fa029413280bf168225140ac8e5a807f1ffc033841b029a1db43b589530c620a440608a170c02181431686610bde17d44f783310666024c01f807f059e05dc02a85ea985f030c5c48c299ada036a612c3f304ea0d625f8c40108652cbe4a8823f165d2cee61482e318492c965928b3a97cf0b8c6564b89879e030c5c44be1818227ba5ebc1fb13dd2f4e0a5826b1b952cd62468157166910262e1826304e216d420487b897a31f940f889528c631ffc4a9886f018208a40a6863097130b345a9c53107512d064b2885b12c222ac1388898967b178c21846d98db21442593c48d16692c960ef81f3164a2c9c48e402988d600a259ccb391677077c0f98844967321bc0ed884c966f0d0453a4b35879223b2597c99114b62542595c34312ed2c9e0a884c1069a0f2c4764b2583e6077c246892091db178c476843091fb179c47e48f781460502017c071008a012447b802f06712c861e585e7157d2c7e1ae83d88c630f3c3184b17819e08c20bbc47902ed2c3e0938098961b052413a867c96170b342468d1c8c1b038c3068e40960b10046e34b038ae61a52201c3d1080528761f98a051af62872580c34915ef15d41f98d808cb30b6403b81d088df0f044e0423b87b20db41dc402982d600a20c7c1f303ea20020c2c0ef1a7d042e0d98c0a8053063c0148ab908ca17242378565042a042c6c8822d0475042e23888df09b2110c5718325063e0fe402783068053063c22085c90216238c044808711be196447185c9088e170c2e781850052016c73e4af18bc22afa576c93d03ba20623e2c7c503ea23ea574c215045d2b8e3de8b870362303a56fcb89037e332a3dec1bf03662d420c4ccbf0366301a085c2b11cbe056c3de812700c2042c10a800f045e0622565cacb03e607d40ef87cc83f307e465f84e119792b5e4c788bf08ae2622527ca4f03d607bc4ca48f583e607bc25988f4957f053c6fd4109808a042251fc81903e2265251cc02707711ef656b81f503be07bc3de48e3947e19fc0f98a3891bf238c0f981df03de237a478c0f704c1238e55f88f103b6238a56dc9790682263a534c07314d12b660f8834512f1257e06180c112bd2b5e56b87c303b21f5a56bc1dd03da238a568c7a703ba2132017c02f075e0b6a565cea51d412afe0f581d9123d28fe51f867f0f852af655f8abc95930f3422b4a658b862992561cd2509c2349a55fc4e509c62f5a55ecbd309c22f4255cce5f00752a5629980c10e651eb60a783cb06821eb2545c029004e08ca53cc5df02a20f3421841098212018247ec3cb1b75196601c85d10b9e003c69c865911f929d60ab87ac8cb309546ff4525859a370c1d486750cb112562e48525092a159232dc65b0861296e2ee8a5a94df058404c4899829e2262534c04703a1042e094810b0d320742533c2cd0751299620285b091330f343d643599b6235c41ac47ad8bce38341ac468f8aa634d22bdc57b1ab1064620585b0831f06443d681b3037a06fc15684430b86172423784650aca32945c98c1f1112011c0d481cf17ce063c44c8a6502d6293c11c88e904061a3a532c16b11e122660de8898906b0f2441a843094c314cc2ae4a5d8056363251fc1f103da23c251dc0eb04b922662718cea8f5b06443d6846f08ca05ac664829f055a170c2d981bb035e2e9c61d8a3f17e2063c51d889894b714cc273855d14b31ae435048fd80de0742476c6870f7f1a8c27347ad88ca34120c8c46f032211c40b5848b0b92159427082ad0f5a065447888fb048a20f23d6c1bd193a0bb464f419188de05ac52c81af0b8616cc15687ad11fa)))) (q (q (ReplayFast.packedGroup 6 0x133c26c84c1193a23544d489d11026193c0a2841b0baa019c4b082ad052214cc06082791b0a25ca123ce5f0052133c23d8055048e04740fa84cf09b21f8c4dc823f0ded091e0f7864f023a1f020f6c3f91ae50156267805503da091c44981f310e1091e0f680550052133c26c82470e1e21e443783c9068207c40f587a7107a0b3c42d823914ea2384138889512ce20ba167c4cf0e1e3772123c1ed00aa00a42e184c103de07cc0fa834d106e1c143d18d8700de1b844298533048e1a7c167882507fa0bdc0cb8dfe85ef07cc0fa87a3059e20940ac80e905ed1a7e24681f30bbe10542e184c104c61b1c41283fd050e218443984b31d221a7c27346c7879207cc260814b0f7e181443984b1037e146c22b888307fe21aa17bc1f303ea1e8c167882500b2399a167c14b0f7e181443984b11475091e299848d0bbe130452d8835096212cc0a588731c6220920f6ce5f00aa133c0f6889303ea1ea20f6c4d9099e10944dc80550052134c26b84c10b92091c3d3887903da019c1e4883d0c9e216c1678d7b1101091e26c84cf084a26e402a802908f6134c26b85c90f360f242468d251af60f6202ac029099e109426c80551ca2091c3c98093135e361c17b8a3f132a293c6e5807f0f5a238413889d512ce236217bc055099e091c21284d91ca2397c26c84cf135e024c01484d309ae13042e488fb1032193c0338965059e35ec4e04247899e136402a8e5102a200a426b85c903e6178c12382f715c6063c4bd83cb1b0e01bc21886850cee1b844aa8df1130629144e58699024e3b1234cc35f07710bde72f8055048e193c2f181f5099e136472881510052134c26b85c910121f9c1e584310d0a19dc6f88d7b101d091e26787c51cbe293a02ac4cf09b2091c363869905ee1f844748055068225e44ad877901822c8413982711362259c4644055899e01bc2e7805491d308fc122895280ab109402a47e18fc20bde34c86c7048e01bc267842509b2173c17b88e900a90bde21282f7068207ac4bc48e98052133c34c8ecd1b0e17241038a8b00711f8601486e1048d015602a87c3814a254a363c24702a200a4267847b09b213040f98699069a32fc34286770d8e1f0c11f86e112961d145c48d87091a18144a681bd19d61f1e10a8dc88f8700a41a684cf08f61bde2468cbc8dc301bc2e48da48d8f05442608ecb0c0a361c25888f50a3235b234cce5f048f0f340a88029099e11ec21284d90b9226e465f86850c06091c47186f70d320ec45e8823f142e3b443ff4699898207cc0fa848d0c0a12c425981bf0366200c5ce8c2d1c621a62123c4d9099e10944dc83cd0bbe054401484d309ae17243e382470c9e35ec15882ad07b2056c1318279050632ec11f86c70fc9091e3e384cf00521f0c123823f0dc223a47018d868f87133c0a884d9084a26e465f87c70d0a180c1e687e1195a1f0c50b88e88fc31364267842513720f340148e0319763b241ec47c789b2133c21289b9079a0544014847b09a6135c2e481f50f8e193c6bd82b1055a0f640ad826304f20a0c65d823f0fc11f1e0fa81ef0982123430284b3037a1f1c1418cea981f30840de81af181d308660181b3194d2c06229820d041638e400d4af787d635ca51dc51b0b6528766108b4c87fb09ec1fe47bf8966178c13b8a05143a1a1c2a987be92cf0a1c75c43fd841628ea1f2c3fd07c9253e2e185c9129e250c4a2c36304161412455c51b0a091b1e4ad88ab160225144b38ebf03661b1a3f0c7e10f621f743f4834709662bda768c3cd099e29d447082631036146c3034ecf8e0a08fc3a24ae38ee207cc3c946f7899e00a47678d870dee2b8c76881f50e9e08fc3874ed18dca08fc36e4ae3802e133c37a82b102b6018415684d3005209e414181ab1c2e2b8a37bc79303ea1bda767c4cf0c9e361c37acecf0ede07c437a4ecf83e607d43764ecd9d961dbc0f587309d9707bc0f9872c8dc31b840fa87308f8b1f1447d4ec99d92281c15f8d869d930b0c6c34ec787ae0262762c05b011519961a082cd0cca10c26fac2c1063519963328df49d8701a41a082ce9d830c5c27a4ebf82aa0d242184e4f86b20fac7274ebd8896113c26d4ea184fa15c626485c304163a8206fc53301820a4c2ea81450c5a17bc349822913de037c2b84ebb818214cc6644eb98822386c08c4eb7881e056402f84bb16060c944f8838f02293ace2088eb29d6b14ac5814eb38976220a757c0cf0ccd3aae0ac8e8e830f08bc11680cb030d3aa63338127026e031c753c08b00b634fa752c0eb04f6396a750ce5b04b63a7e07981a89d3b1464581c5c316052b561f98ad50d0a10b2747c05f081a022c05c806c9d0704dc0454b0389760642062c0c5160539ee0fd8dc89ceb199c4734e7186be0ed2737c0ed1ae539b613c8e5b1cc704941574e5b8992170c12e825f041606a400b88e69ca702fc1dc4e4f897616c2703c3d71c0d38f622884da9c63170c20785190b61388e1b182fd07c1385e25084be9c1f03ac13d820304b93836206811a8c0f170c2aec40b0b69126630386bd091a157223dc47b0931382672f88de9c0f149c2b34e038b92380a268c4d509a1380e15881270ccd37ee1a08cbe9bcb0f1c0a68c2e819b0f440664de3841609726eecdcb1b0d373e0678dcf140d101e2038dc687cb0d8c1f24da582f6369411649cb89b2) (q (ReplayFast.packedGroup 6 0x1cdc473841b0b861724294889d1d4a242c74885310a66246475789008a5309dc02b8a191b9a037448d83f907cd142601f80291cba2b2c26684e70a1215dc0f889170e6e239c2948d530bbe0f3475f86830afe146c750890b09763acc441889d07d6015c5e945298e6e14a22bbc509007e39742738acb0052170c37187cd11ce09142bb8d1d079a146c75087cb04ca393a2bbc6e30a51142601f8e5d0a1114a6473851b0a3312ec532400f801e0b62284c02903b6077456586ed09fb3a7447344e789ce1f640f8892089cf07740ed8800839b047472e80a482e310542bd88da818b14cc1498069141e188435e8697039a29842ac85770af205c422c86d8814b02e401f80a5018a397c26681dd052600a426085c9102e1bcc40285d511ce106c6aa8e6d0f6e0ac43f781271c0a15d4333863b0fc614cc36740c5814a015401f8e5f1681029605c81dd00aa00fc01480c509ce397c2668d550b921b7c3da88e70562049c33387b106820292273cd551cbe2c9a062c0b900aa00fc72f80c4890b0d8c4f340c5879a177c0a881dd0052121473680c5047e0ac409384e70fd21f741f98e7f1c09139e2e48667045e239c0fd86f90dd609441f98e7e818b00a473684cd079a177c0ee82930982031427386f910161fd43f488e700d2038406082b108121b040928af71021139e1e685df02a2105414983f3085a1a14340862f0d7218e470286e70dd21f743f6853317c201a4349855909fa142406f448583ba206c1f9842d055a1a0413c86391c0a1fc20f6c0f703d910261f780e30d81101e1fc8e8a848f0fcc2ef8457037e3902113c2c31d161e2a05cce5d0171083e16182c107c21cea05cce5f017107be47389e71b920d541b18e811c5624aa05cc055007e00a42e480b9047e0ac4093815b03de226c59387151ce907be15682630562049c0928143005207bc10789030f9224242ef83cd00ae39b411980e111fd083e26482630ba2170c2e785c9045e08c42428d950cce239c16086e307d2015c39d8ac90e7907be1318937127e1f5c2ef83cd00ae09e411980e1122102e602a803f018a07bc05c820f1aaa2282107c4cd1aaa1ebc44d820f113d07be0628029098205140f784cd1cda089c3ea893b124a240c48785d50aea106c03382911a4d089e0a284150bbe0f341568263044e1f6c3e487cb07e615d414885331ab210b2113c3cd0bbe051402b822701c208cc484820f125108ce1f986091431089e47f890d041f0d2405241ef828a24dc49f89050bbe0f3456a40c58b920ac4156812715d102e66aa88a280ab00fc02a80c51c0202e20f5c1b316b902e601f80b9018a14ac205888309622c92062c03f00aa2c14062418f8952069a05cc03f0171031601f81df03e602e449184b3164902e672f805589ba2b2c44c8055023a17aa02ac4dd159639741e6815103ea077c3ed84dd159607d40ef80551aaa1eba02ac4b30bba137456581f503be09dc1f9842d0d060ab435782791d1a1f2a01fc4cf00aa091c01f80b910de22340f88b050f4d02e601f824700aa133c26c802903e607d4438886d0f4611ec70088670686123470b8d2b10e500fe0c7803f1c02063c05c824700aa133c01489cf0f1a263c6c381eb029e178412288f90a32181c0628d18807f063c05c824700aa133c26b84d90052172451f88e30dea361c0f78227007e07c40a785e1100e14a40668409101a0a9c5c486790c9500fe26783cf0b92238c01486f51b0e07bc33f84d709b2070c26089790ffe2b646f2803f130205ec0678dcf04660b641078403801e01dc6ff4227931e07c4409418f831e2c140c78029099e02e412384d709b2172451f86f51b0e089c0f8814f100e206c33e86470cee2e24066880c844f17242678247017228fc47180290dea361c0f7818f09ae13644bc87ff019a37944c041ef876223a20c7c0b9048e01542678029139e27444c785d504e607ac122814f11f20a9c32380c58c5e19dc267878d1b0e13644d489cf09a6135c2e48b891376370c4b08533018239ec11340b98172031470080b903e6091c02a87691aee00a40f9824700aa26442ee84d912ee07bc47784d309ae13042e484b1079e12341a184e70d4219dc5c4897f1b862cba062c1f503e6091c02a84cf09ae136401485c9031e238c37a87f70ffa17746c380c5019a0f3c24686b70ff1031611f83b10fbd02e60f981ef048e01540628403080e23bc3b4815900be103405c80331a7e03a45af821d0229100e0628029099e385c0fa81f3048e015426b84d9031e1fdc3fe88030966100c23d87f905aa2c2a17bc26d07fa1faa062c1f303de091c02a8029018a2c1426c85c30b92264445e876911de25dc4c985dd04ee361c20d84b30a3a0ec44a8823f01820bdc2ba857312d625144c342f78a660a442e184c10b921a4c34a86c50c5e168c4f783f103f636ec4c340c58052133c70b81f503e6091c02a84d90b8613042e4818f11c61bd43fb87fd10061ecc2ee8d87083612cc13b851d07621f7c1488533047e030420082f70512082c2828dc906c61fe43fd83c701890bde6848d010a660a442e184c10b920fc42c887fb0d2a0d8c3178bd70a09091e72f824700aa133c17b811d11190bde123805503ea0b3e08e87a4848f133c02a8247059e04744e742cf9cbe07d41238055023a2052123cd55023a091c02a8e5f1cba) (ReplayFast.packedGroup 6 0x219a0ecc5df03b6219c412886902960f243324187909e076c43840b985c6345a052ce5f01990156066803f014a382406681d9014a02e402a8e5f03b6061a0ecc0a50172076c0668e5f00aa265445f803f160a07644cb898f0a56170c20585b1096e00a4303827d12da03840cf818f04c60f342ef81450ede0a4c260847b03da083c0928a0113120fbc0b88c390a9a30d2107c0710ba2173c045831700b634fc05d80a1073107b620a829312f2136c0348341090232fc34086390bde093c05f80c103f63a1c4a941d983b6263c1e685df028a09dc1f982f7085a25b434286830cee1abc1238989080e0d541ae8e81130107361018833038f04bc11741878ede3aaa052c187014a02e40ed80cd005235543b888e702b2114c7474187814a02e40ed80cd0052397c3b888e71d3a02e40ed80cd1cbe02944cc80290ee2239c266897b1182061c5828990830f076c0a284c10bb20bdc1e5866512de260c1058dc8821739dc1ec40a59d6a029206fc4c9034e06a413e804d1cb5029605c81db019a02940e680df0ee63aac46140df821600a406680b90526076c05281cd01be02f402f816982b227c408a410b819a00a405c829303b602940e6840d01bf175426688b70e36239c58288bd02a2037c08586811bf5042e38d88e70a3a133445b841b09823a4434988b10ae6082c24288ba81bf14c429988b91152081c6e440a5819a2c14014803f0172076c052820f099a03342e480df12ee1da40ec88e70216264c07d8169031e061c4b54169883617540a28293098207b410589871b92038c2b988e512fd037e0668029007e02e40ed820f099a0bd406f877312fa239c03483cd0bbe03ec1498169031e25c40c3c289033e300a0b4c1ed041626346e484090186261206fc3cd0bbe10540a281db0052170c17b83f3085a1a1434086830d5e091c16788e70b860b3c0c384f70d7218bc260853314c22f841148dd50ab211640b481fb038e037c6e4876285eb0f342ef8145099a02e40ed82930052172411f82f50ee625f44ab88e700d2081c333851d017e279c204836313190bd60ed85df005200fc10780cd0b860bdc1f9842d0d061abc1238187059f0b0c160876707f20f820c3c5c90996239c28e894f059e081c0938137018e3a9c0c342cf8b921474333894e841f1324265826304d609dc3b989710ae21152085c769047e3aa44a840b9819a042c01f80550172228c0ac873f1d1d02e60858055007e083c49f81450e7e24f406685c31c02102c05c8937123e237c2ef83cd048a09c415383590c8e0fbc33b89351c5a0b3c6a780f11a7d0b3e1aa835d1d0224ba107c20f04a32c14066420f80aa00fc085893d017224dc48f83cd048a3092085c0cd1cbe00fc014810b041e1d0427e420f8216033401f8029041e3adc74e871511cd083e08584bb019a13d42458e01007e00a4107873d09f9083e0a284bb0b86177c1e6820f048a09c415383590c8e0fac35c85b10a0e156a107c0290e6e13f2085c0cd007e00a4085861112822484139874111ce133449385c9041e2c1449c420f8f5a1d0411b8ea9120d07be0938e828217033458280cd021600fc10781ef0e863aac453420f819a00fc450873d1d5507be08580cd007e0f340f7824504e6170c1ac83ed07d6083c2668eab166e227a0f7c7371d562272085c0cd007e042c5828145123a24ec2f0867d0c8e192c32186770c8200a431c873d11ce1334492841b098207bc4878e9104a214c40fd8dc9125907be39e88e70a3a082c0f681ef07e224ca085c4cd007e0f340858929124609141388b3682170f342ef814501f600a413b83f3085a1a0c346857f0d5e1934123867d12361cdc47381ed07f20a240c7890b183a2f4c0dc8e8c819b00fc066810b1cba0bd406681dd007e042c3d58d550f320b3c06682f503ba1ea42ea81df0f4e00a401f810b05ee39b43d042f787e6381417b863d037e182c5e942f5807e033408582f5023a212a17ac0290f3a07d4426810b1cba214417a8d55103d0bd626688470692015c1f98a050d0615fc5e98e6d1085042e66581dd03e22112066c03f0a12033408e8509007e03340e6810b03ba0bd46aa87ba85eb142401f80cd039a042c0ee881d00aa2bb40ee8815099a391417a42f784ee38146a08e8c85eb00a40ee8815140a1a0431c8e051cda1fca085c03f00aa142406681cd15da1f6408e803f0052250449c810b1aaa2292085c4cd124e0d2402b83f3140a1a0c736857f17a6244a066c0291596139c26684cb05ea0a4c0ee81db0fee1bb403488e702161ff46ad87b3028a1fdc20d85c90802033421b87f9024a2e240618d730cf6183c07187fa821700a40ee81db15961bb44738803052605441e683450f66170c0148acb0dda239c17b85d5099a1fdc20d84c1081a0f943fd857307da38ec21686810d061a4c3578ea50a9e39040c7810a868b0f340a885d503b6077413b83f3085a1a0434186390d5e381412387eb03da1fea17acacb09ce00a42e182f50dc61f343ed88e7029e09cc33e86470cee0d143ea8acb099a1f3c26585c9019a2e243e84345848a0f3461283590f5e0fb41f287d285eb2b2c26584cd09ce00a40f8873711ce0bd448e8917029a1724200851d019a10cc16a891907760d142928c2e85eb139c2608acb099a07c448b89230baa0f3475f86810d0615fc51082f50052))) (q (ReplayFast.packedGroup 6 0x2f821fec58707f90cb62a38b1685a3106c19642b7856e0b42310c02b14711206240800d1b7d184662882ed1889181e32785550aae324a2f0c2df18dd16fe01589b4854b0b7c1768cda81b7036c6e282a48a4b054438245118bc6370427545098a123762285c14f144d1426354867e89fb13e428841e389fa14243b781e30e6d14260fb81e10e7d13f6398872903ce1cb2274ca0707b1136e3638c86847308e442a41cf839e0332006c00d0901135e0dc8b628903170c0c8c52b0321118e24b869e86bb0d7433c8c6b05be31c21aecc6718da0b8c63e435597ea06e46304247836a34ec5fe420f847e252a0eccd3507b1061e5f382ed05ce32aa0b8c621048a14920a4c239048a216a0a1c50b0c22091442c410b8a1213f2074c0e307de16fa062c27d0ab90036751800c80832b6c1a68b2a801b003426c84d7148a38042e4869f007e031416082bd002e091c07481ef063a08ec02040e9818a0af416183190a56181c10e8398818b1a7c01f800d09b2135c52284bd097638042e48d870a3603140f78699049e0f6463c864f0c15031603785d10b86173c2e4805b011234fc58080a10a09003600684bb02b20a1c20881191bbe03a407381d91a7d01066438c6f05c631a2006c4bb0082076475e84630d3e00fc25084db08fe003425e8e011cbe12c42e481ef077e03141db824f18f2182c295864e818b07bc0ec8e01098217241dd83d9047614ac30383b904c618bc1ae836f00da022c0a1810b0c7e05c427480c5069a0d52085c4c10292042c31e860a8083003425e84bb1c02397c25085c900e2135410781ef13e211540c38ea3077e146c0d3869f007e12042f0824f076e0ed419a80510081178625d84b109822db4626864f116618fc62d840b0c42087464280ff176d120628d83d90f8e181a1b4c3b7049e321c63c82e718dd042e2608149054a182c32585e10d120da446488db021626943d6888686d3192433c867a82170d3459a404188aa0da469f400d897a12ec70085d10b9e1724725831706220c6402d820f006602247518197010e34fc34f8481012e028401f86d509a226d4123810b18de31a463a8bdf190a2edc5fc8c411906008c020802100191b562e185c911551b360ed82371209042e08583988d8f0bb463446b78bca0aaa350cb710aa62dd2284c509048a3b3a33fc5e509d519e617382ed18c9196e4b082371119193e6268c870aa6322a324c9cf12c2223420380c1012637e2062c0c51329061e268827d0416196a062c5c300fe03140c3463f90e226544c88151069a0f2c302c5e31b790d562ef8dbd0f8505c64368951047e0d52062c5df02a2105413e858f0b86130448f89530eda1dac45f896d052614cc06080e1033e05c406289890cfe25e21aac98f12a21774246835489d31814437435594c22964274414983b23af40a4863f029213042e483550cf2192c32485e70d121a8c21884eb0c9d18fe26085e10c7e18f432586b70d411b062f384311ae2374235bc689079210c231fc5e105560aa412282710c7d1a860ec8ebd098219e42f082ab0c8e192430186a309d6258444680c10126036a34fc5c90d2b14842b2467f9c46134233dc5e509d21aa46ec467991ae09c449c89cf11ae1b34268860a8ccf016c6a2463d848a08e431e465b9b463a7c6c7435582920d5432d81cd116637446ec89ce8cb7188430882711ba1193e049889286ab0a9415585e506a918fe4168605105d18f642c860510b50d5613888d882930d540a78149105918be1b083d882170f64064810a8c4322b411b883084a7281431f82528c23142c4b1460b9ca239544e7460990c608dc4a342478776091a27ec4fd0e2117ae1e78a168b23008c0bc457b817a046a2bcc0bd1c1915de2ea83cd0da915c620c85310e65091e123824e8abf055c218455b8d5e16720e3c203038e09722a7c54f0f3e091411f87de8a9f20043d482370fcd15361e6891c8a530af41924525904a08e441045099d9e08e438044fd8ee208dc3a844f785820af418f44e3869a0d0c43b44a987e632ca240c5d10b9e027c47b418581e60612237c1611bad0f062f282a6877f065c11842f38cb60bca167c0a31a7d09462f082a6841f0afc24041878a5616d206fc20f030e037c12883bf1101061e107818708de0b3a107c20f01be09441df886903ce212206fc3cd078e037a107c187059e0f04107448599da138467544818582076423dc0710671101e2ef85e1131d0f9642d823910dd01fe03f89de86c70d841da4359958613942718d3086ab055c0a5815110490d164d08e7c840f081c45e42f588fe0b52167c89310e2079c4274251911a21b40f3884a849f39a473942479b72157a107c93103ce260a06fc0df1259081e46a81e7114107b62e185c908a614141b3801a83b3113471e4187939e26440f3893881bf26ec0f3897e805b00b416c40cd895206a2052c04d028101561a08760807f00fc02a80a5019a397c59c40a5814a015401f825111e6033426681ed0682037c0c3816980be103405e816881bf00fc01480df097628f410f8b02830f130401f8055099a132c052825103b223cc0c383c9040d076647981ed0682061c1e483d905aa076468a82cd1091081e2ef8029041e1bfc428881f108a239c6128dc90472081c420420f8052076c3828873104a239c17b8dc9041621820f6c84703b6) (q (ReplayFast.packedGroup 6 0x1c141dd86c886530f5c200880884a70afc16087d8817302e4378881d1cbe1dcc2eb85b704a61dbc26c8761088e114415f82c1051212fc25983288baf16dc05c86f1103a397c3b982530ede175c38d844708a20af416082c30f361d9c1f884bf09660c7c029860d0fcf051438245b78de2207405c8e5f0ee609dc38d425381721bc440e8e5f0ee61c6c13b881d0de202e472f871b06ca1da40a58dad033a1dcc15e82c105861f9c50282530d061d542bf879b0ece28942db84b11b191f9e3788e5f06ca1da426c805486cb133c1b2432f8ffe201439340b98de239843f3840b103a1c6c4108769103e13643b080e307de052c258841b057a0afc16183410fda10ac340868d105a12ec3b784c30bc623b405c8d1115ce34341ee832f059a1a4c30787650a5e394a05cc34107de0afc05c482d87de0b0468f48219c021bc21fbc3f71001207e15e82c108160c6a40ec3310de1205e2408dd286533374671832919d920566aa871690230afc16180c10186203e3a6880d940e1e02378c013006d1b7e36f80ed0de117762ee878f0bc61e4a2eec5dd0bbe1e32405c3d30ff52016402879090130af416185270721201e38b8a070e3d20161f7878a9007005c22885c30b0606ac0ea480185820b0c53647ff8ffe0fc41f987848fff1c8c1f687208ff714ec6dc47f9857e0b0c29985310e8a281c3b247f78a0e1fd605e83988fe703b43b347ef881a1c6a3f6c3cb0e091fae6ad8017057a0b04030831c87ab14ec1ea8db88fcf1d9c1fdc2c105860fea26cc4d90fcd1fa63aa85730f361d9a3f3c2bf058201ec19f47e3825e049c08b47e180be046a3efc2bf0582133419f47dd89760af46fa47d9899a0cda076c0ed1c691f4e37681dd0e6d1efe2e1833e8c6738746fe81ca8c5f0af4160831c81cf039c05b811682b7056c14081168aef05442bb86330c5d1e6620583988b5316a42e9473184061efa374c15102ae21ba347c4830a8e28d2345c4830a7628d2309c4cd0b7d17a625084a30ba50f361e680c1047e39aa2c9ce1902b2050404580591a8913f629a80c3185237ba1ffc3ff1a9d0d8e29d8362890b1a3c69844779a7a121222fc21f0ad5112e69881bf17410c9e2538326878f065c0b643718b9213ca193c9a7034e012c0eb42fb878e030c61486ea856f01bc0eb42b580e21e62145c4a71111091e1318b4d0d16091a0d6cc9516ea06e45ff417382a609c402b844a8223069403a8730807b255c122885e803f007c3dd803d13ee292452f87d3062e2cb201ec11114be3a6c59681bf150d007e00f8b2d1d36297c01e811183622a1a01ec01f165a3a6c52f803d0dd22b3201ec2c5003e2cb44fb821f043a04441cd401f807a297c00f8b31036e087c566403d807a2b3452481c113ed00f600f821f1661007e22f82b5052e0a6c3e98a5f035a2c2424d8a4913ee007c4fe803d0ca2195c329865d0bfe1a7417d8a6b064e1f64511866b0936001c0b289d7051605cc5508a2f163a13e404882bb09fa0f7415b86130a1e02c429886eb0b2611dc52541738c46059427d808f0c2617a40b983708fb3001c0b28219154213ec309847908ea2bf452e8b288fa706cc54347d188423842198c06f06610d96037869b1b8e0c64278433b837e168a078c4f901223a5a024c0f106ca0f8a017c16100920cec2e884d5005e29ba3e7c07f11251f36097825c820f038c08347c98b0e378a3e3c4b10b65187e2598575033e167c30f8d82814b069402580a48f8b0f2c21847c383b60d723a8c0950ea10c9666a8ccf05ce3332183c31d060e0c923e0c45b08c234ca3dfc53d045d0816102822a8f771eec5778a7b037e06cc4f489ec8f7729ec3dd8e9b1d611eee7518a7b158a3a6c3dd8a57036217ec54d8aeb000e0a642e6829b043e2aac2b28af3044a154c48347bb800e071452b47a5829e054c3d246498c922d140808b648f6f04fc20e812d08461eda3dac7b51d46090a3dbc08b13711ed658a82e7133511f6210842308f91ece27c835a8f6303c405447ad87e6052c71d4523824e0ac228ac5230a2a11523d3c8e709e511f623e82d481eb03d43d347ab843e086c12e40f781ee163412e47a98cb6263a169c4d505a60cf23d3c0f100351e8619b83390b9204dc1dc479f866e0ce42e18e288f3703dc6f943fb87f629b22c4c5a309620c7a2c2c5850b1211523ccc4cd0cdd1db6038833c8ed7012400d4763833600e23a8c4ff03fd1cce24d82fa87532cf470f83a88e63063c0d6866e8e5b133c057403180621cb2249c2870b711246249849108a91cb624382d8828f095c7214107828e09dc02b81068ce313ec04a83710ce20aea154c15303e2099415446f784ea03a237acab7156a0502275c5390a6e11521a5c4c3069613aa2b1c53b07a6158a375c0c3078e2d4a142c2851af91ba60d78a868dcf14ec1db46e184f63962183c4a5060d1b6624185d28dab313c629859518a90bd671281d709b20bd2363c15305511aa616082bd08a2111c25f831a889737ac042402d889600b21d2c39b074a0e4a34fc441089212fa34cc4a3097d19fe2e184ee8cf7102c2dc46799a7a31621abc0ab1b5102d61ab8242815f125c2794005816a0014057464981fe040c5d9463f8bc617644cb463d938a27441f888d4830f2f9c0c38cb105be32da29fc53f1ce1101e2ee8406876315041d8462f847e) (ReplayFast.packedGroup 6 0x3b42ec86830d1a1abc326821702a209a4168cd5500a909a6139867d07421e2210bc0ed0e1615cc2d0826d04e61c0c02a80eb02b502561008095017a085c07685d90a0e005c228826907da1e24385815105a2091405c80550e760a040ad80eb0eb2067c0d48baa85a30e4c15f82c3146e3aec3bf8a070e9509a610f8bca842f03b42ec85070726005c228826d04e602e402a81a902b603ac3ac87030ae60fb40a88bad085a06dc2ad868284030e4c1c08022812b141c21282c307960e241348263042e0b441978bd5177a025427f857315a6080227fc3930f5a38ec0a886fa85a317641c982bf05820b0c71a83e1025e17042b683b9045e1eb438f87170df61c940618531047e054466442698bb2109415f82c1058609a45e28bc314262f245e583f30ffe1bec71a83e102a2037409781310b8215b42e183b9067e1c7c168871c84d317642838425072609a419782770df61c840a88573085a1a0c357859d037a2ee2134c2c105861e6c71a81250a2209a427f45118e3209d427fc2af00a910be13b826d0e310f2e011839387960eec15e82c3072208841c9442b8bce176c3c843cb88560ef421583cb085d13de038833e885710041e5842b0f011376146829301721cf223cc4c3098a11ce3bb84d90e790f2e20083bb0ff611cc1e583cf0f1d11ce1dd87fb0e1a0f24388442f88a6111c228844d07961c22215c3c50e190fde262877887eb1d5c3cd877e874315cc2ed85a08567118427d87510c561acc28741a18a7a08b2011c3a108560fd40118397043a0fdc21782b280470fd421580231d460e843e08db3032e0afc1618d2d1a362fb423c81a087eb0e841fa821d072d0fd623983f509b911ce1d08473188113761d08c9708e708641cb43f587ea10ae75182bd057e35a21d0c0231d460afc1d08cc305c632d21d0c21f1b66063475182bf07ee10ac1598225085e1d4468d86251a960e82159cdb3032e005c5ef8be3037a06bc14f8bef05662f6a217c02308b611d40d0442b843e086c00b8c41192e06f40d7829f19360acc60041a1844a06821fbc0170586320c67881bd035e0a7c6978c31056702e472441a182ca36cc0c6801708a20acc15f84ff0ea218943138d4b087e0e840ba81a1038606a461540239b66065c0c68ea3057a0afc1618d0b1a1e344c6578beb08e6008c1fb821b193208943a8861702f10fde15e8caf18d20e5c10e83f68837014c27b43f7857a33441fac2ad053e01521efc203045a08ac2e087cc874311e42c843538ea6281c3c1417383e205ca199c31b07be0c7a0f4c3eb07e60fb436f411984a6397c72e86f906921df2040c01708a206a470a405583d21da415f8081058211ec3b0834101721cdc03484c70fda105402a877305260b0c1fd8119060e1d9c38d83ef029610ac34086610bde0ccc16687050ec90c1e1fd8017057a104402f8306823301543b983fb0ece020406e80e301ca1c6c3aa841104fe04620f4c08100aa38043b94081802e0fd403080810ed201546f38772810301543b983f710021d9c1fa805301720e840f2876f0e6e1bb4032801708a205541a981e901020fbc2f9871b0c3a360c0d4819f08350fde1fa805307421dbc37680b90e6e0fac21781e90ed10fd61fb83f50ed21bb402a877300ae379c38d43f780aa1dcc1fa876907ee1d9c05c83a103ca0b0416184dd16ce0f6c5b544dd87ea1da421780b9074207945b7442f80aa10143b943f587ea1bb405c83a10ede0d4c0aa873707d6178c5168d7e883738543aa43f58dda0d4c0aa80b90e6e0e843b784c503ca14a425887ed0c090e8602a8773057a0b0425d831f00aa1dcc00b83a107bf104403043a180aa1f743b943298976207a08fc52b0b71015602a83a107ea1da4194871b07d60fb43f9405580aa12c41fa8769057a0b041a9811f0dd90d4e1a983490ede094c3b043a187ea1da42ec80b90e6e106c376806502aa10bc34385f507be014c1d0411f823e0c7a20dc11f07bf015425884f687431f4c040411f8652017c38d405587ea1da42ec83290e361fa405c8737052616dc02a841b01da1d9c1f684dd0ff21dc440587650a22167436586890c8210bc214811f07420f7a288c41b06521c6c15e82c30fed13762ec8415057a0b0c34b86930d121b14214859d0776141c1c8441b86521fba02ac41b0ede0fd43b4825300a9106e194871b081a0fd43b483290e3603b43b383ed0836144429284dc8a230afc16083470bad13761fa876906521c6c076876707da02e439b84c503be144220dc0b90e6e131426e86ed03ca05541a9851087eb0ca46ad871a86531fa405c873705260ca43b887f90baa16dc3ec87690c1a0fd4367863b1c090fd620b841b0ece0fd43b0460d8fce1fa416182c10eaa1e6c3b380e306521dc42ea87f901721cdc14985b7082e1b4c306860f0e8a1b243b24745857e0b0c382ca070e8a030438247e985820b0c2ba87e88fb316dc19487710baa1fe405c873705260b04161841502960fcc3f6842d0d021a2434b8e910fd116de05c8737057e0b0426084c7066e1d82194c60d06521da42ec85b70ece1fb4405876501721cdc14984090d93030c382460d81721cdc15f82c100ca01a437685d788f61d822dbc80b0eca0ca43b483f30bb202e439b8293057a0afc16082c30f360fe43aa83e11c6a03842e18131067e1d8403485270722))))) (q (q (q (ReplayFast.packedGroup 6 0x2562ef841507f60b0416186850d02180c04a870b0e0203ec3878707052212342618d231a420f74349409587f60b0416183cd0e9609a46918d2107b6102c69440818402000c1c982bf058603843c08a070e9a1c3411f8095010217743c681070e4612643868145057e0b0c503874d0182000c1c982bd01b202ac2958798810302040a2814f0e460a1402a408185820ad43bb823f01820fec3c2841709ba0414316822902de36ac39e80690bde038c072872301021d6a082c643020a1d6c09181070e45048e730805504ce0942082c1050e46398402a827104a10416207827f0209025638682bf0586281c3a6823f01820fec3c286f3029a025430085ea812b1bcc04a841709ba18b42f7812313de03940fd8ddb0eb5089e1a0834d0ef1085e15f82c109ed08061ce81e3800614ac0ad8003057a0b0c20583d90721056e410800282471c8c26e86f301c602542f7411980ce019438e84d90e29041e20782bd058614ac3fa41058b06384a07dc453088e114422682bf058614c42998709140e1c02076c2bd057e0d72056c4c70cc9008e15f84d90db6078a001c003015a008c39182bd0582103418e805f0de1038615f82c30a6214cc40740d78832105c3bf40238006008c3c880ad8802371c3f540238006008c386878f01c21bcc06b873d01d21ddc03484c7015903a615f82c108f5035e408839301ad03864088393012a02b423c878d04a61ddc263873d01af02e413a824515e102b62ea81451022137415f82c1058602b43c283f91c6a0f8406e812f0b8215b41dc85710f0102b62ea81451022137415f82c3082e15cc0718123152a1a5c3a6853110190256033806508e5008e07d801700462c140304023857a0b04200831c800702b404a80230006035c07080b900aa0e4c1f985d9029610b4340863901d21e2439d80ed015604147028758820b09e4082874b0aee07ec111410584f2080c11140ed87260fcc2ec814b085a1a0c2bf80ed1aae1d62076c26f1b4d03a61c983f30bb2052c21686830afe0af416183f9073238d405580dd024a056c08240e187260fcc2ec814b085a1a0c2bf82bd05820b0c61282450f121e6c1fc875d06ae0e6206bc39307e617640a5842d0d1a193434186af0ae6038c06b805504ea282419d823281af035c13183f30bb20e4c0a5842d0d061abc2b985a30962038c20d823281af0a7405c80e30ae60e4c1f985d9029610b434186af002e114413b81a90466168c0df81b917e902b61c9809500460fcc2ec814b085a1a0c2bf800301c21c2c2b980e3015a1b7406b86f701d201541318d7c81af09dc1c985d90296035c11940e1857a0b04161879b07f21c0c1cc826f01c202ac08240d780a60e4c1f985d9029610b434186af057a0b0407e8588815b0fcc1c985d9029610b4341857f020d008e00182bd0586008c05686fa8047000c15e82c3004602b4392402382a202542ec8003084a10541c982bd057e0b0416180230c02180c33a868514f210b41f58399017a085c3ff879b1c6a0f843cf8719025e170438e8e9107720cac375871e8047000c06b82bf0586281c212839307b2008a06bc0d7047e205408540d782a20af416180d707320f34206871681af0e4c05580bd01b2030438b40ad817a10341cc409587261c4c0a887970bbe02541f5842d0d0a180c00182bf058602b4055839701ae281c1e6875281af10941ec40ad872605442ef83eb085a1a1430180ad01ad025638980ad0f2e0544001842507260af415f82c307220e6405580bd0e4e0254342860301b208fc2748752815b0afc16180c301820d4a04ac5df02a210541c982bd057e0b0416188db14f21e2c1138e3507c21d7c3cf80dd025e17042b6828f0efa0c6c18e83b91d7e0d1c14587830df21e5406185311b5a02b43a1400387260af4160850700061c4c3cb85df012a1034076831d00be1aa437c82531d7e1df2076c6850d7203b412282d0812b000c3cb87130a0e1c9c10085df02a210541c982bf0586025405c80550e860a4c15386bd01da08fc3a98a070f06030c08c868106b610240328e5f0df10d6e149878b1c6a397c06e86f900ca17ba08cca7902321aa2153c5df02a20e4c15f82c105861a2446d878b1c6a0f843cf80dd025e17043be8a0f0772030c3c140ed8bbe0e4c15f82c301d902562ef815107260afc1618245012a03b62ac85010a660d4a04ac3930d7a1afc344864d11b60a9c11382670ebd000e04a80ed0402000a134c48d0e9d085e15f82c30a6214cc403415b84c60aba001c507002e114410b815b0172015410f821b0352000c2178e6304b1085e2ec8425082a0e4c15f82c105860fcc3ff86fb0e4a1e6c71a83e102a21c6406e812f026217042b685c3051e0cfc1dc871d0e3e030c29880ad0e2a02e433e824513b502b626389f480070af416082c309fe15b42ba85730ade0f843ac87890e421c2c13c85a5015a334c6708cf300060d6a0adc39305820b0c0ab82731b6238ec341868d0ada15cc357864d07c209a438540ed812a141c20680ab0bb20e4c15e82c101da085c1f687890e1605440ad82730cfa091432386450d721abc18d8559096216f42cf415b81da0fb42ec80b900aa1cec140815b023604c4075805300be1d640f4826d033e187c0ee86330f0e1f7c3ba4217815617641c982171b6210b402a815502a20a043f086dc842f) (ReplayFast.packedGroup 6 0x36a070c5c309e502b60a580ac802f0ef400b40dd87a60d8a06bc1570f49031e063820481a3179c31f40bf808e051a05cc0031b6902b62ec84a8812b0a740b84085877a02b2041c5d905ed0206038866e80fb30fc1268bf680d310041eb843280ab148c115402387a61b9a00cc1971b3d004e3248dae801b2e3c67480ff178d000e15f8003001a004c3b14017898e3b0a006c2bd030d000e6d980550032003400180170de201a4139870d00aa008c1c982bf0582055c360847b044d01a600c871280071bc400183d5001a0154011801908a6111c228844d01d21c1c384871304e6005c3878343098612cc46585090d4e048428b40178046000c15e82bf092e0d72006c00d00321c3c25d8003092e118c277400d80aa008c2f2800d02a60d4400b806900fa192c2fb808302e6046203ec0550bca008c00c86c704e21bea034c9fb0005005e1a8805502a617940118393012a3a1436086870d1a17d4351864d002e12c471f834b00d210443178053010901a604084d904e21c7200bc07d002e0af41608332801b02e40068069069a1bca006c00d0173006470086dc801b003404ac0190e190036001805500460e4c00b845102ae1b0405f826304e2034405c806f100600340d585210b6612c43028d43012900360068dd281730e4c02a85e50abe1a34326815700461b041318003002e11440d480b91c2a160c04084c50a421f1c30240b980321c0a02ac0551cbe1bc2011c019004602e402a8e5f0dba077437f40d180321b72011c023003207c436e40238032035c01186fd03c21bfa011c0d70032008c1b286fd03ee1c3a011c29d01ae008c15182a100320e4c229844708a2113415f82c30dfa1c1c3868195046a0d041798701059a034206bc003003207cc0ed870f0e5a1bfa068ca070e1102fe0f980be8103223c38a4069857e0b041a1834d08f61dda00cc01300721bc472f8055046e0064034819b010102fe13286c08103004c01c801708a206ac72f805501da07cc0ed874f1c4e1cfa034c003002600e4033c497015e17240ce40658b8616d2031cb4f044a2d2a00cc6f105860b043cd8105046e01943a5841704821cac031814f051a0a5c0018019002603a43a3806700de01a43a780810e9a10741ea816101a21d240a080c3141a03743344081820a08dc03280e90e8e0904395806300ce01a43a7814f0245019e3958003057a0afc39a806702b61d3a033c0e90e8e053c001839300ce1d341ea87490186283433186770102381a033c1e70bca131c1a38dbd167a1a04346861d0c9a072c0db8dd880cb000c29e8063020a0a3416182c10f360afc3988203039a02fc0978137034236cc0bd806701c610ac070833f00ca035a070c0030e6204bc101801708a2071a06bc3930eea1ddc204871c80cf000c29e810500c636cc7038003040606840bd853d039a0afc1618a07029e0b043cd824b072610ac033873b0f0a02b40724067800614f40e68203034205ec398812f017e0b0c160879b057e281c06b814f01c21cf43c880650e46076c0334065802e114403240e1800614f40e6842b0e6202fc0a7828d05860b043cd8393081207242af842d07d60fb4070832e8393000c10181a102f61cc4097868d0c9a005c22881a904b2098c13d8dd103b61c52071c0030a7a381a032c27b00c9019e14680e313fd01960d4825880c7041412082370006018c26c806500ce1d1c397817b04060682032c065020a08dc37281c90e9a05847638002839301940828237029e0904031872b0dca01a43a784d90e8e048e1a185e50f8a1a343268331111e1c5a085c58304fa102c6b7408180060e4c297853b14ce1d22034c72d0005019608282370482018c0018203034205ec6c840638006042c29e8063039a01a2031c0630006005c22882bf0582019403387390e62080c0e440698006042c29e8063024602043ef81e300d2073c39741e380061ca40e7c497033b149c2b2415b892e1f0a040c10b00c6000c00b8451057e0b04040819d0dc61cc4101815b039304bc19f81c78b8637b20cec003021614f4074815b1c0e1cf20adc0030a7a01a470387768247000c00b87430df201a439882030efa04bc0ad81a08103042c00180170246020439f8731040601a409781a10ef2056e10b85c3039e0982091c0030a7a018c14e8393057e0b040f286e303d2366c03482630dde1efc0e3408182160b0c160879b02461cec1f680e901021ce41a381f3072636c434386a31195048e03481e7098a0b0c160879b00060e4c3988203025e06840b780e90eea0fb46d88d9b0d02098c30e8259033a0722085c73500ca01a437280e90e8d041e29e8230820b355c02a40e585820b0c1fa40e1857a0b0418e805f1ab61be41a7879081b317042da408181020fdc39c4095857e0b0426084c3066e1c72040c4c3098e1cfa001c6f101020e4c072878f01c203643a080b9053a025453a80030479025604080e50f1e03643a080950171000e04080e50f1e03643a080b9053a000c085817b01f7120415b40e59c02000a06cc0e101021c440a8839301b201542f3855f012a076c6cc40e18102000c15f82c108f61dec1a383290f2503667308002812b02040018271020e1c92040c0810652000a040c2bf0586078c503815b0102000c16089e10f421bc411385df07f60e4c04a8a7908521c2c1f783070df5)) (q (ReplayFast.packedGroup 6 0x45a153c5c10ac90a8e09480e68543290c5c7429d89ea2b2a149c3af167d057e0af808a8523154c5cb41f183e205da147c92103be2652146c46502d9072e25c84b50396078a142c5950b36318a012c02511f909d66b0806084a30d34128420181aa0802137c36f07b20ee431081ef006d09a603f83e50f9d099e4bd823712b909461a0895a84870f44219424180b603b211ec1ef076508d603489b88467066c6cf422f8b9a159a0a4ce570a9e0d440a4807f10dd08a611489b1069a26b2042c91f12f202144c0422986860d044e842278686231a05ac2270169080611286b483ff001c0b28a8f14fe2a24549800b1509024604880ff003a09d42fc80b283f70074209400b88ba126c15c83db09f21a4421f865f0be2002a0cec08b13e202a403640f381e6059e077801a828b051467d8387194e2f341c2836f06fe342467a8d0109f206745ca81930bfa1ac40b3419d870a34241b78cf509f20dfc680830d19c6127c33586ab02cf28ac0b34193803a03fc6ae4145828a059e7518d04828b0bc46764141899a19bc3618d48827f1724241808105b1006600c81fa827700642f44135803216a2001c0190005029600c80a4814300640504123803234e205ac0190245025e00c8096816300642e9408d8282006604689d9016a02c404680190f6a108c52e82df05d60e0c57f40b5811a02d40588423104e297416f8a1a816b02340588421083e108c16f82ed05d62cfc57f824304d22abc58384611abe09bc3298a9f0d3a359457d84f90cd902c609a808d0486108c2108b3f05c6116c09d8827004202c400c87b507020db41148b0715f6194432b865309f2024433585ff0d3a28ac1d182011aba02d42874135827602c4210808d00321ed420e8a1f04d2008458d846106da2c4427c813507b104ee0a280b196260234170813b0482090a046c0190f6a04fc18985cf09e200643da813f011a0c543db408d827e064c0468b1b16322c4c22e80b102ce2c420c9c13f00320dfc3da40b1811a04fc58d84f900321ed418a89f310562be41cf838d143e024400e80b10575059e00c83750f69051600c83830f6904fe570882b15ba3a8c14e408d8a4e108420e824f011902c604884f90ce619ac2ff86ab047a02c209dc47d15f104d62a58884825b13ec1128a411a9a28aa05ac14505f502763e480e8811b00643da838107162b9200cc019051a107421083d900320a347518243083a108405a401980323a8c1218827011a035404e8285104604b45998aa3011e13ec51586ab0c4607fc1128323084d04b620e8ea30b9602742b289be813b225c75188270032023406a8243105621d4128408d9d46209c1f58421083e0274096839b074a023410f8134825b1074210812d07b104d67518243013a2ab411486570bfe008441d8aa8825b3a8c2e5819c813b3a8c20e84210b960274751813f02761074210812d026a172c2b48266816b093c4d5409d870a285200cc0191d46090c20e84210b96027441583850ad2093c448409d8b9604ec7518019016a05bc1188167013a0a3c1f585cf027e1074210812d026a108c556821f055e045c563887f14fa075c0808207053e22a445c889d002e22da00ccea302ce0274147824307d604ec2e58019155a0e6457a8823045e2a7427d8a2b0d56188c14840199d46172c2b28243083a107c4158019046608d40c984590aa6144c1f883f3138d08d61508233003220ac0c98ea302ce090c22c85531456001428984f909f617e42cc85950c460a4c18b8234854308cc00c882b1d46172c2b28167013a090c1f5841d025a04d420f805301fe04540c984590aa6234c4db88d6853b0b9c121423390562abc751829d048500664158ea3048608cc00c8aaf053b0b9c55942339056064e5838ea304860b9c58d40198d5a17b435885fd0d56188c75185cb0aca059c12182dd07d6173c2e2841d0846154c22c800501fe04041498019062e27e427685b10326182c119848f09c22c62149cea302ce090c09d85cb13d6085411789e5052329041128d93084d0a3e751828f0042059a147cea3013a0b141f5841d0842172c147856507b20e6a147cea302ce090c22d8d6b0cae17fc00281010436215c10f8a98851b3a8c2e58d9d0ac90a1675183eb083a10842e5856507b20e5213ac65d0cd610f2137cd5f0ca2188c04784fb148211846af83a30ca608fc74c42698ac22722133c24f0de9094e02f8aca84a32bfc06a8a1a84830bc417488c480171ccc00587b2847b26f428742358842107c5528d65164508ce20e842315062a4426f8595093908a622d80211ad5089e205851f107d05ee0bd83b102d6031c0a981f6842f12d425c80e8815f02bc24b83a7029508166c48e928403024415d407982b2017c20681e10229013e02784ad0351002603c801a8003000400480b083f711fc36c40038006164a0fbc0031c6d07c6001851483d3000c3b541e58006161207ac00301e9078e00187a683c3000c70c41cf800613aa0e6c0031bed072e00184908393000c33341c78006222a0c2c003030906560018e1a82e7000c1a2417180060b3a0adc00309a1055e00189e680db000c03641538006361a0a5c00311cd051e00186ba8247000c6bc4121800615f208cc0031a8904160018d4681db000c69f401b8006006a074c00308a9039644c8aec81c727c402840db829e) (q (ReplayFast.packedGroup 6 0x4542d585ad0b5e05bc01f813d1b8e02c410e82a10735045672f800b006611ac167869901e612fc252821d032e1a7c0b7806f051206540ac8de1022a01245228313018e094c0c34171919a05c20e4c00b04c60ae415781db056905be019800b0112021c18b816f052a0c6402d801b012e028410f839882df002c0378e4b042216ac18b8033007e0c44040816f042a006412981c9045500660c3801915622aec17687ba82df002c2d5806f062e00fc0b78031000e061c05882dd04a50846019869f00be016c144801b030a0824235821085430a841ec40f3842a03cc13042dd897a12dc0b242c39ac6389212bc257034d07d6180866e815b18c405641eb95a207d40ef879c83bb2e842a98ba4815b1f940ee89048107002c13181eb0106077449b893f114602b448841eb8016098c0fa81df0f5e1f6c3e580ad0fa906c60d881eb174d06c60d881bf18750abe49b88a3126a24f4564884c84ab01bc59c825304aa0dbc16182ae858b056408a42b5851e0ad41e4898e85870afc04942b98016098c0f981df05720a3c48e845712350b0601f80b0857f07cc0ef854d051d0ae60f981df11390ad6005826315ae0a3a157cb81037e3312037c2af157201bc15a84f480df01bc157816c80df0abc471806f0052075c1578d90856b0abc6df42a58fa2150c07442a1875a0e6214fca03133102be4a880af13210a760a887a284230844130858b01d10a4669b848484ab081c56f8255037e331c65c8091198109565c38b7b17062e145bf83db0b2a0be20f1cadf04aa06fc0f14255970215445c24207968e06fc5e04011802200da102c36701510796726837683c734dc66241d396f206c460241bd981606c45c141bb981206c45c0401980320b620d4c4b7051105c6130827d0d3105962a2854101d105160f280f507cd04fe27d8204826b0c9c0e9403584aa0232005c00b1aea00d409f800b1b3e05b42218e65035204d201ac00b006a002c6c8403582da00a40fb81d7002200d209fc00b1b7d04d609f82e9026a0b7a09fc1af037a30ec613813585da28f2057c23f10d901fe269815307fa06aa005cea3001501162408e1680170114005807f055e02ba06ec253065a0f62057ca1d009e02bc0a28321037e0dfc5c98b8f05e22e42057ca1d009e0c7a045c12f030a029203fc045037a002c0dd8ba7055e28740278b9f05da0bc45cc8ba300970dfc1904045808a002c025813500fe0b04157816b01160ab456580af09ce154c2ab82c3070a0a440d88c22808b00cc6be800b009604d40cb82af02d627c4045830b00920b14022404981da01b4028404581160c2c18981ef00fe0b0406380490176094c09f852701ba01141118d6505ce05c2045c07f02ca022c17681b1182d04d6005804b05820abc0b581af03762d7409a82ad15962d5c05782ed05e2139c5aa8b590aa60e145b041359afa002c0d7804b03762d74160829f02d627c45ab84e505da0bc45aa8b5906260e141c3857916b62d845a182b5020216642a980af09762372025c2af1c92012c6b0404d85ee0134683855519f101362a9855719f9012e1038d7d055e392402684a7034e02740cb83df0f92002c0b581e30095042e4838237109d022e1508b9280973924025808b02b21a6c25381a7009a013c74d82cf090220cc3378219026a0c4c0858253193e32945bb8bbf1946139402080ff81fe076c4514135863a0a942418134840f0abc724804d094e069c0b5800b032e35f410387c903c5081e25381a707be3924025804d009e0b3c34d84811a8620cc10c81bb0cde0a74189810b04a62d1c5c18b7d02022324103429d88160c720b8c2b9171d05965c581b1182101fe5c981b1183d01165c681b11825002e157804500160a746aa82748017011403f82af032e022404382f3147a0b740b282e908ea0bb417882df062a0c340a2805b036603b45298c15183a306c05083851832002c611404580fe011418b8e0b0549011618b807f054a011407cc61309e5011603f8317054a021c0448033032e35f4157816b062204fc15f803f026606540c2804501ea03e4040809702e22914111852b0d3d0afe01f8317054a021c0448081167e0cb402d82be854b0c941528ceb05c6336215fc03f0102094c0c38aa7060e0232129c2bf167101fe03f82af02d60ab41628aca80ff01fc6be81bd035e0abc27a82f3181e30ec51e829f05da0bc42728c2718660c541298387186e22fc0808bae85e700cc0238199034a12ac0c282f2860f04144ee407f82d60b1403f425f830a097a03fc1af062e0abc7258307053e35f459c8033032e05ac02d8311063203b4063807f1b8e04fc23d8041167630b209fc13f0d2a1a7c70b808114890c1e6028c0d05da301a157c19702d60abc0eb8077056e00da15ccce919be2f1c0488ce480ff0a7c15c807e85ef32a4652855119410486244812085e7006c73c81a485d3307c0d98d0481071ee43f888131036020c3eb42df982206cc66b42dd97b206cc5f442c38586306a168c96f04da2662167c46b11990b360b582c5815e00fc279429185222e4a160c2c1035e06ec5a842c383622e42160cb770362300a15fc26903e60ae215ac2b5117d0ae614781df05710af627a8b3904d20aee0f981df03f2248415cc23f12010ad613b826b132e362c4b642af807e0e9c0a9409d82d6027208bc1310252) (ReplayFast.packedGroup 6 0x274a016cda10062051c01681d0817302e40ea41a7879e0f0c414400980ea0022058c5c10b92173405840d181a213ca0d2cc6318c2165462e41a1800606820d1c5d9053d06865dd8ba903722d1204ac0951152209411f88c0833b153c1a780ae80a308b41158165026e129402841958446027c00d418987e2271a0b7c16f10e609b44304187844a0aca0b8c03102e102d600180b482e30cb416a89dd090608c2052c0a5063d05be139826510c905b6289843b0a19059e00180f282bf053c35b415180063132097c15b066d048612d825d0346059a07ac44f01e903fe441812081bb04bc06e40399b3e35d401c800301fd028e111809f813e028a0a2c217099612220a1c5cd0ac904ee233813b0b4e12fa031c06309b504f6271887906822232091cb3f146a135404040638246018c633412385d604661778c7c822b33a45cd80fd179d044e10a821d0f6102163b1802b010901b6036815e82130cf4083c5c90b8614140ad40ff80560d7207cc8c9044e235207ac445097d03ce303864f18a2154462a40e598962d8c6238c4f01222ec2071c165039903760938112807f109401f406b80d6038a06dc0030da1011600b8044815f050c05740a381460232063c20904b102fe08283b481630a940584085818e02fc04240d3816e006a068c4c9099607c200bc0170519032607a83e280a304bc02881188183030406d405581920152063cc6d18ce0b8463c40bf85d60b9463240bb8aca0e142b440a5871a0c8204bc097014a22c413688c2816b2d8c62981c1188502b6123800306aa2d32033c3d918b5005e0338016814b099413988b4802f005c001819b09ea0c5c07c835c802f066c07c8016812f09c413b826b12e1005e0f7819b06e213d4001835d06160c4c6e38016801f069c0d28449001d024e0018b7103823242045cc5f05ce315a042c5e118d1020e0968c4080f3000c0d6406f97e6135c629406385e231aa00bc01706d10126044804880ab0d841d94049810e025c076403f858e0fcc1f688d0806b151c0b940198176006a001cea30006006401d4029806a029200cc00300de05b40148e0909de36fc001c2cd0005005e0ec823b0639002e29b81ca8007000c005845f0776000c037801915960ac4093811d1aaa358400b800b032e041c01f80ad050609e410a8083034a06fc0d980628033000c005845f002e000c4f8813d003201bc72f80330016087c0b5821d054e015402482c5051203cc027832080ab05dc34a8539016901261bf80030016087c1538e5f00de006400b821d042a00cc024815905120c7c02780f2809307bc1b6819c8033397c00b800b08d608544f880190b5e05c40b48288803327c4001800b042a11ac10e8e5f058a006434a81710511006623580031cbe00cc00585c1039e129c07981a8802f022c001801701123b1a00bc0030016117c001800b00de022c024821f02ee065c1dd8e5f1672021c10a81a10032015403c87a90dd21b3448f89531302005c04289790d2a1a2c19e408582ee01bc04380d1010a0cf4345856480f301bc59c895f00f2263c48f895313021ba427e801705961db44bc407980de002c13181db164224da02ac21f0ac50066005821d077601bc0f981df03f2006455e89010bc60d340a8843101a61a1433b83d3123214d41d48df105961db448b40499cbe021c04480331c960c5c10885af0b5a15942b185cd0a7214dc188821d08d60e640a280a106d500660f981df1239000e037801915960474037801901ca07ac1e78d611596000c0058197007e08fc056821500a900fe0378acb00160a0c1408279034a1ef404140199cbe000c024800b032e087c10a821d003200fc0378b3903de08ac15e82bb03c6295201fc46f02c201bc0f7822b033a0af41b7818707562cfa00cc00b043e01bc59c80030092006401f8a550126078c14881bf03b900fe03782bf017e112a00cc06f0006012400c81b1017e002c10e819701ba081c1dd8215006627c40f7818905da01e40e9836f06fe02a419081bd00360c04181804101fe072200cc049000601bc0cb80dd07b20cb4005821d043e00cc037804f007e002c09e89f10102006413e81a7089229140c3826f06fe20fa00cc00b00de031c02783d9058200641d6837f07d20952063c4ab04ad02fe0f9848d051d000e0458003006601240058197042a05ac700806f001609f474a828316720a1c029803f017e024c0b7858101ea031c15e8109163e0ffa063c0c7045a07a42578164821330240d98cc4817f01bc59c82bf03f203741ac408b80de002c56581091ac200dc14a8d670245000e72f808b0016065c0198049007e0854001805f02d608540cb808701120a246e38099061e02040ca4003810e014c08a8299065a000c12783d906b202fa08ac06f1672014c15d805f017f002c144811502dd022e0438089007e01bc0058a490116011c0468119017d06ee02d81048333084c1cc40bf810e022405f808b0332011c058808d0892113c0828548832b0a5c0c2808d04c217042c5858701d20a4c244416f80de2ce404981c8822b1634478404980de002c0248acb050601bc02480e5159612c400581eb023a0a0413c83cf0105012601f806f001605bc08a85af0b56397c0ca8469061604f44f881ef1b8e12dc058816504a6087410a827d1aa20124054836f06c2093c0dd41958016)))) (q (q (ReplayFast.packedGroup 6 0xb6161802c80af14ac0348405086e0494219823301de03d41648e011bce058c0358387006e382c475836f1072100c56580ff0616009404880e51cae153c02b809481eb101421b812701ea16e441f8ae881eb101421b8127059212dc0b28d9e81df146427940e9834e07344184007800e065204fc007013d037e003813a8143001c050408d800e0232024c0490071028e0038049010e022405180ec81af137c13440bb9b2e037c027405380062eca00fc1a9037a21ea003c00314e6035c00382331519001e00f8a710436007c5388219141628bc542800708ea035c54984590aa628a435885fd042a29dc50889e3062a0c3418b81fe803f035c00f838f003e014c2458297025604cc14a8a930286154c10e8a771cce22ca00fc007044a282c00f812d1525007e24580d7053217341c280bb003e155c06a885c81af000c3dd80d705da2a0206bcea300062a32067c317023502c605880be818f2dcc02780f703c901260298048818703bc06340c1829a109406b406d87a229ba035c58304fa1eac2da40559d120dfc21c404182b60202014c269069a02ba009c0c30026033c2a38023877e00e2009c0131d46397c0aa801580061842009c01301863a8c02a8023005205c400a402987a6195200acea30186004c00b803900aa008c01982d9027a05a43058041005235f47308361002a044c34f837f00d608fc0018c51189e314c26f803e8083005c30580c300260154011816901f20e7409e804102aa01b41dd83ab070a000c1388c4b18aa03046218671042a30f2036cea3076a0dec0b34023804603a2035c251039501560dd81ee8053090403640138186150c5228013062a0dd41bf823c8027005c06185470a8629140b480f90a76182c2e685c90b820b2475180b100aa004c1c3838f02cd004e6c982b71b3e00a400940558b8212dc0c8401383de27c400b801301da0c1403582cf0641004e1b080a9042a004a014cd9f00660224043805b061a0c5c00d8105095e015404f8029070a088a074c1d9076d030e0618e5f02aa005c09e8041048a182c29e803902e6016c0f783be8187005c074813d1cbe01040a783c51bd2180c32380c3000610d2061c017027a03a472f804101f603d40a783c51bd2180c32380c30686057c0f383311249030e00b813d01d2397c020814f078a37a430186470c0219d406189a914ce16ec00182aa81f7053c1e28de90c06191c300867501862c8455f83c10b76299c4d440f5802e397c02080e9027a053c1e28de90c06191c07c8b0d045203d43058ea304c6148420582a71add03d620382fb05ce1a92074c99d069a267a073c40d022d037e71984871c99032e20083d8807f00fc31e40c5817a09d204cc1a503be0772030c0cb0455014e029831900c2087411085c70b66026414b8295012d026610e800314ed01860958061021e10da030c21d00a6031411081390b9a0a6c14a806106f20e0c00f83b5045e037a030c053149229dc52681b706322a3a029c0991492014c03085fb0442001c2e38297053608742da80e714e62b045538a51152e16640e2824d1229039e5248007052e0a640018a9314e2293453b8225049a16644a440999492298c544821d035e2b3a030c22100c20e1c1174061827204ac1c38099003e17341be8060818b174405cc4f303360a3205bcd5f037e194a03fc101000901ce347822c802300440c5406580560f4c091803680c30ed41274047808e04d423580b902a6146c2e1855d08d6011c09a80b902a6100c03081d100e6146c10a81ec80c3011c09a84a11ac206aa023c46b008e170c0a980b90a360312023c01103ed010e2358dbf0086019414584a7008e160c13e80b701f6018418c807f01e902de0be817f024203a2021cdbf08d602e402180e7002e018418c80f502fa05fc0f0801b042e02dc10683fd0516075409b820481eb04d40fb81d704f60a8a073c46b1b7e03d44668197028d02e62678e1680cb205c18c8dbf08d602e40a9851b00ca0a1c030819714d102e602181d501720184094828701cd002e2b2800b09d907ce019803882ab005c09e8041046e094400b813d046e055432d41f18a7e06c20e6c3c5119d04c609881cc83d70ebc1ec41e9882216e20f1c0471c41073e0e7899904ee23020efc599050a32520eecc8d0b2e323a07fc5b1107e03fa0bcc47502f1076e23b867883a70e9c24a815a83330664111413b8b8204ea0e7c27304e223720e5c96102ab0d0c4ac40d781ae05520a6c0d7039605343fe41cd826e02a400441cb81ae05544364015802a0d8405f415582aa0a720dec23910cd02465b48c73176a024463d41a9837a099a086c3d10351033622c810c80ff01fc06640c1846e0302090c20b024107260978339041a00220dfc69d02d9045608a88d711ba0fb4469405780ae1a820dec245041d042e0858920820731645b4810318f506e60328e1683130254009c003002504560c483f307de2732006c00d022901f603e8c58836736dc0b6416582ca071a0d8c66f0672135416d41ad8a06029c0d64091812231da0d6c00902b619ba0d4c1a906ea090a0d4cb0f076500360d4800c8317002419e407b803600240fa406380c601ea08cc47f146901ee63c811918cd01de00481e9067100b60c58da1005900c617a807700f60b5a016c02d0062110432c41a98202040c5a441898312) (q (ReplayFast.packedGroup 6 0x36002800d06fe371a006c00506de0dfc1c3838500120194009805319de2e3c0068ced19ca33a42ca845d03f50026008801d007e0164164830d062a056c012801f072a0d9c1af80090361007e18680250b920df4083801f0136046403b4059807e0074008836f05920c340838025007200dc026c08900b601aa01fc011061a016200fc0bf00b6024200ec37b002211b4186838b004a03241c28bf1071e019411984f503b6007c08f851d007e056c073866e802311c4032801107160c8418082ff06f60e140588bf10039007e67b8ce905e233fa00ec5270006019a008c065046611c427a832300220e1c0258e0d016a0c0417f82fd01c600741eb811d03b609a200ec36f06fe019433d823309ea0c8c01c823300ca06340ed803f19fe340c5f28cf30aa6007a008c065046613d45f88233009a15ac032867b08e20074052837d06020bfc17e80b10432041c03e876d002101f61c6802b01a6093c08a8cf6803b08cc026856b08e201940298e0d016a088c00e807d061200940ed89cf069e2064038804103de07c203ec321072a0bfc17e80a71b2a359400482d2803b19ec6768ce7171e33bc22e80d5003a03c46728375035a33a417e811480cb0014032823300fa003c01083d1167e000c045407d80ca08cc27980030b7e022c0074065800a0e14189846900ca13340dc4065861601660408e0b066d01465378036800b08cc0024021802626e2002c0050042003a021c1f10081008600182f118bd007e27c84750199003e0018000800b000c62d40018072010c0008c810716003c5da821b003d000602c800f176a00f463c8c4901aa15540008021003a319c5b4823318fa04b461f821518b2014418a8c7a800300f463c800f176a312406a8555040230fc10a8c5900a231ec032800501fa2da418a8001010a31f2032c03d18f2003c5da8c4901aa15540288c7b0bfa1ac40b6859718fe0c4c0428062801f08840328c7f043a3164007821d018a00e402d80a280cb3a8c01e8065062e018a032c03d00c6088401e856b043230fc63c8c8118fa154422c821d06260df42bd810318ee04fc1ce80e8807b010c624803d176a08cc03f8c7c80b30c8c5ee40439d46000463e403d9d4631f41108c8106e60e1c63b8c671892154c1918bdd030e086461f400198ce122c0218bb500c60d7403e8c811892154c01c819717ba000401e8c59005600e401b8d7d00b2023c0e7809702ee0a9c032820904be07dc027408f8b1e02da02cc1e102b2291c02c806a80fb010c5da8c49043600e40cb800117b9010e245806300860e2464040438072319c6248553032e08645ee8c3f044a0acc1b98c76807b04b410a8c3e801f07045b44001987e066c63e8001025a087c64040018156088c61f8225031a003c63c80d50aae092431a86370c2a17f40008178801f316423a8c3f044a023c0c6838518ce116c01082e318da00f40ba81c3008618a40fe824b00fa04440074043804228ca01ec08f0c3618642fe8627016609ac0fe401f9892066c63e819717ba30fc0498c7b0156087c62c81010a56087c62c819717ba312461f82250a4e007c1ef822b055a1f8c04b401f9892007c4b488af1aaa00f200fc21f18b2312400f8273055a22a200fcc7b043e31642cd8c7f0af6007c6aa80431c96037c12d807d04e6250a049c12d190101fe1b7837f070a31dc63d8c8109f228ac35586b10cd617f424f819318e60c345b4406b81da021c04f405d804a00da028c07f0b3206ca023c54f06a209a201ac035068622544cb89d50a16270a01ac87d12fa26cc28589a2803f3a8c27a806b00ba000c05c803518c600e400f804702f6354400b8050806b00e4751801f008e05ec6a8805d006a000c00b855318be01ac028c16b042a23ac028406b803e00e475180f880bb02e40018ea3006a00e400f804702f6017408781b501f21a8202ec0031aa23a5435080930382154c64a4035808e03446aa806b006a05bc07b82d0806b000c01c801f002e02f401a821501de00da01ac03901a2007c04e8d5b00ce017401a409d81a200e400f80dd1ab6019c2a383be80cf093c0334047803e3a8c023867f1c1d011e075801f007209ec70783df0946060c04e401f80723a8c00b84f50176007c1fe821702fe011a00fc0bb021603446aa8d5b015e005c0608ea309ea12c4001854f017200e40358e2f026a007c0bf8349042e320463e855301f6036414f826d0aea28946c0898b07d639ba06cc0d11aaa356c05780170a9e0d2403580f50182000c154864b0bee1b5a05dc0d11aaa356c05780171d4613d425c84b501c2153c05c80ff003e02ec0ce80d8821f2fec2a98bfe81b3000c6408c7d0aa6036205dc3fd0dc202ec0a040ff80060d246408c7d0aa6036413d86e11c9615e206cc0d90006354407f8bf6821703446aa8d5b015e3a8c27a84b90006005c2a780b9099e13340a580d9003e0ff41a4818f190231f45fb855301ff067c07dc60912dd03d62f381a2817303d405c40f980ba0dc40b940f784e60994122897481eb1474296814a81a33a8c06840ef8302018206cc10b1d5a28c2067c2351cad025610a80ac8123188401b406b8a56104424980bd00d60a1c067406b850e02f403580910332385413f8e4b023501ae249846b017a01ac14380d90fc612dc0e3409188220a1c24980430af501ae1438dbf03d1) (ReplayFast.packedGroup 4 0x382c002865517e20092002c4711b3e00cc01382330006006400d8e0b00020f1c1b78385070e0dfc072800b00aa01a402b801f008e018400882151ab6001200fc4f306e205740ab89a1042a0622005c3850042002c1b8801e8067006401b40259c8e008400380f306e214740a2401b803211c400d80251c160cdc19c812f039201d428e81ec80370c2c23883c71c66013c00c801b06de0e141c380ad042a04c47058108803708cc2388003078e000403780ad01b6087410f8215034201e4178803e803311c40018001078e367c11980170066397c022865500a20084719804103de010c1858309009e0c0417f801b0032038c056821f072a0d841278151190e035c644404380e2010a020c01708e2000c0008d9f006601140288021061a013428e8040808b2c142388387070a0dbc6cf8033002e000c00083c704660084719804d03de27c4022808100f60c2c0278095015101166cf84710b9201140e981d9066a012a026c47100660c3402d804d010207b4020403f81062f7a002c097000900f6001835c803f382c0ec401d9d463b02008c2030455002e0bb833700160082006c76d002500260c281050119001e27a89b8800b00241198005070a001c03284f5000600f462f8c4318c6154c0674007800a0e141c3800d010e07cc044805b000d))) (q (ReplayFast.packedGroup 3 0x47400b826902c200e4751802f01da02840248003000a018c01e802b00da06c406583110732087c0ed400f80e21a6c003400b800a3a8c00a4007800e0014751803c800f3a8c003868f000a000c03181eb0045001e751800f000a000c3088e5f002e00a2002c019000a0c3402e8005003a00640018001137200dc6ad8838800b0064238800300020f1c119801b000a002c008837f1c160c2c003805709ea0154034810d006e007c10a806102921b5401a401f813200d2008c00b000a006c00c8003000208cc2b580f3061613d472b400b800a0c2c10d821f000a006470580c70159001600d801908e2000c00083c70466) (q (ReplayFast.packedGroup 2 0xdc0158005007900060018001160a004c01c80071d46074c0038527160a001c006868b1d461592003c0030002001c0028ea3001200f40368b3e801301c40038161000a3a8c01e800f007200bc08e806b01da380400481e3005a01cc00582630186017c04b400980e238bc0048030801701c40058007001e) (ReplayFast.packedGroup 0 0x803b0336))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20973 : (runProg 6 (evenMask 217) (s20973,get4 s20973 0) p20973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s20973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4857,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1260 u26 26),Z6100,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z7418,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3432⟩,⟨⟨Z377,(R Z5044 u76 76),Z377,Z377⟩,⟨(R u90 Z1538 90),(R (R Z6374 u88 88) u104 104),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2633 113),(R (R Z7551 u88 88) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩,⟨⟨Z690,Z5432,Z690,Z690⟩,⟨(R u102 Z1901 102),Z6588,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2946 113),Z7728,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4072 u76 76)⟩,⟨⟨Z951,Z5740,Z951,Z951⟩,⟨(R u106 Z2174 106),(R Z6977 u92 92),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u127 Z3153 127),Z4680⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4908 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6148,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7442,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3542⟩,⟨⟨(R u65 Z447 65),Z5098,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1623,Z6430,Z1623,Z1623⟩,⟨(R u113 Z2727 113),(R Z7638 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3828⟩,⟨⟨(R u15 Z728 15),Z5462,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6664,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u90 Z3004 90),(R Z7800 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4172⟩,⟨⟨(R u22 Z1027 22),Z5826,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2192,Z7028,Z2192,Z2192⟩,Z3200,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4953 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1411,(R Z6268 u104 104),Z1411,Z1411⟩,⟨(R u113 Z2525 113),(R Z7496 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613⟩,⟨⟨(R u15 Z518 15),Z5146,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6490 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z7676 u92 92),Z2806,Z2806⟩,Z3866⟩,⟨⟨(R u79 Z757 79),Z5508,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z2035 36),Z6712,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 Z3057 127),Z4364⟩,⟨⟨(R u22 Z1096 22),Z5860,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2249,(R Z7116 u92 92),Z2249,Z2249⟩,(R u127 Z3253 127),Z4780⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R Z4991 u76 76),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1499,Z6332,Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z7520 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3680⟩,⟨⟨(R u15 Z621 15),Z5218,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1820 36),(R Z6544 u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2872,Z7708,Z2872,Z2872⟩,Z3984⟩,⟨⟨(R u79 Z793 79),Z5647,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2113 106),Z6945,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3111,Z4524⟩,⟨⟨Z1187,Z6044,Z1187,Z1187⟩,⟨Z2342,(R Z7341 u92 92),Z2342,Z2342⟩,(R u63 Z3271 63),Z4830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1267 90),Z6112,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2390,(R Z7429 u92 92),Z2390,Z2390⟩,Z3452⟩,⟨⟨(R u68 Z390 68),(R Z5049 u76 76),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R Z1550 u86 86),(R Z6386 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2645,(R Z7559 u88 88),Z2645,Z2645⟩,Z3762⟩,⟨⟨Z705,Z5442,Z705,Z705⟩,⟨(R u102 Z1955 102),Z6610,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2976,Z7732,Z2976,Z2976⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z967 u81 81),Z5744,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u106 Z2178 106),(R Z6981 u92 92),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3164 127),Z4704⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4915 u76 76),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1366,Z6160,Z1366,Z1366⟩,⟨Z2475,(R Z7454 u104 104),Z2475,Z2475⟩,Z3560⟩,⟨⟨Z455,Z5116,Z455,Z455⟩,⟨Z1630,(R Z6452 u92 92),Z1630,Z1630⟩,⟨(R u113 Z2739 113),(R Z7642 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3832⟩,⟨⟨(R u79 Z744 79),Z5487,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1978,Z6678,Z1978,Z1978⟩,⟨(R u106 Z3008 106),(R Z7827 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4196⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5832,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2214,(R Z7068 u88 88),Z2214,Z2214⟩,Z3211,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4960 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1418 u26 26),Z6286,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2530 113),(R (R (R Z7505 u88 88) u92 92) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3617⟩,⟨⟨(R u79 Z551 79),Z5169,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6508 u104 104),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z2834 127),(R Z7685 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3875⟩,⟨⟨(R u15 Z761 15),Z5597,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,(R Z6894 u104 104),Z2039,Z2039⟩,Z3068,Z4448⟩,⟨⟨Z1151,Z5865,Z1151,Z1151⟩,⟨(R u36 Z2259 36),Z7122,(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u127 Z3257 127),Z4800⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5006 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1504,Z6340,Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R Z7526 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3688⟩,⟨⟨(R u79 Z646 79),Z5244,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1826 36),Z6556,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2881,(R Z7714 u104 104),Z2881,Z2881⟩,Z4003⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5652,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,(R (R Z6952 u88 88) u104 104),Z2125,Z2125⟩,(R (R Z3122 u92 92) u128 128),Z4540⟩,⟨⟨Z1192,Z6058,Z1192,Z1192⟩,⟨Z2347,Z7351,Z2347,Z2347⟩,Z3317,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1280,(R Z6124 u92 92),Z1280,Z1280⟩,⟨(R u102 Z2394 102),Z7434,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3465⟩,⟨⟨(R u1 Z415 1),(R Z5053 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6396 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2678,(R Z7564 u88 88),Z2678,Z2678⟩,Z3767⟩,⟨⟨Z717,Z5451,Z717,Z717⟩,⟨(R u102 Z1960 102),(R Z6632 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7755,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4116 u76 76)⟩,⟨⟨Z977,Z5748,Z977,Z977⟩,⟨(R u106 Z2183 106),Z6987,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3183,Z4720⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4919 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1392 u92 92),(R Z6238 u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2479,Z7474,Z2479,Z2479⟩,Z3578⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5127,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R Z6466 u92 92) u104 104),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨Z2753,(R Z7649 u92 92),Z2753,Z2753⟩,Z3848⟩,⟨⟨(R u79 Z748 79),Z5497,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2001,Z6686,Z2001,Z2001⟩,⟨(R u63 Z3024 63),Z7846,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4244⟩,⟨⟨(R u22 Z1079 22),Z5836,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2236,(R (R Z7083 u88 88) u92 92),Z2236,Z2236⟩,(R Z3224 u128 128),Z4755⟩⟩,⟨⟨⟨Z244,(R Z4965 u76 76),Z244,Z244⟩,⟨Z1470,(R Z6302 u92 92),Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R (R Z7509 u88 88) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3632⟩,⟨⟨(R Z562 u76 76),Z5184,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1783,Z6520,Z1783,Z1783⟩,⟨(R u127 Z2846 127),Z7692,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩,⟨⟨(R u15 Z765 15),Z5604,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z2049 36),(R Z6934 u92 92),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3085,Z4464⟩,⟨⟨(R Z1176 u88 88),Z5870,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2269 106),(R Z7155 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u127 Z3261 127),Z4807⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5010 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1514 22),(R Z6350 u88 88),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7536 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3704⟩,⟨⟨(R u79 Z657 79),Z5265,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1835 36),Z6564,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z7718,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,Z4032⟩,⟨⟨Z935,Z5662,Z935,Z935⟩,⟨(R u106 Z2165 106),(R Z6956 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u63 Z3126 63),Z4548⟩,⟨⟨(R u22 Z1196 22),Z6068,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2358,Z7395,Z2358,Z2358⟩,Z3324,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6132,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7438,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3503⟩,⟨⟨(R u65 Z437 65),Z5062,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6408,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),Z7592,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3794⟩,⟨⟨Z721,Z5458,Z721,Z721⟩,⟨(R u102 Z1970 102),(R Z6648 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u106 Z2997 106),(R Z7781 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4144⟩,⟨⟨(R u68 Z1006 68),Z5752,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2187 106),Z6999,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3196,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R Z4932 u76 76),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100)⟩,⟨Z1401,Z6250,Z1401,Z1401⟩,⟨(R (R Z2505 u104 104) u128 128),Z7485,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3589⟩,⟨⟨(R u106 Z492 106),Z5142,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6480 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2791 102),(R Z7665 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3860⟩,⟨⟨(R u79 Z752 79),Z5504,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2025 u104 104),Z6700,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3049 127),Z4340⟩,⟨⟨(R u22 Z1086 22),Z5855,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2241,(R Z7091 u88 88),Z2241,Z2241⟩,(R Z3229 u128 128),Z4765⟩⟩,⟨⟨⟨Z275,(R Z4987 u76 76),Z275,Z275⟩,⟨Z1494,Z6312,Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R (R Z7515 u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3652⟩,⟨⟨Z588,Z5190,Z588,Z588⟩,⟨(R Z1814 u100 100),Z6530,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2852 127),(R Z7698 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3885⟩,⟨⟨(R u79 Z786 79),Z5628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2107 u42 42),Z6941,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3094,Z4496⟩,⟨⟨(R u22 Z1183 22),Z5942,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7296,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u63 Z3267 63),Z4811⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z5033 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1527 90),(R Z6360 u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2610 49),(R (R Z7547 u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3722⟩,⟨⟨Z669,Z5307,Z669,Z669⟩,⟨(R Z1894 u38 38),(R Z6576 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),Z7724,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4048⟩,⟨⟨Z941,Z5729,Z941,Z941⟩,⟨(R u106 Z2169 106),(R Z6972 u92 92),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3139 63),Z4640⟩,⟨⟨Z1202,Z6088,Z1202,Z1202⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7406 u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3412,Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1262 90),Z6106,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2387 106),(R Z7423 u92 92),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3434⟩,⟨⟨(R Z378 u4 4),(R Z5045 u76 76),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u90 Z1539 90),(R (R Z6376 u88 88) u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2634 113),(R Z7552 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3759⟩,⟨⟨Z691,Z5439,Z691,Z691⟩,⟨(R u102 Z1906 102),Z6592,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),Z7729,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4076 u76 76)⟩,⟨⟨Z952,Z5741,Z952,Z952⟩,⟨(R u106 Z2175 106),(R Z6978 u92 92),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u127 Z3154 127),Z4692⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4909 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6150,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7443,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3553⟩,⟨⟨(R u65 Z449 65),Z5099,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1624,Z6432,Z1624,Z1624⟩,⟨(R u113 Z2731 113),(R Z7639 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3829⟩,⟨⟨(R u15 Z741 15),Z5463,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1975 102),Z6668,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u106 Z3005 106),(R Z7820 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4176⟩,⟨⟨Z1063,Z5827,Z1063,Z1063⟩,⟨Z2203,Z7029,Z2203,Z2203⟩,Z3201,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4954 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,Z6276,Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R (R Z7501 u88 88) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3614⟩,⟨⟨(R u15 Z519 15),Z5147,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6492 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7679 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3868⟩,⟨⟨Z758,Z5587,Z758,Z758⟩,⟨(R u36 Z2036 36),Z6886,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3061 127),Z4368⟩,⟨⟨Z1129,Z5861,Z1129,Z1129⟩,⟨(R u36 Z2250 36),Z7119,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3254 127),Z4781⟩⟩,⟨⟨⟨Z300,(R Z5000 u76 76),Z300,Z300⟩,⟨Z1500,Z6334,Z1500,Z1500⟩,⟨(R u113 Z2568 113),(R Z7521 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3683⟩,⟨⟨(R u15 Z622 15),Z5219,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1821 36),Z6548,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2875,Z7710,Z2875,Z2875⟩,Z3992⟩,⟨⟨(R u79 Z794 79),Z5648,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2115 106),(R (R Z6947 u88 88) u92 92),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R Z3118 u128 128),Z4531⟩,⟨⟨Z1189,(R Z6046 u88 88),Z1189,Z1189⟩,⟨Z2343,Z7348,Z2343,Z2343⟩,(R u63 Z3272 63),Z4834⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1268 90),(R Z6114 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7430 u92 92),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3456⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5050 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1553,(R Z6388 u88 88),Z1553,Z1553⟩,⟨Z2647,(R Z7560 u88 88),Z2647,Z2647⟩,Z3763⟩,⟨⟨Z711,Z5443,Z711,Z711⟩,⟨(R u102 Z1956 102),Z6612,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2986 u42 42),Z7736,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4104 u76 76)⟩,⟨⟨(R Z969 u81 81),Z5745,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u106 Z2179 106),Z6982,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3165 127),Z4708⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4916 u76 76),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1388 u92 92),Z6164,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2476,Z7456,Z2476,Z2476⟩,Z3561⟩,⟨⟨Z459,Z5124,Z459,Z459⟩,⟨Z1631,(R Z6454 u92 92),Z1631,Z1631⟩,⟨(R u113 Z2744 113),(R Z7643 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3842⟩,⟨⟨(R u79 Z745 79),Z5494,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1983,Z6680,Z1983,Z1983⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7830 u104 104),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z4204⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5833,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2217,Z7071,Z2217,Z2217⟩,Z3212,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4962 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,Z6290,Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z7506 u88 88) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3618⟩,⟨⟨(R u79 Z555 79),Z5178,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z6510,Z1765,Z1765⟩,⟨(R u127 Z2837 127),(R Z7687 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3878⟩,⟨⟨(R u15 Z762 15),Z5600,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,Z6917,Z2040,Z2040⟩,Z3071,Z4452⟩,⟨⟨Z1153,Z5867,Z1153,Z1153⟩,⟨(R u36 Z2260 36),Z7124,(R u36 Z2260 36),(R u36 Z2260 36)⟩,(R u127 Z3258 127),Z4801⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z5007 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1508 22),Z6342,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7528 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3697⟩,⟨⟨(R u79 Z647 79),Z5245,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1829 36),Z6558,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2883,(R Z7715 u104 104),Z2883,Z2883⟩,Z4004⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z5659,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2135,(R Z6953 u88 88),Z2135,Z2135⟩,(R (R Z3123 u92 92) u128 128),Z4541⟩,⟨⟨(R u22 Z1193 22),Z6060,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2348,Z7357,Z2348,Z2348⟩,Z3319,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4898,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1287 u81 81),Z6125,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2401,Z7435,Z2401,Z2401⟩,Z3467⟩,⟨⟨(R u1 Z423 1),(R Z5054 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6398 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2684,(R Z7565 u88 88),Z2684,Z2684⟩,Z3769⟩,⟨⟨Z718,Z5452,Z718,Z718⟩,⟨(R u102 Z1967 102),(R Z6636 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7760,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R Z4120 u76 76)⟩,⟨⟨Z979,Z5749,Z979,Z979⟩,⟨(R u106 Z2184 106),Z6989,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3188,Z4724⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4920 u76 76),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1393,Z6242,Z1393,Z1393⟩,⟨(R (R Z2501 u104 104) u128 128),Z7481,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3579⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5136,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1659,(R (R Z6468 u92 92) u104 104),Z1659,Z1659⟩,⟨(R u22 Z2768 22),(R (R Z7653 u92 92) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3849⟩,⟨⟨(R u79 Z749 79),Z5499,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2002,Z6688,Z2002,Z2002⟩,⟨(R u63 Z3025 63),Z7847,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4248⟩,⟨⟨(R u22 Z1080 22),Z5837,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2237,(R Z7084 u88 88),Z2237,Z2237⟩,(R Z3225 u128 128),Z4757⟩⟩,⟨⟨⟨Z247,(R Z4980 u76 76),Z247,Z247⟩,⟨Z1471,Z6306,Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R (R Z7510 u88 88) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3637⟩,⟨⟨Z568,Z5185,Z568,Z568⟩,⟨Z1808,Z6522,Z1808,Z1808⟩,⟨(R u127 Z2847 127),Z7693,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3882⟩,⟨⟨(R u15 Z766 15),Z5605,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2050,Z6935,Z2050,Z2050⟩,Z3086,Z4468⟩,⟨⟨(R Z1177 u88 88),Z5871,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2271 106),(R Z7156 u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R u127 Z3263 127) u128 128),Z4808⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5011 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1515 22),(R (R Z6354 u88 88) u92 92),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2597 49),(R (R Z7539 u88 88) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3706⟩,⟨⟨(R u79 Z658 79),Z5266,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 (R Z1843 u4 4) 36),Z6566,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z7719,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,Z4036⟩,⟨⟨Z937,Z5702,Z937,Z937⟩,⟨(R u106 Z2166 106),(R Z6957 u88 88),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u63 Z3127 63),Z4552⟩,⟨⟨(R u22 Z1197 22),(R Z6076 u104 104),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2364,(R (R Z7399 u88 88) u92 92),Z2364,Z2364⟩,Z3392,Z4847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4902,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6136,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7439,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3505⟩,⟨⟨(R u65 Z440 65),Z5089,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6410,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z7625,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3797⟩,⟨⟨Z722,Z5459,Z722,Z722⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6652 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u90 Z2998 90),Z7788,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4148⟩,⟨⟨(R u82 (R u68 Z1012 68) 82),Z5823,(R u82 (R u68 Z1012 68) 82),(R u82 (R u68 Z1012 68) 82)⟩,⟨(R u106 Z2188 106),(R Z7018 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3197,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R Z4933 u76 76),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100)⟩,⟨Z1402,Z6256,Z1402,Z1402⟩,⟨(R u49 Z2511 49),Z7486,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3591⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5143,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6482 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2793 102),(R (R Z7668 u92 92) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3861⟩,⟨⟨(R u79 Z753 79),Z5505,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2027 u104 104),Z6704,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3050 127),Z4352⟩,⟨⟨(R u22 Z1090 22),Z5857,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2242,(R Z7093 u88 88),Z2242,Z2242⟩,(R u63 Z3233 63),Z4766⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z4988 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1495,Z6326,Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z7517 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3656⟩,⟨⟨(R Z590 u4 4),Z5191,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1815 u100 100),Z6532,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2855,Z7702,Z2855,Z2855⟩,Z3886⟩,⟨⟨(R u79 Z787 79),Z5629,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2108 u42 42),Z6942,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3095,Z4500⟩,⟨⟨(R u22 Z1184 22),Z6030,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2300,Z7302,Z2300,Z2300⟩,(R u63 Z3268 63),Z4812⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5034 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1532 90),(R Z6362 u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2621 113),(R (R Z7548 u88 88) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3724⟩,⟨⟨Z671,Z5310,Z671,Z671⟩,⟨(R Z1896 u38 38),Z6580,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),Z7725,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4052 u76 76)⟩,⟨⟨Z948,Z5730,Z948,Z948⟩,⟨(R u106 Z2170 106),(R Z6974 u92 92),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u63 Z3140 63),Z4644⟩,⟨⟨Z1235,Z6092,Z1235,Z1235⟩,⟨(R u106 Z2380 106),(R Z7408 u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3417,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z1264 90),Z6108,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2388 102),(R Z7424 u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3436⟩,⟨⟨(R Z379 u4 4),(R Z5047 u76 76),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1542,(R Z6378 u88 88),Z1542,Z1542⟩,⟨(R u113 Z2635 113),(R Z7557 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3760⟩,⟨⟨Z694,Z5440,Z694,Z694⟩,⟨(R u102 Z1907 102),Z6596,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2961,Z7730,Z2961,Z2961⟩,(R Z4080 u76 76)⟩,⟨⟨(R Z964 u81 81),Z5742,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u106 Z2176 106),(R Z6979 u92 92),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u127 Z3162 127),Z4696⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4910 u76 76),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1343,Z6152,Z1343,Z1343⟩,⟨Z2454,(R Z7446 u104 104),Z2454,Z2454⟩,Z3555⟩,⟨⟨(R u65 Z450 65),Z5100,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1627,Z6444,Z1627,Z1627⟩,⟨(R u113 Z2732 113),(R Z7640 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3830⟩,⟨⟨(R u79 Z742 79),Z5484,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6672,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u90 Z3006 90),(R Z7824 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4184⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5829,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2204,Z7030,Z2204,Z2204⟩,Z3203,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4955 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1413,Z6282,Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3615⟩,⟨⟨(R u15 Z531 15),Z5167,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,Z6494,Z1712,Z1712⟩,⟨(R u63 Z2815 63),(R Z7680 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3873⟩,⟨⟨(R u15 Z759 15),Z5595,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z2037 36),(R Z6887 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u127 Z3062 127),Z4428⟩,⟨⟨Z1130,Z5863,Z1130,Z1130⟩,⟨(R u36 Z2251 36),Z7120,(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u127 Z3255 127),Z4782⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5001 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1502 22),Z6336,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7522 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3684⟩,⟨⟨(R u15 Z634 15),Z5220,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1823 36),Z6552,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2878,(R Z7712 u104 104),Z2878,Z2878⟩,Z4000⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5650,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2116 106),(R Z6948 u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R (R Z3119 u92 92) u128 128),Z4532⟩,⟨⟨Z1190,Z6052,Z1190,Z1190⟩,⟨Z2344,Z7349,Z2344,Z2344⟩,(R u63 Z3273 63),Z4835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4891,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1271 90),(R Z6116 u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7431 u92 92),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3458⟩,⟨⟨Z406,(R Z5051 u76 76),Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6390 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2664 36),(R Z7562 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3764⟩,⟨⟨Z714,Z5446,Z714,Z714⟩,⟨(R u102 Z1957 102),Z6620,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7737,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R Z4108 u76 76)⟩,⟨⟨Z970,Z5746,Z970,Z970⟩,⟨(R u106 Z2180 106),Z6983,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3166 127),Z4712⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4917 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1389 u92 92),Z6168,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2477,(R Z7471 u104 104),Z2477,Z2477⟩,Z3572⟩,⟨⟨Z460,Z5125,Z460,Z460⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z6456 u92 92),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2745 113),(R (R Z7645 u92 92) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3843⟩,⟨⟨(R u79 Z746 79),Z5495,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,Z6682,Z1989,Z1989⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7834,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z4212⟩,⟨⟨(R Z1075 u81 81),Z5834,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2218,Z7078,Z2218,Z2218⟩,Z3221,Z4751⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4963 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1452,(R Z6294 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R (R Z7507 u88 88) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3619⟩,⟨⟨(R u79 Z556 79),Z5179,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1770 36),Z6514,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2840 127),Z7688,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3879⟩,⟨⟨(R u15 Z763 15),Z5602,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z2047 36),(R Z6932 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3073,Z4456⟩,⟨⟨Z1155,Z5868,Z1155,Z1155⟩,⟨Z2261,Z7126,Z2261,Z2261⟩,(R u127 Z3259 127),Z4802⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5008 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1509 22),Z6346,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2575 113),(R (R Z7532 u88 88) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3701⟩,⟨⟨(R u79 Z648 79),Z5247,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1830 36),Z6560,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7716 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,Z4008⟩,⟨⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u86 86),Z5660,(R (R u82 (R (R Z913 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u86 86)⟩,⟨(R u106 Z2163 106),(R Z6954 u88 88),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3124,Z4543⟩,⟨⟨(R u22 Z1194 22),Z6062,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2351,Z7389,Z2351,Z2351⟩,Z3320,Z4841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4899,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z6126,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7436,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3498⟩,⟨⟨(R u1 Z426 1),(R Z5055 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6400 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2688,(R Z7566 u88 88),Z2688,Z2688⟩,Z3771⟩,⟨⟨Z719,Z5453,Z719,Z719⟩,⟨(R u102 Z1968 102),(R Z6640 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u106 Z2994 106),(R Z7777 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4132⟩,⟨⟨Z988,Z5750,Z988,Z988⟩,⟨(R u106 Z2185 106),Z6990,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3194,Z4728⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),(R Z4924 u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1399,(R Z6246 u92 92),Z1399,Z1399⟩,⟨(R Z2503 u128 128),Z7483,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3581⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5137,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6474 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2782 102),(R Z7655 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3854⟩,⟨⟨(R u79 Z750 79),Z5500,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2015,Z6692,Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z7848,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4320⟩,⟨⟨(R u22 Z1084 22),Z5853,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2238,(R (R Z7088 u88 88) u104 104),Z2238,Z2238⟩,(R Z3226 u128 128),Z4760⟩⟩,⟨⟨⟨(R u22 Z259 22),(R Z4983 u76 76),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1481,Z6308,Z1481,Z1481⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7511 u88 88) u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3639⟩,⟨⟨Z581,Z5187,Z581,Z581⟩,⟨(R Z1812 u100 100),Z6526,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2849 127),Z7694,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3883⟩,⟨⟨(R u15 Z767 15),Z5606,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z6936,Z2083,Z2083⟩,Z3087,Z4472⟩,⟨⟨(R Z1179 u88 88),Z5872,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2274,Z7159,Z2274,Z2274⟩,(R u63 Z3265 63),Z4809⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z5030 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1516,(R (R Z6356 u88 88) u92 92),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z7541 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3716⟩,⟨⟨(R u79 Z659 79),Z5267,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,Z6568,Z1871,Z1871⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z7721,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,Z4040⟩,⟨⟨Z939,Z5707,Z939,Z939⟩,⟨(R u106 Z2167 106),(R Z6958 u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u63 Z3128 63),Z4632⟩,⟨⟨(R u22 Z1198 22),Z6078,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u102 Z2376 102),(R Z7400 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3395,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4903,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z6140,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7440,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3536⟩,⟨⟨(R u65 Z441 65),Z5091,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1606,Z6412,Z1606,Z1606⟩,⟨(R u49 Z2707 49),(R Z7633 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3823⟩,⟨⟨Z723,Z5460,Z723,Z723⟩,⟨(R (R u102 Z1972 102) u104 104),Z6654,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7794,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4160⟩,⟨⟨Z1023,Z5824,Z1023,Z1023⟩,⟨Z2189,(R Z7019 u104 104),Z2189,Z2189⟩,Z3198,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4934 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1403,Z6260,Z1403,Z1403⟩,⟨(R u49 Z2518 49),(R (R Z7489 u88 88) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3595⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z5144,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6484 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2796 102),(R (R Z7670 u92 92) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3863⟩,⟨⟨(R u79 Z754 79),Z5506,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2028 u104 104),Z6708,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3051 127),Z4356⟩,⟨⟨(R u22 Z1091 22),Z5858,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u36 Z2247 36),Z7103,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u63 Z3237 63),Z4769⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z4989 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1496,Z6328,Z1496,Z1496⟩,⟨(R u49 Z2546 49),(R Z7518 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661⟩,⟨⟨Z618,Z5192,Z618,Z618⟩,⟨Z1817,Z6536,Z1817,Z1817⟩,⟨Z2859,Z7703,Z2859,Z2859⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z788 79),Z5630,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2110 106),Z6943,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3096,Z4508⟩,⟨⟨(R u22 Z1185 22),Z6032,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2312,(R (R Z7313 u88 88) u104 104),Z2312,Z2312⟩,(R u63 Z3269 63),Z4826⟩⟩,⟨⟨⟨Z353,(R Z5035 u76 76),Z353,Z353⟩,⟨(R u90 Z1533 90),(R Z6364 u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2623 113),(R (R Z7549 u88 88) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3739⟩,⟨⟨Z688,Z5311,Z688,Z688⟩,⟨(R u102 Z1899 102),Z6582,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2930 49),Z7726,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4056 u76 76)⟩,⟨⟨Z949,Z5731,Z949,Z949⟩,⟨(R u106 Z2171 106),(R (R Z6975 u92 92) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3151 127),Z4648⟩,⟨⟨(R Z1256 u26 26),Z6094,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u106 Z2381 106),(R Z7409 u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3418,Z4855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z1265 90),Z6110,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2389 102),(R (R Z7427 u92 92) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3437⟩,⟨⟨(R u68 Z380 68),(R Z5048 u76 76),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u90 Z1545 90),(R Z6382 u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2636 113),(R Z7558 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3761⟩,⟨⟨Z695,Z5441,Z695,Z695⟩,⟨Z1923,Z6600,Z1923,Z1923⟩,⟨Z2965,Z7731,Z2965,Z2965⟩,(R Z4092 u76 76)⟩,⟨⟨(R Z966 u81 81),Z5743,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u106 Z2177 106),(R Z6980 u92 92),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 Z3163 127),Z4700⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4913 u76 76),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1364,Z6156,Z1364,Z1364⟩,⟨Z2465,Z7451,Z2465,Z2465⟩,Z3559⟩,⟨⟨(R u65 Z452 65),Z5101,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1629,(R Z6450 u92 92),Z1629,Z1629⟩,⟨(R u113 Z2733 113),(R Z7641 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3831⟩,⟨⟨(R u79 Z743 79),Z5486,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z6676,Z1977,Z1977⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7825 u104 104),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z4188⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5830,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2212,Z7034,Z2212,Z2212⟩,Z3208,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4958 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1414,Z6284,Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R (R Z7504 u88 88) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3616⟩,⟨⟨(R u79 Z550 79),Z5168,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6496,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2826 63),(R Z7683 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3874⟩,⟨⟨(R u15 Z760 15),Z5596,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,(R Z6889 u92 92),Z2038,Z2038⟩,(R u127 Z3063 127),Z4440⟩,⟨⟨Z1135,Z5864,Z1135,Z1135⟩,⟨Z2252,(R Z7121 u104 104),Z2252,Z2252⟩,(R u127 Z3256 127),Z4783⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5004 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1503,Z6338,Z1503,Z1503⟩,⟨(R u113 Z2572 113),(R (R Z7524 u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3686⟩,⟨⟨(R u79 Z645 79),Z5236,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1824 36),Z6553,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2880,(R Z7713 u104 104),Z2880,Z2880⟩,Z4001⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5651,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2119 106),(R Z6951 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R (R Z3120 u92 92) u128 128),Z4536⟩,⟨⟨Z1191,(R Z6056 u92 92),Z1191,Z1191⟩,⟨Z2345,Z7350,Z2345,Z2345⟩,(R u63 Z3274 63),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4892,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1274,Z6120,Z1274,Z1274⟩,⟨(R u106 Z2393 106),(R Z7432 u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3460⟩,⟨⟨(R u1 Z414 1),(R Z5052 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6394 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2669,(R Z7563 u88 88),Z2669,Z2669⟩,Z3765⟩,⟨⟨Z715,Z5450,Z715,Z715⟩,⟨(R u102 Z1959 102),Z6624,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7754,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z4112 u76 76)⟩,⟨⟨Z975,Z5747,Z975,Z975⟩,⟨(R u106 Z2182 106),(R Z6985 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3177,Z4716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4918 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1390 u92 92),Z6234,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2478,(R Z7472 u104 104),Z2478,Z2478⟩,Z3575⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5126,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6460 u92 92),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2750,(R Z7647 u92 92),Z2750,Z2750⟩,Z3847⟩,⟨⟨(R u79 Z747 79),Z5496,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1990,Z6684,Z1990,Z1990⟩,⟨Z3018,Z7835,Z3018,Z3018⟩,Z4224⟩,⟨⟨(R u22 Z1078 22),Z5835,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2224,Z7080,Z2224,Z2224⟩,Z3223,Z4753⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4964 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1468,(R Z6296 u88 88),Z1468,Z1468⟩,⟨(R u113 Z2534 113),(R (R Z7508 u88 88) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),Z5181,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1772 36),Z6518,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z2841 127),(R Z7690 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3880⟩,⟨⟨(R u15 Z764 15),Z5603,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z2048 36),Z6933,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3075,Z4460⟩,⟨⟨Z1168,Z5869,Z1168,Z1168⟩,⟨(R u36 Z2262 36),(R Z7154 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u127 Z3260 127),Z4805⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z5009 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1510,Z6348,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7534 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3703⟩,⟨⟨(R u79 Z656 79),Z5264,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1832 36),Z6562,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7717 u104 104),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z4020⟩,⟨⟨Z917,Z5661,Z917,Z917⟩,⟨(R u106 Z2164 106),(R Z6955 u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u63 Z3125 63),Z4544⟩,⟨⟨(R u22 Z1195 22),Z6064,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2352,Z7390,Z2352,Z2352⟩,Z3323,Z4845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4900,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1321 90),Z6128,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7437 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3500⟩,⟨⟨(R u65 Z434 65),(R Z5056 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2691,Z7583,Z2691,Z2691⟩,Z3774⟩,⟨⟨Z720,Z5456,Z720,Z720⟩,⟨(R u102 Z1969 102),(R Z6644 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u90 Z2995 90),(R Z7778 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4140⟩,⟨⟨(R u82 (R u68 Z999 68) 82),Z5751,(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨(R u106 Z2186 106),Z6991,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3195,Z4732⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R Z4926 u76 76),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100)⟩,⟨Z1400,(R Z6248 u92 92),Z1400,Z1400⟩,⟨(R (R Z2504 u104 104) u128 128),Z7484,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3586⟩,⟨⟨(R u90 Z491 90),Z5140,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6476 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2787 102),(R Z7657 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3858⟩,⟨⟨(R u79 Z751 79),Z5503,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),Z6696,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3045 127),Z7852,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4328⟩,⟨⟨(R u22 Z1085 22),Z5854,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2240,(R Z7090 u88 88),Z2240,Z2240⟩,(R Z3227 u128 128),Z4764⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z4986 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1482,Z6310,Z1482,Z1482⟩,⟨(R u49 Z2542 49),(R Z7513 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641⟩,⟨⟨(R Z587 u4 4),Z5188,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R Z1813 u100 100),Z6528,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2850 127),Z7695,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3884⟩,⟨⟨(R u15 Z768 15),Z5607,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2096,(R Z6939 u104 104),Z2096,Z2096⟩,Z3091,Z4492⟩,⟨⟨(R Z1180 u88 88),Z5935,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2280 106),Z7170,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u63 Z3266 63),Z4810⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5032 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1520 22),(R Z6358 u88 88),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2607 49),(R (R Z7546 u88 88) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3719⟩,⟨⟨(R u79 Z660 79),Z5289,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1885,Z6572,Z1885,Z1885⟩,⟨Z2912,Z7723,Z2912,Z2912⟩,Z4044⟩,⟨⟨Z940,Z5728,Z940,Z940⟩,⟨(R u106 Z2168 106),(R Z6971 u92 92),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3137 63),Z4636⟩,⟨⟨Z1200,Z6082,Z1200,Z1200⟩,⟨Z2377,(R (R Z7404 u88 88) u104 104),Z2377,Z2377⟩,Z3397,Z4851⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4906 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z6144 u104 104),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7441,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3538⟩,⟨⟨(R u65 Z446 65),Z5094,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1617,Z6416,Z1617,Z1617⟩,⟨(R u49 Z2719 49),(R (R Z7636 u92 92) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3826⟩,⟨⟨(R u15 Z726 15),Z5461,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6656,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u106 Z3003 106),(R Z7799 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4168⟩,⟨⟨(R u22 Z1025 22),Z5825,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2191,(R Z7020 u104 104),Z2191,Z2191⟩,Z3199,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4935 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1404,(R Z6266 u104 104),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R (R Z7494 u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596⟩,⟨⟨Z512,Z5145,Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6488 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2801 u86 86),(R (R Z7671 u92 92) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3864⟩,⟨⟨(R u79 Z755 79),Z5507,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z6710,Z2029,Z2029⟩,(R u127 Z3056 127),Z4360⟩,⟨⟨(R u22 Z1092 22),Z5859,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2248,(R Z7107 u92 92),Z2248,Z2248⟩,(R u63 Z3247 63),Z4773⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z4990 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1497,Z6330,Z1497,Z1497⟩,⟨(R u49 Z2547 49),(R Z7519 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3665⟩,⟨⟨(R u15 Z619 15),Z5211,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1819 36),Z6540,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2871,(R Z7705 u104 104),Z2871,Z2871⟩,Z3980⟩,⟨⟨(R u79 Z792 79),Z5640,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2112 106),Z6944,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3097,Z4512⟩,⟨⟨(R u22 Z1186 22),Z6038,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2318,(R Z7315 u88 88),Z2318,Z2318⟩,(R u63 Z3270 63),Z4827⟩⟩,⟨⟨⟨(R Z375 u4 4),(R Z5043 u76 76),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1536,(R Z6370 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R (R Z7550 u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩,⟨⟨Z689,Z5431,Z689,Z689⟩,⟨(R u102 Z1900 102),Z6584,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2932 49),Z7727,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4064 u76 76)⟩,⟨⟨Z950,Z5739,Z950,Z950⟩,⟨(R u106 Z2173 106),(R Z6976 u92 92),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u127 Z3152 127),Z4676⟩,⟨⟨(R Z1259 u26 26),Z6098,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2382 102),(R Z7410 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3420,Z4856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20973 ok20973)
