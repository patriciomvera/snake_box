import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s24076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952334995500) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 8855401025763917086774) (lf 55528357437477) (lf 55528357437477)) (node (lf 1108007568553951430) (lf 115459727441956) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 14093889000144529899582)) (node (node (lf 13624254603) (lf 8855139796094808195088) (lf 13624254603) (lf 13624254603)) (node (lf 1351139264859291660) (lf 1004423672578670604) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7852630117) (lf 16375513144) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 12013756563) (lf 7084369463003828371480) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 129757338239032) (lf 35737953443865) (lf 35737953443865)) (lf 7584211023) (lf 3342667)) (node (node (lf 51129237069837) (lf 9150368779262130241576) (lf 51129237069837) (lf 51129237069837)) (node (lf 12175328513094792527882) (lf 8560280116893024223240) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986896951) (lf 92369916026920))) (node (node (node (lf 872488965) (lf 100066497560630) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 981897974504915022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 67626206978123) (lf 9003056033251550101540) (lf 67626206978123) (lf 67626206978123)) (lf 8658067577)) (node (node (lf 9731940491) (lf 1134986279256424464) (lf 9731940491) (lf 9731940491)) (node (lf 63225878437907) (lf 14966620196) (lf 63225878437907) (lf 63225878437907)) (node (lf 16577781927) (lf 129757136912476) (lf 16577781927) (lf 16577781927)) (lf 3309861)) (node (node (lf 85772108734610) (lf 963853888913047576) (lf 85772108734610) (lf 85772108734610)) (node (lf 16845856939) (lf 115461539381328) (lf 16845856939) (lf 16845856939)) (lf 62129722695761) (lf 3375457)) (node (node (lf 270363) (lf 1116985074618368040) (lf 270363) (lf 270363)) (node (lf 129757137682572) (lf 97865930522636) (lf 129757137682572) (lf 129757137682572)) (lf 66528306077753) (lf 1116982327450206224))) (node (node (node (lf 11208351879) (lf 1080969474624847936) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 1135039055815114836) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8389369941) (lf 1098969576328593446) (lf 8389369941) (lf 8389369941)) (lf 1157563659344281792)) (node (node (lf 11745222791) (lf 8855401004873196158992) (lf 11745222791) (lf 11745222791)) (node (lf 12013838485) (lf 12819185706) (lf 12013838485) (lf 12013838485)) (node (lf 16712081641) (lf 9003002008747719229510) (lf 16712081641) (lf 16712081641)) (lf 3162419)) (node (node (lf 1253401) (lf 9297915703657241051164) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 76974940848136) (lf 516143) (lf 516143)) (lf 7986913395) (lf 3178861)) (node (node (lf 1564815) (lf 1135012667535654956) (lf 1564815) (lf 1564815)) (node (lf 7583965201) (lf 8117513225325939146764) (lf 7583965201) (lf 7583965201)) (lf 8255332411) (lf 819744752848519196))) (node (node (node (lf 9731907719) (lf 1135043456478969976) (lf 9731907719) (lf 9731907719)) (node (lf 90068884532267569981440010) (lf 1004418174752014344) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 827459) (lf 8117513241818613563434) (lf 827459) (lf 827459)) (lf 3293449)) (node (node (lf 79724123619464) (lf 7084306412609045069848) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 14094426194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15772246187) (lf 3408193)) (node (node (lf 3959660571) (lf 981870486714220572) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 93467615510536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007157) (lf 3252619)) (node (node (lf 12953329821) (lf 864786791604420654) (lf 12953329821) (lf 12953329821)) (node (lf 6241820755) (lf 127553281785876) (lf 6241820755) (lf 6241820755)) (lf 14020102025499227553884) (lf 92369916166184)))) (node (node (node (node (lf 548869) (lf 837765199141748782) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 9150566947541339553850) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9076798001593970114710) (lf 134151425392676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105567)) (node (node (lf 13624369291) (lf 7600815242275805528080) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 12819005460) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7047274567) (lf 134153707094086) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 1220629) (lf 8855256894083166552088) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 1004418178912763974) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7449731119) (lf 3539279)) (node (node (lf 10478164982626875817996) (lf 9150404808059149271080) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13893197963) (lf 8117234002149041668108) (lf 13893197963) (lf 13893197963)) (lf 16712130791) (lf 734172510832263184))) (node (node (node (lf 2483134469) (lf 1135007172595253302) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8855401038958056620110) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12765696388745191309338) (lf 8707628905994274553894) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8658034801)) (node (node (lf 1171471) (lf 7600923328666862616592) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 105014366961700) (lf 12550856883) (lf 12550856883)) (node (lf 66528037642343) (lf 134156257230956) (lf 66528037642343) (lf 66528037642343)) (lf 3326247)) (node (node (lf 3691192343) (lf 1134990677303263256) (lf 3691192343) (lf 3691192343)) (node (lf 16980123835) (lf 129755190755408) (lf 16980123835) (lf 16980123835)) (lf 13577380161132323242064) (lf 3514795)) (node (node (lf 1319067) (lf 9150566937645734903848) (lf 1319067) (lf 1319067)) (node (lf 12322920481182758551566) (lf 127552744914956) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 136905775554793) (lf 89620398571544))) (node (node (node (lf 1122313) (lf 981897979403911246) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 860264503768612872) (lf 128104447385737) (lf 128104447385737)) (node (lf 12839492372788973043740) (lf 111062083518506) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3219847)) (node (node (lf 1187857) (lf 9150666003643397701648) (lf 1187857) (lf 1187857)) (node (lf 2007205) (lf 1062954526829281322) (lf 2007205) (lf 2007205)) (node (lf 1117024664621465768) (lf 9003002015344788996178) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326259)) (node (node (lf 3825410069) (lf 963856087935975452) (lf 3825410069) (lf 3825410069)) (node (lf 1564847) (lf 6051198663690790535176) (lf 1564847) (lf 1564847)) (lf 8255332403) (lf 3342701)) (node (node (lf 2214830105) (lf 1135020364117164076) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 738671708118220820) (lf 50033618214931) (lf 50033618214931)) (lf 16980599003) (lf 963859940924637212))) (node (node (node (lf 10268844169) (lf 6715299469142098378768) (lf 10268844169) (lf 10268844169)) (node (lf 129205167022219) (lf 1004393985764278284) (lf 129205167022219) (lf 129205167022219)) (node (lf 942187) (lf 111062620389426) (lf 942187) (lf 942187)) (lf 3244301)) (node (node (lf 1204243) (lf 9150341748868272947224) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 15571083368) (lf 135801968418983) (lf 135801968418983)) (lf 68727060930661) (lf 3522881)) (node (node (lf 3959644171) (lf 9298140883638609985564) (lf 3959644171) (lf 3959644171)) (node (lf 13893165191) (lf 9127264264) (lf 13893165191) (lf 13893165191)) (lf 13724918087124272316500) (lf 3219847)) (node (node (lf 864779649611399312) (lf 1080959575597416494) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 64327135158293) (lf 990873288056438804) (lf 64327135158293) (lf 64327135158293)) (lf 16980599021) (lf 1116985077504344104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865988708352046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 963875879145603136) (lf 30239724216359) (lf 30239724216359)) (node (lf 712729) (lf 990882084149461028) (lf 712729) (lf 712729)) (lf 2056415)) (node (node (lf 15944059559947) (lf 9150341744470226436112) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 122605479264276) (lf 131403384971407) (lf 131403384971407)) (node (lf 6912794663) (lf 134153975529546) (lf 6912794663) (lf 6912794663)) (lf 3440927)) (node (node (lf 10182981046451145187346) (lf 864774696976515096) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 67623924949035) (lf 1099000917913403462) (lf 67623924949035) (lf 67623924949035)) (lf 16175194287) (lf 3162451)) (node (node (lf 10537361549) (lf 9150449844055423057960) (lf 10537361549) (lf 10537361549)) (node (lf 1053962173398212746) (lf 738667308461096972) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577880247) (lf 819744752043212816))) (node (node (node (lf 1543577607) (lf 981886984287633466) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 981902372551442516) (lf 57727112241189) (lf 57727112241189)) (node (lf 9224371956933029609626) (lf 111061815083046) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8657969217)) (node (node (lf 3154239495) (lf 7896134284241535614992) (lf 3154239495) (lf 3154239495)) (node (lf 16308986035) (lf 1099000915631702052) (lf 16308986035) (lf 16308986035)) (node (lf 13282196222757368004648) (lf 1044946171204288568) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3375405)) (node (node (lf 10268893319) (lf 9150666008041444212760) (lf 10268893319) (lf 10268893319)) (node (lf 1581213) (lf 1062972121699680338) (lf 1581213) (lf 1581213)) (lf 141303419347177) (lf 3260771)) (node (node (lf 1826977) (lf 95663149137964) (lf 1826977) (lf 1826977)) (node (lf 1071978770998051014) (lf 891789696731381772) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 140754200477940) (lf 864780748853870616))) (node (node (node (lf 79790579942186610048679940) (lf 119857706909780) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 12818907144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 138553297944732) (lf 129753781469226) (lf 138553297944732) (lf 138553297944732)) (lf 3293443)) (node (node (lf 10035172900632860393480) (lf 6715317487938654404632) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1826872) (lf 1499191) (lf 1499191)) (lf 7181262891) (lf 3277113)) (node (node (lf 88520954912905) (lf 783712102706954268) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441222253865320480) (lf 8117233999950018412552) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16443662547) (lf 3482023)) (node (node (lf 2214797329) (lf 138546787287084) (lf 2214797329) (lf 2214797329)) (node (lf 133605361377491) (lf 93468420816916) (lf 133605361377491) (lf 133605361377491)) (lf 16846250203) (lf 1134996726765027356))) (node (node (node (lf 1138699) (lf 684626313834856464) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 105012756152332) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1892515) (lf 134152364916786) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 5570207763) (lf 83568521216024) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220062870) (lf 105015306485810) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13429734148749317144620) (lf 3227975)) (node (node (lf 12550643867) (lf 864783491727196200) (lf 12550643867) (lf 12550643867)) (node (lf 1908935) (lf 120955406614536) (lf 1908935) (lf 1908935)) (lf 16712114419) (lf 3506557)) (node (node (lf 352291) (lf 864791189650931766) (lf 352291) (lf 352291)) (node (lf 64327672045589) (lf 747687703466000420) (lf 64327672045589) (lf 64327672045589)) (lf 16980549869) (lf 102265520603180)))) (node (node (node (node (lf 1204363) (lf 1135002774548742190) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 1135012667535818816) (lf 100616656707719) (lf 100616656707719)) (node (lf 8120868889) (lf 990882084149657636) (lf 8120868889) (lf 8120868889)) (lf 2023615)) (node (node (lf 24740957888517) (lf 927820693310373904) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664227982) (lf 1062972117538930708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15638257831) (lf 15838576720) (lf 15638257831) (lf 15638257831)) (lf 3178789)) (node (node (lf 86321931657363) (lf 927825091759816728) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104751532957843482) (lf 1004423676739420234) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16040911023) (lf 3490139)) (node (node (lf 10537312397) (lf 9150512894450206359592) (lf 10537312397) (lf 10537312397)) (node (lf 14832722061) (lf 93467883945996) (lf 14832722061) (lf 14832722061)) (lf 9150697582724241866934) (lf 89619862028304))) (node (node (node (lf 9597689991) (lf 927847087293972544) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 1080983764853276756) (lf 31338833158153) (lf 31338833158153)) (node (lf 8389369947) (lf 129753513033766) (lf 8389369947) (lf 8389369947)) (lf 17249050817)) (node (node (lf 11745239183) (lf 981863889644453904) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 1004418176765280294) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16175145191) (lf 990907372917112888) (lf 16175145191) (lf 16175145191)) (lf 3408175)) (node (node (lf 14429642899) (lf 7084306414808068325404) (lf 14429642899) (lf 14429642899)) (node (lf 138551351525532) (lf 1099000919389798492) (lf 138551351525532) (lf 138551351525532)) (lf 140753663541484) (lf 3211625)) (node (node (lf 1826971) (lf 927847081589604396) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 1044912086343680012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056315) (lf 1116982327987077144))) (node (node (node (lf 9740061028098951421958) (lf 1117010366271782998) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32438747504683) (lf 891817738707189768) (lf 32438747504683) (lf 32438747504683)) (node (lf 761937) (lf 990885382684344362) (lf 761937) (lf 761937)) (lf 3178761)) (node (node (lf 79724190736521) (lf 8043483061248158040088) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 14966931530) (lf 30239992635415) (lf 30239992635415)) (lf 15906726059) (lf 3506491)) (node (node (lf 84122707067016) (lf 8043708243428550230044) (lf 84122707067016) (lf 84122707067016)) (node (lf 614467) (lf 738665111048454152) (lf 614467) (lf 614467)) (lf 16846315731) (lf 3195253)) (node (node (lf 270353) (lf 1117024657037197356) (lf 270353) (lf 270353)) (node (lf 119861130453138) (lf 108861583835156) (lf 119861130453138) (lf 119861130453138)) (lf 68727732019293) (lf 783718705078321192))) (node (node (node (lf 5033517067) (lf 9297843639466133225488) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 1004413776973873164) (lf 59926403964941) (lf 59926403964941)) (node (lf 133056612319394) (lf 14093533240) (lf 133056612319394) (lf 133056612319394)) (lf 3195157)) (node (node (lf 12013707411) (lf 1116976278525018136) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 1099000916571226162) (lf 66524816023607) (lf 66524816023607)) (lf 16980484331) (lf 3195211)) (node (node (lf 12550627467) (lf 1080956277062205480) (lf 12550627467) (lf 12550627467)) (node (lf 15570878600) (lf 74772159856648) (lf 15570878600) (lf 15570878600)) (lf 2023543) (lf 3473791)) (node (node (lf 1400995) (lf 9150512902146787754038) (lf 1400995) (lf 1400995)) (node (lf 7986667591) (lf 11006312484) (lf 7986667591) (lf 7986667591)) (lf 1056891) (lf 113260637044780))))) (node (node (node (node (node (lf 90117) (lf 136350381572140) (lf 90117) (lf 90117)) (node (lf 10773096719422698307588) (lf 9150666024534118629430) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 999917328870719638) (lf 120957285662756) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105595)) (node (node (lf 11476787339) (lf 9150287701274697891856) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 1062972117002059788) (lf 1433647) (lf 1433647)) (node (lf 7315693605) (lf 13288210502) (lf 7315693605) (lf 7315693605)) (lf 3375389)) (node (node (lf 14161240211) (lf 7600878297068635340824) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 909835989198389318) (lf 66524816023593) (lf 66524816023593)) (lf 7584210991) (lf 3359055)) (node (node (lf 51129237020685) (lf 7084369471799921393704) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 9003001974662858768392) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986798647) (lf 10939293740))) (node (node (node (lf 1409359877) (lf 963870386754863158) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 1080977167783460942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51133398212635) (lf 93469628776486) (lf 51133398212635) (lf 51133398212635)) (lf 8658067569)) (node (node (lf 10537246859) (lf 783705505637187600) (lf 10537246859) (lf 10537246859)) (node (lf 11289668611578869858322) (lf 860285396368900132) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15503777959) (lf 134155183489116) (lf 15503777959) (lf 15503777959)) (lf 3326245)) (node (node (lf 1237015) (lf 981868287690965016) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 122609640030288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 111225898279995991999184976) (lf 3408225)) (node (node (lf 221199) (lf 1134999473396285480) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 9395699724) (lf 1695823) (lf 1695823)) (lf 8121131065) (lf 1134996725959720976))) (node (node (node (lf 11208417415) (lf 1116998271643877440) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 1135043453861691476) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241820701) (lf 97867943788586) (lf 6241820701) (lf 6241820701)) (lf 3162371)) (node (node (lf 13892706439) (lf 9150548910053085855760) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 14966669354) (lf 16443138213) (lf 16443138213)) (node (lf 136905372803241) (lf 9003002010946742485066) (lf 136905372803241) (lf 136905372803241)) (lf 3227955)) (node (node (lf 13745439023113) (lf 864776894657429532) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 630578718380752904) (lf 1581247) (lf 1581247)) (lf 7852679251) (lf 3195245)) (node (node (lf 1826959) (lf 113255335444524) (lf 1826959) (lf 1826959)) (node (lf 1513271052884099088) (lf 9003001976861882023948) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8255135803) (lf 837759151358033948))) (node (node (node (lf 92919001325703) (lf 6198790635077291409424) (lf 92919001325703) (lf 92919001325703)) (node (lf 102816082649227) (lf 1004423672310235144) (lf 102816082649227) (lf 102816082649227)) (node (lf 827427) (lf 9003001993354556440618) (lf 827427) (lf 827427)) (lf 3326217)) (node (node (lf 87970662170764) (lf 756688305919426584) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407757334) (lf 14966997074) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9224444023324234301610) (lf 3440961)) (node (node (lf 6107144219) (lf 1080949679992766492) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504384708614) (lf 765686708812726280) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68727597867093) (lf 3424633)) (node (node (lf 10805780625) (lf 927837186387722286) (lf 10805780625) (lf 10805780625)) (node (lf 7852433491) (lf 129752305074196) (lf 7852433491) (lf 7852433491)) (lf 14020088513050675347548) (lf 963862690173468712)))) (node (node (node (node (lf 90119) (lf 864786796906020910) (lf 90119) (lf 90119)) (node (lf 10773348923200854310916) (lf 927847081992372288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 712789) (lf 891802890870915108) (lf 712789) (lf 712789)) (lf 2105535)) (node (node (lf 13624500363) (lf 756683907872915472) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 14966489108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047274535) (lf 13556645962) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 15944596496403) (lf 9150404799263056248856) (lf 15944596496403) (lf 15944596496403)) (node (lf 11511308769138242289688) (lf 1004423676470984774) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16175194347) (lf 3211601)) (node (node (lf 10478164980977407000588) (lf 9150422822457658785832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15772377291) (lf 6272631652368769122316) (lf 15772377291) (lf 15772377291)) (lf 16712130775) (lf 756694357259911184))) (node (node (node (lf 2483200005) (lf 864793393975787578) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 9150548944137946316878) (lf 1384489) (lf 1384489)) (node (lf 9224371956933029675210) (lf 97867675353126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056889)) (node (node (lf 3154255887) (lf 8855301925681393827856) (lf 3154255887) (lf 3154255887)) (node (lf 12282388627) (lf 945860936114782244) (lf 12282388627) (lf 12282388627)) (node (lf 66528037642281) (lf 990900775847247928) (lf 66528037642281) (lf 66528037642281)) (lf 3424553)) (node (node (lf 5838675991) (lf 8855401009271242670104) (lf 5838675991) (lf 5838675991)) (node (lf 1532061) (lf 129757338239056) (lf 1532061) (lf 1532061)) (lf 13577380161132323209296) (lf 3539297)) (node (node (lf 1319063) (lf 9150666016837537234984) (lf 1319063) (lf 1319063)) (node (lf 12322920481182758518798) (lf 129751768203276) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 141303956283625) (lf 83567380365336))) (node (node (node (lf 13745036271623) (lf 1080977171206242382) (lf 13745036271623) (lf 13745036271623)) (node (lf 92919873962120) (lf 860268901815189512) (lf 92919873962120) (lf 92919873962120)) (node (lf 16980353243) (lf 11409162282) (lf 16980353243) (lf 16980353243)) (lf 3227907)) (node (node (lf 9346855575561) (lf 9298239956233342550032) (lf 9346855575561) (lf 9346855575561)) (node (lf 2007189) (lf 1062972119015325738) (lf 2007189) (lf 2007189)) (node (lf 1925227) (lf 9003056064037875679324) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 3825410057) (lf 1080949679992438812) (lf 3825410057) (lf 3825410057)) (node (lf 1581121) (lf 6272559592575707807752) (lf 1581121) (lf 1581121)) (lf 7718199347) (lf 3285391)) (node (node (lf 2214830097) (lf 117653516222508) (lf 2214830097) (lf 2214830097)) (node (lf 63227757748243) (lf 7748371182666264117268) (lf 63227757748243) (lf 63227757748243)) (lf 16980598971) (lf 981874339434151964))) (node (node (node (lf 11342585993) (lf 6862873421732043227152) (lf 11342585993) (lf 11342585993)) (node (lf 837765199679471754) (lf 860280996711710732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 106994141370981130044981282) (lf 11946033202) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 1543675923) (lf 9297915701458217795608) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 15839256684) (lf 855784546461073558) (lf 855784546461073558)) (lf 68727060930605) (lf 3547567)) (node (node (lf 6107389979) (lf 9298275991627431346204) (lf 6107389979) (lf 6107389979)) (node (lf 15503909063) (lf 108860778528776) (lf 15503909063) (lf 15503909063)) (lf 13724936101522781798484) (lf 3375485)) (node (node (lf 1335331) (lf 1116988373153251374) (lf 1335331) (lf 1335331)) (node (lf 7852499029) (lf 8117513229723985657876) (lf 7852499029) (lf 7852499029)) (lf 16980599005) (lf 1134999476013858856)))) (node (node (node (node (lf 1138823) (lf 981880387217866798) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 981890277923520576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8120885273) (lf 1044925280483213348) (lf 8120885273) (lf 8120885273)) (lf 2056383)) (node (node (lf 15944059559941) (lf 783705503087034384) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780147877691534) (lf 1004418175557320724) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040927463) (lf 14093533264) (lf 16040927463) (lf 16040927463)) (lf 3473695)) (node (node (lf 10182981044251920580612) (lf 7896071238244798824472) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11584834533905444192282) (lf 111063492853834) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16040943823) (lf 3277139)) (node (node (lf 14832345243) (lf 9298023796645367906344) (lf 14832345243) (lf 14832345243)) (node (lf 1810635) (lf 6272640659568023879692) (lf 1810635) (lf 1810635)) (lf 16577781975) (lf 837759150552727568))) (node (node (node (lf 2617319431) (lf 1080966176089964602) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1080981565829988436) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224371956382669815962) (lf 11140726822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056833)) (node (node (lf 5301985295) (lf 9150512881256066826256) (lf 5301985295) (lf 5301985295)) (node (lf 16308920467) (lf 12819152934) (lf 16308920467) (lf 16308920467)) (node (lf 13282196226605860044840) (lf 1062960569982206008) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3391789)) (node (node (lf 12282175639) (lf 9298239960631389061144) (lf 12282175639) (lf 12282175639)) (node (lf 2072769) (lf 1098993770618060882) (lf 2072769) (lf 2072769)) (lf 1153054011731837160) (lf 3309923)) (node (node (lf 1269911) (lf 864791188308672556) (lf 1269911) (lf 1269911)) (node (lf 999912930287337614) (lf 909804095509299212) (lf 999912930287337614) (lf 999912930287337614)) (lf 136905708437736) (lf 89620398899224))) (node (node (node (lf 9739988966106397196292) (lf 131948912214051) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554691580040) (lf 14966390792) (lf 127554691580040) (lf 127554691580040)) (node (lf 1827035) (lf 134151828045866) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 10035389081661512728588) (lf 6862891440528599253016) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339772796967) (lf 13289119814) (lf 31339772796967) (lf 31339772796967)) (lf 16040960235) (lf 3359035)) (node (node (lf 720660063086346376) (lf 9150404801462079504412) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17248559265) (lf 8707529810309797806088) (lf 17248559265) (lf 17248559265)) (lf 16443662515) (lf 3506545)) (node (node (lf 4362346521) (lf 1080981565829988396) (lf 4362346521) (lf 4362346521)) (node (lf 120410953375891) (lf 8117333085738890510356) (lf 120410953375891) (lf 120410953375891)) (lf 16846250171) (lf 92361929850915))) (node (node (node (lf 2885787659) (lf 7895891089861657165840) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 891817738975625228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1990891) (lf 13288128568) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 5570453523) (lf 963853888912719896) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 122607492530226) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13429788191944845590572) (lf 3293511)) (node (node (lf 14698127515) (lf 927833887449907240) (lf 14698127515) (lf 14698127515)) (node (lf 1630345) (lf 127552476479496) (lf 1630345) (lf 1630345)) (lf 16980549875) (lf 3539325)) (node (node (lf 417827) (lf 8855301946572114755638) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 93469494558756) (lf 1761367) (lf 1761367)) (lf 16980549853) (lf 105557411594275)))) (node (node (node (node (lf 1335435) (lf 837769597188259894) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 9150666030031676768320) (lf 127005875314855) (lf 127005875314855)) (node (lf 991257) (lf 8117513238520078680100) (lf 991257) (lf 991257)) (lf 1958111)) (node (node (lf 9887652990688889487364) (lf 79170474704912) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 1099000914557960212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040911047) (lf 16375513168) (lf 16040911047) (lf 16040911047)) (lf 3195173)) (node (node (lf 10268876947) (lf 7896134288639582126104) (lf 10268876947) (lf 10268876947)) (node (lf 12550824107) (lf 1062960575552520266) (lf 12550824107) (lf 12550824107)) (lf 16040714415) (lf 3178845)) (node (node (lf 14832345237) (lf 963862685006069800) (lf 14832345237) (lf 14832345237)) (node (lf 1941725) (lf 6567806579146423091212) (lf 1941725) (lf 1941725)) (lf 2039929) (lf 963859940119330832))) (node (node (node (lf 10134560903) (lf 105564055699520) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 1117012562409111636) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241869853) (lf 134151559610406) (lf 6241869853) (lf 6241869853)) (lf 17249018097)) (node (node (lf 13892722831) (lf 1080943082922999824) (lf 13892722831) (lf 13892722831)) (node (lf 1466533) (lf 1004423674323501094) (lf 1466533) (lf 1466533)) (node (lf 16712016103) (lf 1044956066809086008) (lf 16712016103) (lf 16712016103)) (lf 3457327)) (node (node (lf 12282159239) (lf 756690504942682140) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 1062977068226936936) (lf 532543) (lf 532543)) (lf 140753663541480) (lf 3228009)) (node (node (lf 1237135) (lf 105558753935404) (lf 1237135) (lf 1237135)) (node (lf 7583965263) (lf 1062926485121597452) (lf 7583965263) (lf 7583965263)) (lf 8389615707) (lf 756694358065217564))) (node (node (node (lf 9740061028098951421956) (lf 1080983768276009050) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 58827831894059) (lf 909832137216704520) (lf 58827831894059) (lf 58827831894059)) (node (lf 1585337443753263136) (lf 1062942977796014122) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3211529)) (node (node (lf 88520417976457) (lf 9150287705672744402968) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633258023) (lf 655423) (lf 65424633258023) (lf 65424633258023)) (lf 16040943819) (lf 3522875)) (node (node (lf 87971199107208) (lf 8855364982673246896156) (lf 87971199107208) (lf 87971199107208)) (node (lf 680003) (lf 8117306057544056471560) (lf 680003) (lf 680003)) (lf 16846315699) (lf 3277173)) (node (node (lf 532513) (lf 1135039055815114796) (lf 532513) (lf 532513)) (node (lf 133055269986450) (lf 111060607123476) (lf 133055269986450) (lf 133055269986450)) (lf 68727329366109) (lf 819747502097350696))) (node (node (node (lf 9597722763) (lf 6198808649475800924176) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 105012756348940) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315726437) (lf 14764703800) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 14161191059) (lf 1134990677302935576) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 122608834625592) (lf 31339772715033) (lf 31339772715033)) (lf 16980517101) (lf 3244363)) (node (node (lf 14698111115) (lf 1116985074618040360) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 990866690986672136) (lf 1663051) (lf 1663051)) (lf 8121147507) (lf 3506559)) (node (node (lf 1466531) (lf 963870381587464246) (lf 1466531) (lf 1466531)) (node (lf 5839052823) (lf 108862657576996) (lf 5839052823) (lf 5839052823)) (lf 1056879) (lf 10939433004))))) (node (node (node (node (node (lf 155653) (lf 138549404860460) (lf 155653) (lf 155653)) (node (lf 10773348923201055662114) (lf 963872580610719802) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1108007568553951382) (lf 127554355527716) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105591)) (node (node (lf 13624270987) (lf 756683905188560912) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 1099000914021089292) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852564517) (lf 127556637229126) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 14161436819) (lf 819738700702728216) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 108864469598278) (lf 66524816023577) (lf 66524816023577)) (lf 7449960495) (lf 3457359)) (node (node (lf 10477894764999764770828) (lf 819747496795750440) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14698537163) (lf 81373255860236) (lf 14698537163) (lf 14698537163)) (lf 7986667575) (lf 119857706909763))) (node (node (node (lf 2483101701) (lf 981884785264377910) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1117005965339295822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12765561280206010400794) (lf 6567806593440074252326) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1056893)) (node (node (lf 10537279629) (lf 7084369458605781860368) (lf 10537279629) (lf 10537279629)) (node (lf 11289920813158002606098) (lf 105014366765092) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076870068535266164902) (lf 129757942218856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407)) (node (node (lf 1677910035) (lf 1080947480969510936) (lf 1677910035) (lf 1677910035)) (node (lf 1581243) (lf 120959097602128) (lf 1581243) (lf 1581243)) (lf 13577380161132323242088) (lf 3473761)) (node (node (lf 516111) (lf 8855401018067335692328) (lf 516111) (lf 516111)) (node (lf 44535523139655) (lf 9395896332) (lf 44535523139655) (lf 44535523139655)) (lf 8121032761) (lf 756694357796782104))) (node (node (node (lf 13356032135) (lf 1135012670153392192) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 9150666042126304673878) (lf 128104447402149) (lf 128104447402149)) (node (lf 8389369885) (lf 11408965674) (lf 8389369885) (lf 8389369885)) (lf 3187075)) (node (node (lf 13892968591) (lf 9298122862643030704144) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 891817740988891178) (lf 16443138197) (lf 16443138197)) (node (lf 16175145129) (lf 1062970465587003472) (lf 16175145129) (lf 16175145129)) (lf 3277107)) (node (node (lf 31337759285257) (lf 927827290380140572) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 630578719991365640) (lf 1564859) (lf 1564859)) (lf 7852679219) (lf 3244397)) (node (node (lf 8191210140627507527822) (lf 1080977167783411756) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 90169885884436) (lf 1728595) (lf 1728595)) (lf 16980599027) (lf 864780749122306076))) (node (node (node (lf 10268778631) (lf 684626311150501904) (lf 10268778631) (lf 10268778631)) (node (lf 129205167055019) (lf 1062954524547579912) (lf 129205167055019) (lf 129205167055019)) (node (lf 876647) (lf 11945836594) (lf 876647) (lf 876647)) (lf 3178765)) (node (node (lf 87970662170760) (lf 7895963151853741735960) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730988573316399126) (lf 14967079004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1941613) (lf 3473729)) (node (node (lf 3959644179) (lf 1116978477548601372) (lf 3959644179) (lf 3959644179)) (node (lf 14430101703) (lf 8117333079141820743688) (lf 14430101703) (lf 14430101703)) (lf 13724936103172250681444) (lf 3449251)) (node (node (lf 12953329817) (lf 963865983540953134) (lf 12953329817) (lf 12953329817)) (node (lf 5704933397) (lf 134150351650836) (lf 5704933397) (lf 5704933397)) (lf 14020102025498824900700) (lf 981877088682983464)))) (node (node (node (node (lf 155655) (lf 927837191689322542) (lf 155655) (lf 155655)) (node (lf 11275640994) (lf 8855365002464456196160) (lf 11275640994) (lf 11275640994)) (node (lf 8120885333) (lf 909817289648832548) (lf 8120885333) (lf 8120885333)) (lf 2056439)) (node (node (lf 7453250302387237781643) (lf 7895963147455695224848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 105013293023252) (lf 96218744414351) (lf 96218744414351)) (node (lf 7986798663) (lf 127556905664586) (lf 7986798663) (lf 7986798663)) (lf 3359007)) (node (node (lf 46731190542357) (lf 837753099212242968) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1062958376529264710) (lf 1531963) (lf 1531963)) (lf 16175194343) (lf 3244369)) (node (node (lf 10478164982626875768844) (lf 864783493069537320) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14698504331) (lf 90169349013516) (lf 14698504331) (lf 14698504331)) (lf 16712130743) (lf 89619861700624))) (node (node (node (lf 1105927) (lf 927843788759089210) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 9150666037728258162766) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191345281055680184474) (lf 11140530214) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658034753)) (node (node (lf 5301739535) (lf 9150449830861283524624) (lf 5301739535) (lf 5301739535)) (node (lf 16308953267) (lf 1004418176631062564) (lf 16308953267) (lf 16308953267)) (node (lf 13282196226605860044900) (lf 1044943972181000248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162411)) (node (node (lf 5838921751) (lf 9150548914451132366872) (lf 5838921751) (lf 5838921751)) (node (lf 2072763) (lf 134155384815696) (lf 2072763) (lf 2072763)) (lf 13577380161132188991568) (lf 3162467)) (node (node (lf 1319055) (lf 9298239969427482083368) (lf 1319055) (lf 1319055)) (node (lf 113813078204559) (lf 134149814779916) (lf 113813078204559) (lf 113813078204559)) (lf 1153058410315284712) (lf 783715955561054232))) (node (node (node (lf 13745036271621) (lf 1135020366734786638) (lf 13745036271621) (lf 13745036271621)) (node (lf 127554691580068) (lf 860277697908342792) (lf 127554691580068) (lf 127554691580068)) (node (lf 14832853149) (lf 120957688315946) (lf 14832853149) (lf 14832853149)) (lf 3260675)) (node (node (lf 44531361898509) (lf 702645107706527768) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443023509) (lf 12819251250) (lf 16443023509) (lf 16443023509)) (lf 7315742795) (lf 3178809)) (node (node (lf 84626873552489231146975240) (lf 1116978477548273692) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1441187619047669792) (lf 81372987424776) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16577896691) (lf 3375473)) (node (node (lf 4362346525) (lf 131948912214060) (lf 4362346525) (lf 4362346525)) (node (lf 102158438002440724053245970) (lf 8117306064141126238228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315739) (lf 1080953531236483100))) (node (node (node (lf 11342651529) (lf 7084234350616960499728) (lf 11342651529) (lf 11342651529)) (node (lf 1053944579064422562) (lf 12818939916) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1925351) (lf 127555295051826) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 1812111379) (lf 819738698689380376) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 15839518828) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 68726792429613) (lf 3162439)) (node (node (lf 10537361555) (lf 783718697226567720) (lf 10537361555) (lf 10537361555)) (node (lf 14430036103) (lf 111059801817096) (lf 14430036103) (lf 14430036103)) (lf 13724936103172250566740) (lf 3391869)) (node (node (lf 303139) (lf 1135002771931168814) (lf 303139) (lf 303139)) (node (lf 6241820693) (lf 6272640672762163413028) (lf 6241820693) (lf 6241820693)) (lf 141304224719085) (lf 95668450738220)))) (node (node (node (node (lf 1204359) (lf 1080959579020197934) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1080969471202066496) (lf 100617059377319) (lf 100617059377319)) (node (lf 991317) (lf 1062939679261130788) (lf 991317) (lf 991317)) (lf 2023663)) (node (node (lf 24740152582149) (lf 819734300642869264) (lf 24740152582149) (lf 24740152582149)) (node (lf 1071961176664260774) (lf 1004423673115541524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577798375) (lf 14764703824) (lf 16577798375) (lf 16577798375)) (lf 3490079)) (node (node (lf 10182981046450943836164) (lf 8855301930079440338968) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 122609103142986) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16040943791) (lf 3359067)) (node (node (lf 88521223348365) (lf 927833887852838952) (lf 88521223348365) (lf 88521223348365)) (node (lf 1941707) (lf 91268860657676) (lf 1941707) (lf 1941707)) (lf 16577781943) (lf 864780748316999696))) (node (node (node (lf 4764803079) (lf 1116994973108994106) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 1117010363385823316) (lf 57728185999399) (lf 57728185999399)) (node (lf 1810525) (lf 120957419880486) (lf 1810525) (lf 1810525)) (lf 17249050873)) (node (node (lf 9731956875) (lf 9298086833846011674640) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 14966636582) (lf 102816619585683) (lf 102816619585683)) (node (lf 13282196226605860028456) (lf 1098989367538040888) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3457325)) (node (node (lf 14429659287) (lf 9298275989428408090648) (lf 14429659287) (lf 14429659287)) (node (lf 16980123805) (lf 1099000918718709842) (lf 16980123805) (lf 16980123805)) (lf 1153054011731837160) (lf 3342691)) (node (node (lf 1269903) (lf 1080963973643681836) (lf 1269903) (lf 1269903)) (node (lf 1071978770998050958) (lf 945832893065134092) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 140754200477928) (lf 963859940656201752))) (node (node (node (lf 9740061023700435124228) (lf 131952334995540) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127554691563656) (lf 860285394489851912) (lf 127554691563656) (lf 127554691563656)) (node (lf 1827031) (lf 801734195918815274) (lf 1827031) (lf 1827031)) (lf 3326211)) (node (node (lf 10035389081661512728584) (lf 7084252369413516525592) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796951) (lf 14966898758) (lf 31339772796951) (lf 31339772796951)) (lf 16846266603) (lf 3391803)) (node (node (lf 720660063086346376) (lf 864776895999770652) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140750441922720) (lf 90169080578056) (lf 140750441922720) (lf 140750441922720)) (lf 16577880275) (lf 3539313)) (node (node (lf 270361) (lf 1117010363385823276) (lf 270361) (lf 270361)) (node (lf 133605092909203) (lf 97866467393556) (lf 133605092909203) (lf 133605092909203)) (lf 16846119099) (lf 92369915838504))) (node (node (node (lf 5033271307) (lf 8855121781696298680336) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 1004411577950584844) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925283) (lf 13556596792) (lf 1925283) (lf 1925283)) (lf 3522833)) (node (node (lf 10134659219) (lf 981868287690637336) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 1004418177570586674) (lf 35737953558569) (lf 35737953558569)) (lf 139104396091627) (lf 3342663)) (node (node (lf 12550627475) (lf 92364614238248) (lf 12550627475) (lf 12550627475)) (node (lf 15637995657) (lf 129751499767816) (lf 15637995657) (lf 15637995657)) (lf 16980582645) (lf 3359103)) (node (node (lf 1351843) (lf 9150449851752004452406) (lf 1351843) (lf 1351843)) (node (lf 5839151175) (lf 765702100364902436) (lf 5839151175) (lf 5839151175)) (lf 16980484317) (lf 105564055535660)))) (node (node (node (node (lf 1335443) (lf 864791194952532022) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 9298239982621621616704) (lf 100617059360903) (lf 100617059360903)) (node (lf 1794139) (lf 8560280132286187012132) (lf 1794139) (lf 1794139)) (lf 1958079)) (node (node (lf 9887652997285959254020) (lf 1080943082922672144) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 1004393987374891044) (lf 1466419) (lf 1466419)) (node (lf 16040911015) (lf 129756465823826) (lf 16040911015) (lf 16040911015)) (lf 3227941)) (node (node (lf 10537312403) (lf 8855364980474223640600) (lf 10537312403) (lf 10537312403)) (node (lf 12550824091) (lf 1062972121162809418) (lf 12550824091) (lf 12550824091)) (lf 8855513644349823500462) (lf 3277149)) (node (node (lf 14832345229) (lf 981877083783987240) (lf 14832345229) (lf 14832345229)) (node (lf 1810573) (lf 765688906225369100) (lf 1810573) (lf 1810573)) (lf 8121147497) (lf 981874338628845584))) (node (node (node (lf 11208302727) (lf 963875884313002048) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 1135026961187029076) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133398294557) (lf 990883183661088806) (lf 51133398294557) (lf 51133398294557)) (lf 17249018049)) (node (node (lf 11745222795) (lf 1116971880478834704) (lf 11745222795) (lf 11745222795)) (node (lf 1466517) (lf 1062972118746890278) (lf 1466517) (lf 1466517)) (node (lf 136904835915945) (lf 1062970465587003448) (lf 136904835915945) (lf 136904835915945)) (lf 3506479)) (node (node (lf 14429642887) (lf 8855193845887406506012) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 1099008066416705644) (lf 516155) (lf 516155)) (lf 140753663525096) (lf 3309929)) (node (node (lf 1564823) (lf 1080969471201902636) (lf 1564823) (lf 1564823)) (node (lf 5436465169) (lf 1098955282677432332) (lf 5436465169) (lf 5436465169)) (lf 8389615675) (lf 89620667007004))) (node (node (node (lf 84122371432583) (lf 1135026963804553306) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 105012487913480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 843877) (lf 1098971775351849002) (lf 843877) (lf 843877)) (lf 3227913)) (node (node (lf 720655664502898824) (lf 756688303235072024) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424633258007) (lf 1564752) (lf 65424633258007) (lf 65424633258007)) (lf 16040943787) (lf 3350935)) (node (node (lf 87971199090824) (lf 9150512887853136592924) (lf 87971199090824) (lf 87971199090824)) (node (lf 1630279) (lf 91268592222216) (lf 1630279) (lf 1630279)) (lf 16309182643) (lf 3309941)) (node (node (lf 10805813401) (lf 819750795330633774) (lf 10805813401) (lf 10805813401)) (node (lf 133055538421906) (lf 9932767252) (lf 133055538421906) (lf 133055538421906)) (lf 14020102025499227619436) (lf 837761900606865448))) (node (node (node (lf 10403029131) (lf 702640709660016656) (lf 10403029131) (lf 10403029131)) (node (lf 1351104630041640972) (lf 122604942393356) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7852597349) (lf 15570108472) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 12013723795) (lf 783709903683698712) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 122609103093816) (lf 66524279136297) (lf 66524279136297)) (lf 138554573168874) (lf 3260747)) (node (node (lf 14698373275) (lf 1134999473395957800) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 990866690986868744) (lf 58829979639883) (lf 58829979639883)) (lf 8121147447) (lf 3539327)) (node (node (lf 1351717) (lf 1080963973643927606) (lf 1351717) (lf 1351717)) (node (lf 135804116164807) (lf 111061680865316) (lf 135804116164807) (lf 135804116164807)) (lf 1007727) (lf 117658683621420))))) (node (node (node (node (node (lf 286725) (lf 819750800632234030) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1080966172667183162) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1108007568553853078) (lf 129753378816036) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105583)) (node (node (lf 11476885643) (lf 7084306408210998558736) (lf 11476885643) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 860277698713649172) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1892455) (lf 129755660517446) (lf 1892455) (lf 1892455)) (lf 3473693)) (node (node (lf 7748434236364146507923) (lf 7896026202248525037592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 122608834707526) (lf 66524279021593) (lf 66524279021593)) (lf 7449927727) (lf 3490127)) (node (node (lf 10478164982626875818004) (lf 8855256902879259574312) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15772278987) (lf 666609714423037964) (lf 15772278987) (lf 15772278987)) (lf 16712130803) (lf 734170311808974864))) (node (node (node (lf 1409392645) (lf 1080963977066709046) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 1135020364117213262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12765696388745191374874) (lf 765703199876530214) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8658067521)) (node (node (lf 85771571798154) (lf 9150404794865009737744) (lf 85771571798154) (lf 85771571798154)) (node (lf 11289920815357025861650) (lf 1004411579561197604) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1908841) (lf 134155988795496) (lf 1908841) (lf 1908841)) (lf 3309863)) (node (node (lf 1677910023) (lf 1116976278525345816) (lf 1677910023) (lf 1677910023)) (node (lf 12953542813) (lf 122610311200848) (lf 12953542813) (lf 12953542813)) (lf 13577312605488510992464) (lf 3490145)) (node (node (lf 10551816850932691550222) (lf 9150548923247225389096) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12322920481182758551622) (lf 120955675049996) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 113643749955258445950943288) (lf 83565836787736))) (node (node (node (lf 7305658333200028598407) (lf 113260637093966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 9298276025712291807322) (lf 128104447402121) (lf 128104447402121)) (node (lf 68725718556701) (lf 108863060230186) (lf 68725718556701) (lf 68725718556701)) (lf 3195139)) (node (node (lf 7600842263877932630150) (lf 9298140877041540218896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1351829) (lf 105014769614890) (lf 1351829) (lf 1351829)) (node (lf 16712016041) (lf 1098999263142838352) (lf 16712016041) (lf 16712016041)) (lf 3309875)) (node (node (lf 1677893641) (lf 85767544471580) (lf 1677893641) (lf 1677893641)) (node (lf 1564855) (lf 8117197971152999383048) (lf 1564855) (lf 1564855)) (lf 7986896947) (lf 3309933)) (node (node (lf 1318945) (lf 1117005965339246636) (lf 1318945) (lf 1318945)) (node (lf 63228026216531) (lf 738671706507608084) (lf 63228026216531) (lf 63228026216531)) (lf 16980599019) (lf 927831143905607708))) (node (node (node (lf 11342520455) (lf 6420151563962208682000) (lf 11342520455) (lf 11342520455)) (node (lf 129204361715851) (lf 1098983321566609416) (lf 129204361715851) (lf 129204361715851)) (node (lf 942183) (lf 108863597101106) (lf 942183) (lf 942183)) (lf 3195149)) (node (node (lf 87970662154376) (lf 8855193843688383250456) (lf 87970662154376) (lf 87970662154376)) (node (lf 100617327796375) (lf 15570821224) (lf 100617327796375) (lf 100617327796375)) (lf 68727060930667) (lf 3506497)) (node (node (lf 6107127827) (lf 1134992876326518812) (lf 6107127827) (lf 6107127827)) (node (lf 15503843527) (lf 97865662087176) (lf 15503843527) (lf 15503843527)) (lf 13724936103172250681428) (lf 3187075)) (node (node (lf 12953329809) (lf 981880382318870574) (lf 12953329809) (lf 12953329809)) (node (lf 64327672045651) (lf 81369229623316) (lf 64327672045651) (lf 64327672045651)) (lf 139105067245805) (lf 1080956280485314600)))) (node (node (node (node (lf 155659) (lf 95668451049518) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 9150512907644345892928) (lf 1368103) (lf 1368103)) (node (lf 991319) (lf 90165322645540) (lf 991319) (lf 991319)) (lf 2056431)) (node (node (lf 1155085) (lf 8855193839290336739344) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 105013293219860) (lf 131403384971431) (lf 131403384971431)) (node (lf 7986798631) (lf 129755928952906) (lf 7986798631) (lf 7986798631)) (lf 3408159)) (node (node (lf 10182728842672787832836) (lf 7600923333064909127704) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 1062972120894373958) (lf 32439015923739) (lf 32439015923739)) (lf 16175194319) (lf 3342673)) (node (node (lf 86322065875085) (lf 8855301938875533361192) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206509461643) (lf 6567779557548658819084) (lf 129206509461643) (lf 129206509461643)) (lf 16577880279) (lf 783715955024183312))) (node (node (node (lf 1006706695) (lf 963872585778118714) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 9298239990318203011150) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224371956933029675162) (lf 108862791794726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056881)) (node (node (lf 3154239499) (lf 927820693713305616) (lf 3154239499) (lf 3154239499)) (node (lf 12550824083) (lf 1004423674189283364) (lf 12550824083) (lf 12550824083)) (node (lf 13282160193960349040680) (lf 990902974870536248) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309867)) (node (node (lf 10268893331) (lf 9298122867041077215256) (lf 10268893331) (lf 10268893331)) (node (lf 16980074653) (lf 1004423677276291154) (lf 16980074653) (lf 16980074653)) (lf 132507192107241) (lf 3195235)) (node (node (lf 1564833) (lf 9298275998224501112872) (lf 1564833) (lf 1564833)) (node (lf 131405532684431) (lf 8707664920497642422284) (lf 131405532684431) (lf 131405532684431)) (lf 1153058410315284712) (lf 837759151089598488))) (node (node (node (lf 22541666230281) (lf 117658683621460) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044928033423917192) (lf 860280996443275272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 139103053766813) (lf 127554758180906) (lf 139103053766813) (lf 139103053766813)) (lf 3285391)) (node (node (lf 44531361882121) (lf 6420169582758764707864) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152365310100) (lf 1564728) (lf 134152365310100) (lf 134152365310100)) (lf 7315742763) (lf 3211577)) (node (node (lf 84122774184073) (lf 1134992876326191132) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705568800) (lf 666607517010395144) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16846332147) (lf 3457393)) (node (node (lf 270365) (lf 136347495596076) (lf 270365) (lf 270365)) (node (lf 102158438020455122562727954) (lf 747678905762365460) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846315707) (lf 1116982328255512604))) (node (node (node (lf 756688309946753158) (lf 7600743184681767469072) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1053937981793255562) (lf 14966423564) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1990887) (lf 129754318340146) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 3422724115) (lf 864774695634173976) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 16376127604) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 13429788193594314408036) (lf 3211591)) (node (node (lf 10537361547) (lf 819747494782402600) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575865442438) (lf 9127460872) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 139104933028083) (lf 3416479)) (node (node (lf 319523) (lf 7600923349557583544374) (lf 319523) (lf 319523)) (node (lf 7852433429) (lf 91270471270436) (lf 7852433429) (lf 7852433429)) (lf 17249050861) (lf 100066497314860)))) (node (node (node (node (lf 1335431) (lf 1116988376039227438) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 1116998268757901376) (lf 96218610196615) (lf 96218610196615)) (node (lf 696345) (lf 1098968476816965668) (lf 696345) (lf 696345)) (lf 2023647)) (node (node (lf 24740957921293) (lf 864770297587662864) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 1062954525352886292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15638257863) (lf 15570108496) (lf 15638257863) (lf 15638257863)) (lf 3522847)) (node (node (lf 10182981046451145187332) (lf 9150449835259330035736) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11585104751532957909018) (lf 1004418179181199434) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16040911055) (lf 3391835)) (node (node (lf 10805813389) (lf 8855364989270316662824) (lf 10805813389) (lf 10805813389)) (node (lf 1663117) (lf 8707610877302113878028) (lf 1663117) (lf 1663117)) (lf 16577650871) (lf 927831143100301328))) (node (node (node (lf 4765048839) (lf 1135009371618508858) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 1135024762163740756) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241869909) (lf 127554489745446) (lf 6241869909) (lf 6241869909)) (lf 17249050865)) (node (node (lf 9731956871) (lf 963849490866536464) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 122606687027238) (lf 133602945163411) (lf 133602945163411)) (node (lf 136905372803303) (lf 120952453726264) (lf 136905372803303) (lf 136905372803303)) (lf 3359023)) (node (node (lf 12282159251) (lf 6715371533333206204444) (lf 12282159251) (lf 12282159251)) (node (lf 2072733) (lf 1062972122370768988) (lf 2072733) (lf 2072733)) (lf 132507124990184) (lf 3178857)) (node (node (lf 1564827) (lf 1116992771199516716) (lf 1564827) (lf 1564827)) (node (lf 1071978770998018190) (lf 990868890009927692) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140754200461544) (lf 1080953530968047640))) (node (node (node (lf 9740061028098481635332) (lf 1080981569252753494) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1400875) (lf 105012487716872) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 801734197529428010) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 10035389081661512712200) (lf 702645110390882328) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772698647) (lf 13557555274) (lf 31339772698647) (lf 31339772698647)) (lf 15906726091) (lf 3473723)) (node (node (lf 87971199107220) (lf 927827290783072284) (lf 87971199107220) (lf 87971199107220)) (node (lf 581699) (lf 738665109437841416) (lf 581699) (lf 581699)) (lf 16577880243) (lf 3178869)) (node (node (lf 4362346513) (lf 1080983764853276716) (lf 4362346513) (lf 4362346513)) (node (lf 133055538446547) (lf 9932570644) (lf 133055538446547) (lf 133055538446547)) (lf 2072701) (lf 92363473387560))) (node (node (node (lf 2885902347) (lf 9150269686876188377104) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964965) (lf 909832137485139980) (lf 59926403964965) (lf 59926403964965)) (node (lf 1990819) (lf 655416) (lf 1990819) (lf 1990819)) (lf 3178773)) (node (node (lf 10403094675) (lf 1080947480969183256) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 1062954527366152242) (lf 35737953558553) (lf 35737953558553)) (lf 16175177963) (lf 3162443)) (node (node (lf 14698111123) (lf 963862685005742120) (lf 14698111123) (lf 14698111123)) (node (lf 1908873) (lf 134149546344456) (lf 1908873) (lf 1908873)) (lf 138555110105330) (lf 3383707)) (node (node (lf 1368227) (lf 927841584434233398) (lf 1368227) (lf 1368227)) (node (lf 5839151127) (lf 7748398213060121411620) (lf 5839151127) (lf 5839151127)) (lf 9445872513900345131228) (lf 105557613084716)))) (node (node (node (node (lf 89070240874630) (lf 927841589735833654) (lf 89070240874630) (lf 89070240874630)) (node (lf 127005875364007) (lf 963883575726997582) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133398278219) (lf 9003001990056021557284) (lf 51133398278219) (lf 51133398278219)) (lf 9445859000902036996286)) (node (node (lf 86321394720907) (lf 1116971880478507024) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284424723) (lf 12819136548) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577781959) (lf 127558113624156) (lf 16577781959) (lf 16577781959)) (lf 3260709)) (node (node (lf 10537345173) (lf 9150512885654113337368) (lf 10537345173) (lf 10537345173)) (node (lf 12550758555) (lf 1099000918181838922) (lf 12550758555) (lf 12550758555)) (lf 1974385) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 1080956277062533160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1941645) (lf 8707628891700623392780) (lf 1941645) (lf 1941645)) (lf 8121131113) (lf 1080953530431176720))) (node (node (node (lf 13355786375) (lf 981890282822516800) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 1117024657037197396) (lf 57728185999369) (lf 57728185999369)) (node (lf 68725718605853) (lf 1044926379994841126) (lf 68725718605853) (lf 68725718605853)) (lf 17248952513)) (node (node (lf 13892706443) (lf 1134986279256752144) (lf 13892706443) (lf 13892706443)) (node (lf 2007219) (lf 1099000915765919782) (lf 2007219) (lf 2007219)) (node (lf 15638257833) (lf 1098999263142838328) (lf 15638257833) (lf 15638257833)) (lf 3522863)) (node (node (lf 14429905047) (lf 9150341751067296202780) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 5460866824533992112136) (lf 516151) (lf 516151)) (lf 1990771) (lf 3342697)) (node (node (lf 1826967) (lf 1116998268757737516) (lf 1826967) (lf 1826967)) (node (lf 62127843434513) (lf 990868890010124300) (lf 62127843434513) (lf 62127843434513)) (lf 8255332443) (lf 783715955829489692))) (node (node (node (lf 92918464454791) (lf 1135039058432458864) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 945860934235734024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 942181) (lf 990885382684540970) (lf 942181) (lf 942181)) (lf 3260681)) (node (node (lf 720655664502898824) (lf 6715371531134182948888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424633159703) (lf 1826896) (lf 65424633159703) (lf 65424633159703)) (lf 16846250155) (lf 3375425)) (node (node (lf 1269787) (lf 963856087936303132) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854511682) (lf 747672310303211528) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9224480056519836713138) (lf 3342709)) (node (node (lf 10805813393) (lf 837765193840148526) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970954113170) (lf 120956211920916) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 14020102025499227619420) (lf 864783498371137576))) (node (node (node (lf 11476770955) (lf 7600761199080276983824) (lf 11476770955) (lf 11476770955)) (node (lf 1351139264859291684) (lf 1004418175020449804) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 7047258149) (lf 15838576696) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 14161207443) (lf 9150368770466037219352) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 122610311200824) (lf 66524279136281) (lf 66524279136281)) (lf 1957999) (lf 3293515)) (node (node (lf 1286173) (lf 783718699776720936) (lf 1286173) (lf 1286173)) (node (lf 50033081278475) (lf 1062924286098538504) (lf 50033081278475) (lf 50033081278475)) (lf 7986896983) (lf 89619861889040)) (node (node (lf 24741763391493) (lf 1116992771199762486) (lf 24741763391493) (lf 24741763391493)) (node (lf 135804116164759) (lf 11006509092) (lf 135804116164759) (lf 135804116164759)) (lf 974959) (lf 119857706909740))))))
set_option maxRecDepth 524288 in
private def p24076 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3237dc7610df519a63b086688e171da438546cf8ed21b3a396c7670e59190e3b386428e231d9c38846018ef2180239ac77d0c011cce3bd86008e631dd4300446b8e6211aa397c72f08d51cb6396846a8d2f1cd423546958e6611aa0d3c695034d1a4e34981a68d231a5c0d3468d8d22069a32ac68d034d004632a80108ca31944008464d8c9a0042325c64b0021191e32380108c87190c0084313867a0c4a18bc33d062d0c6619e831887070d641c143cf86b60f3a6eac2430419374e122820c9b3707dc6cd4d7f88aa35fa6d3c1f91b4d35ae0ec8d6a9ba318cc6664d7183ce35c21efc55d07bd346e2418d1a9a730cf469c4d3386ae34ca685c3491a150a561a4829485370d2414d426b83f209aa137c1f904dd09b60fc826c8857114c21543b388ae0eca1d8c45707610ede22b83b685db0d1c17642f1868e0bc2179c34705e50c8e1a28322844f07dc113422383ee088a114c1f7045109c60fc827099b7020c66d422183ee0882204c4550811101e22a8406880b115420242eb868e0baa177c34705dd0ae60fd82b884e707e4139440188aa1002201c4550805373e2878ce48867114c219442f88a610ba216c453085910c622984309b1b07e46c64d1588aa345268cc3471a313736288853a9b97039402082248ecb09645f942978442089c24e82968d1f1a3c0d346ab8eca1aaa365c7650d95372628885349b8f078c0724dc58cfa1d726e1c04509460dba6e0c0c1017a007a6dfc3470b1a04cc1774dbd869202e46854dbb826a36c26dcc161030d36de0e7872b030e1a2e375868a9b6b1434285847893070d1c09982ea8ec71d943b149019202260c47082f911bd260e18282ff1305240618382fd060624026d9c499099136b6302860d0bed36962ae8dac931326246d24db188aa164c1b584069b5f11546738d9b0b26101a6d6c10507b536ae4d08927009e22f26d4cd9708f1369e270847893eb00f4037498993ea0c0417b898893eb264417d89f49b4b242c47482f5122d368e07d83dc9b43365c6cd4d9f8242367600a806e9b3700f41134d9988a611541eb4d978942127430f42a583e60a926cac0fb07b534de31b8d369b27122401a84b100ae364639e86618e3e19826c7c1e302b532466448c91074a326a67ec1f70932088a35bccfd0d6d151e055828a891f123c2a382db08d6084c32b87349b1b1384045827085330d2414c4d8b852a146628c851508f136260f8807304bd2e1e0a58147170d361e5b480cf174536165eb814716d1360e30686030b6935fe09a840499e70d642688cf31afd36060d481b302a935fe0f8807904bd35f60d481b302b535ee68981128cfb1c7c33e4d79860e15a233fc6dd0cfd339e2518ce69aef183c3088365076135d624c8d4a9ae7140c1a080ab051135c605c80e286a3189419d81db06a135be28184eb0a5135b6313834e9ad718bc1e0845a9ad301cc6954d678a8a0fbc0778113054a359607386769ac7352c31a861e9ac3115c22a836e9abf051c1f781129abb01e412e46c18a8a0fbc077856b1a0a0a9a073c7670d81038607381ad01c1356e0f1815d8176037a0acc159035605721efc10507bd0b8619f82e0999b0cec6664c5783e207cc62b4d598816104449442b7803e33b415b82ee9aaf1b7c6aac7770d6d354e39186858ede1a126a8c1e51a9f04d40ad4d4d99fa1c0a6a5c5c70b8a11e26a4c1e71a8f02e4072451d97fe30cc1178b6e89b7136c28e420d83ea0832112c1f70449339e0fb8ce686ab0d0c31e83549a8b0d0c1aa4d438a0614aa1dac457018a0ed26a0c1db199a34fe22d86e70e4f1ca43934d3d81ee007a69dc13303ca056a69cc5c302d60c5a69bc50b0c3d349e2358d2709e534d623f82089a67124401b83629a63081c02a8d2f8d36196e3b4865a8b6f144429c45b38b6e18142d94d2d8e8a1a72695c021019e026a694c46b1a4f1d043b3872c9a3707b40148d1a9a4b09ec691c5211a4313342784d1f83ba055a0c7c0a7031e06540e247458ec21d1268ec19701b6029a68dc27b041534662cb813f05dd345e0a8814f038934562cb813f0809045608a8d138d3e19ee3a5867a8def027437b87670cc934462d485ab0c3d343e28785389a1b06b40d582990c2a0bc2685c511053114f603f80a68a6f14dc303853c9a1313342794d078296168c43b4d0388ca12ba003c007000a340a07bc0f701ea0712682c6c10ece1d5a1dac51b076933de1a482968773115c28d83b8801300240018cf69a07151415246a988ae0ed232bc6570d51340635386f38e3e1bca67fc6010a561dd467ec7770e991bb63b386f68c8b191437646ad8ece1ab267ac6ef0df11c4e2678cf48c9f193c3894cfb8012000467cc48906c11ce625886498c921ce2362c64f0d891bbe32486ee99ef13341c04cf58e8213ca679c3810ca61aba37fc6f70ece1d02149c3490525194e32986fe8d4b1d9c3524cf18e4a19c63a8867099df04e409e801e99db04ec09b801e99d704c4097801e99d302ac06a4ce7808a089a672c453070a0ed20d2c1a5034616f418c85e119c71b4c3bb876a99c30cec1a84cdf812e0342628cb9904f6314266ecb8d180e09e45f94cdb83ee0a341354cd984f62eb266bc417082a102c4964cd5917a103c45b4cd383ba04cc0ad420783da081a668cc6f0a4231b2667c04100860712666c1db069d) (q (ReplayFast.packedGroup 6 0x3b8e51283bd11793b860368d4e9d2f09bc2898e969dbf02940704dfd83b61b7c6fe48b3916623241de8a2c91670f041dd88b29dbb146c06283b69db709d454f416f82de384e05f8e129c5b09647164ed986e60dc412a45c383b609642e1816b1bfa0c6476bc6d50dc13b5603580e49da713641374ed19aae0a2235ac1db1bf910a62e184288d63096414086b10d6a355437282890bf63382767c097171939fe3988e7e9d9b02b40e583bd1d973994678ccf101a53b265ef8199174d0306060821d05311a4e34980d29d8f00cc1094eaf8a363aba762c2931d8706ec1794ec189be09c275fc5bb0bc13af66ef81868e0b1c143924ebb8256069a75cc13f080d3ade09a84069d6b110469a4eb3842e39320d2c259034938863128e209d63370414c4eaf818a0a62756c3b51b1a379a1c6c38d02f610c2755c3850c06181c754c431036a1aa2345c68b0311377e34486d88ee705842de8773031134d627583c10c4a35ac6ef87250bfa34d2753c1351abd3a960da84308e5f19243974ea380da3542329c3ab0752122432983829d43059418b4de7818a379a74fc5fd0bc13a76052815c9d37375c0374e99836a039274bc4e10d51385e2e48e169d2b1b740b185bb034e0fdc2134e9386d20eca748ccfd19ce0de2747c13302ad34fe0ed8d3e9d1b0da41db4e8b99c20624744c6890dcd3a1e05680d29d0b13142878e5c9d07049c09282a50d8a1932740c16d02de007a349c6710d2539fe3a685289ce7140c05587090e0619d435f874d1ce539f628180ab0e421c946aa86710e9e39ce6b98e7301a539ee33687489cf3163c30f4e778a120ea22abc5570c3d39d628482889ce709e42944e71896239be324869a9cdb1a642a2872c8ca7194c34a4e6b8156140c6c54e698c4e338219ec1cb067a3992733c0ab01a53996222862508b5350e392874f0ce21c846aa80ab0a06350c2a3823701a9398e0b085bd0631398626c826c9cbf189c72d4e5d8c7e14ea72dcce10bc239663ad86e08233046400f4e578c6e37ea72ac2590631199e04e84b10c92199a729c1731c2d377e3178ddf1ad539462628d669c9f0dec1d44e4b812e392a726c293053214541384e4b815609640698d731c9335543374e4781660eaa6a9c4450b0533ce0358d488b07073c1e080971ad6354c39281a30ce2034a19ec5bd02c20cf42228625039e1c8439186d30d0a1d6c18c8317030e06242f085df19e601cc267854501de13c43a086ad01ce1cb412e82a50b06141c3984e4583c60372721c3c11a7d390609982ee9bf314046fc4e3f815638f66708e0301a538ee05b80e49c73140c7038e378eaa14a271ac6850d1d38ce26285368ee71784345c68b0ee538c603580e09c5f13146a04e2d82d6170c18c4e2b845e0342214c16b085138a60d681bb02a9389e09982f09c4b01a46e34e23807a0892710cddf08b5387e24c82249c3b05cc2184e1b82c610fc2dd84289c331b743b84e17870a10c26adc0691ab53856241827b1a3634b42794d53839e354a709c389011938461c283b49bdf16f43bd850304b21d346aa86d31bde0a22707c0a501c506962de85e1034a1dac6aa82889c1b1d4c2954e0b82fa17542184e0986ca0eca296c365076e185420345278a5a17ec2934e07839a38163188ce09c0719cc3734e01817233da6ffc6b50dc937f63198ce09aa735ac6a981889bf713ec6874de9817237a269fc6331a7e33826fcc0ad075137de3a7852a9beb05840c44df38bf233823aac6e90ea91a0634286809be30c041a64def83460c626f6c45b1bd71c9c3a94de98a2233da6f3c51b19ed3796284828a9aeb35d429546878ce21a1a6f1c5bb084d37860dd815a9bbf17843ad87229bbb35ac67880d49bb708dc6024dd9814a067a0f0c1e11a89375e01c803b038936be0f28d449b43069c3994d8b81a614a46bac6750ea935be28783b69adb004c0374d698e9611aa6b3c50f0a65357e1b284069abb02b406a4d418a1e14ea69bcb4116ea09e45b04d358e9e14a2686c51105291b6e36d872a99f31d6c2f24cf38bbe12042f042b7868e0ada14bc1f7052d123e0f7848e99d30d246c54cdf83ee3682360c1f30d8126260f98d66920307dc6d7477d8046357a3bdc6231add1de619d8d408eef072c66f47758b8e34da3b7c07919e5151e1a085468edb24044c4476983ee35d23b3c33b1ad91d862688d5c8ea309e46b44729835e343238fc35719f11c660f68d34854707cc151420383da080a144c3410511097e0f8825e84c307c4130425d83e20972375c1d719d10d7e1ab835e86c70d5c1b142e3867e0b8a109c1ef04250a2e1a0828a850f0d04143438186b20e02172c33f05c90c5619e8314841307b4104420583da0812105c1ed04150a9e0f982a6869f0cec1a7434d86760d321e6c35b07990d861ab83608d231bac34846e98dd61ba236dc6eb0db51afe37586be8ceb1bac33a41a78e52069a344c7290d111c1e39487068dbb1ca438c46738e5219ca008c6dd00211a8e36e86a28cdb1b7433646638dba198a364c6dd0d91194638f86508cd71c7c335474f8ea21d3a382c7510e091aee3a886ba8d6b1d4435a475b8ede1db238bc76f0e2d1b563b786d48d671dbc35947318eee1cc232ac7770ca91c563bb87148e071ddc38146d38eee1b4a3a5c74b0eb51c763a5871c8da31d2c368470d8ec2) (ReplayFast.packedGroup 6 0x29ae0018a4b08fe2acc7aa8aa514e5293e52d8a490006292c23f8ab31eaa29ac5628a4f158e00d411e80cf1a61299e6c884ae94b7000c5598aa914b6299a554cab31f0a000c13a8ac094ef3c745284a7189a20e941c04a49800600a45248a7114cf2acc7c2800314d609dc5334a7180062acc52dc39f072e3db45334a49800600a4525847f1492295c37a86a3040a08ec1cf8a7094af2acc5258003004a3dbc01480011eaa0e7c1ca8a7314f6118453b4a499566292c00180251ede00a423f873d1e3a08ac102869b0c9229b45548a8c8e7b000c012802914962acc7aa8a4914b229941cb8a5d14ae296a230c3a506c1080e0a4811280072acc230873d0406292c1cb8ab31eaa2b5c56980030e7a2b7452bc3a5001233d467d40038e7a2a7c0018ab31f02080e528802114d9000e001820315663d541cb839f16522c6c59d8b0d074a33ec37886fb070213447c28ac88e7b1cf452b8a8d873e2baa52bc73d14ae08ac1018ab31eaa2a7c7c08ae715a629441cb803515562b7456b8737074a3d5a39eca5704062a3454f8ae70e7a2baa592ca6b1ed229da39ecab31f0208ac592873d0cc22ccc5288a6d006a3d8402a4b3395663d545694b25956608ac7aa8ad315571224554c47b095e148456e4aa5891212ba551c09d1cf63422546ca5704062a7c573839515663e041158a8d14da2acc7aa8a511ec2015432c864515a62b7456b83a50e3d2a365598f811eaa294401a8ad294af295c54f4a8799ea0e0252fc6af0cd63cca52bcab31e3a080c0d781bd0c160d1c30c834305920b1c0a985af149b1db45674a4b84062b9a230cf81153d080e5598f55068e0d2467e82450932091c1158229005a2ccc1018a4d154a2a1c59281451546015c32f867b022618740e081af098a131c1db8aa901ca1054459420396662acc1a38349093208a40168cfd0456091c1228a5f14ae120c53382030d4211843308a4b1e962a32533cab31f0a2bac560839f04ea29b2230cab316660d1c1a48cfd14ae1214567848308c209141238a5f03da12641148015005a08ac34c86a114ce2aac5328643073e0e54524807514b5299e3308f7294af0d1c559834919fa09141238b3314be08ac52b820894bf00ac5928a4a94af3e345998ab3068e0d2424c8229002a33f41238f55037a1864350867d1f16295c5258a6700562aac203814902260f9452f8f8f8aa20f6a555c0ef01e22aac52a4f8b95662ccc567834706921264114802d1e162a22599cf8b16663e362428ab3068e0d2424c8229005a33f41158f8d004a0824350866100ae052c5674f8d868e2acc1a48cfd048e295c2d1860b0c3215842d88f550c3a07040d783b701ca297426288b29e1b052c7864f8b85962bba599c34715660d2467e8245153d2aae1a283471e820ae42a98b32954703bc0788aa31e822aaa7c4c4d904e51a5637986948e5f15143974f8785fe0c144d94f85868a0d1c1a48f5184da3d441354f838cc23dda7c0c2431e391a36365868c9eff0d141a380f905713df678c86b70a8d3dee17a89fe9ef315143a585689eef00d402b4f0b8056051411c8f0a9eeb15446ca4f73828a015a7b8c07301353dbe7aa83470692121c2448229007a29627b6c613068a18741a383491ed611b42718229002609aa7b5c345069209dc1368ac09ed30d141a48f6789c2022c1394f65804a1c62738c47f047639c27b1c4d107012c960128023150d2a3e1d28b25083e2c820c1cb2503062a3a7b0c0cf15b93d660778f591b8a1df27acc47d1eb13d7e23f8e719ce21c627aec48504113d6e461841110ed21b605981a690d321a417c886c9e5b03bc7964f598a8a3d127abc6450e3d3d561a383491ea7128c02282289ea311b400982289e9f1a64350869d0dda19ac3a2838101360efc2784f4d9d12061a7a5c14b00ad3d2629084f09e8f01e426883829e8b167c1f7856892870cdc4a14f438aa215da7a0c345068e3cfe082855d0571286e1018f31013527ce50d82ff13e53cf635f87349e770d141a48f2e9e7305146c94f37937e0bdc4db4e61868a0d247304d798a8a03bc79b82a50d8e039c33e87571af2044a79bc2fb05fa3cd60898dc50ad13cce039809c9e6319a434e4f2f80fe09aa796c1131a261c62795c4891e5300d41b14f278056044c68982089e4b01b40ad4f238e961a7a790c5450ad13c7e2a88da29e3b0d1c1a48f1b807a088278cc5030a513c5e3188e3d83ae38f278ac1f903ee0a522adc3d50811155e2ad85568bc316f42f04f138566041c2a882ce9e2306b43544f0f89ca14e273bc0b31ced3c360128239090a3c2e02b8f099a5e0822783c17d0baa10ba782c0b5016e007a02ec05d003d380e701834e9e0705842de83169e03189421c845a9d0f07641de8e869dff079c1aa4eeb84b2398a060c1e7017203047754efd888a268a6b8c23918093526603823b194933ce5b48c7d047a2fe2060c1e7017235c403f8d49051e07e467980c11a8a181477dcced003e0aac1774d49864a3932679ccf31ae201fc05c83251c9a09c42368d9b1a9134f603f81f91a790b8e17f81290afa0b8a77ccba904f6301277bcba304f62fe277ac4eb0bc93bce09f84089de316ec7104cd9981233646544eef820603fc0e24eed9c8204cc15e81569dd733dc774c6071a893a36061850f1d193b9e0b9838b08613b962e785d308f1))) (q (ReplayFast.packedGroup 6 0x70e0e18ae90d3a2b0c0f683c708aa115c2458489154d0f1e23f8cfb159600a41e382070d421a6c33586491ee212bc1e08b2a878f08ec58041ed95162b0c0e18cfb0d3a2b2c574861b0c1214d40f68aeb15c507b60f6847f099e115422b89d715aa370c55a848b078d275e2678489078f2b7c1ad845508a6148453d89d3078e275a561c1c319f62b0a565c27b04ea2b2a34ec3950387070c5458e7b15a600a4574847f15b22bb413d8d1b099a01d434e4ad388a62b4a768c3a51ac939ee54582c715412aee23d8b2d1576348c1d28b0b8e821bb453b469d88a61a8434e866b0e8a02742798abd82fe175c2284aa7961e370c55e4a9d8336114c59d4a9589b209c21e4c48b09122a746e18aa68387023c0d881b903860f2454a819f15362ba430486170b5a167c1f58b0b08762592585c45314750f260e183c91cf62c2c57586090c2e114c2d68ef3083e0f8451d4a6194c20dcc5844b0b8792070c73d8aeb08aa114c7688b3507c22c2a768c59f15d1193638383a8879f0d641e780f30c9935ee21184211b412c2e20f840f14612aee22a8457157e370c58843c983862ce45748aeb165e2c641f183c894c7115422b848b09122aec6e18b0a916f136427e41c395ba2ba473d8ed1165e0f24593808f038606fc22a81b1082e102c20a88b716160dcc06f8a63019e056c43948b78c12115430b8457074a16d451543c9964e01d41ac845508ae0f246bd8b0a87932c9c04781c308aa06c422984571b860dcc55d80df14c607bc0198237116e00840678055117219641e486429da32b747688ef388b22c8a768c3e1083e114c22a8a310c12185c20785b5147539ee58c845916290f3e20f83ce9ceb19242564df787ea0e946fb4e5b883611542088a349bef115422b8dc5882e287a6bdc3f5074a287a6b2c03709220d82327c41b14551936327864c9ac30f646cc801508de3582325c64b1a5b1bec53b46f78dee0e0a694c3bb1471259e2298967087628f267dc45308ae0e4604584e107212cee2f984509667004c0534b298eb617721efc45508a60f7a592c1131b8a15aa57bc2ef05e20ab410dc21b08f123060598e749163115422b88b114522bdc1de88c09643115422b891b077624aa58dc4fb0a6922de22a8457143e0ef445b4b13816614247684b0d8c36182429a4af7838606c457b4b058c6214040eb83bf15e32bc41a74b038c5e0f046b58deb0a5522c60e184550362115c1dd83c111622bde03480de95e337dc3724aeb88aa114c56b4add8aa2366256bc0fb07b12b4e2fa819b08a129a653a8dc314d12b264b3896188722582563c6270b76396a562c1f703ea0932559c63b0b692aae0778545022635941534aa988363d6a54bc47d1e892a3e03a84cd1e9d2a361d288ae94f734a47a44a7780ea13341c041b7891206da539c4cf04f23622535c48b1d8d299624484b094bb35ec68d4a5b8b2e3bca52cc63308b5295e242854504120a94073869894ab39a4527c6550dbd292e0e68e8a879f03cc2a583ce9493051c02b4761899e13ca364c2a70d2f1b2434b47518c5a0d3a39ec4730aed13c623382a488c30aec54f4205899e13c20c1c5a10ad101c613d8206800729cc52d846100e2000c525847f15660d1c1a4873d0ea22ca457882050d321a84322866b14ae1d8452e803d045211bc7bf839f073629ec0c18f328ec311843a88b290006292c23f8ab3040a1a643228a570d36192435086610d5a3d5458284890e7a07b401a84af09620d8402a86290a020e547be876116251d460018a4b08fe2ccc5248025040e1a64350869b0c8a19843248750949311840018a4b08fe293c0158a5514ae292437a4a5580e22acc1a3834915ee299454b803d1efe11bc1144a4f9496118439e800308fe081c34c86ed15d60e7c1ca8a4f14d91cf60018a4b08fe2acc7aa873d004a081c34c86a10d361914330864915ba2b4c3a8c489006a12bc02a83bf06c11cf639e807115660d141a3834908da11cc1148015007a0ae452a473d80e22b345598a51068a0d1c1a4803d158208a4139846f00320ae2230c003149611fc5598f55068e0d2453984611ed21cf401e822908da3dac56e8751099e2b14538873f14931a8c102475194961484001847f14911cf6539846106f6000c1cb873d04f609dc592473d89ca29cc23083970e7a3da40018a4b08fe2acc7aa82070d36192456e8a7114b21a6c32486a10cd6000c525847f15663d542908a7114d61d4456244618006292c23f8ab31eaa11845828b030a42133452482771f0a2b12524c2050c2734b427844618006292c23f8add14e21cfc351820509ca000c7b68ab2836f00d423040718006292c23f81ed15663d540de8613036e18645248a5b00e20e5c1ce843116660d5c2448a73040e1a6434d864914ee29c458984cd0e5a14fc2a58b21080e0f5a53bca8d00e32acc7aa8a7300e22b4a539ca4b00062acc115823d14ed01c6525807114b62924001847f040e1a6c3248add14e3122404dc521095d01c65758a6d03820e541cd8a5b1492000c525847f15663d540fb81b700e23c7401e822b040e1a6435086ed0cd6026c046801f158201cc7998a4f160a2c4c0c184d101f60e0c5478380949f01cc5598f5515a629c456b409b9f0a2aca038ca5b1492000c525847f068a0d24528823d1ec2081c350866b1ee2026c52780711f11) (q (ReplayFast.packedGroup 6 0x5845044fcf8c3a183c30d86071f9d01f603e807b03893f4626e826e9f9f365c1144fcd99d63ed400f4fcb859217da7e4c2bb0645248620789209f8f00640904e9983523a627e2c1b506453f0e0fc81fb107e3ce44154fc1894e3e027cec1ab1f393efe09182f29f7b0e640704fbb89ba09b2759c47705660ac4759801e9f730a3c3944ec583f207dc0fd8ec49f6f0e7c29b4fb58236054a7d9c1f703ea092a7d8c2ef05da04ec1124f9d8376038a7b6cf9d1eda23e27d7c22904953eb60dd80e481e707cc079405580aa3eae33086c69f53134c27e4fa783ee07ec17644938926132275ecf0302c23af27d2c06b04a92b8e28b8ae29f47085415682ec9f0f181c30a85710b5d3cde7c38f369f4307ec2ae84789f3f08543944f9d882a3db447847a98f5211e27cdc80308f13e6615682ee9f2f0ab47204eb983f207dc75c4f9599de101a7c9c173033d3e4603682549f1b112c2184f7380d203826e5c4071ee6100267cc08304dd1d9e31081d319f21d9a347ceeb02c21b5434743158b7a0c523b3c3050ecd1a067118dca889f113c70e414d8d0205327c5c2a91a313e2609f82f29f0301241274db79b6e116a44cc3c1077622627bfc32505720b3a01fc03f07653df630386150b5d383e0ef8e0e94070c1417b8a029ee704e41ee42e182520b82323c0550cb6191a6fac1cf1be93dc6218842b02ee0f6a784c1b30861014678480509edf12247af4d91882228ca552c0351b222a927b6c4170836273a7b5c101038933e667c86e09ed304fc17847178e2e1b82798c0291ee23cc4103468b82c61a2c75f4f65804a00cc522cf0900a9063618d82ce8317062c0d0818c88a310cc228498f926210445224987931e0be44c34f6181423bea444c88f077622227adc043044d3d5e19282709deb01f477a4f5591ce26ac20989a49e9f239c20b899e9e93112c2fb4f459e4a24c420b8a3e922f245c20b8a169e7305f41914f2d808a0892779c0bd1de528361de8a0c9e4b106c20a89249e47196402a46af8cc21aba77ac191014d1bce35386f31a6523b617c88ec9de701fc14940dd837603726c8cd9100a93bc60f38d449dcf006405349c5877a27124dcc3bb13713ae605c82928a471c943a78522878f03bc1e340f386b603ca1e7c1f3079d2ce62c78b38830711f40c1409b88f6026a74ec4391de13a2e0158f2c9cf7140c7be4e659df2329272dc6231de938e63188e389c7f075c71f4cdf9e3a337a56fc1d915bd1c4621d871080e300a40384e5380560822538c47b14e1348e23d8d2292870ccc4a1486d868221b2721c1d91c8537c60e88df09c2f18fc6a24b0182762c02535c23714d5156e2c7855a9bef11347734d79839a39a26b8c1cf1cc935862258e169a4b11347294cfb817635ba0b8c17106452ce623b8cef003e0db42034b37871202fc1d94b2f8b2e3ae2593c493092a187a170c57d05c12c8603f807b19ed1c1622d870507552c7629b8b19873e0382584c5cd16112c2e0d981ab033d2c260b983d1089a10ba580c21905e12bfe11f8d7095f709241064aed800608bc52847b58f6a11e242cc41110b12b8e289847895bf02ac1e08cf11ad52b660e786331d151de6319877895ab13ac311852895a702b41df850107552b2e03f82709587181c30785f6955f18d42d64a818c7a36ba537c1df1d3929762808b028e23058c38848b183b20ef47804711839e062234ec47d0b4235e479c43c78a8a0a920dcc3c715ba29bc30d860908ae129c0dc869d14fe2cbc0e1839307362a9c58b8b310a662c8c1d2852114451a760dc8a6f078e129c1fa87110212070c34e8a81161a0e4c53c8a7d1bee22c45904711894e29bc1fa845508ae2a2c55380f10e220e6c50f8b0d14660eec56f471195162a9c1e48a6f078e06e454082c9155e1c440a48afe8e23009c52e8113166e19dc1ca864516322c9c1d2835e837329bc1e384a715860f841fa843508aa06c40dc871112be067c08481c308b229f2388c43b0e212b0e56e8ef2878f2b74537839d072e186c304845508ae129c1cf8533078e2c9c5978b19166e2afe29083a507ea28a21e3c61b0c12129c2998abf078e3bcc22a83f507c2107c519852116292afe779871188aa114c1fa83e114610f3638883cc9577103c4cd4115805604541044ab7932a0eec4cf4ab194460ef445d4aa794de2a9c1cd839d07262adc55883ef07ca2afc56e8b1f150a2cf413d8aba957f11fc53f8b1716462cc41d28b0b1a492ade1648ab707de375455f4ab187ca2ab41f78add15612a9e5538add07da0fbc59c4ab794de0d7455ac4a706f12a9e1f683e5165d29ee22a84531ac129be56a845708aa370c55a4a698332029a531c4571cb6249c0348ee2840703c41f28202925b0fa42b446799e460822257c65b0cf10f26244848b094e24b40e189c914f629bc1e483e114c50f26245848914d2129c49684af079208ec2d286170c1216d45534a63873a298a553c1bf0362396c4938f25134129ee4968aeb151524b60df81b10212055c244848b14d2052430b84a70c1216d42d28455125a102c4934a6f88aa115c55c8dc3161129a622a845715f6370c55b49d7847a3d924e4c45508ae29a21e4c45508ae0f22364c07f04dd1a760e1839f14dd152e3228d32895f0b1c54543c7963a107c59840f381e6152c36441c3838639ea0f6c3bd1391) (ReplayFast.packedGroup 6 0x3d9c3545049868e163430f4ccf999e08a2760c593080d342e1908ec08ab3004c05e82271a1515562ac85550c3d411e24c822699c7338c18c50458a9e153430f50438396025c0c45041898214ca6f2c0b31bc940fe28482110a8d40f60c386850dc20d322c3c5890b0e11e281dc5fd0bb940e62628e5ca06f18f40f050358a020efc2944e0383ae380a819c58b0b5940c62c5902f86ca357c0dd83b6a05b13045594e039c060352815c5c90b8a18346e5836b1a95263e1b28edc80b7162c203405980b6000402c44db89b6263c11d823517dd40a624f861ea04f033c5d6502598f631fc2ed8c80a0473c5400f8dc1007a0a62810c1f70535407e0eb8f62a03b0f8c65c4f3d83ae3382689c3410a123cf4145410f80560824689810ea0371cf427e50198aa20f5a80bc46d09f940561df8f1689b731f426d8bf8a027072c04b868aa023135427e4fa38c0618342d64e37918239dc38386bc837306e45744ccd8c6238dc66641178986044631d853a800b045c0028110943b18bc3128a1c9f332ea413a8c4e9f2f16447cc4f698b223e8a170c2ff05c1391e2848e4680e3120c0384f618b223e5a227c5c9089d3cb62cb8f689d07128c796455b8272156a6fbc5d11bed33760948e82931f30dc1168c04914f17c416744db846230b224ec615114e3cc426d833300d212743b68fa71ec201847ce82f11f32337224ecf61114e3cc41b98377093a01a430a8f9d0a6e31dc63f8c7d080e14844c74f6189b6229c7988377093a018403483330c2a14dc7b08c7718fe31f42908f449ec31db47d38f609e133c246e5449d9e62127266ec5191fc112761cf84db114e01a419986150bea12747ce82f10eda216663d845918ed12761cf84d3114e136c307861b0c0e18540fb8cdf093a3e747cc84788f73168c2d28ca68f6b1ed442c87b88f6b106c20787b498a333748008c5104ea2eaa807c8f10822272a479c40b082e23ca806c4790f5210443fe4915942a105c48a500b86ca2cba452cd15055a2292509c9550876284a804c03d1fc1401e5d4823117292e465c88bbaa00b127411145258a4a3fa26c8cd91124a102c4954d91882e36426f6c62f1bda14a2291c62f0a46116a801ccd717eb238c20d89a097232fd413c8b9092df25c44bd82f912dd316e4b888dd060a25ea5ddcc15177609d462d500199ba09dc6284755877625ca292c7550a493d8e7b18e049fff1ad47b1c7551fc9332603c8f6298830f941f68cc897d70fbc1f583e317d5229e45380e096cb08e41178c40968f2d1c13a8b64969709d45a54ffb939a0eec4e149b386060bf44d9420b84722d72029c02500a634bc10548a7873e136c10680c90c2a0ccc7ff85730aea0afc1658ffb114d3ffe1cf860f0c0e0e742fb4ffd890a32a2453c2ed02b21db44534ffb8c2a07dc24e85191f62088a7f6c23317dd3f8624e82249ecb08c47af4f378cc6014a726c22f1ec9376e13b8bd096bf376c5b98b5f16a9376e7268ddb17dd393611e822f186d2fc65b9823b16a92d7e11e823116b915ae2a1856a96b32dd45aa827716c1229e63f8c2d16d22fe411788a6963330b45b4822f17f12abe5ae8b55045a2da2522cc9904ee312a4c3c9871355240e522890316b12916119823917e1240e1168b5e91a315d455744db80d6136c07048cf85f2240a453c0331489136e03586071de20284052808f16323cc4307861511a207dc24e8a09073a17dc79b8fe1065a15cc1658159098a3eb47f68fd70a322b8c45384db1ee211644674a09851e3f42468c0a11e62094c4688eb901723a647d68e4c91a32c644688f37049523463038ef1014202940478615086a112c7d6832d049607d41638fd71b1e233e48b8fd90d6a1b9c36f86890da6233c6c2830514122342467c8cf14121c4420a89229e63181c30a8f30948b120c0128a449ff333ac0ad48ad83f622b27fbc035006630ba7fac55d1149286e039827514353fce24182089fe317cc1674fef97fe09ec5d24fed9932312c5ff82771ed93f8679b82549f97301462782771949311e5fd8277188d3cde30786071f9527be79b88ee91db0bfc4f748db9e6e23b447c48d191a2236a36bc6d70d76230248bc91708363f827f5ceef07b1234618288d09d6709644604e4d8a3215cc1968e4d042e091430786150a32007c759855f1e2703ec7894b1980d62c627f4c631069d3f9e5d485a117593f9631885289bd737ac2934fe381f204827f0c41512213f5634481848a4b18c42924faf946a10444934f318aea16c2731c6310a4a2bde3aa8e049243106c20a892092a7028467648d99f4e2bda10dcfa7027e3da47cc821a91a709d479848cf91b2234c4668e2d119d236e4a982f711b5282650481888db735c436d8e628c3b06cc0dd808d19d509ce30e861b09ba09cc7ea80830389193632686e69ed700dc1094db19b6211e2456cf6b003d229e203837506da3eba452c10507b921a64538869060a0bfc45248a7915a21dc17b88a68e0b18943824aa982822aa246ac04506f1234646a82f911a13dae30e861b01fa3daa7eac0871fa93f7e07d8120931f263c20d840f12553f7605d83b29a6302dc0234a03804a34c2484c90905f224524f9ca0313e53f6e0218fce9fb3076c0e781d511a93f5e5808efa9fab137413940dd835603727e9c0170026086467680469f5b06ac7d64a0982c6)))) (q (q (ReplayFast.packedGroup 6 0x20240fb87bf1e060b4c61c41c983920cc43df41c983920ccc40c41c982fe0c9440481fb002e07d400d81f721be43843d681c921ca042485e88070fda11146dc86890ee242b440a90cf1de21f643c780a700de0bec04b804f168543962b090e383f607d416750e19502437a856c6232159437e40b8563101d05360e4814d1b71435e20d88168bcb05f486b429b8a2a0a6a2f1c5e50bf2178a75ec1c9088a052475e50dd8932091c6cd4af183b60eec2808af09577105455d50db87ca30025efc77317bd43662c484a4a1af07ec0fc85d5064543560e681cb0f29434e0dd80bf018641340ab50d1a05e359a578c63115e139ae1e08e6aa19f130c12650cd8dca0d32840c4c704a52e6604b8259173138d6840820a8d9f1b3c34d4a558676058c52a4ce3815638d482141a18342338a865c3c10a5136be31c8daea19331145fc827718fd431e6228bf904ea2e8a0f0c63f03c143162618250a18706cc0ab50c184de314285fc6310a55148e1dd85010a453d367a68f3c9d2b0cec74a86e71af1317660b8c5d04ea2ef22efc5bb0c4e177a76bced71e05292e04b8a4aa17b163417650bb8d4a3daa85cc49d1c0142de1228226a16b183430185b09ed712447b5500189ca4002859c1d9078237b2858c0a718a142660f2813321320bba857c1e51c2d1a1e3438710a15b13ac2f050ab89d62eea854c643214f196402b50418c764102852c1350805428e12c8e48a143143c1d84e499d0e392446043b9818a0ee284fc2a920f542762c682ef03560d52040c4c10101426e6738eae9f2707747c94e21888a073c71044d389a6135430f4eed9dda079484cc6051a892fd628c847909b233da4e2c41517e9027e74081df038a038c04f8cec913b271444e4997877a265a84bc6150c0e16d21c7c0bf071d15be2b78478a12b046c0ab4e4b8c7a392a4d3c4150816269a1eac2cd0b6504e61b5813907a9424e2a282a687ab10141ea8478a123304c2cf8c169223045c488508f8c0a185429d438f871e1aa2846ce8319ce379c68c8dc2923b0ef448e4eed83ca3bb214cc0b90531421e2c58404a10b073c21d845aa10704cc7ad42358a8a08d27c4c5971f11297e52f8a72a06b32a45d6827918a5174e2e98322a02b052c7bb4f4b80663d2a1e5c03506b6191432183cb1e553d2e1198f4a9f07089c7b3ccfd008233da713cf830d411a362c68e2685c304a434682e08d1710fc3454f3584d602fc7b34e4f8dce1c1c1df8501015a393c05683bf0dce1b94339874f01a640d404784e5074139e622a8e788a6b18dc27d85349bf702e47074535898a14d26a0c54301e23cd218ec31d0571343e05d852d06ca037458dc3971fb924364f989308f670cfc09486908ee70fb41f58be48c430fb41f78c1e8b9f189c0b1843f14950eb60569014822f0eb4493863d0b9e24943108773022e23f42888b1a822f18848438871022e238c478833111ae025c1d689270c7a1ecc48c8e870cde355481f8e4b12091ece3b986210b9e24941d689270c7a13ec6b347738c42421c43888f10662235c04b85cf124a0eb4493863d12523b346a089188c43173c49283ad0982249a08bc5cf124a0eb4493811711e2421c43887b3075a249c2e789250662235c04b84c30a1e3df448c8ecd125215bc6da45cf91e2421c2e78870875b421c43883ad124a23c42e7c33111ae354c84143ad875a421c438833111ae23c404b81cb0b9e246405680d3075a0cc446b86710e4a42122e7c63f075a421c438833111ae23c404b81cb0c56421439286711cce23f47088d0f1246139427d843b202624a21d6d08710e20cc446b88f1012e072c1a187b31bf624a4310908d124a18fc22283bd1232115c2878d0f0a76139427b84b90ee6404c23c890d1246173c2aa83aca11b421c1e088709bf7421c4388dfb078224926fdc639211a37ec48c508da10e0ef4438508ba02e1322844c3651fb9421e84188f11de22494275833111ae188c06088fd0a060c9422281a512193bc631f8ef09bd70f046f58d6aa10b106c6b89083866624a2840c22d045e2da2105c20b185941fe2ba85b29c9716342da4c618396392a2e8c4830ba1296e7fa8a5a97832f046308275183527be25e847891b7236c4f745d1805209ec2e8507d88da1322810c1f920413cb65978e831e5941ee2c682eea0f30aac175507780da0562309c4830c2601c246dc34b11b541762ba905ca0770bd41088c2c846b122c169823509621cdc35280e704260034152467986ee2ba22b5c4850cf215aa666c62709d640ec666507583563512839c58b080141c66da853aa0df0b2c0ab4ed583ce3b5282fc2bf1a3105ee0bd905ea0db162c31e85b4a0d718ec31b8576914b229468c43ad870a0eb2834ce5919c10eb61d883ad0d51357e2c58d5ea0cf11dc2bb506586ca416a817c6070c0a40ba831c6070c2a16c281ec301207941861b28ea70c2a0ec282fc177003d417631a85b0875b06d41d68432a0b7100c20081bb0c2a0eda82cc3670a2e0eda82bc38708f13a961d883b30c2a06ec2044a8f87620ecc3078ea48ba32a3c68d45cd8b9a174423c505581760eda829c01d0241414624a858f08f11c3638686f08e171c2c37c50338c7614ca040c63b206501ee03d80810d51413e11d8e52a09b03ec00f40778d5a01dc12f81650c85412e26683829f7711147214f679f76) (q (ReplayFast.packedGroup 6 0x3c544004fe981020ca440088331fcb025c8514fc59d9a025c4004fbf849e1f527d7cd5504f223026f7cdef0f253766675815499af11340b98dd891e723cc80749219242335c7d74f8d887e404a78ac0971c793c0e740819e9dd3022c270826e9bb3077c6ec4ec58186007a6eec3c103b23772089c001001a044a34ac69506c1037e05080de8de71bcc7b544b5893207dc2d58d11208a137c23c44b3896a11742594a498046292272cc49b2051178e72c85e29d6b07d40fb84da8f6b11dc23a84710f69393e19988048ed718ec3b547a988ee11d423887ef0f52260e0fd81f71305380e04082591036393c19585e5064a1f044128e031039393e40d832d1051380e0e6843f0b9e09e45634b9183ea07e45c84dc18c1e14ea6dcc503217d0ade23b82b695db2bb454f431d82020c726dbc5c91f19368631f85b69af711fc8274d7583ae3fa209bc13720f128763198a1c9ab701fc685438f8a260e3a6abc28301023702686c1cf1b6d33760f98cdc943700a450d42b78b220ada620c3ef188133c671a8bef17f208cc5aa4c1783ea07e4522ca4517fd21460fa81f91027204c62547fb86621fd2346c1fb03ee3e243fe847708ea11c4806840f0d191f8e27d8c508d770204428883b0b861fea300c1f503f22fca095c0bb0d5104a60fd81f7025204ac3ed8f890fc50c46036831085bb1af435d81a705ba18025e7c6b51aae0a2a5d7c82b02c21f1242bc081068207ec0fb86330d6a1b9c36f81a710ae1cc235bc5030c5e35cc35b90ca8bc31e541de8838834316f431385e10342397a5cbc44508721f2a562c5b90b7616f47e14a8f8dbe355437383410156075c2a382df034d216e3138f3d1af21e22405c31710160c62346c68d1f35215e2bc8fbe904f20dc21c8830903f33c422d4819839a397a40bc1fb03ee42f2408c7c3012e1e4a405c25b091d1f9e0fd81f71f1211dc23a8471130642f43da47b7826a016a3d8c62f0a0235d4743458583ea006c0fc90b0862307d40fb814c810302041888eb910162e5c1de88170f3d0c46040831103ee07e475c8f151a1a0a4c27f86070f3e06b46a281f503f21e540ed878d18962ffc13b8f6286230c440648811010207dc0fc8d0d0b0a1f7c0fa801b08ea07e41988333014e1f5427e8c508b0b0204188858503ee07d41258ac500da1ec420d84c71085161678a81f903ee0a4c19dc1ad1dd10c460ec80c91022020406b81f703f218cc547833b0fb21ad440c8f150526185427f80a91d8a0c4440f43a983f607dc09182d905d61fba19dcb97102e1f9c05681d903ea07dc0fc8f150526185427f860f036a06ec762882706760bdc125806d0f6d0cee319833b1ba21de437384350e0e0eac1d4835d06f6101c218885710b616140968d7a951f020454781fb03ee07e478a8d0d0526183c7e28832972f035c0fb81f91a1a212a547c63303b2035c69f86b5103220b42f28849087610e43e3832f1099206621a8e4e86230cfc0fd81f703f218c40eb8c6b189630cc18782db86220b6416d8da0902f07dc0fc8d0c902302040fb81f91a1a2042086c5e1158e043240ac6271e79204604080d71d722044405879f077a212a408c1f503ee203e5ff8c33045a31da406c0ad1c05202e04080d70f7f0f043df480787821e323f6c08f1c791f667218d3f0f7f0eec3cb47ad888a34fa0b8c1fb03f205c23c7c0970b9d04363ce85e50f25035e062851b2041020604087ad082e203a040c0810fda043440588190f7e205470386e50e9e035c3ec84e5101220346ad878f012e0f045d24081900e203c20a840b102e02044084807900e203c20a8575102d206619b880690272e9413a8bfe901314041dd8fe48fb31f643f64807951e035c4038813089a203c20b87ad023e3e4a403c81908722064086880b0c4e201c67086e10eb61b9c36e8a8f0bbe2e5c1958808972f20640b58de307c6203a547c10d10161efc40c83390bca204c21f8807151e13945634a8f8fda035c3ecc1f503f2314206bc10d1016035c34286e10d69035e06b87bf011e1c4440985e5101237d4221880e81af0cdc086880b014a1e3c0ce8199073e023c40388190fb2189c79e86e70ce63a1c40683851a4a180c30780d70a660dc454740d78fda043440586270f1e3cf4372874f0dce19cc0fd81f503ee20542758eb507822f8c6038c3918de035c293822f16cb051c7454807821a076c40547d99032204c086880b011e1f642e787be8fb3204c086880b0c4e11dc00e8199033a02943c78f3d08721b843ad85df101e0f745f5476b8982359a0e4c43f0bbd05362638250821b1fb43b587ad21ae04343ec8eff0f1e07d40fb90cf102a36e440381fb003611d40a68333206e206427e87bf014e13ac04b8b9705a62eba0a6c1f503ee04343ec90cf102a3bfc00d847503f20ccc81b881909fa029c855410d8ed61eb46dc880702520724192880903ee0bec7818333206e20643df8c17021a438c5b28109088a0532086cdb9100e1dac3d682fb182e40dc3df8333103204a4192880903ee0b2c407810d088e2f3c117814c982f40dc3df876b0f5a07240fa8c1705962f1c086880e9e071dac86b87ac9b7307ec0fb877185da0bac30290748ed707ec0fb876b1306201a3b5ca81102e079470b88150c5207241928809066620642de87ed09d617743b586d308ea13f41988c7f064a) (ReplayFast.packedGroup 6 0x355409182df05150006253847b09123ad468487410e8e1d0c322866b0c923ccc2588001081e0d8a19ec37f03b202ac31785031ae6392435e8d550e4e19cc3a6908501aa3c64295802108f62a8a19ac41d05ba07640b3862f010211dc00e81f503f239f422d84210846107c19482f304f609e41ee8bf685e70d740408503068207ec0fb8e7b0a5239fc3a9857907f221b409182df85be0bcc20388228653076404080ab0c5e140c1a08e870f621a4c33784a707f635543988eb505160b7c379418185ba059c12783271bf2076404080ab0c5e140c0c086bd0ea635cc1458f190a56122c253847b06523d1c19a86fd0df239f438e864908b63ad4224841509610ca604080ab0a061af41458ad3006e35cc6fc80790c5e1d4c78c852b08f60d6419483358ec21bfc7a3432982fe0204281862f0ea614ac23d84a7099e1af4145834103f607d400d81eb04f209dc0538653171e3ad42a4848f0e650c9e040884d10720cd419487f90f8e3184416418183b20204055867301a606044268839066a1fe404b87c683030764055867301a60354317872708b60d046fc8ad300ea0c9c1fd840b034e0604224871b0dda412c7a386b6864f02ac28183270e9a35546b9828b1e8e33d469943278a063c64295904b19ea3caa16ec24f0f460b74199879485bb093c3d187970102059c28187d90d6a076c7b186e70dbe1b943838d550e9e39dc4608db906f611ec16e8789067a10ec3c98f4704b21bb4389424f82ce093c193844f0fb10c9e0408795064e1e246b887250e9e1dec3c6424f83b2059c3178081049e39ac05585030a521d4c33980d500421d346aa8707011e3a742eb851f03ea11d40fc84fd18a202043fc868d0afa1fba127c24f09d6020422280ab1bba01242818b03094e07643178d711a8607d40fb8fbe849f13ac0408503015618bc3fc85cb1c1a0204055850303b2172c35e828b1ae6139c27484eb0c5e07d40fb84a70af61c2433a80d501a6012411b80330cae093c3c0457b810202ac28185cb0d7a0a2c6b984e709d213ac317834103d637e4569835900f200dc2bd82370cae3a1c56f866f0872176439886530b0215fc379457b81021af46b98df900f20d6405585030516122c25384e709d218bc1a081eb1bba10e42ec8eb51e8e194c39986f90af61ce232bc6d901020d040f58021046e297c79985bd0cca1ccc03b880a8b97139c27581d90e4e19cc3838f0101aa034c0108df900ea1bda2cec4e909d6140c0ec80ab0c5e0d0437386df0e4e19cc6aa845b01aa034c6b9828b0bb2008411b807309161cc42ce8666864f02041938def0f190cf60bf808103ea006c0fc87a30652029c3c68795200238e20b3c657067a059c35c85cb0f8a1f0c69f85e5172e0cb43e845cb83b2020433686d5012e399c33887250dca35c435a88451056172c7e1466d887619b469f87f48daf1a1482146b98036059c0538657067a07d40fc81d90d721ef43e185e506521f2c3e890011d391ae60ec80810d721b5404b8e670ce21c946b886d7066620da36bc5e50652217236ac7f10bca1ffa35cc66d064a1fc2336c1d90102025c3438e668caf0cf40b387890f2617943ce843b064a34fc3ca433d8036059c053866d0cae0cf42e1448d84b21b5c775433d810207ac24682590f7a1e0c19e448d81021b6c460848d0d7919b60b380810f121e5c3c681cf02c2096446086bd0d721c9c36a8e550bf2116c22187988caf0204055801b02ce029c32b866d0f8e20e43fc86331e2919b6040866d0f7a1fd431986b51a7e38fc34686e70dbe10ec04987ef0ce61c1c6aa857d0dd519b604082591c92230404b8d551bfa1f1232bc0810666170c3e88fe51009170e04081f90f8e2e643fc41678662059a246c0810a1216f431281d901560d0439386730e0e22c47438d5d1cee391c01080350b8612341fc87350d7e195a246cd3306c6123468945c386b201d404081eb0dea1bc433680110df602740b28f470dae39520b3c84b0102059c3cb87950d6a34fc37387071cee0dec16e87a3089f11043cc42dd81020cbc22787930f1a170c3ce416785ba20ec04081f503f218cc71f808f02ce21343f187f882cf02043198e3f0d6a1b9c33986eb00421b7c6aa87071a7e142473b8e471182379403a81670842195e2be865682cf00d41ac86b50dd218cc0ec808101560d040f5873507f234cc37a86f100221bec7a38167086e215c54788209077020441c8845065e20ac3fa82591c6e23041bd86b9089e1b54716883e85bb0b7441d87e7103920ee04086b51a7e1b9c36f8441087219cc3838d550dd6211c32bc049010207d40fb8e771c8e23046f28f470e02195c28e8f6a85bb020431282dd0d6a34fc71f86e70dbe110421c86730e0e35543758021108e15f673b8e471182379481f8f470e021be433186ef1eee104469942dd83b2020441c82dd105617943fa883f1e023a7439087251aaa19c446082791d0d0b760408509158a18940ec80ab068207ec0fb81f90afa210c41d87df042240fc6118c2b061e0b722bec0810a122b1431283410afa1cd435f8eb30fe920ee31281d90986217c22d84411075217e0fa81f70e4a19c47c08d5c90973f143e6884b06622102425c84b1fd2217c69f844110a93fa60408335065e210441988010d6a09645894fc581021e7c055884b1f8a217c7f488410c66))) (q (q (ReplayFast.packedGroup 6 0x17f43e58e5502be358216ac3370c6218b43e687cf098641fa0b4c25901561af4373816881ab012c08a801d06660cb419b801b014e06940b88081015611dc23a847105aa1fc40b080d50d7a1b643738f3d069a17e42fd862d062e0a2c7cd82d3102e1fba06ac333066e05c4000867305ae20043188e070dca1d3c40380810a0602ac0fa81f70a563f0406a42d78a1e14d216ac04b022a0074199832d066e006c05381a50d6a1b9c04080ab0ce61ddc0248fb2834b05c404080ab068207ec0fb81f902522ebc3e2882b012e09641278b9b1726069c16c812305d620720b8c1d703961f1200ec115003a075c0e5884506621f4200ec115100a012c23a801d106e1794195832502e221743e88805012e211404080ab034a1ddc02482d50dce1a2438842d583ea07dc79e862d218a21820d2c85d0fa2201404b8686803b04544028001034a057c0b0816b0fa2007442e4169851217ec79e401d88ee00741c28d25089a05a421641a581020964055824f01020d040fd81f7034e048c0d282eb105106960fb81f9034a0a0616a82d9184d093e04082590d7a1b6411bc2890bfa39520d2c081068207ec0fb81f90626309436c8173834e0b5c62a41299c9e1fd208ac04b022a04a43d084150f3104a61888787082e1e6208ac04b022a0cc41278129064a02040b98d350f9a20cc04b8eeb1bbe37d20b9c081015607d40fb88010a062c0c7e08ddc825b140c27581a48253006c05385d7000211d421a8b97070a3aac1d08e2f09f9045602585d700020454094812d067217945cb412d8656175c220812d0d76209a096c4351d5638ba094c04b022a0004094812d089a0e140b98d25085a11dc00e81699aee0f6a096c50f010202ac1a0812d0fea0764562883f065620ac0b58e550db21b740d384291bc60dec1fb83b106ca20f2096c12d0ffe1e141958831046e40bc31d87b502cf01b40b2c11f02b104b60eb862719c21b843ad86df0da61b9c287808101560d040fb8ac70bbe139419584c5208204b4716816b1a72200c0d383a90b46167c61f412d906a103c868882e8253000428785d7067207642f281290f8a1f2c56384e5098a410486887cf081e1f22094c5d7067217940fd81f9025217e42dc8ac50b760c8c3ff815f149504a62eb83390bca076404083410252059441f862502c63e343f38ce309ca2074262812d21a220f20b2c1d903f607e43138e5f149613940af83230c063942094c5d7067217940ec808101561fd43ff8e5f09ca3a540b387fc822b175c0fa847503f213f40948c510b0a305c0478199033a05fc04080ab03f607d40fc83c110820cac0eb883304b21ac45e88bf31886313427680ef08820452094c08110021fd4281862303ae381437386e50e4e1d3c4038f190a5635c42ce404d812e3b2a025c129009a012c3f541298faa02040fd81f703f2260c3ed81290f760cac3ee82591846310c1698c448253260c3ed804d0fd61f543c5808103f6006c0fb81f902fe025c05382db064a1f7412c8b9b17260b4c5ce404d8faa1e2c040801b03f20cb419b87dd014e2e643dd404b8f161e940e88129002e01bc3ea808101561e041a081f503d607e416e87bb06620cac3ef87dd102a096437386e116c2312c5f981a70d66033c025804d02d2059414086510d423fca16ec78b03a204a43ea808101560d0404b82db064a1a3c3ee42db82fe175c3ef83390b9e17943f2427f81021e2c1088790849f3a1400041818b923d220b8c4fd0b09059e26290d081a70764069410d8c5e14aa03bc0ab1bb90006086807700020cb419b81670f8e20e441687f902c2025c56c8443108d00060868077000205c41958181010201dc0b38839105a1fe440a86df0da638b4424844d000202043fc825903f2116462642378102096405588150dbe355414485050a0e13fc36983150dc21d6c35985bd0c4e075c0f5822b098a14cc27286b104fe177404a84851cda3d720c0c3bd109905c6086807700020ef419c85e50ff21f1c42688390f1e2122086c07700360cc419280a7021a059e03b83bd000104362e1882c80ef02043cb81670f4601dc0868789064a1e342468792821b0cc403bc2370f2a059c3d1879700ee1e7c0ed878d0f2a189c0c087930bca05c43ce86030c1e10e43ca862719c21b843ad8f0f021908de3ca81670f461e5c040878921aa1e3419c85e510b61e7436f843f0b9e3ebc5634167866600043cb80770f3e13ec2f0823702ce1e4a11bc1db0c661e340c0c08104b22c4c670416783ea006c0fc832f21621e3203bc7bf000302041a081670a0618bc12782dd0156076403b8001203e3c5c35a8bcf0dce1b7c37286731aaa1d3c3758d731b72008401984cf04f211ec245823709e61d043a387430d5a1a94330866b0c9229cc53580571e6612c40b082db05c101de0ec80ab0c5e140c38487031ce61afc33a874d1ae60a2c06a80d31e3214ac0198021099e11ec11b84f30e821d1c35686a50cc219ac5398a6b00ae3ccc0b087b28003059c12782dd064e0764040862f0a0637e45698181066a00046f6842108460bca000c081067a0df41bf8359015607ac0008d6b1bba2b7c52e8721004200d423d84890e2a13cc69387410b7e01dc1e584268003020419e843b0842108c19481d9010202ac1ae862f0102140c1a081fb03ee00042958cff0ea61d342bc83f910da) (ReplayFast.packedGroup 6 0x17c427e4287837e11540d8815b124106961818f7a82e706fc0d88287053e05540b981a508aa15d4490429f86ee0a1c0df860908aa06c430b81570b6a2482143c2cb02e7069421a86110c1217dc1ca8172834b069414f828712cd0a7e21b8453088611044b44173834a05cc14f82d505b20b5c21e82da85ab2c7c1f382d485b7114c22b844312b10b661d283e105b10b5658b8aeb05a90b661f58b3514f62c4216bc45308ae10dc4ac429f853e2c8c5758b2d05ab0fc4545429f87ce2cb20b9c4e5034a114c22b828712ce13ec0b9895712c60eec2808fff0666284a0b9c1a5050e259c27d84e508a6115c21d81cf144205cc51c85011ec6284c2298455146210442078923150228ea143c1a508a611144b042818a020eec3178df91a9a432a13fc03121510726056850109d6362a0d2c1a503922b7413f83ed07c22a4a13fc1c9037e06c4837845508a609fc21c8a310822248a13fc1c9037e06c4837833708aa096e6ac8a36849f00ac7b2421388aa114c07480f107b22cd2105c065003d07ae29f85430a8a366457a41c9836206940df860908aa185c0ab81a0834b182422a8617023e0b2c0d0c5b1124105fe45c8441118d05ce22984571a5228820b8c6150c0e145c28980d10b6105a610a8f69026e1464758412989ee11e2091c4f90b0d045620883bb1b89035606a83bb124a3d1420590871255035648c840b082a246c843891e81a315c423c40af815e23f420d89ea815f105420b88fe809727144d0841711d10076260801d123e103c48d401d8822193a000c0af003a03540fa801b03ee07e400080d100960c9419887c3014e20440918ece81a300740fa81f703f20452025c001003a020406a822b002e07d40fb804b011e09d45f782111c0621444c180cf02e5012e0258001015e00740fa801b03ee07e4068832b014e2e34091cb95045a431a068c08103ee20ac3d789832076206a025c01d01aa08ac00b81f503ee050402780d0800302bc04080d50156012c00083a303f607e43c188050fe21b5419583250f7a05c43fa85cf087e058c313885b14aa02440498f4d0dce1b8436e875b1c36378c0e4876f07d2150c6218cdd155502be00e808101aa07d400d81f703f202bc0bf80a7173204a4024804f0f520844091412983f2020400e80d5015e006c0bf80a71732012c18683390456005c0fb812904222d740378a81185a0bf4401412983f2020400e80d5015e006c0bf80a7173208ac00b81f503ee1ea40a080d180de2aba057c01d010207d40fb81f9015e034412c811598462fcc1168c4481a31fec3de40af803a035409480810156075c08a808f01a219c433986e502d202ba094c08103ea07e4024804f0252084411787650f5104a60fa81f70247082c5f74115803a0204115801703ee07e408a8c2316ba0964037814120761ea208ac01d010208ac00b81f503f2084408a8bf316aa096403781410f51045600e8081042203540eb804b045607ec00b81f9045a0d3437386df0da604540378b6116ce09641878128822b0c341a58339010207d40fc81411306047c3d4882904b2400471681a1104a10d47c940d581aa012c3d1808103ea006c0fc878d04b21e4c2f2832b064a1e743c480a70f2a16ec21f90011031035600e822b002e07d40fb81f90245012e025801d0456020400b81f503ee07e419683370f7a1f0c12c8c2317e6084411780d50f81012e00e81f5003607dc0bf8333065a029c86a804b02c22ebc3c987f1102204547678b950ce208b4866404b803a08ac040801703ea07dc0fc832d00961e343c982590247308c5f9827f045e03564c1806f16c1012e2eb8333065a012c339801b02fe029c00e822b0102005c0fa81f703f202ac08a8b99024603545f782110f520504027817380de2d5206ac5d701aa1b7c6aa8081015607dc09482870a8e096c2818e15100213ec61c4129810202ac1a081fb03ee08443d487ef1f123aec3fe4123971a38ac5ca4115810202ac00d817f014e00740fa81f70fe220447678777045e2e52025c01b02fe029c00e808103ea07dc373804b015603547678097049e2e54415822d0699035609480af9be20d3417a87a880971b9c36c80810f1a1e540578792803b020408a801d0f460ccc19683370f2a1e4c3c4878d039a058402586d90dce02be6f98e548097007408a87a3065a1e4c0fd81f70d1202bc025829f0f223e244c188170f361e1c20987a0815f007408a87a30f1a0204196879304b207ec0fc8c42809707ac00e81150f461e3419b878903f207d40fd877f0036029c1998795039a0204196879304b2058402580b1015e035404c86510d8e1a9c321869903ee048c0b98f5d0412117c15281a517760b4c61441a5803a04543d1878d01020cb43c9825903f217c46294173803a04543d1878d01020cb43c982590c01048e0fa81f703f2139413d8bed17220b4c278821281ab2e2c5cd8185021200ac07788a70c862e7c34c8ff28097007408a87a3066e1e24196879302c20ccc3c6824f010209643ca81cd068207ec0fb81f900961e4406a817318490356040834103ee07e414081a68097007408a87a3066e1e24196879302c20ccc3c6824f0f2a0734040834103f607dc1758123034d007608a80810156012c000801b003a0ccc1968337014e069406a87bd0f86096416a8f3d0dbe355436982891c5a)) (q (ReplayFast.packedGroup 6 0x308c2298313072e3122381c37706e23eb469883cd080e1bac0fc807f003e1c0649081e31f6916666778ced0b310c4e76883a506251bf65f784530dfa2ff237fc20d1489134626886fd80f20e945438ed081ef33ac00f80f702ad1bde1a384790a2a0c547d846f3874a29dc38583c28dd70ddc0704345868a0c6c14382ce8db70aec1774599892a166236ac4c504a9093e245824e8d8f398436344f589ea352c2f046c795823b6c53646bf94ce016235dcc4518fe09e45d146b99c620e7c71946b789063ff2358cfc714d116060dd81ad02ad15ee2c0857a8d3b3f2419c46939ada347430d468f95f61a3616381588d0f19d41254139967204e42ad467f80c238ea33bcdc7016e02d47e6405d80ba19da33ccee5064519de7828dc68ceb1264197429f89b222dc14f85870bde16c2337c2a9067119b6147824a87cf13ac1f346678b2e3f5a24bc4971d81199630c81bd080d195e27190508c87183432146538be2193e1be84fc8643137c190464389c6145230fc5d51e71186e77a801088eb11d427e4321864209b230bc33d07b5184619183388c130e2435446018c0637022fdcdc306f107ae55d81ea8bcb3e140d685e48bf33dc41eb45e599f211b4197410f88fe043a2f0c51504250d261a4829519ee01042dc45dd8082089a2ecc49d0671172e31e83551f720ca22e1c339063639022dfc58d11a116ee31a83288b730b8411345ad981e302c1d28c0c8b2739e42c984788387070c48884111421070e20b81c282ff05fc21b8439117d16761dd88ae8b0b052c0a48b528b032e1c0a48b3e8aff099c23c457d80461a722bdcb871685155e2cf8bb88aab36341d04549942a249417b89fc8a7f290c22289648a6b11044b5452997d232fc1f48cb88a2b16542c8847885b32aa416c450b8b9a10c60bd84308a0f13846c680d103190c7e14180810692136414784d2810f0c7c0438a948a0b0cf423c44f38bd217bc10944ed8a2a0cac13840c78106031a274c5870b5d08d62d0823487ab0f5483b44d3896a13f2261c20f00060c54174837d08f1065603f8195014d0c4e38683c2832b01fc0c7819500860c4a25ac58705a912c62638fa4891f161c55944719d02071201fc0f9003d00e601c803e856b33ac68f4269856a09a400f4465868a0cb41908641062d10be7f78c98838305ec21740e3835e070407144238b9a10aa1e6c6050c2a14e2101c149084503c6078820307ea0f3433b445793e624244864455941e0bdc4fc4453988e321a227cc03189a09dc6504449890a394a21ecef718fd10a66778402884f028400f43278c32182c2d84089a182236a042c089010a0c9a16fc50b05bd108e16989888843173421840f3899a03ca0bac17902ea007a20fc6490965104e1a3813303890fee08d8d5687f3078c05c81c487ef41447ca43e782c6188c21f8ebf1c32378a1efc0430082071211ac47d04690f6604381c487971da480843c98b1616d21d4c3a90296051c5e343a996ae05245a4401180223a6a1d1c01109690dfe0088e5886fb0044269409f8022027a1adc0111fd501f6008807c867b00442aa433580224112197c011199d0ca60089048864f004468b431780222c9a18ac0110aad0c4e0088d3c86230044777430f8022375a0c7c011031d0bce008877485c300446cb42dd8022337a16ac0111ac50a1e0088d1081ef004407b42138022187a0e2c011038907be57f8bf083d7269c4d041c38816244a0dfc1bf082e10444cd41bf91c6102c47241b9802207dc2f385ed09f236a20d8c32d0aed05ce2328380804f047c0ab401182e62b941cd828706ee004401383e3038606c414386090c2e2ba42d6859f14c5009e00881c302e62b941c9828706e606c430d860908aa115c5888b3d163e0fd41d2837715d214cc2908a288023070c0b98ae507260e741438373036206fc5888b3d150a2c7c59a8357074a01d457583df14ee06e454d8af906ee084c380802703e62ba40088037154d06fe0e181b1050e182430b81bf15d60ddc5748a8b0b5a167c1f78a62837f070c0b98ae507260e741438b31162e29fc2e88aad037e375455c41c382e62b941c981b1165a2cac58a8481099a07ac0e18b2283d706c4596828706e62c1c1fa83e30cf206c4596860908aa185c253859f0b5a28d20e1c28706e62c1c1ab8aeb07be2a440f58af306ee07cc57483c91ad22a5a0dcc2870c12115430b8457143e103c2d88a62836305cc5728add050e0dcc1ce839b07260ddc57481b9161a0b740d881bf850e01245308b1716462cc476883a51a5a1bc20d8c28702e62b941bb8add06e60e741cd839315d22c3416e81c3021206fc22a81b103de2c1c587852102ae36420f7c28702e62b941bb8add06e60e741cd839315d22c3416e81c301e20d6c01381b903de0b5401b86f5002219fc03a820315f90b7622a8457150629e453e8a7f157e29d2143ca530c2e182416e85b1050d0b7617982e115a2052c16e81bf0362056c0b98ae515ba08e40128455073a0dc41cd88f3061e3d2c80a89c904f62c3a187cad105c208e4012865f0cb619ec34d8ff31532080c59842f382e62a7457242e185c22a8216ecae903720b744eb41838a8a0b4c1e38d0503050b8614382c90c2e18242d842df89ee14e216ecd2f05b70094019822f00ad0b66439840f10ed0b5e24c90b685ab0fd4699429f89b2) (ReplayFast.packedGroup 6 0x366c14d43118976134a14bc163084905ee1b3905681e71f9463e40db82f610ca030c7d10782247201dc377062203cc030803b01b60d52030c0f30622018401d83730b660e746c1801d0ae20e7c1cb80a10ee60a5c2c58f0900b5152e2908ca08a1b14845f141c5832e06440e24311807603cc3f18692852f1f1c3e58d9081e71e8407987a306e61bf40608f1a81e700ec3d1837301e6007410684db0dfa1db463e8c7718e630b414b839f18fd0a5e2908a711eaa1cdc1f9854a81e707dc286803b0f46036406d8061041a1e743b682971b3631f45fc807f08da121c23f801f073e09c41cb831101fa31fc1868c7518f203cc63247a1841a1e82321c6150c85040646583bd145d03f607e81008fcb148463f450d868e2932252c1290a1a12923f1c6190c1616d23efc41113c91f761be85e709f91f6e4d1841711d51f6621e88f28fab267c1e0888a86770ecc19d83b08b730ca42dc44b589f212d23e8c875077621ba139c3b307623b740d681bb04e51f163dc88b289d318d427447c38b0e4172332c6650a7117861a385e08f53426c76e47738b1a1e322cac5951c4500ee1bb87a91b0600ec31e8e4b0792083416e877280770dcc1bb87a90b6600ec3e18f9d00b60b242cd87c50f8e0afc83d47c598fe2e8c63b8c7d18e62fe423d87c51a351f0e1bb87a90b660b243e147c78f8e18ea3e1c06f007a0dcc1bb80010f861dca3e7cd6d1f291f3616485b28f9731fc63b87c98a4231f23e3c1c3037e0c0417a840b120d19be33782ce8f8b14842448e750d351f0e2c5805b1f2a3e746b647c18f160fbc66c47bf8c2a183c2af8ae28f3f0f0444a467f88de132231dc67f0c7627c417d89108ee7136c0df470da1b62f12363c95f0822235a17ec77317be0fbc65142258d8e13ca071cc35193e08c4601403b86ee00ea04fc8d1202d00ee3d4907f0f521c3423a90170076038c7ce8061013e083426d837300b606fa04fceff1b36089484f80b9013e0ce201dc70d202e11d43d48d6d1b3a27d401d84d91da603447be902280770dcc106839500de1e7c17e803b00b623cc0df9007046209d461147b98f7231f42cf8c808f7b431c7b647bb92b60ef444047b59112265c1e088888eef15dc7a187768f632b8c1db47af8992125424984f321151ea61bb87a30f3a08343d08f9d1202248214bcf1d007a3c6c05c82968f470834037803d0f43136c025479f990a30dc64b8c4f09a232323cec3730df91e2644d83bd13851c361bb908f0f1200746b6800106e61c345598920832b3e140ca426983f209a23cdc3bb0f611e660d690d28f2f1e4c5fa477f8c0a1dfa2f2c28d0bc9037e05a80de8437165c10d47958f2633a235cc6b9159d08b61168ace825304a400e80008f273ae400042e1841e0b823c8c1cb1e991e3e21f8e9487d30fa46a0461384f6184a3c6cfa71df5087e68c821f1f4115fe77d8f610afd1dbe3b7897a8f172f145f1827b17091e261bb85368ec31d8462d42fd97f62ff45f78bff09a22fca0d2c1a513e20bf450b43fb87f6160218ec31d059d1e0e2a987888f030bbc7d38cec8def14bc29884990ded1dee1818301123d1dde2c784008e3712d42b78326820304040e246b9800608cc528467f8e36238a116c003045a2a7a31dc30105ea24122d7c63b0b5d062e744818a880b33bc20245938ef635fa03ecb71186a08bc601401d8d7201f400e87d50eee078c034867686eb1edc09a837502b514e62c9821289eb0d1c31b84f50a7112de20b897480fb08ac3bb87810f0601f424c878a87f3420c1fc407d8f0208ac3bb820d15da3bc425b8141003a2c643b482d10f52078c7b98e250b023eb433f807d007e0baa3c4c551020d1e0e3c08b1c896f1e043bb822b0f061e2425b878ba106363a3c4c78104561e1e10681ee8f0b3fb45aa478389821dd23c0c0690eed1dfe0fb860d0a2a0b723bdc60d0b251dde38e801d1ed91dd6115820d09b51c76260871c8e8f047400f46578c1a195a39cc7390e8e102c4ea47398e72273a08dc11b003d1dbe20789768ed326cc4df82f5136d1d961cc84e28ec31d844df830111f11d86181830711dd0f0e74083c28e9b083c11182e180060b823a3c4150e73103c4e5473586d60db428547339dfa24ea398c1b3011a33b2375cb7b197608f4608401d803a1bac38ec63b212e14ea38dc98d05ee2612389c2111bc90aa619c82a91c811c3e2218441128107be0f78cf281bb254c06e401d803a1bac58e470d99de3e54760858f025105e60468e8102f20ce2385c5112011007600e839f1ee63e74375908f06e6101c4904709975a302413a8c528e07401c5c646eb8dd60e7c00ec01d0a6d014601280508e0324fc49b82f912711bfe21b89688c230af430846fd965e24821e1c17506710c4e2378576803b13041b8801c80bb0e941e1870b1991007602e8c870d721bac1068c07079a326467d851f01920ddc5ba8fad004a00d42038397191e0e941e1801d0e1e050479b405d86e20c4c35c86fd1bd233f470f8013002a2cbc0fb805c8dfb1bf418943f983c60fe434046fd8dd601fc1bb81f7079a3eb47ca870100bb01744904453847231da189c6ff0dd61ae41b88453062608345f984cf072e1bf237fc6b906e2114c37f83139b7a1ae4106851f01923ba45fe8bff17de0c4c5fd445384ee1ae41b886eb041a147c0648703148a))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc3f342b98fca227a117c20d045e012c479429f8186387a132cbff08a62dba117c22f0976012c1b8825b19e20652117c04b1ed906fe21380e0832b12dc46e41158a4212ca03ec4510741012e106807d022a07bc025407d841a01f208bcd8718ed01f60ca8117022a01f40df8920843f12647c141bf89321f9c2a8820f00061ff4139906b0b6d065608a8cf10095045e08a807d022e065402589210d7208bc25c87e70ffa09cc62881bf043e09920dfcc51045e06fc3fe42738a2200740008531053e1412132c76d0ab23d5a0dfc267037e165c10e878c837f36843b64195822e045403e801d011e012c49086b9045e12e43f387fd0a222c840df828d032a0b3c685818d1e7e0b9c1748fa104260714179863f0cdd06fe288804b003a33dc6f380a9035a385c48b830306021dec3198877077a38f208bc11500fa00740008acf17f2320424282730972012c4908b190fce1ff42888117037e11e4298833c822f1ff42888b210fce3204567801d08e60a7c8648a69051a09941678d8517ae041415c83ef0b2e04fc08b82f30be90a7e288853109aa13641be8597069106fe0df90c884e72fe45b48acf022a01f400e8001087a431c297853109b231dc6c382d91c9a14e461683211a1612643f3821f0ab106fe565807f14d206320c8c0cf0de5045608a82c900fa0644260807c8337300c11c8b7083232acc2c581ef037d045603e84c10b6501f63d2807d0336148c106822e80fb36cc106807d0336148c35c822f03ee126408a82cb057e15d406881db09be2d64846823904b6301c6c884eb1ab224ba08ac52303360454106822f216a418c0c8863d206e0ca41394191a0c6148c0cd8115041a08bc24c81f70d720a7c1678345032e06441ef87f5044e2c84155801e868b418c85a820d068a0ce43378525031a3d9a1a2c4990b761fac3e3429f841a08bc24c81990c7509ce8238cfd01822cca08ac20d0229076e0a581491699045608a81f90336148c35c822f0932076c26f80d083b7148c0cd81db045f38d43c241db822a07e403e819b0a4612641b8825b01c210bc6c883bb0782076c0c687c10a0e09cc45741db8eb618ec27583371ab2231208ac07d041a314206acb7516aa09ec5a0407d873e148c35c87af0402418c25d829f09ca129c0cd820d072a0dc41d8822f00fa0e6c06a81150c42244449281db123104565e484591799035611c834508b22d1a03ec52303361ae43d7829f040242d483184bb06e20e541d8822f041a0e6c1aa847509a613f408a8df71026368c22c80d500fa06ec3988f5a822b18ec7ef8121022a240a1aac333066e17bc2dd84f90f8e414c332434584722d1413a8b62845f083420884170602052c0a482fb045e15ec5a583a8845f0af4117903706aa2dba117c63b1fbe42f483989fa840316a42d585750c9d066e10687e3041a08bc0cd85230d72147425a8d5b00fe11942cd8b1916d22f5c5fc8a09004608041d18345059e32047978cdb07d231e479f85bb0b960b9c2fac1c50cdd119683e8acb064a119426444b5896a43222f1c4eb126914962dc8525208d147625a843c89bf137426f8286896b083429186b90f5e178c14fc1f9053d096e59787ea845f08343f1820d0fb6096c0cc820d0a460e7411784990c75096e106843d0a460b1c28e82c70bea13e43e181f7045d066e6c282c70a4607bc0cd8d8481fb03f415c419b896a105c20d819b20fa3d143d18a43066e0cb43f0419b857a066c25a84a70d8e427468c8a1d04b51b1e25d8523163218ec3f581990fb1066e08484b5082e10440ea852320ba15d42c58dad086a066c199832d0d8e28445028161207912d625a87da8a4b18f433744b5896a147645b85e284b7105c20881d504b636442928a10845f147422c822f1821045683980f5022912d682e85890b163cc420b84110a461ae442784b48fc707bc29147358e6a368a3f0cfc704e243223edc7e30a451e963c385228eb708345ba8239180d18ee7e38121002a1dcc11345e3873e431a2b6c3eb2039159e2b6845f0acd0a5e1bd8296895f12bc002452380961f847a785230b6615842ba81bf0fb6162c27585b50c7a18ec47188e10882178c1a8463b882e417c31d45239e9e148c3ad905c8a471fbc29187a50ffd148e3f784a70fc2075420b814b037e1f6c68784eb132a2adc5bf8523202213f421a8439088a135c4ce8e1d12751fbe25387e110061fbc47584eb1bd6110447147ef8782052c5b747e18fc216cc2b08575037e3d3c2c585b50c7a1f6c3f788e1082e26323f0c7e11e9e0f0463b47e190061ffc3d284170fc1200e43184171115200645b808c8fff0dc40df858b00b63e540d580de8ffb3cb467e47e5877a271a2abc55717791f8e3f284c88eb7162c0df45259ba21b943a786e10eb613ac3f1852508b23a7a3fdc5530a311fe6571812a8feb0f7c70f47f18bfa2ca23f7cdd10dc21d6c66684591cb51fae6738f5b00b51f9e68a8ce70802100c2508f5a845f2dec1178c3c8fcb126458c47e389d6149a3e8cf2d04423a0c111813d1d811c4604b87108f4713ac63f47a1817233e20edc1db0a02398a3cec3b10766185476146ff95c60ec237ec3c111211a4e22184410dfd134e23984fc820304041dd83c1116911b62c5849d0c6a40ac109435586aa0eec48a43559416105c48741159b22045406a429b88da) (q (ReplayFast.packedGroup 6 0x1ac213c0690075104e06788d28823414475b43f9895e015a1efc70f0e650f664d78445127d0f3e29f83cd888614d21d4c3b30762030c7f043919b2a2b5c237842086ab2ffc64b823d16dd0d261dd83c111510d1605f8ec4867b01041db4329877621fa046c08d19dd0c7e302831e864312ac293431f8c1a185429c43179a023daa18ac60d0c2a186429c4311847208fc60e430b8b9a10ca179c253005901360ec804c85d337dc584847885cf110421b8a4685ab092c016408381060f62154c0a319d50a1e4ff82f7142d09ce17f830513e108be43e83bd128908965f18bd104f22e1210ec1bb0e6107fe44b889f060a21920edc883077a25720cdc19b19a906961658158832b0ef40ca8415081628aa0cdc4150816230a0cacee3077a103c50f418b9962167c65a41318ed225ba03ecb79028e2f9a03dc30b0d9e0822025c1db1b0900b6025815900f6063c03e802d12f610544ba407d826201f40258053073e3912098c04b02b2047c03e818b0be204c403d802d032a1ee449f89911342224410e89aa832b062c27d807c831701f4025818b003a078c0ca418b8096056408f813100f600b40258159021207fc49f8891132226bc04b844503161ad2098c1310666007402581e500fa065623a867682630654000804b03ca056c098807d00a635f41998fcd03360e54400419b873e01f20cad0af009501f60258159023e01ec025815900fa063e16585b280fb065403d802d0096056403e81ff12f501f60d2807d0002012c0ac82c700f6014c01681091afa063c1128413038e066c4c8893f1356224437e86330d6a3c5404b86e703463f520cdc22f03361694732422f8b4a3f2a112c9870e020b2c3dc89911122268410ec4431c85063e21e818f21910696025815900fa01ec029802d1aa2371c0f28d450c721dbc0d281ff85961ee20d2c93f135622446a989ae832b012c01681948337014c0ac819b031d01f629b807b80f607fc03e804b02b206440298d7d034a2a047228001043a08940ee815b072a1872112c001043a0b2c85a9063062213e4308421d89b222dc2c386350b621f7418b856e834b0e7c03dc1ff00fa012c10684a700a600b40d28a81043a379c03d8e4518a225e4442897112da0f040ec8af71b7101ee02580531b8e012c03e821d0002089400080a702e201ea10ec04b00fa2a040d281ff041a129c029802d043a391462887b512f222144b989710c5e07642808af70a55087602580531b8e0872112c1dd01463fe210ec02d03fe1ed404781a5041a129c5228979110a1e6c4b941a58096014c0fc822f03ba3fe404582730096056402981a5031e07fc10e820d005a1ed4112422f8096056402981a5031e01f454081ff043a07e4016822f050e3ba42708eaf0a36161c24c871b05521ea2143c04b02b200b40ff821d034a014c0c7822f04e70dc41d9422f8f6a0834112c42f12ee102c4ba421d80fa012c1b887b683ff130403e4191835e06f40ad407d809600b40c8807d099236ec24a8493211608341cf82250edd064601681eb009601f42978531026a353c24b81af003a000409484f7032106566c7813503d501f60ca802d03d601f402541a583f2014c722819b9b1e01fc6754195809606546dd84c8831f07e403f8f3b19d6063a0cac02d03d5064619e859280fb04d41e68371080d014e0d68de0808f0db4023402d8f0e012c0ac81950d720b9c24c908302b607740d284c1005a01f42c6805309e60aa203ec49903ee33f40c8831f043d00b60ca804b0d720b9c24c81a52106056c0ee81f702b200b42c6805305aa0aa2029cdbf058a418a016c195009635f435c82e709320fe40d284c12106056c0ee82f3166600b40fb820d028233f403e8191043e0e8c3d48265113a26e43cf82f518fe2fe45b48c811b0e12040294191a0c615c428c407d85ce33f40258d7d0d7212641fc81a509820bcc022908300b6056c0ee8b33002a004c0fb820d087a3144685828f050e33643d4826503fe01f431a8101043a301c0c885db0726066a10ec23904f62dd20c8cc0709d6064203ec1ff045e084c30b807d0b0e175c265821d047238545ba421d96aa2fec6008bfd019e0f8c54641ff968208e45c641a585ce36cc02582e70932420c0fb81a50a2236d47cb8222834b0bcc746804b05ce1264841815b03ba35f435c83f9166600b40d681f7034a09cc0ff821d09ee1bda0ffc5310932083435c8cfd043e1e5c1178335062a0cf439c839b04ca07fc22c819a83ff2fe45d18c751902319463c8c7b03fe01d42b683ce834b012c17384992106056c0ee8d7d0d720fe41798b33008a07dc0ca81a5165e1ce410682e918a10696179851f00960b9c24c908302b607746be86b907f22ccc022801303ee05641068195034a0f347ca8738834b10f416581a519b20fac0cd839304ca064411c8b6d16ea17445a0419196aa2e346038bfb03222ff2179c04b05ce1264841815b035a07dc8238e1f05e636fc19087fb20c50c862c6849903ee15fc67b42f385ce126426482e71c3e411c02584992106056c0d682f30a2212640fb85310f2e130c2c88e4085e7012c17384992106056c0d68e1f0a2233dc82381dd03ee0654174c3cd09ea170a173c20d19e108be1c88d8d1b4e0e4c19e8f06832b1e1c02581e502b604c469d820d208e33c2025c22f00961e1c0ca42738fa2) (ReplayFast.packedGroup 6 0x6440a588df05a60afc566441d846a2b9c263841c88c308d4573841d0006083c1a3837705861ae45288191159a052c169908111bd107611a8ae705920d0e001820f06ee092c0c88342846b08d456682bf046a2b3415e8a891e822b84577847d0b4210743af86a31af6118211ac2350596182a11ac2350005182e00182d30c162a2211ac23515dd182e25381bd0c1606bc1a386190b6a055c2d2814912151f7615d8acc8fb7018c00f423f8b4208fc5324345868a0eca067cbab019e32623ecc01d00d2239a3e8c3ef028e008c2474793924a246457889108ea307343a846ef88f61bba037c06b00dd14d6653854518d90bee1d284cd0a690a2e0118aa48483140c145421185f60844120455d88de3d841134173806a05ca25cc02b08923c9c2ae86a080a308e4793400d9e4e0034028448f81de1514592413988e604e21b4c78f091d005e00b836887ab131c1ea447780d6343a063c041018d037e03580de8567089c23781f7097208820fdc1fb056508767d3821c880b414c20241958192065209cc4770271130e3c984c2892f07ec24b47c7a0c23a9c1c38314862f0c5c6b247c3870a04aa311cdff1c0904b6311812c8a73352c29c47c1845600ea3ddcb73019e325a310c22f0c4211144e847af8a3a1104080418d859e063479f46ef8a420e94691835f0e8505ce03a8021019e05cc791435f89121bbc324835f081e12b2309c47f0a42340c30947a3836a06b40cf43619e223c0a0b9c6ed0c8a00d41d2817306c117760dd82ef0bb9102667784088f3f370c176413b82760baa386c39d194109ee6018ba704f63282150c5c105423a82229c45320ee1e8c2d9815905920774747859b0af6325c5ff8bdd0056093c7af8c33090e366a229d0770f4616cc0ac82c900d200040ee8157025e04d484b87a506e63e3c229879f16160e6c28e85110e1a10f411d8e648f4b000421b87b48f470ddc0b2479f80d20004154429187620a441d9479b873614da128c25100591e5e6098521181d19ae113846f01f916e628083bb1ffd150e60d83e5179910762a1892c8707360c84b85b8813b346c350866b0d321bb401484cd00ea0e0c70a809d083a2af23c7c4c50f0f0ddc016431f863e10023bdc23d1af605143bd4785890a009411c82088ef734bc02c476f914a24823b4c3451c111d6e1d886a906e638a23abc92510e22b7c47e44b78bee12dc2e385c513dd1c16126803a896f3e8c2fb4189845612da066c1a3019a062237bd0910b4a168c61046eb84aa00b2117c9470dee2334034887d0dd608bc1e0894a8dd71bdc466806910fa076420a840b129a25242c587b7026a357c1ae8945015a1b3c4a786210e0a1404816894a8d9f162c82e44ff81721b3a117c01d09fe1bac11747338696250a398c4c706f11c6e2ac86f3807600b227fc61509fe252c38d902d129913fe28f871b129a252c37984ff128d1bce84b894c89ff1bcc034887d094e13fc30a8b0320ba188238dc415128d1c3e035802c8def105c4a346eb8dee1baa380c55900591bde1ca89470de601a443e83c11296410420a894c8de7251c20b88cc8dd70ec41b289490816251a02fc06900be00ea362c0691c621b12367c06900760392362c03b01c11b0e0b883b686870d0c1a3876c84bf133c12f44ef9dae35e2235c4810d861b14073874508d61d5c27784a90ac903fe1ed8d9501fe055a19ecf53067a08a21fcc02307f1170e0da85c28d8f09d45c4469580fe3a5a2dbc5ef0bd216da349c60f1ab63802343c0231b25191e1ab80350c8d1a06240847b194d1656097909483c70bac2ca8e4080d301a40f14677873a0bf20f1c1e31f5a056a332c0752095195e52d8d188c771a1c12a4621888611044a7461d9f0e2b8a30bca0b07762852188c3110dd5102618a84088c2304d40ab460988762b62301c2eb05de128434045f59a9231fa2f2c60d0c061f722e5c6431c81170e0dd8107068900de01b85450a6916ee7cc8c0483db158c0f688a08b6f13e429c459d86ca1bfa1a4c349078228322c9c8cf121d1646459857f8202158c28e457b992e2ffc11d8c768adb409c5bb408d80ca376202dc08d00b50b86170822888cb163410e430b86263d0c185428d88ca3252063c28d018d0b6e0a382da86230c445c0823b16b51416282851c86cf0d9c3d8455d8cc2003402b4559898e16ca28bca25117a0efc51f44558a2e11520e4c623039105a63c9816882df030c74940a3814605ba26ec1b50bc90a4626e8290807f07ec01f453f8002007442a4179802605e229ac3570d2914c630a865689db13b47e840f187ca03c20e4c3bf039114be0e6878e8a4b1a4c56442b38dfe0ecc15983448a4722cc20a851d95620f042ce451b8a3610de1b4843689a332bc6558c5909a230f228bc30511d90da61b484528a23226444e408d836606ec04645078a2a0872282c329088e0402194c7bb07820ca43dd44f5a02e134c3cb44f390d20f0422b44e196be1ed210ec21d05dd137e1a286a889ab05240a58b4e85230a4467c44c39aae12e628c8cf6862b181418a44b7807607ba25ac51511b112ce30e815a895f0d9c28b83b0892f1574082849487530ed474183a8892b0d14249cae30d5111d651f83c1117911965b880cf174d114e1a283b688a32efc60c8a1b18bd10167e38fdf080910de00f83450c110d261a488aa80d7))) (q (q (ReplayFast.packedGroup 6 0x36b214cc333046b27b44f480b9114626c46a9833112a1085e2538774842b27b44f184eb0b7108160358ede8387001c07240b981721c3a09bcf4506ae3642060c01f07a6070205cc0c10102070c05c806b026e03841ce8858826f01ac0708169069601a413585710aea09bc11a40b98d8a020406081c300d637ec05c8215041e0d2c0348fd9003a081409b81211fc603a410b83b51d5a38441cc8299065a0a4e1348c7a842f08ac1498c65069a32045b486e3058e1b2c12a8bf9094e0094242820914ae1e4c34f82e31ef104de0348dfb017208541028217069608ac00e813706460a4c6408bd716d20284011801f020a31e415783390576175c2b58bf88647379c18d8eac826f01a46fd80b9042a081410b8e991f5a04dc1cb83b4840b0a6463b4137811e0d2c0348fd9003a3fec050801f020e0a4c1a682050dc20ce435982cf026e42e2149c34b0a920eec48c82f713ed0816047834d0dc21a4c3598323031a04de12b81fd04f902e66a3808f069601a47ec80b9003a3abc14982050e52095c0fe908104d60d3463b86e1026e3fea14cc34b0ab209aa102c0b90532081414941c3936210340e1801d13d201a447e80c1010201ac1a782f713ba16342df80dd05de27b484f829d09d6277c75e85b912a229bc4f1434f80d223f43ef80c1003a27a4318806911fa074c1a786e50e9e1b9c383872700d602041bc847706ba0db44f1850107760eac56a8779074e02a44f6843506f6383c815843112a242144f3440d80d202ba0e1c069098e02ba060c081081a030477f89e10172007450a80691222070c0ea898f06ae282c30b8a190a02383c4aa8445137610762758dec881b01a420d89108183285c06089ea87e3150c1f083ed17950f266208beb17c90f1e11781cd0396225a1d1c9d7004a389a001c0030a7103f600180fc8707000c335408580060212041c00301050c7e001831e86ff000c1c1437d800616da1adc0030c750806001820086af000c2364347800617920e2c00303890d0e001865281ef000c07b43358006186a008c00300210cbe001837e862f000c1ad430f80060cd217dc003065d0a46001830e8427000c109428f80d627d2145c1630c1109be13782c904a909be01684c7000600b426285770a9a153c39e807f05922b2c137866d064a190410942879472290450a85cf12c509de001828f074509a6292843b0886111451e41f983f209a4013c1dd0552009a134c0690a7906e600181b8847f2a046df858d057e09a42d7823e84d3130411fcdbf057a163409986db057e114c82e866e846b1464700420b8312082c0f7420580d619b20f8c57308f106de26383c8835f000c0ee847082f711143bc40d982f6124a05ac0030b5616a425e837d0ade193a04dcf531a2a370a03ccedd1dd20a42038c6131cde01c202ac277040900de1228db2800f032405c80bb01b208d40fa8f05006e01e405a80071b86199c7414007819202e406c823503ea3c1401b8079037606b41558603058e08ac0dd80c90172036411a81f51e0a00dc03c8dd3055641ec16882c9000e017402a8b7309122daa02ecc970912320a02ac0c900ba329c5f08c8518da008c1e3803500a90176034801d0912321c6398c8917b214840a285a11261001e6e9805d0996026c0f9846318ce31b4635800716cd026e0db809b16ea2dbc5b58b7716ce1a0453883570e5d026e0d78c99190631dc64d8bdd0d02026a0dbcca5194e14d45f08c8518da1a041e383570d2d06be0d7868108fa32a20d7c007190e31cc5ec8521028a1afa003c00718fe32a45f1809b828a168434340078a42026c55287370046039c5f2800717a90176364805c826f1acc13e405d81d2017203cc0030592374c07481ad036a083426e832f1ea608ac24382c70576017602e8b7516e62dbc5b58b7716ce2d8434084cf06ae29c40f9872e80bb017464b8c99190631dc6358c9b18ae312c34084cf06ae1cbc11f405d872e0e7402e8c8d17c232146278079004607c4323405d80ba1484668854b18fe32a45f18c8707e215f202ec1af026e3114639805d18e906be6548be3190e11f414541378d02026c35f8737028a19145ed81b717b100de11a82c904d208d40fa8f0501b202ec0348137041a08ac129908106e20e5c1398287006e30c45b681af18d10a1e6448c9118760a1c6384037862e00dc24082fa862f2dbc63581af186500de01b82fb990e31bc61c83a5050f0b4c18b4037899a0a1c5b58b6716ba0e9424881f3006d0a1e1438c2f074a052c2d1891e850f0a1c0d78c66850f0e9476886f50de2198c37d8009202909ce5b48c7718fe31946168c8118e631d47fb81f30a8a124424082fa84d709ac139890505f22442135c287124d09a615d823581b200b41258235037613741348d1920f601a44904269817208d43d080b509ba09ac05b8268864f120c23f8ca4846b036401680d904aa03641cb824b000602e405a81ad036a07dc33a86431fad034e05580d2845b08ac38584da837b0d6403a864a832311542c9891e82a710347454003959e08d457383270686000c0a98a88800708d4573837714a20c9c1168aef00060d1c1608191159a06be2d1814b05a6242a0a9c22d15de168c11a8ae7064e04241a381bd06ee06bc0a98a51028a000c48582d30fb90c9e193822d846a2b9c001834708c208b420e837714a2) (ReplayFast.packedGroup 6 0xf0a0b6c16d002a411c86e82d70456131c05481b90aed05b60e3801521ba0b5c0128ee7066e05b43c181af0aed071e00a904717ae38c41ce83ed18f50696438892512222c1448c404387da2f5a012c78f1ba6009402181af027f091c01d404380862f5c0128db30456091c0258bf900562da41b88c73006a3ddc32c865b0c8a1a6c104845d06c60fcc4904043804a010c147802c8087091c1228025008607dc26384c501ea06ac0d98921027e0d6c1b8801f1f5a263c63b81a5063e11cc13384c2834b0ffc20283371e86040428e88b30ac63202012c4990282420c1158245048e06945b48bf91902009424282090d4219841b88f7718e5069624c9083048e0692063c08119ed02be1c29060814f0d1c2f6830f015d026e6e183fd013502961df8a2681430dc41bb80a7072e0e741cf80a1014a084c3c38e9900d212fc7d98421038e0914490876f0852031c7ef818c838f3ecc034808f049607f400380e51daa071c4908069003a031c12b8f6d122e3d14311827c84270ddc38041fb872210b2090c51d083222ca063c5311f29029e1bb802d014e06741958331066e00040fd8377098a131c320812100fe342c56584ed08e6084c2cc81c5018e0b82090c3970002029c0ce8ef5097e10841cf819904d6029c0ce81fb06ee0b82053c39703f60ddc053839f073a09cc3c3812105c31314047824b058e1a3c17041218a7a131425f8ee716663bd4000808f024241dc170c2fd0096249448c8871075a2442090c2bd024219e42e5833904522b0c590426b848a131c13582ce84e7029c1ce839f0a7a0e5c77a81fb06ee00b4199834b000208ac26284bf084209a41398245089e14446638cb7198a2df460c85a3090200940a5807a84e71314047824b1de60b1c347804b05fa1d5a135c371057a3fd483b89210a6210020fdc26b05c200041b88397076207ec1a283b30dfe1efc0da81bb1e2509ae1b88377058e0aec016855920ee374c1cb879d06760e7c139839d05fa09aa170c37116350b7e35280e709e23b1a157c161034e1b6418c42998bda084a140c78f0a7509d668c836f093e1e7a12cc3bd0321086616481b68277086409d423782c2096411b414f83ca0dd483640bd8352430a041c083007a079411e815721ba366c097846f066637547bf83130c7a0dfa041c14f007a0af404181e30441020e01e80690002046c15e814f007a079404180bd21320aca136cc63178609d460f423d83ca3a3a11ac47d047a12e2111c59f005611247af869f08ce1d2c54b42158716108a0f0c3870dfd020614180810a3107467568f3483930aa40ab41b7849a095401e82e0833f06dc479403f807e1e020aac635096d018e58581dd02aa067c0da8062835f00b426386ea82f732dc65e85211975056e198822e8227071419c41119efa0442086c113149102be2f684f9065e11e204fc4a1013d02a621e811718fe2da45fc848306e2280c01a8c72811b004c046406380d2000403181ae814702bc0ad89e1014623f40bd830112fe131c05440af82b6278408689e90c6205ec05188fd05ee277405780b91146074405485bf13da26c440a84eb03921b847b185610fe107262d980a882b70ccc4f68235015e02e445181e112a2056c4f180ad009a26c20adc50f0152130472e40af8172228c05480810782056c05789e882f7028c47e8c770fbe02a405c88a307820ef44f489e30a1e40c20adc0a90172228c1e083bd13d21dac4f14119826a06ba051c0a9047e046430a858b0b12028c19e8dc30452088c0338730814702e4451810d13d202a41e080a3098e00b44bf8afb101d028e05481190c1a028c31a823f02b60f5412641198146417405440a38172228c08689e901520f040ec89b1010227b46a984eb12a20cac74e89e71bee09b40bd8385014605bc08c845282f702e445180a903b226c44f6810d13d2354c4a8832b13be0f042de8d35086a13ac317823f13ba0cfc4f182150a02072414089e11cfe023c1bd863d0af20e841a185b082b725fc3a68774821b02a4260853701520204057c4f706d102a605489e1021a0abc85788fc815302bc05c88a313d602040ad80b9114605ec054808113d6103c4f287c713c618b44068049005905ee4f5862d0152043405c88a3098a0a640b3895102f627b431b84fb1362359c78a80ad13c50a664f580b9114602040adc3bd0532278a054c0a913d602e44518081077a278c0ad88fd05331f1c20789e48153056c05488fc82b704344f58081060a0c1c17f89e112fe277431f8e1705be06ac25a40a9821a02a485789e0815327ac315810d0172228c18182f912fe27740368cd31362254478a8097051602a405689e71b9e278a086c9eb0172228c4f48629053227844d8810d060a0c0c17c88fd12fe2774036813319a625441e08e071aa61b9c4f6872705c6056a086c0af017227a445183c113d20a644f080b913d6228c20789e51aea1b943a7810d1012149c19089e3094e25fc1b2832380da0de2086c9e90532278405c89b113d6228c20789e51aea1b9c393862909ca13ac4f6810d095625fc77082e38172228c0d481dd12a23c5484280ad13ce35844f142af828202ba086c0b9114627a414c89e11aea1b9c393810d086a35aa086c0b9114627a414c89e1160a278c6ba86e50e9e1b8c3b189eb0c520f04086840f0bfe27942d38ea70ac2)) (q (ReplayFast.packedGroup 6 0x982124c443029e165c2c589b513b2093c17c8248829f276c0a784411399053e4e6826104b223dc09a8069029e357c4de85111a7d098620a89d884bb096447b81dd023e184212cc4171399093e19989bc849309244e9840b1399092612489d9082a2732124c58b139a105c47b80691d4e14443bc41a180020e541d983b10dfe02fc30a8607000205bc00f855b03420ecc0dd81ad02ae1e6405a42479262178c47c412d90ea21e4432886b025a219a11acd790e2e386a118c3852111048e0918dac839301a408f81dd00020722113c6d50059046617682ad094903f61188337065616040ee808d00d2000408c815700da3a3c113813d046a0b3c07e83830cfe090e3ba87b902b908d609e83132106132411a42278e3a0774046823100da0cdc19582270b0201a400081190f0e08d63ba81ea844f160474790dd044e0e0c25082cf156607da118d077041902360348001011907ee034800103f636ec210420985f6094a0cbc0ef05a60b7a013c197004e0824016420184023eda10ec7b91dc50806262820c827b047c22940d38782034a02ac48300a9011e09e804682f31e3c10041398b1e04e200bc015002d006e00d8178800713e400141e3a0ce0c2a066c1cb019904ce09981e2842711bc1b34209884e0cd206bc0d70a35080e12c886883ef15742bb41cf8f2e30520aec21d046a0574101404d809a35c40d186d70e45057611a89af043a24fc0ae89ab003a22444bd80971d9a08c20aec235135e087449f897b0c4a0f640e781f709d61bf41dd81e71332037c27f806b0176057434a8981011e04b4345898b13521f0c1c2861f02de22b2101c9910406087411a83d9135e24fc1098209135108d611a870f112108d611a89ab046f0f040024235803a224410e893f12f6025c72b89991d0e19c437286b50666264210ec23513560cc44c88337043a26ba11ac2050dfa0012118c9990c7e069210ec9a10882007444887e91a7e105c1de88e903d61f1c4cc421382c618cc00e889103b203b43c883ef1341082600e88911a7e0ef44cc850f070a0ec41b281ea840726ac4d78991127e0f647dd889100d234fc80183bb08ee26620fbc1cf088a13ac20e85fd1c41070e0e180e0838f014c6b741b987521dd20d2c50f050106467ee800106890216042811a831b15442fc41838c6a048c0c0416d9aaa1b4c11b41539c3e3f84299410f83220eec22b405f8026347402f8ef5052103e63168629137903b631390690bbd039e7419005076d02d61d8834501f21efa04ec41f0e85017617a805c80f7190c10e405d88162802028c7750f6a0012017c6ff076615442a985c2801f425c86c400d842616ca002c00519360b240068005057e326a006cbff001e003464b8005193606945ee8adb18d603bc0288c3303ee01ec5b7835500ba051c4eb810f07da0f941d186990d4232546498c830d5a039c330839d0aa2128c7418ce7149201645d2847905060b440058031005e072c04b84cb04ba0a8c15285c1055d01ee5ff81a517ba01ec1f68c95073a0e6c1c98ba5193210bc04e8c8a80f7003c5ff8c6b007605040d28bdd001a325c2bd8e8a80bb2ffc0068c97034a2f745b7835516c9014663581a517ba003464b802b04621c64350866100a20b6c5b74051834a2f740068c97049e00ac11887190d32191400783730076320c0a081531a65003e006800f049a003c6198005193606945ee8c77058605b2007c005193606945ee800f048631dc16180b4801f2ffc00781a517ba00ac115800d192e0dcc02e8c770b4a3d7a007c255001b071c3c381a517ba31dc0028c9b00920afc05a40058306003400283770af500160d28bdd03062ffc0158c77029212142d183e919261584167829d07de2b6c224807b1e4e1a64350869f001e03b407586ad0cfa1d2c36880050ace15a418484ef039a35e4234854105a21b8c373818d0d96069c62582e5050a0982006c1a517ba31dc0a485a303062ffc242802b07de158456d8b6f04ca06e4006878500a201ec64b86a10d3e03b407581d7014219f43a58ba5000a159c0658a4f1af106e60a383ef0469060e0d28bdd030631dc15d80b50059060e0c18dd51865060e0d28bdd18ee0fbc1018b6f06ee325c0c181b8840706945ee8c770046080c0dcc2bb18d5069616381a50af606e45ff8c9708fe0b2c64d859f057a31ac790875f0eb21a8c32489d714ca2dbc1b98c82837306e464a83eb0596326a0dcc39319160e6c0dc41c786ee2dba0d2c2cb19362ffc63b837716de0dc40d28f0c837332645ff839d174a10bc04e41a5806a320a0bac5a11edd02d60ba8bff16de008c11580b5034a394a05ac16d186607dc0ba8255021213145ff8483090a326464d80b5114e406a0d2c6a10cc2405476c8c8282eb05b4619824518d6325c5b78f590592326a0b6cc6b01de08ac169816d16de008c0a2803305be429a0b6c20f02da0ddc126416d98ee31ac1248c9704560b4c0a485a506e60c2464190bb0d9901f626a807c820b179c14c40a98f7e137a021c485082500961b88499002a08a476e904721ba05640128283098a129c05c804b0349009601280a9008605b4082839d0a5105b600a82d7004a0b3a054c025002a411c11590dd05ae010c05482cf020a0e6c2944025802a12641148019004a07dc0b684730f0606a40da817504e233dc30385731a8a) (ReplayFast.packedGroup 6 0x258c0a780991176013405980b7142a1a143708814815f28fc0518963013222ec0a78097039614fc5208f45066628543168f3d0dce1c9c344867301523a1c51c8a230b9202bc21a8d61071a057c0bb87db030a04246c040af813222ec0518963039602dc22d40a98e4e02640518963039a10ec0b180c10a39028e002821701ae249405180af0151035e0a68099142a013c0eb8260818b053450a40a9813222ec2268a390a3a076421a853f0166077450a80ed0ac2064c054811f056902a600c80bf1c26022c06b87691e6a0c6c18b80a8815f067405140ad83b2207a051c0a306622852051c633023e026445d8337015e05b40518a3914463e4c05687ec815f0cdc52080990a3a02bc09e8a39018a0cac50340c5887228fc04c88bb02d603043738814815f028c09e80af147d028e19b8633023e026445d853f02da28e47c9808f0552071471f80c5014505b6520809911760764780872b0dd20d420a6c14d147e2a0431e80991a8a14740d58d5f1b2105362cd80b31e8904de263907e82170ccc52040cd9482189404c88bb019a1b9c79e40cd8132147429f80cd124a3644027903104c2131c30e40cd888a026445d851d0a7e037c5198171019a005c51c81b7017e046c2c040cd8d12033429740df826a357a058ca3f0132147420780b120c228ca060c6dd081e28cc1b29061214a0dec1e284248173026419b896311760ccc50a8633086a112c51c816314962732059c0b30662258a059c459029e2a0451f80b3016f026445d8711147202be057840f146502ce3418715013214745408a3f081e28cc1b2905b015e41841e28297147102be04c80af0a39000e6dd81350a7e0ba42e68963071a0304222824f06da29041c5800281630e1c1c4853f081e28cc09a824e8007112c6dd8db7036606a42e484070c0a1854001906f0bed02660e1809900d202cc6c8409980d214fc10281371472258c0b18a15029e02e4034892503a60d044298a41050e39a411a843f01321b9c36f8ac70d12355413c81871182042c0de81270162069a059c1c3016e01ac0598fbd01bd02ce05c8a15016e0dec1188a230166142422c864d0d6902de4e68069124a070c50a81d3017208c451180b30a1201ac05b844d0896258c520848d1cd22f3c50386df1e8a083c2ea8f8b02fa35544fe88c10e26095c130869d029902de0e18a15017208c451180b30a7e02dc7058963140e1ad40b686de8387079c124806b0385037e29f80b700d224940358f450b16084420280de842305240a38b7a81bf2d440a58bd6816f077c7078cd701be02dc3a341d782823d146c8853f03ae081428e41d7898e1874818404f9176013c18081d71ba21b8c37386ab0ce6084410a4217866e2902108c8bb009e05047a28d912062357c805898f1fb627f405182170421085645d8a230a3a35720dbc06919ca147209fc5f1034104b63d7810100c20d24459857f0ecd03d61b281a081cf05bc1b0407d8b8e17144f78fa280831ea4110804101cd01161248001066601f46a286050c0e18f431f9017025a0b2c15e8045036e08543b882ef027e03d421b8270842b01141bb804500fa351431e863f0666405c09682cb036e00ec03382c70e0a08a403e8d450c7a18fc09682cb008a09241ca8373077209c20dbceed00da13246cd8242808b0114016412d80fa0ccc6a2863f09a618f40969077047a1654106901b1efd04b6199807d1a8a18fc31e901b066601f46a2863f025a13f426b86f3008a01f46a2863f0c7a09241b9833b04e106667fa83c8825b1bcc1bb804480fb079403e812d05961c6a096c1e50de601141bb833303ca1bcc022807d064a0d4c096901703320b1c0338249049a06dc1148ead04e106de379806704920974138412d83ca1bcc022807d058e019c0d5824900021e3c81c8dcd025a09347cb8fce83330b2c03e412d8c7e41c203ec1e50de606b40d583330492000403e8265025a18fc83886011b9a0b247cb81b6825b099480d834709ea18f4725821880fb079437980450e3609241ca837707360dcc00287b905fa0cec771404783321ac2022c33304e60e541cf839b008a011c03e40458f1e0112023cfb309fa134c80888b7008a0dc412c804680fb0e7c070839b072a09cc12586d504aa3b641e5901b034213f426988b71f6604b412a824b09321b54198807c825b0794259407d81c23ecc115807d04d20a34291845080fb085421084311fbe06d47e9831c808f12fc7d9868f048a0b1c19883250f2a01f4134842108623dc40da804680fb0384146812d024201f2022c0e10dd60bcc1bc82c705920aec02282fd04d50116022863f0a7638bc6e682751f9d09ce38082c9035d09c63e2800484d700143dc847484cf109c75b87ce84cb131c26285f1203500460da81ad0b020042130cf4f04c224f44cf8415027a0572130c261134a102c4cf426184c226b44cf84150d9e0572130c99f026a0984447841502ba357c3da8979009b111402642618fb2050437941cd839a10ec52c425d80d600041b98b370f1a0adc0f0851484b311cc26b86fe832b24840348195033508fe11f802d00ca096484b829507f60aca12cc02d047e437412c90630529096625d802d047e00041fd829b01a104ce0998f1a849f04e46d84249873e1b120a7c9cd029e102c4e940d981b21ec20a7c25d045e27340a7824920ba)))) (q (q (ReplayFast.packedGroup 6 0xb1c83b4043898a13dc27d801d0002180412986d504020e6c1bc804501720e54490843104360d940028203022e05fc63d401b801a006c165809e8037003427b800106d21e3c00d824d0485006e006801b09ee00041b4839b073e1e3c05c8227211e1804022837308620f0c850821d00860af402783910abe04a424387390f720b9c63d8c9f174e300c0cd80951ce1013e10e86571d6e080c3dc80988087066402d401b89f6003600684f900361e1c1b884c7027e14744598001032a106420880608037003400d813f06e600b4021800d00363b6409f401b8036181c30a85b50a45010e00d800d09f2003c046804300020de424d81f104e1010e106860f07360e5400085f102de03d40d08431075e0aec163833706661efc83b81e9062d006e00684f9072a000400d800f041a010c1da816f095e1aa405f8479036a06b415b82088087003427c801b011a003c0008379014e09c200dc00d0be2003427c8395000213a400d8373076209c200dc00d09f200041ca85e90bde0df42f080c106f1003600d839b09a613f48088fa9072a0004006816f009e0ec4354838f0bf20dcc1b880530086406c3b980c1059a0b0c05140438e022482006c0430a22003415f82cb00b5010e164851d02020ca4223839b008622cc2bf8ca280871564106401b89fa3ea41cf839b072a0004272801b001e08341648043058e018c19887010259006e7d4839f07360e54000801b001a144421b811d01cd006e1cd839f0002406c09e80ed1f520e5405882c501cd00361ca839b001a0e7c45b84fd1f52000400d80438d520e3c06187470f45006e28e87af04da15fc459813d01b500361cf839b001a0dc4043400d873640447d48395001a09a47548504801b0e5445b839b073e003415e8fa904da006c28e80f50eb616cc490401b87360e5407b8497079100361cf839b116e134c80883950002016c021801b018a0034215826904da2f042d183e308e9006e124839f073603e4068805b073609241cf808700860e5400084f7022242842838105073e00041cd815d1dc60f3418880e31b3e00f400d8f1a81a3016c1cd8249073e021c07f811101a104160828709073618842d28cca820b16842dd81ed0f11034627b800104aa01b406840ff8736092407cc0870342147408085110652111c13680f78afe16cc4594087872a1e3c3c383770342147408083290456131c22388b30afe2f0c5c18cc102e6330a021c249072a0e7c000839b010e010c07b878f0f0e068428884c70b22317207bc05b07360924000839f072a021c021800d01ee116426840f786f2000401e80f71b3e04cc00dc3fb0236020c00d40f786461ef2021c37106e600b4128822b0172128c2858269182232fc5db8c5900862dea043c05b04920e5400088b7010e1e3c08880f706e6089a07bc4d9073603440fd829281a33f1c7ef84091241016e1678249013e0e541a380d1114e22dc1cd839f00b6063400287af0a2214745e083f107ca1b1c5e9405b813e229c124839f203622dc1ca800100b60dcc0d740ed8a3a036e20b806081a3027c45380b1872a092400084fd203622dc12c804f02f20e7c23280c081370de404d8250813f027c83b878f044e423c816837309f63d0c068409f8f1e089c847902d0076019404f822d0eea04140fb409f844e0dcc3c7908f00763adc81681ea811b07d42c388d109f90146165805102a21c02028c0b11b7e01740348001027a036c046907702ae05640978135001e0ddc2d990971b063e3c0e08051000a1e9483f826901c63c6c6cd809f047e07e41d0405181b60564046837700d200042c08373212e0edc07b80b10116056483b8069047e04cc02840db81b6063a058c2bd057e02c40ac405d80ba036e263878680bb16cc02e80db059a3e4206dc0050b66017416682c51b7e425c1cd90410726036c034805306f21aa467384e081b701742d98393023e360c034800100ca0dcc3db8f7501b62cea02ec5b302b2003c076844b0726360c05e843320ee0dcc3db8da50aa203fc0f2909707360e742c083b7000a36fc84b903300d206dc08083490f6a17d428884eb00ba3bda076d0970b660e6c819813d1675035e09281270ca10346490873d20ce0c7a066c63101f226fa062c0fb0e6a0f6a060c37304a202e42518dc3076a08a205cc03d11a902ce24c878f099102c61bb85b2815f09540ae40a99d32351c1ad40a38b86124a007c37705921ee42d980a3001e01ac0028393072a14dc28b82c705f9028e106806706e60ddc191800f00d600146ea81f5059215643dc82711dc614dc84786010f3613ec02281190862080c04cc2e718f5003e007820d06ee07d41b9832307622cdc37f817102722482007cdd5041a0ddc0fa837307120e1c191800f12420c547ca400f8e36003c068404f88e60e1c2ce404d9bb62f12001c04d147e000c520804f01662492027c141009a3d12001c04d009e0ccc50a8a3f0146258c057826106061d4437380b101521de451c840f086a000c519404f815e098404c8925009e0ccc50a404d81722854026810a8173028c4b180b9148203343d640b98aea14fc05c80b782464172057c0b71482028c4b180991176053c04b80c1142a0a2c51c80af0a7e15d4263818311a1030608580b7815e01360518963013222ec0a785d7009a033406240af9e8a02bc51f80b38146) (q (ReplayFast.packedGroup 6 0x1840a4800080133dd478f8fdf022211341b5838d01f9001e08b80e480032da40078b6902de00140038009072e0024000837300ce0e4c5fc822b06ee002c5dc8bb1176e148453880550e75002e1158071004d0026021800b074200042cd837706e601b400489210eee112c2b9810d1b96423c00b400b86ee013c1ce800106ee010c0368f2508b205ea000c00b00360e5c1bb80010025005e09080608027166c0ca81b9157500061cb837306ee2cbc00086050c1a185416e83b1002d002e00d800b0076004c09a8373080e163c597890106ee039c1c380178eea03e2009c59b032a2aec008c3731dba01941bb838707121dd40208e230efe00fc008905880172fe463a85d1174500261bb86f702aa17440c5400782de2da4004800b18ea022c04c801706ee423c559815d00b60dcc0218393025a004c75b806500d6001c0a981f7079e32fc1f7808517ad001e0a68703012e001a009c37300260394490409981160ddc021843d01e6053a045c397001231d2005cb6902de00241bb822b17f2002c6588071176601b4027837306ee010c04c8f450b6615d484b839d0762049c657400b96d205bc1cb800b17f208ac1bb839300ce009c08a80710e762edc02ac74500aa2e74045809d009e000a04ec3ed07c22f5c0768bb4804f0ddc63e400b86ee1f22004c3770086133400481cf182611ec1b9837b0b5a302c244835f095a1be439b83810c8a002c38f40098012009c1b9837718fa1bbc63940278456010c04e90c9004e04ea04ec043087900260218009087a0ddc04e8c7d022a1cfc35182cb0e3200ac5eb409d86ee16cc0ae837718fa01b40238bd704463202004c377013a120c021800901e63482004c48306ee1d043a486ed0d46081c0048373074a32b204ec521013a348a0b7c04318fd025612a81ef012905b628984e281af1ecc32a8a6b01ae1a9a0b5c033023f133c039802100ae42a432c86ad0e5a0a8412f40cd8a3e033207bc11f01ed057e78d8e9082af08ec0ba413f88e604fa092c4c7024905567f3855682a303841828060827b04f408f805b02b103f62c580e4818f05445f040818102031c10f858d0bb902ce1a080ab0d2101be09a8e290a59006e1bb804e802f005c0aa804e802f143c00b801b1c6601bc0d2863f0c0a1dac002853706e202cc8178d6f214206ec178876d01fa0e5c6c3415586ee0dc40e341538c6e37240a941518a1a0012003c0070571053600381da80a7001c0294011800e0042000c00104cd011e0038046828f001c13840b7800202da013c001004d01ee000807a810b000404240b5800202d2017c001005d04fe00081e08243001c090413b800e14f209cc007078d04b60038ee28257001c23a41298002082a093c0070f5d049600084e882470004361411d800e0d2208dc00709e50466000849480c3001c030411780020c52089c0071dcd044600082e8821f001c0ff410d80021bfa080c0070201042e00387d4820b001c19440ff800e147207ec00705b103e600387b481ef000415a40f580020fda077c0070a2103b6000904c81cf00046d840e580023e52071c00115c5038600388b281bb001c6d540db800e341a06cc00710e9007e000801e81a3001c44240c9800e2232062c00710f5030e00388868183001c44d40bf800e228205dc00710c902e600388968163001c44f40a9800211e2053c0071125028e0038878813f001c445409b800e22fa046c007117901ae003819a80d3001c43b4025800e220a00ec0071191000600080078e1e01ac7d9806b01c2029c03481c3004a0234002801d021e001c4c78920800f009400e80050386029c034808d021e027c05d821300d629bc34a80070bb20ac40514007804a007400281c3014e01a4046810f0e1e02ec109800700d60cf4125408d811a1b14054806b01ba3e5c3878169014e001c12483970c86026c79781b1014102a6387806b1602037417782ab037d029e38780070961028e74c8678813f02ec06c408d8e1e01ac06e8f97011a12d2012c00700d61c3c12a84c700d61c3c12a824b093203847d98e991f5a01a41b88921080e2cbc201858f0152077c1cb839d08420f747ef8024813332c42908cb2812b013c130407d994a329c2ed8c9e800f092403580e1000e0b2404a82c705760cb4050806b041a175c0fa825300fa2f5c63e8c7f19022da4632847b0fa101f624e833300d603840028069003a01f475685b3021d01f60028069003a3d4c7a89055021e01f40aa876509d10256003824900d603847d682c90576127436d8d1905d636b46e98399025617ea003c06b01c209240e180950592001c0358fad02260c3416382bb0142039474c80c903ea0834115809f01323e7c09d84b50ba61a5413a8378813f2f8c5ba8c6f1952161407790931f56016204cc30d000a01a400e86810b66236c22b8cd10a4213ac5f086c1194d025604a86c50592028204ac1c3049201ac36282c9000e0b1c15d8bd71f5a31fc6408c6518fa044c0f980ef0a8a0c341cb82a718ea0d64266839d204a11aa046c3870ff1003600d82490019016e02d8087823e03f2031cc6f174209e4621405b803638cc01d40539a7e221a027c01b0a6d004e009806e808b051c1f785a30ace1d7433e86610219010e124801b001a001200dc395003a010c007801b0009010e01684f7003a00041b486d50086) (ReplayFast.packedGroup 6 0xec41e880e2803f000c05d40198a061af43a985470a56083c2538015849a003c12940138aea0602008c04900010036001801d00b5002e02d8003808600640068003008e19dc01280190de6001476c800d072e011c011839d005e004409d800b04dd004600c800d0006011c00a802500560fb422740038026005400c802300060b2c025803e8007003400c8005002a008c1b98397008e000c01784eb002100660138025001a010c00a802900be006400f807f00560ddc1ce8fcb089e0fb400285210005006600c80f7022500ae012804c80530564013c00d05960112012c2c900270114006c0290026010c0068cd918a210f400385a306ee05640288371000a01e40154013859600940ac804300260ddc0148025150200540ac843d1df201042d2815d01061dd2009c02502b2021c012815906ee00a415f804318a2004c1968ff10aa9004e012815900da00a40128043087a005477c85a5057e056401381351a3224043ba8012804f00a40128043087a005477c85a50672314415f80bd02b2004c3ba803d0aba04cc13182bf004a04a4097810707ae3d0c708800500ba00e4013827a8027004c0ae404180da0092014c00f0d1a0096021800d802a00140068025087a3144014814905961e2a014c6f31db201e40274025887a0054011800719b20ddc3c384c701aa052c2d18060801b008c0fe800f041a0b24163800d098e012c030803f0052028c1e08024805313ac2b1856d005100fe49484eb0005008e2eb8043007e010400782c9065a0b1c15d804507420bf46c680228083010c19b833300aa15d42b9805302260e5c09d8005023201048644053865a00fc021805280ab0cb401f8043008a014e2aa8c50808b02840034023802a08940318045206a34dc0118481091d00fe1ce803e8083019c02c403f807e010c2f982c700820014196804503a200e420c820d000e131c01540458d7608940a2800f1a6d010601f85eb0be60014021804f06660cb415d81d10d760e4c106816d00f6049402a403f800a010c62885f3007e013c19681d0807f010c6288005065a074401c84190e3600aa01dc16b048100c61e0862f210a1c943a786710e421b4c6aa872b02c610ec0ec83410a0602ac05982411ae6034c03b8d431e322c0c018848b00e6024c23d80d7023d00460088002806f016c1e080a6804f00fc22380448027019409e8037004e004c21a80531c8624e42c18970804f04f41ef8027132634fc01bc03701be00ec2058040804f04f40328005004e0f040614027806e037c01d802700ca3eec205809e804f01941e080c48017009c0054067804e0542028c02700a1000e013800280cb009c1304061804e091a02dc027029d0166013811c80ab009c08d404f804e0182022c02702010106013810a807f009c0824039804e03fa01bc02701f100d601380ee8057009c0704029804e0362012c02712650046052809a800f001c0128373072e0e7401380050f7216cc0a3812b00520bf2003c7b90b660094021837300560e84008815d00da009c00280e1027e0e2400389208023009c012804300560e842d9800d03fa08ac0c48011028d00ae013802506e600143dc85b300920004021800d03fa0e4c0708edd021a00e409f8029166e0cec1d982b70b020222012c00d03fa16cc3dc8024803b148400a400d8056003c002801d001a005429085b30f720b1c0138159009624c2015c027000a007400680150a4202545fc8c090b4216cc1b9802b18060fac001402b804e2fec60480050056000c1f18c01072603ec5fe8191074a28b2015c02718122f141f78002804b07bc057401d980a0b1c007801d04562dcc3dc85b3194e05645f083ef01b900760078b7318fa329c021801d073a0b1c03e804517c100760138043002a1a040078b7318fa052c3dc85b3194e2ea40158c8d00ea00143dd80db003a01640b281590cb2197c32e82c1011a0094376874b0cd231b41f186651a5615141f3856480570e4c0028459193d00a60c880fb0169005601a8b75002a0dcc6434015806a2dd41bb8ca5002a32a401b8c0700560e745d5802902ae31fa00ac2cb002900d601a8037858e005201ac0490dd601241b88c87000a00ac1ce83931756323c0b9822b005900ae65084590009005600a8c8700562f8c5ba8c7f06e232940028035180e02541e0877a806b31fc65285a500562dd40ac8be3028a1f340158b7517c6249c03483ed0e1a033a00acbe300562dd463f8023006a00546038f0b0472117c22e83270d6e29240788659193a0b54322855109323ca405483f31f1e4064081838b1b6e06bc0f14015804e00fc652835d005605645f18b7518fe05140028015045608cc61c803700c23b7414f8122802b009c01f8ca500562dd401a835d02b22f8c63f81451492196432280151e5234cc2438c39048a00dc12d88e4802b009c0158b75006a2f8c524865f0cf61964002803f194a0d740ac8c7f028a0fcc1fa8c9d002a32a41f780450efa0fe422280e9194201841c98190802b009c63f802b16ea2f8c2a88f8f1b4a005463781971872091424c8e1f006e09dc040403f86ba2ad4015c377194a2f8c1b9800f190e301c244802b18fd00ee013826107820322015c02b0b4a39c2013c78f009d006e56b8da30b1e3ada00bc4a11c45004e2ba80b6801701240ce808f00161164764400b8392))) (q (q (ReplayFast.packedGroup 4 0x4411b80d08023004409b80030e720014036803500464194037836500350046009801102ce004c0018011001600dc01089c1017e18c431083c11ad61c9c00c4021806e004c001800b045e04e401287f701721fcc01040258026000c1178037001600440128447027201b46bc86e70dbe1a246aa90770212061c0d18241041e0b1c16a4025818227447dd89ba8023002c001802701a225f40088fbb045d004609e8010802700dc009806500061f4c3eb80d103b20ccc01d897c802700cc6d78033006e000c005801f0c72010c3d387ab004a23e43998013006223d2012c01f00161eac3d38025066e08bc22188f0806700dc019801f0016000c47d87a70f5600e401dc02102b5009628190b300762b7a010c3c10c5e02ac1a084451ae2008403b80ad0e4205840498091004a3432019ca810079008628180ab216601dc56f8d6b09ce00843908d5504820a240198d890d5e015a01ecea300061ce201dc0ab0a0635ac58180770e4211ec2548d550da600ec6b9403983b2075400f4037800600dc002402986ee00b426383710006001401a8b37027e03d439c40118de600a40088164805300e404380288073000c3b0402f80060014015c3c100b500a60018cd30261009e002800b0782000c05c4025819619540a180eb04fd008e1c283651d4a) (ReplayFast.packedGroup 3 0x5641668006800b01b400440018002007400240098052000c02d80430f960054107800300b6003408788db0012140c2a38d550dbe00443dc85a500150046001810f00b6033479e89be801b16cc0218005001a002e1648000801305a401b4001980a0024000802c801307f4000802904a9000600880010282000c036837300ca002c76e80128003000c000802906e623cc7b6871b1b060024839400180220dcc000814100da002c0328edd0006004e3aa80048003010c02480010052000c02d80c70292001400f80030055004611580290f8200443ba801702be390415f8006802300141b98edd000600d2005c0030016)) (q (ReplayFast.packedGroup 1 0x1454080b1082a0302002c003005e007c002841b0161001600080030c7a067c379400180520014016800300b6010c0078000800b00a400480050dd6) (ReplayFast.packedGroup 0 0x8003005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24076 : (runProg 6 (evenMask 217) (s24076,get4 s24076 0) p24076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4302 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z877,Z5640,Z877,Z877⟩,⟨(R Z2236 u108 108),(R (R Z7209 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u65 Z227 65),Z4765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z6088,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3433⟩,⟨⟨(R u65 Z449 65),Z4980,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R Z6488 u92 92),Z1411,Z1411⟩,(R u63 Z2814 63),Z3670⟩,⟨⟨Z680,Z5220,Z680,Z680⟩,⟨(R Z1894 u38 38),Z6878,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3031 63),Z3907⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4442 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,(R Z5818 u106 106),Z964,Z964⟩,⟨Z2303,Z7291,Z2303,Z2303⟩,(R u63 Z3265 63)⟩,⟨⟨(R u102 Z277 102),(R Z4798 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1254,(R (R Z6180 u24 24) u88 88),Z1254,Z1254⟩,⟨(R u113 Z2635 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3495⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z5036 u106 106),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u94 Z1482 94),(R Z6630 u104 104),(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2871,Z3758⟩,⟨⟨(R u15 Z726 15),(R Z5296 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6946 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3086,Z4042⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z995 u24 24),(R Z5851 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u48 Z2360 48),(R Z7342 u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z343 79),Z4891,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1322 90),(R (R Z6294 u24 24) u88 88),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u100 Z2690 100),Z7793,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3553⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6717 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2914 49),Z3810⟩,⟨⟨(R u79 Z754 79),(R Z5372 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u48 Z2050 48),Z7023,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u63 Z3137 63),Z4138⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4730,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1049,Z6008,Z1049,Z1049⟩,⟨(R u49 Z2512 49),Z7475,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3357⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4926,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1364,(R (R Z6378 u24 24) u88 88),Z1364,Z1364⟩,(R u113 Z2745 113),Z3615⟩,⟨⟨(R u15 Z621 15),(R Z5173 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),(R (R Z6779 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2965,Z3854⟩,⟨⟨(R u79 Z787 79),(R Z5457 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z2137 44),(R (R Z7092 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R Z3201 u30 30),(R Z4226 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),Z5700,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2241,(R (R Z7214 u24 24) u88 88),Z2241,Z2241⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z238 65),Z4776,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R (R Z6114 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨Z459,Z4988,Z459,Z459⟩,⟨(R Z1418 u26 26),Z6580,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u63 Z2826 63),Z3688⟩,⟨⟨(R Z695 u30 30),Z5245,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u102 Z1901 102),Z6897,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3049 127),Z3978⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4466,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5825,Z969,Z969⟩,⟨(R Z2319 u47 47),Z7305,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3269 63)⟩,⟨⟨Z300,Z4851,Z300,Z300⟩,⟨(R u90 Z1262 90),(R Z6206 u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2652,(R (R Z7566 u24 24) u88 88),Z2652,Z2652⟩,Z3506⟩,⟨⟨(R u15 Z518 15),(R Z5041 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1530 94),(R Z6646 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R Z2883 u24 24),Z3763⟩,⟨⟨(R u79 Z742 79),Z5305,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2001 u47 47),(R (R Z6956 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3099,(R Z4058 u86 86)⟩⟩,⟨⟨⟨Z141,Z4630,Z141,Z141⟩,⟨Z1012,Z5954,Z1012,Z1012⟩,⟨(R Z2373 u38 38),(R (R Z7403 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3320⟩,⟨⟨Z353,Z4901,Z353,Z353⟩,⟨(R u94 (R u90 Z1332 90) 94),Z6342,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R Z2695 u114 114),Z7839,(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3561⟩,⟨⟨(R u44 Z581 44),(R Z5082 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6731,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2930 49),Z3817⟩,⟨⟨(R u15 Z759 15),(R Z5396 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,(R Z7046 u104 104),Z2096,Z2096⟩,(R u127 Z3153 127),Z4166⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4738,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1069,Z6040,Z1069,Z1069⟩,⟨(R u49 Z2518 49),(R (R Z7493 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3375⟩,⟨⟨Z406,Z4935,Z406,Z406⟩,⟨Z1382,(R (R Z6392 u24 24) u88 88),Z1382,Z1382⟩,Z2764,Z3619⟩,⟨⟨(R u15 Z632 15),Z5186,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1798 100),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R Z2989 u26 26),Z3868⟩,⟨⟨(R Z810 u112 112),(R Z5491 u106 106),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2146,(R Z7114 u92 92),Z2146,Z2146⟩,(R u94 Z3212 94),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4346,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z5732 u106 106),Z922,Z922⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z7234 u92 92),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,(R u127 Z3255 127)⟩,⟨⟨Z249,Z4782,Z249,Z249⟩,⟨Z1171,(R Z6144 u104 104),Z1171,Z1171⟩,⟨(R u49 Z2610 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3463⟩,⟨⟨(R Z482 u26 26),(R Z5005 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1465,Z6600,Z1465,Z1465⟩,(R u127 Z2841 127),Z3697⟩,⟨⟨(R u94 Z705 94),Z5266,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1923 u97 97),(R Z6905 u92 92),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3057 127),Z3998⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4494,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z974,(R Z5838 u106 106),Z974,Z974⟩,⟨Z2345,(R (R Z7312 u24 24) u88 88),Z2345,Z2345⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z317 15),Z4877,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1268 90),Z6232,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2671 u36 36),(R Z7664 u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3527⟩,⟨⟨(R u79 Z543 79),Z5054,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6668,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,Z2896,Z3771⟩,⟨⟨(R u79 Z746 79),(R (R Z5320 u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2024 u104 104),(R Z6973 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3120 u92 92) u108 108),Z4078⟩⟩,⟨⟨⟨Z162,(R Z4654 u106 106),Z162,Z162⟩,⟨(R Z1020 u92 92),(R (R Z5974 u24 24) u88 88),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7409 u24 24) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3325⟩,⟨⟨(R Z374 u24 24),Z4908,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R (R (R Z6356 u24 24) u88 88) u92 92),Z1341,Z1341⟩,(R u49 Z2719 49),Z3585⟩,⟨⟨Z602,(R Z5095 u106 106),Z602,Z602⟩,⟨(R (R Z1630 u24 24) u30 30),Z6744,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u113 Z2946 113),Z3830⟩,⟨⟨(R u15 Z763 15),(R (R Z5402 u86 86) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2121,(R (R Z7068 u24 24) u88 88),Z2121,Z2121⟩,(R u127 Z3164 127),Z4186⟩⟩,⟨⟨⟨Z194,(R Z4744 u106 106),Z194,Z194⟩,⟨(R Z1074 u86 86),(R Z6054 u92 92),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u113 Z2533 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3395⟩,⟨⟨(R u1 Z415 1),(R (R Z4945 u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1392 u92 92),(R Z6422 u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2776 u38 38),Z3645⟩,⟨⟨(R u79 Z647 79),(R Z5197 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z6802 u24 24) u88 88),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,(R u90 Z2995 90),Z3878⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2155,(R Z7181 u104 104),Z2155,Z2155⟩,(R u94 Z3221 94),(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4366,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z951,(R Z5737 u106 106),Z951,Z951⟩,⟨(R u44 Z2258 44),(R Z7274 u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3259 127)⟩,⟨⟨Z264,(R Z4791 u86 86),Z264,Z264⟩,⟨(R Z1180 u88 88),Z6164,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2624 113),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3488⟩,⟨⟨Z486,(R Z5029 u106 106),Z486,Z486⟩,⟨(R Z1471 u30 30),Z6616,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u127 Z2850 127),Z3739⟩,⟨⟨(R u94 Z714 94),Z5290,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u102 Z1959 102),(R (R Z6932 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3068,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4522,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z984,(R Z5844 u106 106),Z984,Z984⟩,⟨(R u48 Z2351 48),(R (R Z7318 u24 24) u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z334 79),(R Z4884 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,Z6272,Z1287,Z1287⟩,⟨(R u100 Z2679 100),(R Z7674 u92 92),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3538⟩,⟨⟨(R u79 Z551 79),Z5062,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6700,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R (R Z2909 u88 88) u104 104),Z3794⟩,⟨⟨(R u79 Z750 79),(R Z5365 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,(R Z6979 u92 92),Z2029,Z2029⟩,Z3124,Z4114⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4686,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1025,Z5994,Z1025,Z1025⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z7430 u92 92),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3351⟩,⟨⟨Z380,Z4916,Z380,Z380⟩,⟨Z1355,(R (R Z6372 u24 24) u88 88),Z1355,Z1355⟩,(R u113 Z2733 113),Z3595⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5167,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6757 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2955 113),Z3843⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5415 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z7086 u24 24) u88 88),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3185,Z4194⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4750,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,Z6072,Z1086,Z1086⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R (R Z7506 u24 24) u88 88) u92 92),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3413⟩,⟨⟨(R u65 Z440 65),(R Z4950 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z6448,Z1401,Z1401⟩,(R u102 Z2787 102),Z3663⟩,⟨⟨(R u79 Z658 79),(R Z5205 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z6822 u92 92) u104 104),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,Z3018,Z3884⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5630,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2197 44),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u63 Z3232 63),(R Z4282 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u26 26),Z5650,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2237 u108 108),(R (R Z7211 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z232 65),Z4766,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z6096,Z1129,Z1129⟩,⟨(R u49 Z2548 49),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3451⟩,⟨⟨(R u65 Z450 65),Z4983,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,Z6570,Z1412,Z1412⟩,(R u63 Z2815 63),Z3680⟩,⟨⟨Z689,Z5236,Z689,Z689⟩,⟨(R Z1896 u38 38),Z6880,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3036 63),(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4446,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z965,(R Z5820 u106 106),Z965,Z965⟩,⟨Z2304,(R (R Z7293 u24 24) u88 88),Z2304,Z2304⟩,(R u63 Z3266 63)⟩,⟨⟨(R u102 Z282 102),(R Z4806 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1256 u26 26),Z6182,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2636 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3496⟩,⟨⟨Z512,(R Z5037 u106 106),Z512,Z512⟩,⟨Z1499,(R Z6632 u104 104),Z1499,Z1499⟩,Z2880,Z3759⟩,⟨⟨(R u15 Z732 15),(R Z5297 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,(R (R (R Z6947 u24 24) u88 88) u92 92),Z1977,Z1977⟩,(R u44 Z3087 44),Z4046⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4546,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R Z5852 u106 106),Z999,Z999⟩,⟨(R u48 Z2361 48),(R (R Z7398 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3317⟩,⟨⟨(R u79 Z344 79),Z4892,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1323 90),(R (R Z6296 u24 24) u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2691,Z7814,Z2691,Z2691⟩,Z3557⟩,⟨⟨Z567,(R Z5077 u86 86),Z567,Z567⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6719 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2920 49),Z3811⟩,⟨⟨(R u79 Z755 79),(R (R Z5390 u86 86) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7033,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3140 63),Z4142⟩⟩,⟨⟨⟨Z175,Z4734,Z175,Z175⟩,⟨Z1063,Z6016,Z1063,Z1063⟩,⟨(R u49 Z2513 49),Z7485,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3359⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4930 u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1366,(R (R Z6380 u24 24) u88 88),Z1366,Z1366⟩,Z2750,Z3616⟩,⟨⟨(R u15 Z622 15),(R Z5175 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u36 36),(R Z6786 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2977,Z3860⟩,⟨⟨(R u79 Z789 79),(R Z5481 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 Z2139 44),(R (R Z7093 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R Z3202 u30 30),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4326,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z889 u26 26),(R Z5725 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z7229 u92 92),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z239 65),(R Z4777 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R (R Z6116 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2598 49),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3458⟩,⟨⟨Z460,Z4989,Z460,Z460⟩,⟨(R Z1420 u26 26),Z6588,(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u127 Z2834 127),Z3690⟩,⟨⟨(R Z696 u30 30),Z5256,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u102 Z1905 102),Z6902,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3050 127),Z3982⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4470,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,Z5826,Z970,Z970⟩,⟨Z2342,(R (R Z7307 u24 24) u88 88),Z2342,Z2342⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z308 15),Z4856,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),Z6210,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2665,(R Z7656 u92 92),Z2665,Z2665⟩,Z3510⟩,⟨⟨(R u15 Z519 15),Z5044,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z6648 u104 104),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R Z2884 u24 24),Z3764⟩,⟨⟨(R u79 Z743 79),Z5310,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2002 u47 47),(R (R Z6957 u24 24) u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3108,(R Z4059 u86 86)⟩⟩,⟨⟨⟨Z146,Z4638,Z146,Z146⟩,⟨(R (R Z1017 u88 88) u92 92),Z5958,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u102 Z2382 102),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3321⟩,⟨⟨Z354,Z4902,Z354,Z354⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6344,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2700,Z7850,Z2700,Z2700⟩,Z3575⟩,⟨⟨(R u44 Z585 44),(R Z5085 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1606,Z6733,Z1606,Z1606⟩,(R u49 Z2932 49),Z3823⟩,⟨⟨(R u15 Z760 15),(R (R Z5397 u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2099,Z7047,Z2099,Z2099⟩,(R u127 Z3154 127),Z4170⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4739,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1070 u86 86),Z6042,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u49 Z2524 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3378⟩,⟨⟨(R u1 Z408 1),Z4936,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1388 u92 92),(R (R Z6394 u24 24) u88 88),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2768,Z3620⟩,⟨⟨(R u15 Z634 15),Z5192,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1799 100),(R (R Z6797 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2990 u26 26),Z3873⟩,⟨⟨Z811,(R Z5492 u106 106),Z811,Z811⟩,⟨(R u44 Z2148 44),Z7159,(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u94 Z3213 94),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4350,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z5733 u106 106),Z941,Z941⟩,⟨(R u44 Z2252 44),(R Z7235 u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3256 127)⟩,⟨⟨Z258,(R Z4784 u86 86),Z258,Z258⟩,⟨(R Z1176 u88 88),Z6148,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2621 113),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3464⟩,⟨⟨(R Z483 u26 26),Z5006,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1468 u30 30),(R Z6602 u104 104),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u127 Z2846 127),Z3703⟩,⟨⟨(R u94 Z707 94),Z5267,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z6917,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,(R u127 Z3061 127),Z4002⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z5840 u106 106),Z978,Z978⟩,⟨Z2347,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2347,Z2347⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u15 Z320 15),Z4881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1271 90),(R (R Z6238 u24 24) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2672 u36 36),(R Z7665 u92 92),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3528⟩,⟨⟨(R u79 Z544 79),Z5055,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6670,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R Z2906 u104 104),Z3773⟩,⟨⟨(R u79 Z747 79),(R Z5341 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2025 u104 104),(R Z6974 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3121 u92 92) u108 108),(R Z4094 u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4661 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5976 u24 24) u88 88),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7410 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3326⟩,⟨⟨(R Z377 u24 24),Z4909,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1343,(R (R Z6366 u24 24) u88 88),Z1343,Z1343⟩,(R u113 Z2727 113),Z3589⟩,⟨⟨(R Z612 u92 92),Z5125,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u94 Z1648 94),Z6746,(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u113 Z2947 113),Z3831⟩,⟨⟨(R u15 Z764 15),(R Z5405 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2122,Z7078,Z2122,Z2122⟩,(R u127 Z3165 127),(R Z4189 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4745,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,Z6066,Z1075,Z1075⟩,⟨(R u113 Z2534 113),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3397⟩,⟨⟨(R u1 Z426 1),(R Z4946 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R Z6424 u104 104),Z1393,Z1393⟩,(R Z2778 u38 38),Z3649⟩,⟨⟨(R u79 Z648 79),(R Z5200 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R (R Z6803 u24 24) u88 88),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,(R u90 Z2998 90),Z3879⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5605,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2189,(R (R Z7188 u24 24) u88 88),Z2189,Z2189⟩,(R u94 Z3222 94),(R Z4269 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z952,Z5750,Z952,Z952⟩,⟨(R u48 (R u44 Z2261 44) 48),Z7279,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z270 u38 38),(R (R Z4792 u86 86) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1181,Z6168,Z1181,Z1181⟩,⟨(R u113 Z2632 113),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3489⟩,⟨⟨(R u90 Z488 90),Z5030,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 Z1478 94),Z6622,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u127 Z2852 127),Z3742⟩,⟨⟨(R u94 Z716 94),(R Z5292 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 (R u98 Z1967 98) 102),Z6933,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,Z3071,Z4026⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4526 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,(R Z5845 u106 106),Z985,Z985⟩,⟨(R u48 Z2352 48),(R (R Z7319 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z335 79),(R Z4886 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6280,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u100 Z2681 100),(R Z7682 u92 92),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3540⟩,⟨⟨(R u79 Z555 79),(R Z5066 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6702,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2910 u88 88) u104 104),Z3795⟩,⟨⟨(R u79 Z751 79),(R (R Z5366 u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u48 Z2038 48),(R Z6980 u92 92),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u63 Z3127 63),Z4122⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4698,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1038,Z5998,Z1038,Z1038⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7432 u92 92),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3352⟩,⟨⟨Z390,Z4919,Z390,Z390⟩,⟨Z1356,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1356,Z1356⟩,(R u113 Z2738 113),Z3596⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z5169,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6760,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2956 113),Z3847⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5416 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7087 u24 24) u88 88),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3194,Z4202⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4751,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R Z6074 u104 104),Z1095,Z1095⟩,⟨(R u49 Z2542 49),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3417⟩,⟨⟨(R u65 Z441 65),(R Z4951 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R Z6460 u92 92),Z1402,Z1402⟩,(R u102 Z2793 102),Z3665⟩,⟨⟨(R u79 Z659 79),(R Z5206 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R Z6825 u92 92),Z1871,Z1871⟩,(R u63 Z3019 63),Z3885⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5632 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2198 44),(R (R Z7206 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u63 Z3234 63),(R (R Z4286 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4310 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z886 u26 26),(R Z5687 u106 106),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z2238 u108 108),(R (R Z7212 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z233 65),(R Z4768 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,Z6100,Z1141,Z1141⟩,⟨(R u49 Z2550 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3452⟩,⟨⟨(R u65 Z452 65),(R Z4984 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R Z6574 u104 104),Z1413,Z1413⟩,(R u63 Z2821 63),Z3684⟩,⟨⟨(R Z692 u30 30),(R Z5240 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u102 Z1899 102),(R (R Z6887 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3037 63),Z3955⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,(R Z5821 u106 106),Z966,Z966⟩,⟨(R Z2317 u47 47),Z7294,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u102 Z288 102),Z4827,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1259 u26 26),(R Z6186 u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2645,(R (R Z7564 u24 24) u88 88),Z2645,Z2645⟩,Z3498⟩,⟨⟨(R u15 Z513 15),(R Z5039 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z6638 u104 104),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R Z2881 u24 24),Z3761⟩,⟨⟨(R u15 Z738 15),Z5300,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1978,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1978,Z1978⟩,(R u44 Z3091 44),Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,Z5860,Z1000,Z1000⟩,⟨(R u48 Z2364 48),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3318⟩,⟨⟨(R u79 Z346 79),Z4893,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),Z6314,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2692 100),(R Z7828 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3559⟩,⟨⟨Z579,(R Z5080 u86 86),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6724 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2921 49),Z3813⟩,⟨⟨(R u79 Z757 79),(R Z5394 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,(R (R Z7039 u24 24) u88 88),Z2083,Z2083⟩,(R u127 Z3151 127),Z4146⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4735 u86 86),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1064,Z6022,Z1064,Z1064⟩,⟨(R u49 Z2514 49),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3372⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4931,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1367,(R (R Z6388 u24 24) u88 88),Z1367,Z1367⟩,Z2753,Z3617⟩,⟨⟨(R u15 Z630 15),(R Z5176 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1796 100),Z6789,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2987 u26 26),Z3861⟩,⟨⟨(R u79 Z790 79),(R Z5488 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u44 Z2140 44),(R (R Z7094 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3203 u30 30),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4338,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),Z5729,(R (R (R Z913 u66 66) u86 86) u114 114),(R (R (R Z913 u66 66) u86 86) u114 114)⟩,⟨(R u44 Z2245 44),(R Z7230 u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3253 127)⟩,⟨⟨Z244,Z4778,Z244,Z244⟩,⟨Z1167,(R Z6122 u92 92),Z1167,Z1167⟩,⟨(R u49 Z2608 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3460⟩,⟨⟨Z472,(R Z4995 u106 106),Z472,Z472⟩,⟨Z1447,Z6594,Z1447,Z1447⟩,(R u127 Z2837 127),Z3691⟩,⟨⟨(R Z697 u30 30),(R Z5261 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u102 Z1906 102),(R (R Z6903 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3051 127),(R Z3986 u86 86)⟩⟩,⟨⟨⟨Z88,Z4482,Z88,Z88⟩,⟨Z972,Z5835,Z972,Z972⟩,⟨Z2343,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2343,Z2343⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z309 15),Z4857,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),Z6212,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2668 u36 36),(R Z7657 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3517⟩,⟨⟨(R u15 Z531 15),Z5045,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z6652 u104 104),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R Z2885 u24 24),Z3765⟩,⟨⟨(R u79 Z744 79),Z5311,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2016,(R (R Z6958 u24 24) u88 88),Z2016,Z2016⟩,(R Z3118 u108 108),Z4062⟩⟩,⟨⟨⟨Z152,Z4646,Z152,Z152⟩,⟨(R (R Z1018 u88 88) u92 92),Z5962,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u102 Z2383 102),(R (R Z7407 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3323⟩,⟨⟨Z357,(R Z4905 u86 86),Z357,Z357⟩,⟨(R u90 Z1334 90),(R (R Z6350 u24 24) u88 88),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u49 Z2706 49),Z3581⟩,⟨⟨Z586,(R Z5086 u86 86),Z586,Z586⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6734 u24 24) u88 88),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u113 Z2940 113),Z3826⟩,⟨⟨(R u15 Z761 15),(R (R Z5400 u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2107,Z7049,Z2107,Z2107⟩,(R u127 Z3162 127),Z4178⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4740,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1071 u86 86),(R (R Z6046 u24 24) u88 88),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u113 Z2530 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨(R u1 Z411 1),(R Z4939 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1389 u92 92),(R (R Z6396 u24 24) u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2771,Z3642⟩,⟨⟨(R u79 Z645 79),(R Z5193 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1800 100),(R (R Z6798 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R Z2991 u26 26),Z3874⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z2149 44),Z7173,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3214,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4358,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,(R Z5735 u106 106),Z948,Z948⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z7236 u92 92),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,(R u127 Z3257 127)⟩,⟨⟨Z259,(R Z4786 u86 86),Z259,Z259⟩,⟨(R Z1177 u88 88),Z6156,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2622 113),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3465⟩,⟨⟨(R Z484 u26 26),Z5009,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1469 u30 30),(R Z6604 u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u127 Z2847 127),Z3733⟩,⟨⟨Z708,(R Z5285 u106 106),Z708,Z708⟩,⟨(R u102 (R u98 Z1956 98) 102),(R (R Z6918 u24 24) u88 88),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,(R u127 Z3062 127),Z4006⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4506,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R Z5841 u106 106),Z979,Z979⟩,⟨Z2348,(R (R Z7316 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z328 79),Z4882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R (R Z6240 u24 24) u88 88),Z1273,Z1273⟩,⟨(R Z2673 u36 36),(R Z7666 u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3531⟩,⟨⟨(R u79 Z545 79),Z5056,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1542 94),Z6672,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R Z2907 u88 88),Z3774⟩,⟨⟨(R u79 Z748 79),(R Z5349 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2027 u104 104),(R Z6976 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z3122 u92 92) u108 108),Z4098⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4662 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5978,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7411 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3327⟩,⟨⟨(R Z378 u24 24),Z4910,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1344,(R (R Z6368 u24 24) u88 88),Z1344,Z1344⟩,(R u113 Z2731 113),Z3591⟩,⟨⟨(R Z613 u108 108),(R Z5141 u106 106),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z6750 u24 24) u88 88),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u113 Z2952 113),Z3832⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5406 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2125,(R (R Z7082 u24 24) u88 88),Z2125,Z2125⟩,(R u127 Z3166 127),(R Z4190 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4748,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,Z6068,Z1082,Z1082⟩,⟨(R u113 Z2536 113),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3399⟩,⟨⟨(R u65 Z434 65),(R Z4947 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,Z6428,Z1399,Z1399⟩,Z2781,Z3651⟩,⟨⟨(R u79 Z656 79),(R (R Z5201 u86 86) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1854 100),(R (R Z6804 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u90 Z3004 90),Z3880⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5606,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u44 Z2191 44),(R Z7190 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u94 Z3223 94),(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z5751,Z960,Z960⟩,⟨Z2295,Z7287,Z2295,Z2295⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z272 u38 38),(R Z4796 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,Z6172,Z1235,Z1235⟩,⟨(R u113 Z2633 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3491⟩,⟨⟨(R u90 Z491 90),Z5033,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u94 Z1479 94),Z6624,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2855,Z3746⟩,⟨⟨(R u94 Z717 94),(R Z5293 u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z6934 u92 92),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,(R u44 Z3079 44),Z4030⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4530,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,(R Z5846 u106 106),Z986,Z986⟩,⟨Z2355,(R Z7339 u92 92),Z2355,Z2355⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z340 79),(R Z4887 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6288,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2682,(R Z7683 u92 92),Z2682,Z2682⟩,Z3542⟩,⟨⟨(R u79 Z556 79),Z5070,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6712,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2911 u88 88) u104 104),Z3799⟩,⟨⟨(R u79 Z752 79),(R Z5370 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u48 Z2039 48),(R Z6981 u92 92),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u63 Z3128 63),(R Z4126 u86 86)⟩⟩,⟨⟨⟨Z172,Z4706,Z172,Z172⟩,⟨Z1046,(R Z6002 u104 104),Z1046,Z1046⟩,⟨(R u49 Z2509 49),(R Z7433 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3353⟩,⟨⟨(R Z400 u88 88),(R Z4921 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1357,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1357,Z1357⟩,(R u113 Z2739 113),Z3613⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z5170,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1765,(R (R Z6765 u24 24) u88 88),Z1765,Z1765⟩,(R u113 Z2958 113),Z3848⟩,⟨⟨(R u79 Z785 79),(R Z5436 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R Z3199 u30 30),Z4206⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4752 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z6076 u104 104),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩,⟨⟨(R u65 Z446 65),(R Z4959 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z6464 u92 92),Z1403,Z1403⟩,(R (R Z2801 u86 86) u114 114),Z3666⟩,⟨⟨(R u79 Z660 79),(R Z5207 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1885,(R Z6865 u104 104),Z1885,Z1885⟩,(R u63 Z3025 63),Z3886⟩,⟨⟨Z864,(R Z5635 u106 106),Z864,Z864⟩,⟨Z2229,(R (R Z7207 u24 24) u88 88),Z2229,Z2229⟩,(R u63 Z3238 63),(R Z4290 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R Z5690 u106 106),Z887,Z887⟩,⟨(R Z2240 u108 108),(R (R Z7213 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z237 65),Z4773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),Z6102,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2594,(R (R Z7537 u24 24) u88 88),Z2594,Z2594⟩,Z3455⟩,⟨⟨Z455,Z4985,Z455,Z455⟩,⟨Z1414,(R Z6576 u104 104),Z1414,Z1414⟩,(R u63 Z2824 63),Z3686⟩,⟨⟨(R Z694 u30 30),Z5244,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u102 Z1900 102),(R Z6889 u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3045 127),Z3974⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,(R Z5822 u106 106),Z967,Z967⟩,⟨(R Z2318 u47 47),(R Z7295 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4836,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R Z1260 u26 26),Z6200,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2647,(R (R Z7565 u24 24) u88 88),Z2647,Z2647⟩,Z3505⟩,⟨⟨(R u15 Z517 15),(R Z5040 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1529 94),(R Z6640 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R Z2882 u24 24),Z3762⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5301,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1998 u47 47),(R (R Z6955 u24 24) u88 88),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3093,(R Z4057 u86 86)⟩⟩,⟨⟨⟨Z139,(R Z4622 u106 106),Z139,Z139⟩,⟨Z1006,Z5868,Z1006,Z1006⟩,⟨Z2367,(R (R Z7402 u24 24) u88 88),Z2367,Z2367⟩,Z3319⟩,⟨⟨Z349,Z4897,Z349,Z349⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6322 u104 104),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u100 Z2693 100),(R Z7829 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3560⟩,⟨⟨(R u44 Z580 44),(R (R Z5081 u86 86) u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6727,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2927 49),Z3816⟩,⟨⟨Z758,(R Z5395 u86 86),Z758,Z758⟩,⟨Z2095,(R Z7041 u92 92),Z2095,Z2095⟩,(R u127 Z3152 127),Z4158⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4736,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1065,Z6026,Z1065,Z1065⟩,⟨(R u49 Z2515 49),(R (R Z7492 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3373⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4934,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1381,(R (R Z6390 u24 24) u88 88),Z1381,Z1381⟩,Z2755,Z3618⟩,⟨⟨(R u15 Z631 15),(R Z5177 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u100 Z1797 100),(R (R Z6793 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2988 u26 26),Z3866⟩,⟨⟨(R u79 Z792 79),(R Z5489 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2142,(R (R Z7111 u92 92) u104 104),Z2142,Z2142⟩,Z3208,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4342 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5730,Z917,Z917⟩,⟨(R u48 (R u44 Z2248 44) 48),(R (R Z7231 u92 92) u104 104),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,(R u127 Z3254 127)⟩,⟨⟨Z247,Z4781,Z247,Z247⟩,⟨Z1168,(R Z6142 u104 104),Z1168,Z1168⟩,⟨(R u49 Z2609 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3462⟩,⟨⟨(R Z480 u26 26),Z5004,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1464,Z6596,Z1464,Z1464⟩,(R u127 Z2840 127),Z3696⟩,⟨⟨Z702,Z5265,Z702,Z702⟩,⟨Z1913,Z6904,Z1913,Z1913⟩,(R u127 Z3056 127),Z3990⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4490,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z973,Z5836,Z973,Z973⟩,⟨Z2344,(R (R Z7311 u24 24) u88 88),Z2344,Z2344⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z314 15),(R Z4876 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1267 90),Z6220,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2670 u36 36),(R Z7663 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3524⟩,⟨⟨(R u79 Z539 79),Z5046,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1536 94),Z6660,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2886,Z3767⟩,⟨⟨(R u79 Z745 79),Z5312,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2022,Z6969,Z2022,Z2022⟩,(R Z3119 u92 92),Z4074⟩⟩,⟨⟨⟨Z158,(R Z4650 u106 106),Z158,Z158⟩,⟨(R Z1019 u88 88),Z5970,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2384,(R (R Z7408 u24 24) u88 88),Z2384,Z2384⟩,Z3324⟩,⟨⟨Z366,Z4906,Z366,Z366⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R (R Z6354 u24 24) u88 88) u92 92),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R u49 Z2707 49),Z3582⟩,⟨⟨Z593,(R Z5087 u86 86),Z593,Z593⟩,⟨(R Z1629 u30 30),(R Z6741 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u113 Z2943 113),Z3829⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5401 u86 86) u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2108,(R Z7056 u92 92),Z2108,Z2108⟩,(R u127 Z3163 127),Z4182⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4743,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1072 u86 86),(R (R Z6048 u24 24) u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u113 Z2531 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3392⟩,⟨⟨(R u1 Z414 1),(R Z4941 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1390 u92 92),(R (R Z6398 u24 24) u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2774 u38 38),Z3644⟩,⟨⟨(R u79 Z646 79),(R Z5195 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1817 u97 97),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2992,Z3875⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5600,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2152 44),(R (R Z7174 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u94 Z3218 94),(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4362,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,(R Z5736 u106 106),Z949,Z949⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z7237 u92 92),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,(R u127 Z3258 127)⟩,⟨⟨Z261,(R Z4788 u86 86),Z261,Z261⟩,⟨(R Z1179 u88 88),Z6162,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2623 113),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3467⟩,⟨⟨(R Z485 u26 26),Z5010,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1470 u30 30),Z6608,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u127 Z2849 127),Z3735⟩,⟨⟨(R u94 Z711 94),Z5289,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6930,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u127 Z3063 127),Z4018⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4510,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R Z5842 u106 106),Z980,Z980⟩,⟨(R u48 Z2349 48),(R (R Z7317 u24 24) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z331 79),(R Z4883 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R Z6248 u92 92),Z1277,Z1277⟩,⟨Z2678,(R (R Z7669 u92 92) u104 104),Z2678,Z2678⟩,Z3536⟩,⟨⟨(R u79 Z550 79),Z5060,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6696,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R (R Z2908 u88 88) u104 104),Z3793⟩,⟨⟨(R u79 Z749 79),(R Z5350 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2028 u104 104),(R Z6978 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z3123 u92 92) u108 108),Z4110⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4682,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1023,(R Z5982 u92 92),Z1023,Z1023⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7416 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3328⟩,⟨⟨(R Z379 u24 24),(R Z4914 u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1349,(R (R Z6370 u24 24) u88 88),Z1349,Z1349⟩,(R u113 Z2732 113),Z3594⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5165 u106 106),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6752 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2953 113),Z3842⟩,⟨⟨(R u15 Z766 15),(R Z5409 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R (R Z7083 u24 24) u88 88) u92 92),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3177,(R Z4191 u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4749,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1083,Z6070,Z1083,Z1083⟩,⟨(R u113 Z2538 113),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3412⟩,⟨⟨(R u65 Z437 65),(R Z4949 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z6442,Z1400,Z1400⟩,(R u102 Z2782 102),Z3661⟩,⟨⟨(R u79 Z657 79),(R Z5202 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R Z6805 u24 24) u88 88),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,(R (R Z3012 u106 106) u114 114),Z3881⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5625 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2193 44),Z7196,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3224,(R Z4271 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4438,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z961,(R Z5817 u106 106),Z961,Z961⟩,⟨Z2300,Z7289,Z2300,Z2300⟩,(R u127 Z3263 127)⟩,⟨⟨Z275,(R Z4797 u86 86),Z275,Z275⟩,⟨Z1247,(R (R Z6178 u24 24) u88 88),Z1247,Z1247⟩,⟨(R u113 Z2634 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3493⟩,⟨⟨(R u90 Z497 90),Z5034,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u94 Z1481 94),Z6628,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2859,Z3756⟩,⟨⟨Z719,(R Z5295 u106 106),Z719,Z719⟩,⟨(R u102 (R u98 Z1969 98) 102),Z6944,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,(R u44 Z3085 44),Z4038⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4534,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R Z5850 u106 106),Z990,Z990⟩,⟨Z2358,(R Z7340 u92 92),Z2358,Z2358⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z341 79),(R Z4888 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6292,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u100 Z2683 100),(R Z7684 u92 92),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3543⟩,⟨⟨(R u79 Z557 79),Z5071,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6713,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2912,Z3800⟩,⟨⟨(R u79 Z753 79),(R Z5371 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2040,(R Z7018 u104 104),Z2040,Z2040⟩,(R u63 Z3136 63),Z4130⟩⟩,⟨⟨⟨Z173,Z4726,Z173,Z173⟩,⟨Z1048,Z6006,Z1048,Z1048⟩,⟨(R u49 Z2511 49),(R Z7470 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3355⟩,⟨⟨(R Z401 u104 104),Z4924,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1361,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1361,Z1361⟩,(R u113 Z2744 113),Z3614⟩,⟨⟨Z618,(R Z5172 u106 106),Z618,Z618⟩,⟨(R Z1786 u36 36),(R Z6772 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2961,Z3849⟩,⟨⟨(R u79 Z786 79),(R Z5447 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2135 u97 97),(R (R Z7091 u24 24) u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3200 u30 30),Z4210⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z6080,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u49 Z2545 49),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩,⟨⟨(R u65 Z447 65),Z4964,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z6480 u92 92),Z1404,Z1404⟩,Z2806,Z3668⟩,⟨⟨Z671,(R Z5215 u106 106),Z671,Z671⟩,⟨Z1886,(R Z6867 u104 104),Z1886,Z1886⟩,(R u63 Z3030 63),Z3895⟩,⟨⟨Z876,(R Z5636 u106 106),Z876,Z876⟩,⟨Z2231,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2231,Z2231⟩,(R u63 Z3241 63),(R Z4294 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24076 ok24076)
