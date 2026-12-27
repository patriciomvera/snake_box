import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 6789203534629336137736) (lf 57349)) (node (lf 1269911) (lf 1008913531129298998) (lf 7453331375972059414570) (lf 1269911)) (node (lf 8389107741) (lf 900818893197967406) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 860285395295158292) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188959098322862084) (lf 3359031) (lf 7305676342096147333132) (lf 1188959098322862084)) (node (lf 3959808043) (lf 1135026965952036954) (lf 1044938474891575356) (lf 3959808043)) (node (lf 13490512069) (lf 9298276004821570879540) (lf 13490512069) (lf 13490512069)) (node (lf 62129856946281) (lf 134153237332004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971768328) (lf 3318163) (lf 765693306687799316) (lf 1224996691971768328)) (node (lf 8929061901273753084066) (lf 9298167898639304491024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470512451469747699730) (lf 1080977173689270350) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 105015709368376) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 981874338628845584) (lf 945857082320945188) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 138551887888408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 882810539452432392) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 1044950569250971730) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1204359) (lf 3277077) (lf 9002857859474782650376) (lf 1204359)) (node (lf 4362346521) (lf 117658683621440) (lf 828760195219259442) (lf 4362346521)) (node (lf 1564855) (lf 8855446057362144362542) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 1004413777510744084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033517067) (lf 3375425) (lf 828739303424589836) (lf 5033517067)) (node (lf 7315365931) (lf 109960826650640) (lf 134148204101724) (lf 7315365931)) (node (lf 12175328513094792527882) (lf 8265069186607118663734) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332435) (lf 122606687322150) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570207763) (lf 3309929) (lf 828743702544842772) (lf 5570207763)) (node (lf 33538930286613) (lf 95661806960664) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154513055892) (lf 1135039060915486832) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121032761) (lf 1044957721713770556) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698127515) (lf 13423370264) (lf 1044942872669356068) (lf 14698127515)) (node (lf 11511308769138242404376) (lf 1080987063388209176) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 942181) (lf 666609717040283660) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 127558314983528) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 7305577262904345001996) (lf 2483200005)) (node (lf 1466531) (lf 123158725419104) (lf 1098976173398786098) (lf 1466531)) (node (lf 178127595151426) (lf 963869282075672628) (lf 178127595151426) (lf 178127595151426)) (node (lf 8255266859) (lf 105014769303588) (lf 8255266859) (lf 8255266859))) (node (node (lf 86321394720907) (lf 3260743) (lf 1044912086343974924) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 6862999522521609830416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13557596300) (lf 1135017069743407162) (lf 13557596300) (lf 13557596300)) (node (lf 112434676557187077582389300) (lf 1044957720505810986) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 29139004465171) (lf 3342709) (lf 1098959680724369428) (lf 29139004465171)) (node (lf 103915996995733) (lf 1116991671687872536) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120967255) (lf 9298276023513268551766) (lf 8120967255) (lf 8120967255)) (node (lf 8389615707) (lf 1044942878508122180) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 109962102800412) (lf 6936777503711955402790) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 819740898383806492) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 1004403881369075724) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 630578720796672008) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 76971988254732) (lf 2617434119)) (node (lf 15503515783) (lf 1080977171206242382) (lf 101162318266424) (lf 15503515783)) (node (lf 12027736546106338197510) (lf 8855364995867386429492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211047) (lf 122608834625572) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3277139) (lf 81371108507668) (lf 5301985295)) (node (lf 30240126951443) (lf 1134986279256588304) (lf 30240126951443) (lf 30240126951443)) (node (lf 13893181585) (lf 1117005965339246656) (lf 13893181585) (lf 13893181585)) (node (lf 16980549861) (lf 105015306715186) (lf 16980549861) (lf 16980549861))) (node (node (lf 810733704834072708) (lf 3441023) (lf 891806189405683748) (lf 810733704834072708)) (node (lf 65424633159703) (lf 1116994970222805016) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 630578720997998600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 1044957722384859206) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270363) (lf 109963242922036) (lf 882796793678037030) (lf 270363)) (node (lf 68723839311931) (lf 981894680399265820) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 1044940126306500620) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 765686706262540296) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548869) (lf 3178765) (lf 8560090965708674318344) (lf 548869)) (node (lf 1237135) (lf 109963646361658) (lf 9002857878166480322602) (lf 1237135)) (node (lf 139100905971869) (lf 109962840244270) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577781927) (lf 860288693830090772) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 3506487) (lf 9002776796880513089548) (lf 9731907719)) (node (lf 129205167055019) (lf 1117015865977405536) (lf 945863681135755332) (lf 129205167055019)) (node (lf 13490512009) (lf 927841584031465526) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792662171752) (lf 1004396186532397094) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187983) (lf 3490145) (lf 6789203541226405904404) (lf 1187983)) (node (lf 1482805) (lf 819740897712504856) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1008923977697722454) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 1098979471933562936) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825475609) (lf 1116982327450206224) (lf 1098979471933243428) (lf 3825475609)) (node (lf 35737953558581) (lf 1080977167783411736) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1004411577682149384) (lf 778319) (lf 778319)) (node (lf 140754468896956) (lf 122609640243282) (lf 140754468896956) (lf 140754468896956)))) (node (node (node (lf 1335435) (lf 3375389) (lf 9002893888271801679880) (lf 1335435)) (node (lf 6510092321) (lf 131952334995520) (lf 8560136024794692288562) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 819754092523339828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835899593) (lf 122605479362580) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3506497) (lf 7231970430594467725324) (lf 13624254603)) (node (lf 7315169293) (lf 1008885487810838544) (lf 7315169293) (lf 7315169293)) (node (lf 14698537163) (lf 9150593966940080570422) (lf 14698537163) (lf 14698537163)) (node (lf 16846332147) (lf 122606687453222) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 3285391) (lf 8560136008302017871892) (lf 10403094675)) (node (lf 64325255864341) (lf 1008901980485435416) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667603) (lf 9150548944137946316878) (lf 7986667603) (lf 7986667603)) (node (lf 141303956283625) (lf 1098983325056270396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111115) (lf 117660831105048) (lf 115455969345572) (lf 14698111115)) (node (lf 16711622839) (lf 1135039055815114776) (lf 16711622839) (lf 16711622839)) (node (lf 843811) (lf 76972189581324) (lf 843811) (lf 843811)) (node (lf 2056415) (lf 134153237332076) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 8559955859918876213260) (lf 10000343173)) (node (lf 1368103) (lf 136352864600099) (lf 7748479288848530505784) (lf 1368103)) (node (lf 1459221259480481796) (lf 1116991671687970868) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 122607492284452) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537279629) (lf 3195211) (lf 1098955282677858316) (lf 10537279629)) (node (lf 16040452267) (lf 7896017190651223769104) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879339946054) (lf 9298140900131284402234) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936103172250566708) (lf 1098971775352168490) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182728842672787832836) (lf 3449251) (lf 882796790993436708) (lf 10182728842672787832836)) (node (lf 134702859493557) (lf 109963377033240) (lf 134702859493557) (lf 134702859493557)) (node (lf 189124053827670) (lf 9150666047623862812768) (lf 189124053827670) (lf 189124053827670)) (node (lf 8255135803) (lf 107759388057668) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 981891931620196380) (lf 801732000385220646) (lf 103914386186389)) (node (lf 138001260109995) (lf 900822190524940316) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1004410478438940684) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 666607514057605128) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 6272640659568023879692) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 981902379597906006) (lf 7305793462074738245692) (lf 8486322024707295297670)) (node (lf 127007486189767) (lf 8855401024664405458996) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 115461539381284) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706443) (lf 3277145) (lf 6789149498030877360148) (lf 13892706443)) (node (lf 32439284424723) (lf 1008916277358231568) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843401) (lf 1008926169741606976) (lf 1843401) (lf 1843401)) (node (lf 9298276040563618513076) (lf 860290895269298232) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3691175955) (lf 13423108163) (lf 93465736462372) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 117653516058648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868826) (lf 122604673597448) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889492573) (lf 945866978798223434) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 221207) (lf 1008913530995081268) (lf 91266713616422) (lf 221207)) (node (lf 4094124061) (lf 1135017067730141212) (lf 4094124061) (lf 4094124061)) (node (lf 134155989721284) (lf 76973062479884) (lf 134155989721284) (lf 134155989721284)) (node (lf 3285391) (lf 882780298319003656) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 7231952413996934955016) (lf 286739)) (node (lf 1826959) (lf 1080966176089964602) (lf 1044928579018391594) (lf 1826959)) (node (lf 138551150198940) (lf 981894681607225390) (lf 138551150198940) (lf 138551150198940)) (node (lf 66528037642343) (lf 1004406080929234964) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 3277113) (lf 8560090967907697573900) (lf 900799099506311300)) (node (lf 1053944579064422562) (lf 1135039058432458864) (lf 108858899660870) (lf 1053944579064422562)) (node (lf 128106595131529) (lf 1135007169977516086) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974511) (lf 1004406082137194534) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 3195235) (lf 801722104780570644) (lf 10805715085)) (node (lf 64325255864371) (lf 927827290380009496) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400389) (lf 1008926176720978010) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393785) (lf 1004410481660166204) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3959660571) (lf 100066497314840) (lf 945859281344233508) (lf 3959660571)) (node (lf 66524816023607) (lf 1008923970718318616) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 122604674056200) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 127558314950748) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3490077) (lf 1098953083654602760) (lf 1089541)) (node (lf 123156108116112) (lf 138549404860480) (lf 882803390747803698) (lf 123156108116112)) (node (lf 581699) (lf 8855256909476329340980) (lf 581699) (lf 581699)) (node (lf 16712016073) (lf 81371108728852) (lf 16712016073) (lf 16712016073))) (node (node (lf 13624369291) (lf 3195205) (lf 846753703007846412) (lf 13624369291)) (node (lf 1351139264657915916) (lf 6641530507245635469328) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14698504331) (lf 963872580610555962) (lf 14698504331) (lf 14698504331)) (node (lf 16577880243) (lf 1004403883382341674) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 3457393) (lf 8560172037099036901396) (lf 14161207443)) (node (lf 64324987297813) (lf 837768490630152216) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 9298167932724164952142) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 1004411581708681284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025429) (lf 131952334995480) (lf 127550597431332) (lf 33537051025429)) (node (lf 33539064487979) (lf 6862999529118679597084) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1004393985764278284) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 630578717038575624) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 765688905285795852) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 138551887888419) (lf 9002857885863061717048) (lf 10847144912193109418018)) (node (lf 13490495621) (lf 981894682009878580) (lf 13490495621) (lf 13490495621)) (node (lf 68727060930667) (lf 122607894986788) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973579) (lf 3342667) (lf 828743699055018004) (lf 1140973579)) (node (lf 131403384971431) (lf 9297969740255699828752) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893198023) (lf 113263120072768) (lf 13893198023) (lf 13893198023)) (node (lf 16980549875) (lf 882810542271004722) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931263069331460) (lf 3375485) (lf 91265639432228) (lf 10182836931263069331460)) (node (lf 1098981675520925874) (lf 1008906378532012056) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 189124053827608) (lf 122605479125012) (lf 189124053827608) (lf 189124053827608)) (node (lf 16980598971) (lf 1099000917779185732) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 1134996726765027356) (lf 828753598149492774) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 963856087936139292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 909832137485139980) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 6789068426640514777096) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3195187) (lf 7231871351402665394188) (lf 11208417415)) (node (lf 12416508041) (lf 1117010366271782998) (lf 9002893916859104002108) (lf 12416508041)) (node (lf 127008023109831) (lf 8855419039062914973748) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 6376095780) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3391835) (lf 7748380189865518874644) (lf 7600842263877932630150)) (node (lf 102816619602099) (lf 8265069165716397735952) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843345) (lf 1117015860944044096) (lf 1843345) (lf 1843345)) (node (lf 8121147447) (lf 1004410481391730744) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 89619861536784) (lf 882803388063301668) (lf 12282159239)) (node (lf 135802102669491) (lf 136347495432216) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 860285394489851912) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 1044957722653294666) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 516111) (lf 1135006073083625524) (lf 9002812842170206535722) (lf 516111)) (node (lf 35738221977629) (lf 9298122869240100470812) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 1099000914021089292) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 1098953083654012936) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 7748479262460251439112) (lf 1204357)) (node (lf 2214830097) (lf 13423108160) (lf 6936804531906789441586) (lf 2214830097)) (node (lf 516155) (lf 8043708253324154880046) (lf 516155) (lf 516155)) (node (lf 1621357445551800420) (lf 891817739512496148) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5033271307) (lf 3440955) (lf 7231952416195958210572) (lf 5033271307)) (node (lf 4093992997) (lf 810727101253746704) (lf 115455969427538) (lf 4093992997)) (node (lf 58829979639883) (lf 1008916279908368438) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 1004411579695415334) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187977) (lf 3342691) (lf 7305739396888977145876) (lf 1187977)) (node (lf 29140480991253) (lf 1080949679992307736) (lf 29140480991253) (lf 29140480991253)) (node (lf 16376283332) (lf 1080987069293920352) (lf 16376283332) (lf 16376283332)) (node (lf 66528306077753) (lf 105015977672764) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 10939269144) (lf 1098981670956531748) (lf 6107389979)) (node (lf 66524279119897) (lf 1008926169741606936) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 74774039224328) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 134148203995228) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 6567707499954620760076) (lf 4630585349)) (node (lf 352291) (lf 117661167542358) (lf 9002956961756329164850) (lf 352291)) (node (lf 1630403) (lf 9150422829054728552500) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1098983322371915796) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957195) (lf 3342661) (lf 8560172032700990390284) (lf 1140957195)) (node (lf 25841409253391) (lf 8264843985735028801552) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663173) (lf 1135009369000771642) (lf 1663173) (lf 1663173)) (node (lf 9224480056519836713138) (lf 891817740988891178) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 909808495837659156) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 963869282075574296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917328870719638) (lf 9298140915524447191126) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410180968632) (lf 945863680263340100) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537050976269) (lf 138551552344088) (lf 6936741474914936373286) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 8264952078723155656732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 801717705861644300) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 6789032397843495747592) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 882782497342259212) (lf 1543577607)) (node (lf 11745419399) (lf 963883583041880142) (lf 882806689282687032) (lf 11745419399)) (node (lf 56630687948871) (lf 1135017069340753972) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 107758515421220) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154239499) (lf 3539279) (lf 909808493555646484) (lf 3154239499)) (node (lf 1974417) (lf 900822189719633936) (lf 1974417) (lf 1974417)) (node (lf 1695945) (lf 131954818023488) (lf 1695945) (lf 1695945)) (node (lf 139104933028021) (lf 1004418177570586674) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626117) (lf 3473789) (lf 801734195516096548) (lf 99516339626117)) (node (lf 1499191) (lf 102258876825624) (lf 1499191) (lf 1499191)) (node (lf 51133398278171) (lf 14966030399) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 1004418178912763974) (lf 16846250171) (lf 16846250171))) (node (node (lf 846764701413228692) (lf 837768497676632116) (lf 8560136018197622521894) (lf 846764701413228692)) (node (lf 1548349) (lf 1116978477548437532) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1004418175020449804) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 8559955857719852957704) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3375413) (lf 9002758782482003574796) (lf 1122313)) (node (lf 1908873) (lf 1008926176385433690) (lf 945859282015502396) (lf 1908873)) (node (lf 7896134315035445444742) (lf 9150593965840568942644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 127558314950692) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035172900632860393480) (lf 3178845) (lf 9002758786880050085908) (lf 10035172900632860393480)) (node (lf 133603213615283) (lf 8265123208911926280208) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 1135043453861691456) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1004413779926663224) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 107212047908880) (lf 846777889042399268) (lf 13745439023113)) (node (lf 135801968418983) (lf 119860189937688) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567305453124927516) (lf 1004403881100640264) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672121417788) (lf 1099000918181838922) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319063) (lf 107214598045750) (lf 828755796099006506) (lf 1319063)) (node (lf 68723839311901) (lf 9298167905236374257692) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 747678908379611156) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 747672312182259720) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 6936777487219280986120) (lf 90117)) (node (lf 1269903) (lf 1116999922186387510) (lf 846770194608521258) (lf 1269903)) (node (lf 103916399665309) (lf 9150395804158429397038) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911047) (lf 801722103908155412) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188963496369373188) (lf 3408183) (lf 765688908641288204) (lf 1188963496369373188)) (node (lf 7181033515) (lf 1080987066810892384) (lf 9003056046445689634876) (lf 7181033515)) (node (lf 128106595147973) (lf 837769590544482358) (lf 128106595147973) (lf 128106595147973)) (node (lf 70926084186217) (lf 134148203995172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956877) (lf 3375457) (lf 8560054943508725055508) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 9150666003643397701648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668770955282) (lf 1117005970708299854) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 101162318291000) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893641) (lf 1008895936393117712) (lf 101161244229668) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 963883575726948376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 882780300131205128) (lf 794719) (lf 794719)) (node (lf 1153060609606975676) (lf 1044957723190165586) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1335431) (lf 3293461) (lf 7305793433487435923464) (lf 1335431)) (node (lf 6509830169) (lf 119857706909760) (lf 9002839868166017318962) (lf 6509830169)) (node (lf 1564847) (lf 9150593962542034059310) (lf 1564847) (lf 1564847)) (node (lf 136904835915977) (lf 945837291984273428) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3408193) (lf 8560117989505461846028) (lf 9597722763)) (node (lf 7315218445) (lf 927820693310210064) (lf 1099005860212736104) (lf 7315218445)) (node (lf 12175328519692063694858) (lf 9150512902146787754038) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8255332403) (lf 1044926379995160614) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422773267) (lf 3342697) (lf 9002839851673342902292) (lf 3422773267)) (node (lf 64325524332597) (lf 109962840096792) (lf 64325524332597) (lf 64325524332597)) (node (lf 16376168596) (lf 1135043458961997944) (lf 16376168596) (lf 16376168596)) (node (lf 113643749955258445950943288) (lf 105015977803836) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627475) (lf 113260637044760) (lf 107759387836452) (lf 12550627475)) (node (lf 11511308769138242387992) (lf 1117015860944044056) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 876647) (lf 1004384090159480844) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 1099005865245966440) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 7453151215494289850380) (lf 4630683653)) (node (lf 3557072901) (lf 123158724870211) (lf 7231970454783723536440) (lf 3557072901)) (node (lf 178125514752004) (lf 981883680853590068) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 122606955348004) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940491) (lf 3293511) (lf 76973062455308) (lf 9731940491)) (node (lf 11142328850567594819598) (lf 810727102059282448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 8265069188806141919290) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681396) (lf 105014769844266) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 15944596496389) (lf 3252619) (lf 765703198936973348) (lf 15944596496389)) (node (lf 134702859460787) (lf 1135006070465789976) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510272537) (lf 8855446081551400173658) (lf 6510272537) (lf 6510272537)) (node (lf 8389615675) (lf 1044942872669577284) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 927831143905607708) (lf 7231925408891845099558) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 900819991501651996) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 860290892316508172) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 8559919828922833928200) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3506477) (lf 1044912086343516172) (lf 4765048839)) (node (lf 100617059360903) (lf 1117005968225271886) (lf 1098979471933538360) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 9150512901047276126260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 111063492804644) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3293523) (lf 1098959680723779604) (lf 9731956875)) (node (lf 63225610018867) (lf 927851484065415184) (lf 63225610018867) (lf 63225610018867)) (node (lf 16175079631) (lf 1135020364117164096) (lf 16175079631) (lf 16175079631)) (node (lf 139104664461493) (lf 122607492759602) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 3506559) (lf 945849385739436068) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1135009369000722456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 666607518017028104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 108858899685446) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270359) (lf 927840490224205876) (lf 9002893904764476096550) (lf 270359)) (node (lf 4094124085) (lf 1008916278163537948) (lf 4094124085) (lf 4094124085)) (node (lf 16443580645) (lf 1044912086343999500) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 801715503818375176) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 801715507710803976) (lf 90119)) (node (lf 1564823) (lf 927843788759089210) (lf 882798992701292586) (lf 1564823)) (node (lf 103916332548252) (lf 1116988373153087534) (lf 103916332548252) (lf 103916332548252)) (node (lf 15503777959) (lf 828743701672427540) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004103) (lf 3522871) (lf 6789203536828359393292) (lf 13490004103)) (node (lf 129204361715851) (lf 1135030262339436640) (lf 107759388033092) (lf 129204361715851)) (node (lf 128106595147913) (lf 1008906378532094006) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657395039200723052) (lf 801731997365321766) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 88520417976457) (lf 3514795) (lf 6936777493816350752788) (lf 88520417976457)) (node (lf 33538930286643) (lf 837755296490422296) (lf 33538930286643) (lf 33538930286643)) (node (lf 16309248211) (lf 1080981571735781462) (lf 16309248211) (lf 16309248211)) (node (lf 16577650871) (lf 1099000916973879352) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410057) (lf 1134996725959720976) (lf 882808885621522468) (lf 3825410057)) (node (lf 31339772813337) (lf 1117005965339246616) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843423) (lf 909801897895477256) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 1098993770618060882) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335443) (lf 3391773) (lf 909801898767892488) (lf 1335443)) (node (lf 10805813393) (lf 131954482479168) (lf 846774593728774194) (lf 10805813393)) (node (lf 11806492703664705601568) (lf 900819993112264756) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016101) (lf 1044940126843371540) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476787339) (lf 3522881) (lf 7453331359479384997900) (lf 11476787339)) (node (lf 7315365901) (lf 1080943082922508304) (lf 7315365901) (lf 7315365901)) (node (lf 15772278987) (lf 9150666024534118629430) (lf 15772278987) (lf 15772278987)) (node (lf 16443662547) (lf 1099000915765919782) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 3375473) (lf 846758101054357524) (lf 12013707411)) (node (lf 33538661720085) (lf 1116988373152940056) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151127) (lf 8265123242996786741326) (lf 5839151127) (lf 5839151127)) (node (lf 141303956283577) (lf 1098981670956818492) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698373275) (lf 119859854393368) (lf 127550328897572) (lf 14698373275)) (node (lf 16711622837) (lf 1135043453861691416) (lf 16711622837) (lf 16711622837)) (node (lf 942187) (lf 122604942032908) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 134148204101727) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 666609717912698892) (lf 13221568645)) (node (lf 30239724199943) (lf 136352864952440) (lf 846777891189915704) (lf 30239724199943)) (node (lf 1646789) (lf 1135006070465888308) (lf 1646789) (lf 1646789)) (node (lf 16846250155) (lf 101159298072612) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246853) (lf 3244363) (lf 747678904554389524) (lf 10537246853)) (node (lf 11745419407) (lf 8043591143241168617488) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423038629232654) (lf 8855446063959214129210) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028083) (lf 1004403883919212594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931263069331474) (lf 3539321) (lf 891803990382395428) (lf 10182836931263069331474)) (node (lf 134702591025301) (lf 927841584031383576) (lf 134702591025301) (lf 134702591025301)) (node (lf 189122443132952) (lf 9298240000213807661152) (lf 189122443132952) (lf 189122443132952)) (node (lf 16980599027) (lf 122608700719172) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 1008895937198424092) (lf 9002812839971183280166) (lf 103914386186381)) (node (lf 138001260109979) (lf 9150422815860589019164) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 891817738975625228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 6124985639985762959368) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 6567788564747913576460) (lf 13355786375)) (node (lf 1515687) (lf 1008923975214694486) (lf 7748515319844572790844) (lf 1515687)) (node (lf 127008023060679) (lf 9150548929844295155764) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 115455096930340) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3293529) (lf 6936723450620822208532) (lf 11745222791)) (node (lf 92487031319406406334308386) (lf 1080973871396290576) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1974473) (lf 1117012562409111616) (lf 1974473) (lf 1974473)) (node (lf 2023543) (lf 1004406083345154104) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 113260637044803) (lf 1098971775351734308) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 119852807749656) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021967331803290) (lf 1004393985495842824) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366109) (lf 111057050501194) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 1116991674574110772) (lf 1098969576329019430) (lf 221199)) (node (lf 8389107771) (lf 8043744272225569259548) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 122604942622732) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 74772964999176) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 828737105475076104) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 1116994973108994106) (lf 93465736871978) (lf 8191210140627507527822)) (node (lf 138551150149788) (lf 1008916279371497518) (lf 138551150149788) (lf 138551150149788)) (node (lf 66528037642341) (lf 882810540257738772) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3326265) (lf 801717706734059532) (lf 1138699)) (node (lf 1053937981793255562) (lf 1135043456478969976) (lf 1098987168515063878) (lf 1053937981793255562)) (node (lf 15638012041) (lf 927851486615552054) (lf 15638012041) (lf 15638012041)) (node (lf 1974505) (lf 882796790993641510) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 3228003) (lf 9002812830075578630164) (lf 10805715085)) (node (lf 33538661834789) (lf 963856087935844376) (lf 33538661834789) (lf 33538661834789)) (node (lf 14161584277) (lf 1080983770759037018) (lf 14161584277) (lf 14161584277)) (node (lf 8121147497) (lf 1004411581171810364) (lf 8121147497) (lf 8121147497))) (node (node (lf 6107144219) (lf 107214597963800) (lf 103360267517988) (lf 6107144219)) (node (lf 66524279136281) (lf 1080981565829988376) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 1044909887320743944) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 12818677852) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3522845) (lf 666609713080860684) (lf 872488965)) (node (lf 1335331) (lf 138551552344128) (lf 9002893911361545863218) (lf 1335331)) (node (lf 614467) (lf 9150404814656219037748) (lf 614467) (lf 614467)) (node (lf 9150666052579048063176) (lf 105013293449236) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624500363) (lf 3227973) (lf 9002857861673805905932) (lf 13624500363)) (node (lf 1351139265865924620) (lf 702640711002193936) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 15772246155) (lf 981886979388473402) (lf 15772246155) (lf 15772246155)) (node (lf 16846315731) (lf 846770194809847850) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 3482023) (lf 882786898073387028) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 98960341893144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 9150666037728258162766) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 909834883244310596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069845) (lf 136350381572120) (lf 1099005860212703268) (lf 51129237069845)) (node (lf 67623924949035) (lf 810733699129049116) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 860280996711710732) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 6124949611188743929864) (lf 1958111) (lf 1958111)))) (node (node (node (lf 882786900221427845) (lf 3326247) (lf 801717702841630732) (lf 882786900221427845)) (node (lf 10847144907794593103878) (lf 138551888207996) (lf 7305793459875714990136) (lf 10847144907794593103878)) (node (lf 1876165) (lf 1008916279774150708) (lf 1876165) (lf 1876165)) (node (lf 7584194667) (lf 105015977410596) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140973575) (lf 3359055) (lf 846758097832935444) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 819734301314039824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714443) (lf 117661166649408) (lf 16040714443) (lf 16040714443)) (node (lf 139104664576181) (lf 882803389875388466) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 3391869) (lf 1044926379994693668) (lf 99516339626131)) (node (lf 1098979476296319124) (lf 1080963973643681816) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 12818571300) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 909835982755938374) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386137229) (lf 1135014318951071772) (lf 7231970444888118886438) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 981870486714056732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 909804096918732812) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 6936642379230459625480) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3227955) (lf 7305658327697637818380) (lf 13355901063)) (node (lf 15637733513) (lf 1117010368419266646) (lf 891816086486958140) (lf 15637733513)) (node (lf 118211393151111) (lf 9150566944242804670516) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 14966030372) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3440987) (lf 747678908178284564) (lf 1187857)) (node (lf 100617462112403) (lf 9150512881256066826256) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101141137) (lf 1135030259721961536) (lf 15101141137) (lf 15101141137)) (node (lf 7986896983) (lf 891813887665029176) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642887) (lf 734172510832263184) (lf 1044932977064558628) (lf 14429642887)) (node (lf 135802102669479) (lf 138546787123224) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 801715506838388744) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 111063493083210) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778255) (lf 1135006070465912884) (lf 6936804527508742930474) (lf 778255)) (node (lf 68723839311925) (lf 9150566931048665137180) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 105013292859412) (lf 7047274535) (lf 7047274535)) (node (lf 3416479) (lf 6567788562548890320904) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 846751502910849032) (lf 1335429)) (node (lf 4362346525) (lf 13423370304) (lf 7231952437086679138354) (lf 4362346525)) (node (lf 516151) (lf 8265069182209072152622) (lf 516151) (lf 516151)) (node (lf 1621361843598311524) (lf 891794096455729172) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 2885804043) (lf 3473723) (lf 7305739392490930634764) (lf 2885804043)) (node (lf 2885984269) (lf 819734300642705424) (lf 1044950569519480914) (lf 2885984269)) (node (lf 50033081278475) (lf 1080973873946427446) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679219) (lf 909818390569893926) (lf 7852679219) (lf 7852679219))) (node (node (lf 1319057) (lf 3178857) (lf 7453313349478921994260) (lf 1319057)) (node (lf 64324987412517) (lf 1116978477548142616) (lf 64324987412517) (lf 64324987412517)) (node (lf 14094467220) (lf 1117015866312949856) (lf 14094467220) (lf 14094467220)) (node (lf 8121131065) (lf 103360469106748) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537361555) (lf 13086752792) (lf 891820483057057828) (lf 10537361555)) (node (lf 66524816023577) (lf 1080983764853276696) (lf 66524816023577) (lf 66524816023577)) (node (lf 140752589668512) (lf 1098953083654496264) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105595) (lf 134155384815708) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 6789068428839538032652) (lf 1409392645)) (node (lf 417827) (lf 119860189937699) (lf 1098976173398655026) (lf 417827)) (node (lf 1663171) (lf 9297996781644673400884) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 1099000914557960212) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140957189) (lf 3162439) (lf 882782500026875916) (lf 1140957189)) (node (lf 61026049810471) (lf 9297861653864642740240) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663117) (lf 981894682412531770) (lf 1663117) (lf 1663117)) (node (lf 2007157) (lf 1004411579963850794) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 3195253) (lf 81371108966420) (lf 1220629)) (node (lf 103916265447603) (lf 981883680853491736) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108007568553951382) (lf 8855446079352376918102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 1004418178778546244) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 810737553593761820) (lf 7231889380094826070054) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 8855247889082935050268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1004400582834143244) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 6936606350433440595976) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 891789696731217932) (lf 2617319431)) (node (lf 15503581351) (lf 981897979403911246) (lf 891813888537444408) (lf 15503581351)) (node (lf 47834057990151) (lf 7896134304032744914996) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 122608700391460) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3162451) (lf 945837291111481364) (lf 5301723147)) (node (lf 16107552912) (lf 109960826978320) (lf 16107552912) (lf 16107552912)) (node (lf 1843407) (lf 136352864600128) (lf 1843407) (lf 1843407)) (node (lf 16712114405) (lf 122607492628530) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 3539325) (lf 828755793682972708) (lf 10537312389)) (node (lf 31339772796967) (lf 109963645501464) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 127558314950719) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 108864469696582) (lf 16846119099) (lf 16846119099))) (node (node (lf 846764701413228684) (lf 98966985769012) (lf 846767996659007526) (lf 846764701413228684)) (node (lf 35738222026805) (lf 1134992876326354972) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 105012756447244) (lf 7315693605) (lf 7315693605)) (node (lf 1157563659344281824) (lf 666607518889443336) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13745036271623) (lf 3391797) (lf 6789167508031340363788) (lf 13745036271623)) (node (lf 15637880969) (lf 1080983768276009050) (lf 8560235109484052758588) (lf 15637880969)) (node (lf 8486430125394151096454) (lf 9298167918430513791028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 12818677796) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224988445433233416) (lf 3244381) (lf 6789167512429386874900) (lf 1224988445433233416)) (node (lf 102816619585683) (lf 9298140877041540218896) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618214931) (lf 963883583377424462) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 1004418177973239864) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759301653) (lf 109962102702096) (lf 882806686598234148) (lf 31337759301653)) (node (lf 135801968418967) (lf 123158724870168) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839492374438441861148) (lf 860290892048072712) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245757) (lf 115455097012306) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 109963377926198) (lf 8560118005998136262698) (lf 1319055)) (node (lf 4094074909) (lf 9150666010240467468316) (lf 4094074909) (lf 4094074909)) (node (lf 16040927463) (lf 1004393986301149204) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 6789167505832317108232) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 7231925392399170682888) (lf 155653)) (node (lf 1564827) (lf 1135007172595253302) (lf 8560136020396645777450) (lf 1564827)) (node (lf 139100906021045) (lf 819750793988456494) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911015) (lf 1004400583371014164) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188963496839159814) (lf 3424567) (lf 8560054939110678544396) (lf 1188963496839159814)) (node (lf 90068884532267569981440010) (lf 1080987068958376032) (lf 1098981670956924988) (lf 90068884532267569981440010)) (node (lf 110514274869385) (lf 9150422830154240180278) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132323242088) (lf 134155384815652) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956877) (lf 3408225) (lf 765693307761541140) (lf 9731956877)) (node (lf 8929061900174174208146) (lf 783712100156669976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14698602707) (lf 1135020369217814606) (lf 14698602707) (lf 14698602707)) (node (lf 16577880247) (lf 122607895412792) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825410069) (lf 1008913528579162128) (lf 1044936275599491108) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 981897974504865816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1004410478170505224) (lf 778331) (lf 778331)) (node (lf 140754468946108) (lf 115461539594322) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 1597575) (lf 3326229) (lf 882780299929878536) (lf 1597575)) (node (lf 4362346513) (lf 123156241842240) (lf 7231970451485188653106) (lf 4362346513)) (node (lf 11806208975238779568160) (lf 9298167915131978907694) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016103) (lf 1004418175557320724) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403029131) (lf 3440961) (lf 828739304498331660) (lf 10403029131)) (node (lf 4093943821) (lf 963849490866044944) (lf 4093943821) (lf 4093943821)) (node (lf 12175328519691862294538) (lf 9150548930943806783542) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 1044957720237375526) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 3178861) (lf 7231970434992514236436) (lf 5570453523)) (node (lf 31339638464533) (lf 927837185984806936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8043744299713359953998) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 103361341546556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 113262784528408) (lf 1098986069003108388) (lf 14698111123)) (node (lf 12416639157) (lf 1135030259721961496) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 76970042097676) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 1099005860212703327) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 7748299120674179547148) (lf 4630814725)) (node (lf 6778429477) (lf 123158725681248) (lf 7305757431078695960632) (lf 6778429477)) (node (lf 1459221259480481796) (lf 1008905279020466228) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 105015306240036) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3342663) (lf 1044912086612508684) (lf 10537246859)) (node (lf 11745452199) (lf 900818891184701456) (lf 11745452199) (lf 11745452199)) (node (lf 61028197556295) (lf 8265123232001670463546) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316468) (lf 122606955888682) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 29139004497941) (lf 3375481) (lf 828753594659684388) (lf 29139004497941)) (node (lf 134702322573461) (lf 837769590141796376) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120885273) (lf 9150593986731289870426) (lf 8120885273) (lf 8120885273)) (node (lf 8255332411) (lf 1044957722250641476) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736280076) (lf 963877533110681628) (lf 801731999311478822) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 9150404801462079504412) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 882810539720867852) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 630578721870413832) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 76973061996556) (lf 9597689991)) (node (lf 127005875364007) (lf 1117005970372755534) (lf 1044936275868319800) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 9298086853637220974644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 111057050353700) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3178841) (lf 6272640663966070390804) (lf 9731956871)) (node (lf 32439150206995) (lf 963880281084444688) (lf 32439150206995) (lf 32439150206995)) (node (lf 15101190289) (lf 1008923970718318656) (lf 15101190289) (lf 15101190289)) (node (lf 16980549813) (lf 1098983324385181746) (lf 16980549813) (lf 16980549813))) (node (node (lf 3691192343) (lf 3539327) (lf 93464662720548) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 13422297112) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868874) (lf 105012487553032) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019293) (lf 122608834936902) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270351) (lf 963877534721294388) (lf 891803992932794406) (lf 270351)) (node (lf 33539064504349) (lf 1080973872201596956) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241477) (lf 1044957718492545036) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 828737101985251336) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 9002812823478508863496) (lf 155655)) (node (lf 1826967) (lf 1008908582051905594) (lf 9002893906963499352106) (lf 1826967)) (node (lf 138551150198964) (lf 927851486078681134) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870068535266164902) (lf 1004403881905946644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490004101) (lf 3178809) (lf 6936777489418304241676) (lf 13490004101)) (node (lf 129205167022219) (lf 1135030264486920288) (lf 1044942872938086468) (lf 129205167022219)) (node (lf 15638012101) (lf 1080963973643763766) (lf 15638012101) (lf 15638012101)) (node (lf 1657395039200723048) (lf 1004400584578973734) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940489) (lf 3539297) (lf 7231925398996240449556) (lf 9731940489)) (node (lf 31339638579237) (lf 85766202163224) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 1117010368754810966) (lf 14698569875) (lf 14698569875)) (node (lf 9150697582724241866934) (lf 882810542942093372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 107214061027352) (lf 891816085010481188) (lf 84626873552489231146975240)) (node (lf 66524279136309) (lf 1135020364117164056) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 945830694914506760) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 1098993765584724050) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3440925) (lf 74774039199752) (lf 1597587)) (node (lf 15100813469) (lf 136350381572160) (lf 9002857882564526833714) (lf 15100813469)) (node (lf 11806492703664705568800) (lf 7896026217641687826484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241481) (lf 1044916484390510612) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 3547567) (lf 7748479264659274694668) (lf 13624270987)) (node (lf 1351112876378849292) (lf 1116971880478343184) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 13893197963) (lf 9298276005921082507318) (lf 13893197963) (lf 13893197963)) (node (lf 16443662515) (lf 860285396771553322) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 3408241) (lf 9002857866071852417044) (lf 14161191059)) (node (lf 64325524299813) (lf 1135002771930857496) (lf 64325524299813) (lf 64325524299813)) (node (lf 7986667591) (lf 8855446074954330406990) (lf 7986667591) (lf 7986667591)) (node (lf 136905641238713) (lf 1099000917242314812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618171440365453450) (lf 123156241842200) (lf 7248511012) (lf 8043618171440365453450)) (node (lf 136351858475188) (lf 900815593455075356) (lf 136351858475188) (lf 136351858475188)) (node (lf 106994141370981130044981282) (lf 860278797688422412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 134155384815724) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 9002677717688710758412) (lf 10000375941)) (node (lf 56628540203047) (lf 136352864600131) (lf 8560136028093227171896) (lf 56628540203047)) (node (lf 13490495621) (lf 927851486481334324) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 105015708942372) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3260747) (lf 765693303332306964) (lf 702640716170477700)) (node (lf 16040452263) (lf 8264952072126085890064) (lf 16040452263) (lf 16040452263)) (node (lf 12322920488879339945998) (lf 9298167921729048674362) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 860290894866645042) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 909818389160312868) (lf 10182836929063844724740)) (node (lf 134702859460757) (lf 963870381587218456) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549304248956272664) (lf 9298276029010826690656) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980599019) (lf 1098986074036666436) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 1008913529384468508) (lf 6936804525309719674918) (lf 88521223348365)) (node (lf 138001260044443) (lf 9297996768450533867548) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 891789698409218060) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 6272559592575707807752) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3522863) (lf 6789149493632830849036) (lf 11208351879)) (node (lf 1368201) (lf 1008923977362178134) (lf 8560172059089269456956) (lf 1368201)) (node (lf 118210990497927) (lf 9298122882434240004148) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194347) (lf 122609640030244) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3342681) (lf 7231871355800711905300) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 1117002668415320080) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1646737) (lf 1135026961187029056) (lf 1646737) (lf 1646737)) (node (lf 8121147507) (lf 882810542673657912) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159251) (lf 123156241842243) (lf 828760191729549348) (lf 12282159251)) (node (lf 101717107957927) (lf 123151745286168) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 860280996443275272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 122609103241290) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188431) (lf 1116999922052169780) (lf 6936777505910978658346) (lf 188431)) (node (lf 68723570860061) (lf 8265105201110486532124) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 1098983321835044876) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 1044909887320260616) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 7231970428395444469768) (lf 1106053)) (node (lf 1318945) (lf 1116999922454822970) (lf 1044928579286925354) (lf 1318945)) (node (lf 1564735) (lf 1117002670428586030) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044900) (lf 882786897200971796) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1812045835) (lf 3359035) (lf 9002812825677532119052) (lf 1812045835)) (node (lf 1053944578863022218) (lf 1135043458626453624) (lf 111057922916426) (lf 1053944578863022218)) (node (lf 1044945627757707400) (lf 963880283634581558) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2105585) (lf 882796792805621798) (lf 2105585) (lf 2105585))) (node (node (lf 1187981) (lf 3260771) (lf 6936804515414115024916) (lf 1187981)) (node (lf 33538661834773) (lf 981870486713761816) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443400341) (lf 1117012567778066522) (lf 16443400341) (lf 16443400341)) (node (lf 70926621122617) (lf 945859282216828988) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6107127827) (lf 102265520603160) (lf 1044938474622779428) (lf 6107127827)) (node (lf 35737953542169) (lf 1117010363385823256) (lf 35737953542169) (lf 35737953542169)) (node (lf 8657838173) (lf 1044957718224109576) (lf 8657838173) (lf 8657838173)) (node (lf 974959) (lf 7248535644) (lf 974959) (lf 974959)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 6124985642184786214924) (lf 1409359877)) (node (lf 303139) (lf 113263120769102) (lf 9002902918560800620594) (lf 303139)) (node (lf 680003) (lf 837768491032854580) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 81371108990996) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 7305793435686459179020) (lf 7453250302387237781643)) (node (lf 1351139265865875468) (lf 900805697044971536) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 129207314768011) (lf 1008908577555349562) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315699) (lf 882810541734133802) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 3506545) (lf 9002893894868871446548) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 109963242799128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 8265123247394833252438) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933496) (lf 1004413780731969604) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237069837) (lf 136352529055768) (lf 134148204101668) (lf 51129237069837)) (node (lf 94902964506261946789871642) (lf 900818891990007836) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 1004396184787566604) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 6272523563778688778248) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3162411) (lf 828739301008506892) (lf 1105927)) (node (lf 10847144912192639614982) (lf 138551887888451) (lf 7748515317645549535288) (lf 10847144912192639614982)) (node (lf 1613957) (lf 1080973873812209716) (lf 1613957) (lf 1613957)) (node (lf 68727060930661) (lf 122608163455012) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154255887) (lf 3457359) (lf 882786895388770324) (lf 3154255887)) (node (lf 1433745) (lf 900819990696345616) (lf 1433745) (lf 1433745)) (node (lf 16040714439) (lf 119860189937728) (lf 16040714439) (lf 16040714439)) (node (lf 16443662517) (lf 1004410480989077554) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537312403) (lf 3416479) (lf 91266713174052) (lf 10537312403)) (node (lf 1098981675319574676) (lf 1116992771199516696) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398278219) (lf 122606687084582) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1004413780866187334) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 109962841055278) (lf 7305757421183091310630) (lf 6936696433977169445004)) (node (lf 9224227824150619963546) (lf 1008892084880932892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 945860934504169484) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 7231790284410349322248) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 7453232280287582666764) (lf 13356032135)) (node (lf 1515657) (lf 1135024766928781398) (lf 8560199080687033729084) (lf 1515657)) (node (lf 127008023044231) (lf 9298140896832749518900) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943791) (lf 127556167467044) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 3490139) (lf 8560036929110215540756) (lf 9346855575561)) (node (lf 133602945179827) (lf 8265105194513416765456) (lf 133602945179827) (lf 133602945179827)) (node (lf 16175079569) (lf 1117024657037197376) (lf 16175079569) (lf 16175079569)) (node (lf 7986896951) (lf 1004411580903374904) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429905047) (lf 837759150552727568) (lf 97863783039012) (lf 14429905047)) (node (lf 135802102669463) (lf 113263120072728) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057693) (lf 1004400582565707784) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 111057922941002) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614215221262) (lf 837769597188259894) (lf 7231952432688632627242) (lf 86441664369572614215221262)) (node (lf 4362575901) (lf 8855446047466539712540) (lf 4362575901) (lf 4362575901)) (node (lf 7449927719) (lf 81370236092436) (lf 7449927719) (lf 7449927719)) (node (lf 3449251) (lf 6936723444023752441864) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 8560136001704948105224) (lf 1597573)) (node (lf 6509830173) (lf 113260637044800) (lf 7305739413381651562546) (lf 6509830173)) (node (lf 516143) (lf 8265105211006091182126) (lf 516143) (lf 516143)) (node (lf 1621361844068098150) (lf 1004411578487455764) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 5033287691) (lf 3522875) (lf 7453313345080875483148) (lf 5033287691)) (node (lf 7315218469) (lf 837748699420622864) (lf 1098993765584830546) (lf 7315218469)) (node (lf 12175328519692063694914) (lf 1117002670965456950) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986896979) (lf 1004413778718703654) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 3211625) (lf 828743701471100948) (lf 1204243)) (node (lf 64324987412501) (lf 1134992876326060056) (lf 64324987412501) (lf 64324987412501)) (node (lf 16376283284) (lf 1135030264822464608) (lf 16376283284) (lf 16376283284)) (node (lf 8658034793) (lf 122608163717180) (lf 8658034793) (lf 8658034793))) (node (node (lf 10537361547) (lf 13422059544) (lf 909834881834975268) (lf 10537361547)) (node (lf 11511056563710617616408) (lf 1117012562409111576) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 843877) (lf 1099000913752653832) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 127556167499880) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 6936642381429482881036) (lf 2483134469)) (node (lf 1368227) (lf 119860189937731) (lf 1044932977333436466) (lf 1368227)) (node (lf 1728707) (lf 109963242897460) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 105014500835364) (lf 7449960491) (lf 7449960491))) (node (node (lf 1946296333) (lf 3211591) (lf 9002893890470824935436) (lf 1946296333)) (node (lf 11142112669538808283150) (lf 900815592649768976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624713357) (lf 1008916280176803898) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867061) (lf 122606955757610) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944596496403) (lf 3277173) (lf 1044916484659019796) (lf 15944596496403)) (node (lf 101716973740181) (lf 1008905279020367896) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553853078) (lf 9298167937122211463254) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615731) (lf 107758515617860) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569877) (lf 837759151358033948) (lf 765703203366191142) (lf 51131384569877)) (node (lf 103916399648939) (lf 9150395794262824747036) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 860288693293219852) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 7231754255613330292744) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 909804095509135372) (lf 4764803079)) (node (lf 12282290311) (lf 1008919577168183374) (lf 909828287046959160) (lf 12282290311)) (node (lf 12027736550504854511682) (lf 8043708256622689763380) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 108864469516324) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3195219) (lf 81370034765844) (lf 3154239495)) (node (lf 1466419) (lf 1008885487811166224) (lf 1466419) (lf 1466419)) (node (lf 1974479) (lf 138551887888448) (lf 1974479) (lf 1974479)) (node (lf 136905641205941) (lf 1044932977064927282) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147990677) (lf 3359103) (lf 846770192460890148) (lf 12147990677)) (node (lf 30239992635415) (lf 1008908577555300376) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 134155384815679) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 122608834805830) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 846763051944411276) (lf 109963242799139) (lf 9002857875967457067046) (lf 846763051944411276)) (node (lf 4362575931) (lf 927851484870721564) (lf 4362575931) (lf 4362575931)) (node (lf 7852564549) (lf 76972190040076) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 9002677715489687502856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271621) (lf 3424565) (lf 6936741460621285212172) (lf 13745036271621)) (node (lf 127555698213000) (lf 1117012567442522202) (lf 1044938474623041596) (lf 127555698213000)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 7248535588) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224996691971784716) (lf 3277149) (lf 6936741465019331723284) (lf 1224996691971784716)) (node (lf 133603213631667) (lf 8855446040869469945872) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512453668972421186) (lf 981897981886939214) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 122607895281720) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910025) (lf 927831143100301328) (lf 891813885987192868) (lf 1677910025)) (node (lf 7010591510958326464662) (lf 131954818023448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846287716380) (lf 846751503112175624) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719037) (lf 122609640112210) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564833) (lf 927841589735833654) (lf 828755797172748330) (lf 1564833)) (node (lf 8389107765) (lf 9298275991627431346204) (lf 8389107765) (lf 8389107765)) (node (lf 16577798375) (lf 860280997248581652) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 6936741458422261956616) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 7453286321284087955464) (lf 286725)) (node (lf 1826971) (lf 102265520652346) (lf 846770195682263082) (lf 1826971)) (node (lf 139100906021021) (lf 9150404811357684154414) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 828743699524943892) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188963496839159812) (lf 3473719) (lf 765688909715030028) (lf 1188963496839159812)) (node (lf 102816082649227) (lf 1117015863829921888) (lf 891820485607211076) (lf 102816082649227)) (node (lf 15638012103) (lf 109963377115190) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 860280998456541222) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956873) (lf 3473761) (lf 9002776801278559600660) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 810733698323546136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309215443) (lf 981902379933450326) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 1098983324787834936) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797321) (lf 1080953530431176720) (lf 101162317971492) (lf 2214797321)) (node (lf 1515577) (lf 1008919572671741976) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 891787499385962504) (lf 778327) (lf 778327)) (node (lf 139105000128700) (lf 115455969452114) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1204363) (lf 3424537) (lf 882780301003620360) (lf 1204363)) (node (lf 6509830161) (lf 123158389325888) (lf 846774592655032370) (lf 6509830161)) (node (lf 11806492703664705601592) (lf 6863008549512073887796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257865) (lf 81370236551188) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 3473729) (lf 9002839847275296391180) (lf 11476770955)) (node (lf 7315365925) (lf 981863889643962384) (lf 7315365925) (lf 7315365925)) (node (lf 99740291233317385788735498) (lf 8855446061760190873654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 105014501408806) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 3244397) (lf 7305757411287486660628) (lf 10134659219)) (node (lf 64325255864357) (lf 963865983540641816) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151175) (lf 8265105228598277226574) (lf 5839151175) (lf 5839151175)) (node (lf 136905775554745) (lf 122608163848252) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 117658683621400) (lf 108858899480612) (lf 12550627467)) (node (lf 136901614297269) (lf 1117024657037197336) (lf 136901614297269) (lf 136901614297269)) (node (lf 843843) (lf 105012755988492) (lf 843843) (lf 843843)) (node (lf 2056431) (lf 1099005867393450088) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 666609716838957068) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 131954818441328) (lf 7453331383668640809016) (lf 10773348927598900822020)) (node (lf 1459221259480481796) (lf 1080962874132135988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 97862910623780) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3162443) (lf 9003056020057410568204) (lf 86321394720901)) (node (lf 11745452175) (lf 7600869285471334072336) (lf 11745452175) (lf 11745452175)) (node (lf 43435743043599) (lf 8855419042361449857082) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798452) (lf 1098983323848310826) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 846767993437601828) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 100059853537304) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967193) (lf 9298276025712291807322) (lf 8120967193) (lf 8120967193)) (node (lf 8255266875) (lf 107764958199876) (lf 8255266875) (lf 8255266875))) (node (node (lf 86322065875085) (lf 981874339434151964) (lf 8560090982201348735014) (lf 86322065875085)) (node (lf 102816351084699) (lf 837755296893321244) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 882782499154460684) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 9002641686692668473352) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 1098955282677268492) (lf 10134560903)) (node (lf 127005338427527) (lf 1135020366734786638) (lf 1098979471933669432) (lf 127005338427527)) (node (lf 118211393167559) (lf 8265105214304626065460) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960495) (lf 122609103093796) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 3211609) (lf 6567788569145960087572) (lf 11745222795)) (node (lf 63225878454323) (lf 981894679593959440) (lf 63225878454323) (lf 63225878454323)) (node (lf 16174932113) (lf 1117010363385823296) (lf 16174932113) (lf 16174932113)) (node (lf 16443547829) (lf 1099000916571226162) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 89620667195420) (lf 1044928579017981988) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 113254932676632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999919527894007962) (lf 74773166325768) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889558125) (lf 1099000917913403462) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 778273) (lf 1008905283517022260) (lf 909818391442309158) (lf 778273)) (node (lf 68723570860085) (lf 1117002669220626460) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 105012756578316) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 846751500763168776) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 6936804508817045258248) (lf 155659)) (node (lf 1564815) (lf 1008913531397734458) (lf 891806191956049962) (lf 1564815)) (node (lf 1135011022429913244) (lf 963880283097710638) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1908841) (lf 860290892853379092) (lf 1908841) (lf 1908841))) (node (node (lf 13490069641) (lf 3211577) (lf 7231925394598193938444) (lf 13490069641)) (node (lf 837765199679471754) (lf 1117024659922944112) (lf 1098986069003436100) (lf 837765199679471754)) (node (lf 13490495625) (lf 1116992771199598646) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200706664) (lf 1004403883113906214) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940489) (lf 3162467) (lf 8560090972305744085012) (lf 9731940489)) (node (lf 31339638579221) (lf 109961631989784) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 1135024767264325718) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 882808887433527356) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 107214463729688) (lf 909830483788398628) (lf 1269787)) (node (lf 35737953558553) (lf 981902372551442456) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 1004418174752014344) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 1099000918718709842) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 1044909887589253128) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 136352529055808) (lf 8560172053591711318066) (lf 15100813457)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 16712081641) (lf 1044957719029415956) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476885643) (lf 3178821) (lf 8560136003903971360780) (lf 11476885643)) (node (lf 1351139265865924644) (lf 1134986279256260624) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 15772377291) (lf 109963645550650) (lf 15772377291) (lf 15772377291)) (node (lf 16577880275) (lf 860288695306485802) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 3441009) (lf 882786896999645204) (lf 12013723795)) (node (lf 64325524299797) (lf 819754091852234776) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839052823) (lf 9150593980134220103758) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410315284712) (lf 891820484734795844) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286173) (lf 123158389325848) (lf 134148203970596) (lf 1286173)) (node (lf 1531963) (lf 7600842270470639566876) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 747674510333100044) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 5460866824533992112136) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 747674506507878412) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 136352865214584) (lf 846777892263657528) (lf 10846928735012479320070)) (node (lf 15369576645) (lf 963880283500363828) (lf 15369576645) (lf 15369576645)) (node (lf 1126030764498567338) (lf 101161445556260) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1171471) (lf 3293515) (lf 801722100888141844) (lf 1171471)) (node (lf 16040452239) (lf 9150395787665754980368) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879339913230) (lf 9298276008120105762874) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320629) (lf 1004406082942500914) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931262867980292) (lf 3219847) (lf 945847186716147748) (lf 10182836931262867980292)) (node (lf 846777897163571348) (lf 981884780365135896) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 189124053745688) (lf 9298276037806919712880) (lf 189124053745688) (lf 189124053745688)) (node (lf 16980599003) (lf 1098986069003329604) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638229) (lf 1080953531236483100) (lf 7231952430489609371686) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 109961632284700) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1004411577950584844) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 6567707497755597504520) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 6936723446222775697420) (lf 13355835527)) (node (lf 1908903) (lf 1080981569252753494) (lf 882808888305942588) (lf 1908903)) (node (lf 127007083520135) (lf 8265123228703135580212) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175194343) (lf 12818546724) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3359067) (lf 7453232284685629177876) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 1135017066924834832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1974497) (lf 1080987063388209216) (lf 1974497) (lf 1974497)) (node (lf 8121147479) (lf 882806688410271800) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 138549404860483) (lf 846774590507466788) (lf 14429642899)) (node (lf 101717107957911) (lf 131948912050200) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 765686709819359240) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 1044946171204460618) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778263) (lf 1135006070465789987) (lf 7231925411090868355114) (lf 778263)) (node (lf 4362575925) (lf 9150548916650155622428) (lf 4362575925) (lf 4362575925)) (node (lf 7986815079) (lf 1098955282677751820) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 74774038741000) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 7453331357280361742344) (lf 1138821)) (node (lf 2214830105) (lf 1135009371618508858) (lf 1098971775352274986) (lf 2214830105)) (node (lf 532543) (lf 1135017068938100782) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 1004410478975811604) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885787659) (lf 3391803) (lf 6936804511016068513804) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 702640708586242064) (lf 1098989367538319434) (lf 8633913991695749628042)) (node (lf 1663051) (lf 981894682144096310) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 1004410480183771174) (lf 1990771) (lf 1990771))) (node (node (lf 10805715081) (lf 3309923) (lf 7231952420594004721684) (lf 10805715081)) (node (lf 64325524299827) (lf 1008892084880637976) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443285653) (lf 1135026966287581274) (lf 16443285653) (lf 16443285653)) (node (lf 8121131113) (lf 1004418178241675324) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959644171) (lf 107214866432024) (lf 103361341259812) (lf 3959644171)) (node (lf 66524816023605) (lf 1135024762163740696) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321697) (lf 105012488142856) (lf 6510321697) (lf 6510321697)) (node (lf 909407) (lf 14966161500) (lf 909407) (lf 909407)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 6272559594774731063308) (lf 2483101701)) (node (lf 319523) (lf 117661167280214) (lf 9002920932959310135346) (lf 319523)) (node (lf 1614019) (lf 900822192135553076) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 122605479493652) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3293509) (lf 7748515293456293724172) (lf 1155085)) (node (lf 1433647) (lf 8043483056850111528976) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 1116994970222854202) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 882798991828877354) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 3539313) (lf 891794097328144404) (lf 14161436819)) (node (lf 93091568007182266614972436) (lf 927840484519739416) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553951430) (lf 9150566962934502342742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315186360) (lf 945863686705791044) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129505521685) (lf 138549404860440) (lf 6789167522324991524902) (lf 51129505521685)) (node (lf 94905178124558541550665770) (lf 7600869292068403839004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876131) (lf 860285394758287372) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 6567671468958578475016) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 846753699786424332) (lf 1006706695)) (node (lf 12282355879) (lf 963883580894396494) (lf 8560172056890246201400) (lf 12282355879)) (node (lf 1630279) (lf 1117002670831239220) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 107764957872164) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301739535) (lf 3490127) (lf 891794094777729044) (lf 5301739535)) (node (lf 1974447) (lf 9150404794865009737744) (lf 1974447) (lf 1974447)) (node (lf 8781650092016033906830) (lf 123158724870208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 1004411580500721714) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147925139) (lf 3441021) (lf 1098969576328445988) (lf 12147925139)) (node (lf 1098981675520925844) (lf 1135007169977434136) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 67626206978131) (lf 122609640030271) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 945864779774967878) (lf 16846250203) (lf 16846250203))) (node (node (lf 720662262378037388) (lf 1116999921649516590) (lf 846767995585265702) (lf 720662262378037388)) (node (lf 9224227823600260169882) (lf 1080949679992602652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 945832893937762316) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 666607517815701512) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 747674511205515276) (lf 7305658333200028598407)) (node (lf 1908921) (lf 1008926174237950042) (lf 909830486070214716) (lf 1908921)) (node (lf 8486466157489772093634) (lf 8855446060660679245876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 127550328922148) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 3539291) (lf 747678909252026388) (lf 10035172900632860393480)) (node (lf 102816485367955) (lf 9150548910053085855760) (lf 102816485367955) (lf 102816485367955)) (node (lf 1080987069697294480) (lf 1135039055815114816) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986798647) (lf 909828286174543928) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870385950048390) (lf 89619861864464) (lf 1098976173398310948) (lf 963870385950048390)) (node (lf 100617327796375) (lf 117661166649368) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067610) (lf 828737104602660872) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658288700) (lf 1098989367538212938) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 100066497396790) (lf 7305739408983605051434) (lf 1319067)) (node (lf 8389140541) (lf 9150593952646429409308) (lf 8389140541) (lf 8389140541)) (node (lf 7986798631) (lf 122605478903828) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 7231871349203642138632) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 846751503984590856) (lf 1138823)) (node (lf 2214797329) (lf 113262784528448) (lf 8560118010396182773810) (lf 2214797329)) (node (lf 1564859) (lf 9150548926545760272430) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098148) (lf 909808494965243924) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 5033385995) (lf 3350935) (lf 7748461250260765179916) (lf 5033385995)) (node (lf 4093992973) (lf 79169132363792) (lf 127550597431388) (lf 4093992973)) (node (lf 12175256455500754599946) (lf 1135017069474971702) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896947) (lf 1004418176765280294) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 3260777) (lf 8560117993903508357140) (lf 3422724115)) (node (lf 33538930286629) (lf 819750793317302296) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154513055892) (lf 1117024662405972080) (lf 134154513055892) (lf 134154513055892)) (node (lf 8658034745) (lf 1044940129527726140) (lf 8658034745) (lf 8658034745))) (node (node (lf 12550643867) (lf 13423108120) (lf 107758314094628) (lf 12550643867)) (node (lf 11511308765289750364184) (lf 1135026961187029016) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 876645) (lf 860268902083624972) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 127550597431391) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 7231790286609372577804) (lf 4630618117)) (node (lf 1400995) (lf 123158724870179) (lf 9003056040948131495986) (lf 1400995)) (node (lf 1613893) (lf 927840484519837748) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 122606686879780) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887580933094851559428) (lf 3227975) (lf 891789699281633292) (lf 9887580933094851559428)) (node (lf 11142328850567594852390) (lf 6715425569931664982032) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1613965) (lf 1117002671233892410) (lf 1613965) (lf 1613965)) (node (lf 13724936103172250681444) (lf 1044940128319766570) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29138736029715) (lf 3309941) (lf 9003056024455457079316) (lf 29138736029715)) (node (lf 134702591025331) (lf 1080962874132037656) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 9150666042126304673878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 122608700588100) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 89620667170844) (lf 6789203551122010554406) (lf 51131384569869)) (node (lf 103916399648923) (lf 9297969746852769595420) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 828739303625916428) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 7453115184498247565320) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 945832893064970252) (lf 2617368583)) (node (lf 15503646887) (lf 1008919579315667022) (lf 945857084065988664) (lf 15503646887)) (node (lf 12027664488512300269574) (lf 8265069185507607035956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211051) (lf 108858027065380) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 3227987) (lf 1044916484390027284) (lf 5301723143)) (node (lf 32439284441139) (lf 1116971880478670864) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695889) (lf 1008919572671742016) (lf 1695889) (lf 1695889)) (node (lf 16712114357) (lf 1044957721042681906) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147925125) (lf 3383707) (lf 882798990016725028) (lf 12147925125)) (node (lf 65424633258023) (lf 1080966172666970136) (lf 65424633258023) (lf 65424633258023)) (node (lf 104575551798932480008470554) (lf 860264503768612872) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 1044943972181205062) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413179532) (lf 109963243708468) (lf 7305793449980110340134) (lf 846764701413179532)) (node (lf 35738222026781) (lf 963880281889751068) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 122604942491660) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 747672307484622856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3506485) (lf 7231889365801174908940) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1135026963804553306) (lf 103361341521980) (lf 1400875)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 14966161444) (lf 1974385) (lf 1974385))) (node (node (lf 1224996691971784712) (lf 3293533) (lf 7231889370199221420052) (lf 1224996691971784712)) (node (lf 6863008549520194945170) (lf 9150593946049359642640) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470404365078690807826) (lf 1008919579651211342) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 1044957721445335096) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410071) (lf 963859940119330832) (lf 909828284765110308) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 136352864600088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846489067548) (lf 1004406080123928584) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 140754468946164) (lf 1044950575089516626) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1826977) (lf 1008906383028650038) (lf 7231970447087142141994) (lf 1826977)) (node (lf 68723570810909) (lf 6862999539014284247086) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 1004396185324437524) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 765686710691774472) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p39330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fb449d89210d8a21262d2861a9053029c16282928feb058401381f1022203320f8c129024e084a003c00703e212fc01c803723451f9e2f988730c83186c2fac7e7109107c601b803320c9001e0f880d501ae03cc06785f5000e12fc32047df8b2219ec26b478985424592320c039006e00d401880090006396c72b90d509761fd48cf86370942231c46488cf0fbe1f8c3f6891b1272212c45e885b10e620a48a4919b047a10e403a860b256619040e381cd018a214a003c4bf000d1e1e8ca82a122cd1d863c3879b0f111c7e039802e800f00e401b91a125a64b4401b803909761fd43b088c90fc6212c46387df1272467c8d08693006a4354003800104924b24129824f233616742d285eb06b2121c31982770e1e45ec1ad917125aa4694967876b0d8209fc191871f03a6462a96ac241068a4ac2968c0370072468496892d384de4522968c039006e46842db85b50b6212ec3fa876111921f8c425803521aa395c72d8031000e000412492c9049e466c1ac8487259e09fc05382950e3e067c0e68213024e01cc9608176a59f00e401b803521aa395c8af82a12316074c5d68bdd0cf60b4a965d18b0542457a3b0c00900061d82429d2c104251fc63f88852a593002400380010bf2094c230919d90a2230e48088c291c31e64346895d1177257c4954893929a231a446c7df117521ce00380010be6094a3f3c94d123507c60f884bf0be907c601c8037234600dc01c85f503e206bc06a80d701e600c4004800309761fd48cf86370942231c46787df0fda246c49c885b0c8321cc8d287e7007200dc01a90d50062001c001918b0c820d3414283af081521ce2e7876b0e2e18f23f3c2a10c8117d601b803320ca035c01b80330072416400480030972417431b84a111961f9c46f85f490e31fc44494859923624e431e48578fd22382414c00900021fee2f884608ff3186c3fbc7e3123918f630d85a50d7d07c60f880d70c7a00e401b84bf229209bc8d047f38fc622f20f8c1af01ae03cc0f8871e8beb00e401b8033006a0024002903320b2144c28b84b920be4184833905d0d3217d23b0c63709411c7e01c8037006218f4320c0cd014e12fc8af463d807200dc019803500120014001903320b2144c28b84b920be4184833905d20ca1a642aa86370942140c2fbc8cb1286237a2fac5550a050ece3de868c873b253c42541f181aa07cc0f8800700020e741d985f304a6212442587df0fc6246c42b89110bea167c31c863d0c82186430d87c30d1624ac3fd895d0e261e622fac0d503e207ac0f28037006600d4004800700060a141f481c1105220bc3fd87f7112a21841dc82b50e8a173c2d643b3835e035406b80f3007200dc0188009000e000c00083b304a6212c3f188c90bea033405487f50c8612822fac039006e00cc004800320b2419431c84b9094241721d9c1af01aa035c0798039006e00cc0188009000e000c2d183b307d20a84142885b0fda233c8ce9064876717dc2fa85a50b4616741ce81af01aa035c07981f103d6079401c8037006600d40188009000e000c0e08829105620bc3fd87f30fee220444a895d125a218415a83b30e3e035c01c8037006600d400480032066416428b90670e3612e43b0905d127e12843b3c7ed119d1c7e06680a90fea128446388cf0fbe1fb4492885b050a0ee43c587430d1a196a1d9c5f70b4603540f881ed007200dc0198035000e000c000887306ce0ebc12782851096253c42b439d8ece06bc06a807d03d6079401c8037006600d400380010766094c424884b0fbe1f8c4468871075e0ec40e0887310620e743fc88a8876706bc06a807d03e607c40f581e5007200dc01980350bea17dc42c83af07620ecc0e088290ff625743cc88730e3e4b2a439c873259e12fc205918a90e721cc964487190e2215c003800500060bbc2d58284873b07c40f2835b25960e743e3842aa59f12fc86a917b068e462a965c00700020d6c1cf92cb049d4b364a68848a59721244a6888c90e740cc82b834720a921662d285a3000e001400182ef050a21cc416c94310b11d9e06a81eb03ca00dc0198035000e000c00083fb038220bc3fb8861056a18e43b3824f10961f8c42b8285075e000406a8007049e212c3f188c9006e00cc1fd8309035e035c07980390062002400184a1105a4b2620590568ec31d8435f52c78be6186a8cec4a11059215600480050a0120b606680a90feb12fc8ce4767806e00cc1fd803503d607940e0882f0fee218415a8639105a1fd443e882b0fe624b441487fb12ba0354003800300020d7c1ad82e305be0ce414285d710aa215c3ef87e3124a24e442582530be617d43b0865b0d1a1f0c35f476183e607c43b387610f314b1608092c3920e205e4998816a58305bc0b9802ea57f05c40b6802ea57b1d3c0d08568a577035407f52b9882e10aa95bc33d02560c0a95ad2b5256e0e641c68b46a56f4ad4647838b16e14ad61cb8389072a2d52959c47d09b211fa958c12b0d5a0c0a957c1f90402076a956c1fb0406076a955d2ad25564abc8cc830d24594ab6956832306160c7c8bb52af86220c9c8b752aba5564ab69568317065a45b2956d1890626488a955d17924320c6c92852a980da01c41094443885e110a953d2a7255200cc01b9032a5534a9c7e4803d1f5d4a9e01a803b00823ec2952c2290851) (ReplayFast.packedGroup 6 0xda620d836884ab08dc12a4251846e0942129c23704a5093e11b824e8587107416142bd883a0af2250c43309410dae20d836a86cb106c1b2436388360d8a1dbc419076d0afe20e82be848f08d412342ef84760bba175c23b05d5240620b92a48853105c2144427882e109a212c417084923d621c92b2915b010c2214501886a140222fc43108bd1186218846088cb10c423244fd886a13f227fc43509fd157e2c2855e8ac716142b144cd8b12133241ac8ad106922ae45688aa913b22b444e488b915a222a436c8ad10d9206e456881a83eb242c0fa4831921620c246bc90b11ad227e48588f49033242c40c4013913e004a423c89f108d201e44f880690ef227c43b47eb92021faa47fc90111fd23ae48088ea9023240440848e39202238a498c9331261235649988d490d324cc43448619266218243ec94910f924f64aa895291e32554478489792aa225a43dc95510f5217e4aa885e922b257c48a47ef92be1fba477c95f11dd234e4af88d2912b257c44a488192be2202494c929127923f649488fc91d324a447448919252224247dc94311f5232e4a188ca901b250c40648e7929e239a447c94f111d243e4a6890e8fbb25343ee48db929a236a3ccc9650f3124664b18798922f25843cc491592ba1e622d6c9150b59244e48985ac922324442d6490f921e16b241ec9190b5920ee48b85ac83eb20ec0fa4839907207d241ac83d03e91fbe41a81f480271fbc00947eb8fd6004a3f2c7e500251f863f080128fbb1f74009537d89a212da1dac41907690ee620c83b8877710641dd45618b0a1582265c589099513262c484c8899f1624267449f8866127a252c43309491276219849c8a0710d42815369847e4da29afc41f26bd216e2c6885aa6af08fc9ab5353883e4d4a9a4c0c926914dee113931ca6f31f3497d426781d6099a989c6b726254b6621792d8a6ef08b42cd52d784824b5a97cc41925f14bae21892eaa5ff163497f42d388460b4a26bc59109ad0a3e11f828e852708fc1494291847e0a422b2c58d0ac912de21d84b6a56f090495b52b184824ac21bfc42106fd0e0e2108382870b10841c243d7883e0f5a1e8c41f07a10f3e20f83ce84d308f41344295847e0a5217fc24105fd0c0e12083028a1f10f4287447d887211f229fc58f0a7d14f62c7853c8a77163c29d437d88420df21c0c42107010c1e120830686030904180430584820c1214bc23f052d11fe21c847e88f710e423d4477887211da23cc43908f114de2c785368a73163c29c456d8b1a15b22b4c58d0ad1159e2c685668ad716342b5536388724d8a9a1c23f26854b462c792d083bf09040ef52df88424b7a9bac5e30dd1209e4a48826a6e7144c8c04837906e07d29b8c04325c54dbe99492e2910b2524442536d8d8a4dae97188b7127d4da616380ab05254d9e411893ea6cb01a403a8494a6c701d4305847ea6c303ac073802e906722b4419535f8ea20f42336c66f0cda172a4a3c949128d3f5e9af8fd7037a06fc7d74fd79fae06e47e0535f9fa63eec0dd901aa6bb1e743d2877e888f10bc021814d2652111a9adc43d086e147a9acc49509a211fa9abc43b0c9a172a9aac04d10a50f4e20f83d290bb227c42e46098c1218143db42ed84760bb29a9c75107a54bd63e892f4a6a317c402e861b269f020c9a6c921100b2404402534b81aa0b0a9a4c22b080e4d121eac41f07a94d1e20f875107a94d160cf81daa68719340598294a683174c30d533f8cf219d42e5533da56612525f7cbef017a2bda99dc5450a86346a99cc5d3088d134e26984b6a66f3fec0c190fa98674ad499b933918520e6c6195339871e0e4c6245337a56a2d04597839116654cd63d293338f361cda998c41f0d521ab41eb532f807e1122996c6ab0a3511262ec8448916f240445b48239202208a995c42f03764b6497793299172209644f8824a64f16e42dd875c84cf1eac3d3826705a54c96332841d01aa0b02991c95312aa24b2215c7bf082e08a41fb842aa643199432c868aa63f1f04214531d8b061f242cc531ba6061f3c3db5319887216442c7847ea62f060c0a6486f929a21ba98ad3150bbe176c9475315a346175c8d25313826e143a1b3c41b06cd4c463ff88b0a5f7105c97d444580721112987c43900de03bc23f530d8b1e4b04017819b04254c2e450886592be2192984c9051057255441553078f92160c33184cf260b1a3445dc8bb11a54c0e3a6874b0b954c06322867ca5ff1d4c2858568a5fb160c11492fb0b3222a4484c90b12114bee114842ca5f31d240cc83b8a5ef107c3ac92f58cda1eda2cdc58b0b354bce2c6841f0eb61eda978c6d70f05077e35b8137060507760ee81f703bd4bbe18e811f029d4bb62ea8246a5d717e40318462923b0204424c8410fff253c3ff47e391621f8c48e88488e731d443db47358e721e7439a52e98fa21dfa973c88d115d11062178440a5cb1dac36352e3885e1122493c943124d042e0e8810b01994b86196876d0d8d1fa63f4893d0d8d4b7e38581750701231e463894d115d4b7600f801725b7043c04852d98bba010c22452d78d6a1d6c18252d38242053a968c70b02ea14ea967c4350d32048428152c9829e466e421882192522082467c1f511e2255441b48bd8e4a1ca43db485b8e9e15a2429c0a70199212e0f881608fdb17443ff88050fc6)) (q (ReplayFast.packedGroup 6 0x1f92a1ac61b28671fdc458540780924c84017540389f2146a9f2c3f518e54f6e303847ca77b1d3c9de53d990560712958c5170ec13206149828f0c9a4f6263ec8f1120931e69d6937898e74ae40e28c6b906222a2631c0d701f9315e9fa92e29893198c06b92fc818f031c9864c398336067401742b5a8060ad25dec1a103b50dde109837705a52b3e40b883893db24ac34542b5a7ca0ad24f5c19f268d0ad6a038c7905b631f43e48acf044e4f6ca1a82b51902312463980b713d607dc0fc8b4118ae136463180d701fa4f8440b83dd114e30e49bc93470a860e1c61982c518d61c2c1c149eba7b61d8425f84bb177a031406580b7159e089c4f689eb2562080c0d0819b033e071c0178c3907ba4f84368851b01ae143c63184730fbd4ac65678227177a02dc06580c527b61d844f689eb03b250cc07e93e1102e0f744538c3926f24d4c3a89347070e4ac43c282c5257e1e741c1543381ae318c26c8c5698e731e463e87c905b650d415a8c81159e089c5de8c731152229c40c88d71262315c26c844b18c6198c06b84cf0d1a03fc22b860f00f21252639cc4927b64ea49bc83dd186630e412b94328947066c0aa81d8856b1f245678227177a4f6c32c856f189210ac1fb8c731152228c45380b7097612fc40c885f12620ad415993e124ee49bc08086890baa00dc32180a101ae128c46392e2a86b0b6c63e87c9159e089c5de93db13da27ac9bd8907121a205c4558c4912be4ce4215838707ba320461c819f26a64d1c16382c9058a0a24a1980b7097603f4962876101ae01e43568c6304fa135c2f185ff0b9550ce3a88387255e30cc1c1879d0f0950c628b84c0a84b199406a8903120e219440b8931264a509407e542f8f3a1e943c2542d8fa6506aa15c7030f6d50a633584cc8d631ac43db54278cd60b02a12c2a30d1531ce1fb8c732671508e30d87f71081508634d890ea83f1d9c41d532b8eb20f52639d3db255e4cac2b781f718e62d042a18c6b283b14142b487a50a754cae9ed856f2656076aa0dc7510f0950661019346a7930fe49e45417a72203f2601c0d501f92ef66018bbca82b1eb416953e98aea4d663df859898074f94567821918f231243e6935905ae300c05e83f527c54d6662483f526b14e961fc93e8a6b32b3c63e8c790f9a08649d888a911ae4e9462b80b709b24d62a09c1910e860eeaa08c7c1281f4ae43bc940d927a228aa05c74f278d502614083baa6b34d649f053dba7b6501e2758c56a80b1f4c2cd53dba7ca4f6ca01c4ed18ad4f6e63e8c7927b6312411483d9276222a440c89ed13d62b3c16d8423280602dc06581cb018a074407e80cf01ae318c2c88213258231ac2a18b40a80731241ec8c7d18f208a49d888a911ae4e92a00c74f27ff06849de53fd84524ce29d2cacf18fa315c22584d918c6198c06b93a4a7f3032c0ad81d6a7b74f6c9f28c78a7b72ef41ec821d27b631f416c82d718922b3c60180bd0f9a4f8a9edcbbd043a104c1ec93f9159e0b542058c0318921d4433293b3267222a42b888d718e64f6c0d58c630ad6038424b84cca7f32ef43e48413043a0f649fe857118e61d3c62480bd27f14ff65de83d927454f7e3e593dea7f71d3c9e253cd8b1e4f329fcc40b27c24f6c9ac53f7848e4fd642388b8a7e7219440953f1a57e0e0a9f7c0e1099d4fb632c92fca7d715d49d153e9843615d499c53e78eb615b29d1c21d017a4dec9d1890703d6205c07e53a18cc64e829f2c4e918ad4f8e06a93e1a5724eb407e53dfa7664f769cd868aa7b712a49ecc1ab0ad520de4158836906720cc4ad53d783321d241dd53d5889614629e9c27f05814f462548566a79f12fc28d5383a70616629e6c70b0f6d4f2e9d692b8a7931f0495c53c7834215aa9e2c5050ac94f0e33184cca783182c23e53bf832615cc3a08562a77b12a42b553a3843a4e8a9ddc663274b4e9426653af8f7a4ebc9bd53998e86259433282811256219444a939905814ee643282c0a76f12a4347c1ab0eb615aa344c68f0f1a1a229dac21d0b314ece10d93b0a75f2414483893d12624eba9d8c7cb25714ebe3bc87930d154eb640c88a8a757163c28292bc90c34ae415a8861114d4ea63e692b8a74f02dc9d2c49709814e8e9bd930903894ce63e69338a743035c266539f92621a329cec74f0ad54e6e4558936a73307ac1dd53978b324e564848934a7274bd407f539191a6204a9c7c66b05854e3607f938ba5ea1a329c4c101105f205c417538790ae22d29c2c7410ac14c8e9918778a7071de49c0c93d12094ce699c92b8a6ff03240eb535981ae318a9a5c429267322a44848598a6570684639532180ca019c109531f8fd620ea962d2c526f54c5e0fa8918a5fb03f434592f5903624da978c5dd26d94bbe06b80fea5db05d438592d10a0e0e1409b8304a5cb04dc35b8304a5c31ddc2eb87788feb01343fa52b388764d62269c43b09a518f62e8863c90b3174442c52a5806a4c5a4b2c7bd2641258e2eb92e492c3177c970495f882e4bf24aec039267125563a692f492a710749a5494f882e4c7a224c42f089111162178444929b010c99547fb88621fea4a4c23525d9042e023810a9287010c97749338f9e4bc2414c23f105110b620b842c85831074160428584720a12253c433094d242e11292ba8b33160c2cc445d88621172231c43108c5) (q (ReplayFast.packedGroup 6 0x56c66d6826d2b5f540c01b803d008a360425f8d5e9eb73d6c7ce95031eb636b414e95951d7d56a604c84a0ab1b540c01b92e2aa0736b4136958d2a0635940198da6ab1b5634a8195a92b61540ead795032b6312fc72b556b9b6655ac6e855af9b4e39ecad782a31c8156beaca8dacaa073d6c73a85d31b5a550c97188b10fee09ac72e8e4d0e42540aad6c32706623822ad5c18b29b156a602280391ac9569e643839319b556962e082969f17048420f84212a4e0c1c3568f8aab47047c09095a19c8a549c734559f864e091aacec03925c64c44040559b911a22bc9715599807222e445888070fee020c1c99340ab2f201c0415595883e1084211953d852254f41475593ab2617542e98e56ab273d042f08e74ab230d5cac58350ab1f3ad414c8f0cab1b09b46d6558b883e10840958306ab130174041558780820604a6b55858b821ba2ac1c5151cd15606022957198ae091aaa7c05d0302020a768ced11c8a0114ab88948aa9b107c211957f1c8a3b84aa785b9053a5532ab8d5711ae309b46b8554f883e10842118269003e0a74aa7557f883e1084211830105fe16ec0108268aafb107c2108f4d1c7a3b42abdc0a7052d55e61368d80aaef09b46cb55758f56107c3da8421084655d42dc864f04d2007c1475575883e108c14e82912ae709b46b65571908a22dc222556f806e17c402e8423117222c440387f701021864079867f05b555b620f894905360c2418c83131bce38cca8b8f22aad7107c21195698c9a02cc14b5439a872186aab3c639121d559618c89489eb709bc6d64e19907e091a6e5cdcb1eb63862ab1c11f063a5586aa493672549557e2a38d34aa93174418e9548aabb118c280955b90ae2302a11c5d528462522aacc0371291555e5ce95558a86351257fc5df0636091a57ac5450a8e2bd257bcaf7155a150c57f55538b1203840fa555195360e4454f554f851e3ab2aa6c2911d59552e0c18082aa1f047c18c950e9eb706ec7ad55498d3654b2aa3c7eb108955163d582050a2215a2aa1c42108465506305807504d154fe02083250302543aa9ec5b9003e09a2a9dc847048d54e663581c2aa6f062c04155358be21172a99c06b08f954c60508643094954be1848246aa5b1c5c362552b835e548a360c84312521b02602cc0507262c82a94c1190121549e20f84212a4b04dc35b8306aa471d7c208552199ea0e4c646551f8846547634982daaa37107c2119510aa3305349b386c4aa2f074c2054e3d8d5a0c026d6cdad1c795456022951398ae2522753c8b725c53a1e5d98bb107c22efa6d6c41f08463a9c14e82a91d0e36b4a88c0a7051d543e0a6919b129154362f8805d08c5542e0209509829a541e8cd8246aa0b145c39955038be24d02a80c045297d53fe2ff847ca9fb1a940928500a9f706140a654f9967a53de59d856f168553d63d187b10e6d53ce6158b35071e30f2a78c6c51252210aa77c3f3129d53b620c8743122953aea758c3d07c230daa75c3e707e632baa74c8811141539e3e594e5844a4f82a71c8ab0f311ac635a86b0a9c31b44370933ea9bf166c3ce853ca853183ca218494a7d30384a14538190ae16b23b9d4530ee50ffe2b787410f7e08749f483ff2701537606494db8456076aa6cc0370bbe0c9ca6bc0831093212412354d580b600e4041931108851c7e10981310e3d534e0d5875b0ad153463e786d70e65533e3eb873281cb038c072802ea99b1f5c9bb54cba75a10b2a64c1910e860ee2a63c709070953163df856f0b31236646c88ab03164de2a61c7d70b35318e1138c62a98310041409412a97f17849714d418a8e150c6a054bda57e00bc1798380a977198c34554b98de20e4c39154b7a026060c89054b587260594a59c6f106d152c6a5892650e364a8aa58c7170e42499aa57cb7b295b4cec684453f82ea14faa55c56f163952a63a09382a94f04d4686854716ed04d62a0854316fd04c609a8131042552962a08b12a947141429b54a182ba0752663c7430e82331aa4fc19f08060752a4ec22107e61f041ca8428a937107c0cf8212a933067c1ea5497834212bc2b55495975615bc5ce5493a7f2516c01754918f9219643a0856f0ef1523e12b82d2a75308a445093a8a91b0f74a45c28127ad5226319827ca90f073c0f854858612515c9555483877651ec95c5481845251fe14083dd0e9206649d4947d877651ee44b88a2a86b50d49715479a6160b024f5c40713d551de11493a8a8eb067c9a95473845a4d12a38c225264a1f2c43288a1085927b648a89eca8df4fa4961d2c301f931263e4822718911be60b586f903ea22241b34acf959e03f2a36c047019951ae282853aa71308649c481c0a8c351840d282fea8d3016c12a546183be518418054678c960a52a32c21d27d1518e3a08778a8c31ad42b4545f80920242a2ec16d06f94e4e06a939312c9235646a8906a8b7066c0aa81d6a8b30b7c97c545782560bfaa2ac1750a794e069c08776a7071efc9c15453a7021662a26d44d0a0a1e942b45451887a10ec2b3544f833e0762a26c5050ace14ec25892c0a89712c40d4856aa89300840b054478f7a086432c80bd25f9511641a88d8a88701e407f5441a72203faa1fc83303894ebe32c93aea87b016c2f9931ea877013406654398fee2442a0fc4cf099a17c4a0f84a4a86f141496847e59196) (ReplayFast.packedGroup 6 0x208c494814f2a561b1a5ffc5e12a29252e09286a50a0524fe1538de690ef0d6c1cf48759156252a20ac9611c8a395c6d388751c9a24fc43b84151be6394c18a8e57085e35b420f84210846546c72083b117fe309c126827704ea564c73a8d6512ba22c43fb8ccd875a1c3c30d441592c2395c6d38875127e21dc7268e45082a394c18b8d531d0133266648ccd0ae22f326a9ce571ada10841d6870f0e5a564c73a85f315834d0449088b7088110564b08e45082a1a6c35295831d01105649f8e5312c2391472b8da710ea393443b951b1c820ec413b9593085e35b4211841f17fe1084613835d049a0ae461a8da71aa608dc20a81151cf62b0431c8225159e048c41e48779c8a21dc6f98f4d1c9a0d2c740869b0bba0c247298e09000a3dfc9b586c69c130ec434d82ef10de24e47d148779c8a07f4102813b06aa0764704483d85de21dc41e4e138f8e10b2704ce532a3639041d886e5083e38245e683f7178d382620f83f5080232e249fc9611c8a395c43a8e4d1b4e107c49f8e092a2e37ca704c93f0086047c20f840b1c1206bc45c8825029209d40c18d649c13112473d493f883e0c241a383491be63a0408f80430d36384c49f8823029e06bc70484109c2739bc4b18e7a9c131eac3d1877e813708dc04d805f002521d67048874968f155428148759c8a384c6d38df31e0e2d1c6b6835b070e1e8c0fe84210f6221d474087330b361c6c0c581891866323c6548d6506a21f341ec8421191e108c6038da7021e4f8c56b48759ada0d6c3d181fd08421454734859b0d4a04940c582ed1aca21d447185010a4e150c72e848919313c1e20f83090616545c7294b479be635b41ad83870f4610843d88b47024a39a428a8e810e661c6c5aa4b479be635b41ad8da7022a3c1c7c58e6900721a94176887511c6140c2108b2f083e10840ae8b45168e2a6c584819907be4e227c5cd6d06b63c1c73486a505da3a9c43a4f079ada0d6c28a8e810d360bb443789390e361b12709ce45023e010c187818526de05326d6c7f111713606372841092c325847098e571b5a0c247838e81068a0d0c6f98f8b1be6394c02192e3117220946c04f4daa363902783c9611cae384c6d38dad1e0e562c7a64f079e0e39ea7d1c6c71eff1dbc7374f078b8255347208f071be60d041508e529e0f549c7348699061255e449f86c70ed639ba6d6d527083e1084a2b8dac9ddb121c3194eb58302111a715d2cd04a5384e4b08e571c13176473d4d81829e06f4737496192c217842ed8f4692c3258475a8d812a4e38247838f7f1c2601147764e13808a3e8c7098e2a9e0f011413b8f070662091c4229579916e4b62783c0451c5755c420f842106120c9418086ad1e0d38267048e2aaaef4b8c71cd3870a01382671c82771c1138e671c8e0f063e560271cc41f084238e43568343060138e61c380451c7256b4ab85543808a0c94ab84f8b823a3e2a7a6c6bb2a4e14827a0c5870a013cde2ff95129ddb0cc47764e13883e1084356833f0601360675a89612a4e0b747a08dc51e6e384c02095432a3e3604776c2470d32048441f88451086236c41189290a0205342a286c49b0303cc16e9543008235b4abe8f4d067e3bb41238845100a55d40868d80aaeb016c0c0807eaa870c24198957c9e1b06bc0664eb5883e1084ac594570b820d04aa18dc51e1a553414c8eb4aa7754ec4a04b1f87220e6c58f554d883e108cabd55438842107ca2b83092b01544e34986329da3016c0414961883e10844b080451da2515ca81c3092a254b6e38c86c49da325840228ed12a253d6e00c80212a513b46a93841f08420c246d6c3010d5a14824b0c2dd083e10844b0830928ae55f41988e1292c3549c79b84351ada17cc11b841f0842108c4b082ff28ae0c040138e130d2e1704020829712923ad441f890f0c723d1a4b0cdc512c225240208e132a360d04ac749619b8a108c42087f712c23604768867f1b593b466b68dd18be618626d9c04725b536b608682da92c33d1c6b685f300f221043fb8843125237144b086170cfe35c608a956e92c3183c6b6824912c23d3419f827c92c3549c79b87190d323bb419d89611e1935b66d695031eb617546b880371b6635b4abf83091292211445b958d2b6d35b66d98d6d2a063d6c2ea8dad1da20c24aa64db3aa0635b425f8db31dc20aa46db4db3897212fca818d71006e3d6c6d6841f0842108ca93957f0612252441f88931ba20c1c013802104d216e46d94dd1aa0635c401b8f5b1b5a55fc1848949107e224ca9384b9097e107c21084230b761704134801f1b670a5c6d982a91f0a3dcc7c98ec30132190cab94db39bce37546e88ddb1b6618dc05095729ae336b421084231ae2550caba958b0b7609a403495aeaaeb540c01e8041008a384c25f8d9eaae715542525543aa8636b46b8957f0612540c7ad8949108a22dc2ea92e32af135c66b68d711b5955be21182da9adb540c6d695951ada55bc14d82a91d8555be6d695952a0636cc14e8de69adb12fc6b6556d81024d3430c5543aa0636b4aa195b3097a55d4abb55439b5a5654a81829b2ae53ae6390861a9adb36b413695b12b6e36b4aca95031eb617549718eb91ada0a746cb4eb99172211c6d695952b62540c7ad85d52a8655bc75c829d2ad956de6d695952a0656d675a829d1e8d56ce6d6826d1abd)))) (q (q (ReplayFast.packedGroup 6 0x5745f6409b8d3620942ee842f063a250c08f86c70d8a085c0c994ab05de0bb42b9856107da059447988f7110a227441a94b50136504aafac5290f42162c2c787af0b1a1cbcaaf95551a6d557e2c5858f0b1a1514aaf55f389f210fc28c55e5863639e2ae8c4892b7153e603593189d8318dc2aa849c973f163c2c88b9e9d5b1fa445a4b9f80d6121423c4b91889634425c7cead11712d3e18c8e78962716342c889378166193425b45598d5a0c122abc01f0199037e2c585910aad036e06d80df0fb9155e5c38541171514ae36f8b428a5314a45a78fa08a532e445898f910b162e942c68b9f0b222e34a7c89371ab6160428a8f830a5614a42cb85950ab2155c5c084eb09da2ea4557866301ae4c5a5a7cb130b163e442c694f9162a2d3c0ff82071c5e07641a48b8f1cf23b04af24b91a9f23e442c5858d16262c545a781ff040e574479081d907fa0d2c5c855d1a9f23e442c5858d16262c545a78349171e57947d095d103a638bc73c8ec1853a0c6476083bd1dbd5746ae88de4abcf50343ba55e586921032a7ccf910b1616345898b151f4e53e471795e5171e579c0e98de51cf20c6c76f829b1d8257be1de840cabcf3e4458995e5171e3e9c790832d1cf15796a7c8e2f1f22162c2c68b132bc3057458a54f99f4e3e442c5858d16262c540d78b4f03fe081c09d81d929f20c2419d8edf1cf2047c02085df2a0f541c0a354f99f222c4c7d38b8f066239e25c7c58b0b1a53e2589ce792bc238bc5c795e5126e2e4418c8edf2be23e0c5898f912bc238bc5c78b9106323b7caf88f830b1a57bcaf38f710aaa2de2af8c58f0b1a5702af7d5e10902146aaf3c58f0b1a164423b84790b72007c25b55e1971e3e4449b858d0b22579c73c95e50a2a145c7d08f831e8a176c293804525c63d8445795e111b657b6013802102564c6476f85b9129612dc2aa8f70abd70ef420555e79cf2579c0e98de52bd30aa47d055e78f521e843c255e18b22163c9b18ea502c20124a6a8d94971f2e3c5a754958dca1e0a9f0c14d26cf4d9c3634b8f8f521e843c283490efd2d3e3d487a1169e1dfc5c74b9587020e0c17a825f0b952e3e3d087af169e1cc47d38f910b1616345c78b95292a4f842b786bd16754f8677f95e116852e565d28b3d0d7a2e8a5c7cf910b161e843d78b4f0e623e9c77f8b8f172a1c6c5d14b958b16163458a81ff040e16442b79495171a1f140ae81d703b202dc06483d9155e2dcc11380d727c12e3e2c687a10f5e2d3c3988fa71dfe1c6c5ce4b4f9f22162c2c68b8f17222d3c3728b15962a2e545cc8575173d2e562b8857317492d3e5c78b911dfe3e440ff8207169e2dae0ae81d8969f08343d7858d08120d0c1c08b95169e2dac1c886df17392e562c5858d172a2db45a883910dbe2e8a5cac56f16e62d5c1c886df29292e467c889370b16163459e8b3b0ade2d0c36b854116812e3e77f8937041a163c3d785911cf20c941868e2f1dbe4b5428a838326c63e0c589c5271ec124de2c5858f0b1a24dc77f8b8f17223e442b8856f16262e5caf486d70dca579c5ca55e98f521e842c787af0e621e0c5ca84092bcf2ce41cb8b68a84f0384a1355e58f521e843bf55e38dca1dfa69cd5c10a412fae5f5858f0b1a34e2af0c3271cf1574eae985989a7334e42b88bf0abbf011473c4beb8b1e16342b7857517d557769948148abb7152c473c8e7116151e6070866b28f157663e58663044a575e9cf842cabab1f249bd95d3a72a1a32ae8c2a91cf1573e3e58426a73f4e7c45349379cf2163c2c58b910b222e0c1c395cf1726198c3e4868d126e22ac9bc8b68ab9f0b6416b8b69154a2c9c3e68229085a035c45488a110322194601829b284d573607984f6ab9708a43e687410ade0fcca7795c9a81a1ddaa56c70f0b16163c2a394acab8f04b428755c58a8a319aae1c315029d570621e9312ab7f0cc412355bd86b20eb2addcdcf26c636c2adcc06b08f156de3e99376ab6b1d6c0d583d4ab670fe41f68b58a81f1f043a0940ea9571a8c3a182eea78301d49e04b15962a52ac58b55b18faa1cda39cc7d10e7156bea19861895ef174c75c4af595ea2bdaa96c5d12a5956b60dd8feaab2b0ebc14a558f80c6094aab9c0992ae5563644b83b8ab170a6c7ff5583ab060c6c18e8fc8ab073f3c1988fe2aaff16ac281557d8bfe11eaabdc5c1052955e6280800d08c555c63a78564aad717cc02d8252aa9b0ef4182552b813218dc25055178be651a2a7dc5f10c354e261ce87e09f470db41814ead904a053229fc70b0a7d380601e80371f79376e6db8ddb1c0214546ea4e018bc20114700894b1c1f4e1c9714e019bce155414e956a9aa710544b08fa31aa638049b583130632383a700c5e1008a3804766832b2ae137f63e68598927f24fc6e14d539f4610544b08d530bc201146fe8eac9eff178402282469d5b36dc6cf8dbd023e0c641238845104653ea6a9c4151f46178402289611d5a36dc6cf811f0632354c6f695071efd354e34d8319023e354a756c4151f4625846fed51b26d637f471983191dc137f6756829d1bf93ab618c829d1d594dae2f095809eff0d2420f8421029e06bc7bf4fa3882a3e2e6e2951b2b693dfe20786d707593d362ef869b048e0bb4437883e9aa701042ef8d53048d3c1e9e48e098fde2282639c21b18e5354e20f88451086) (q (ReplayFast.packedGroup 6 0x149c69b4cb18a2e18e671b80df1b464b146fb82350c7232c471d8f83013637942ea8433107622dc6fd8e171bff01149714dfb81be12fc6d14cb19bee037c6d1809b19624c5c2ea80452a0532c631c809b1bee175411a8de501be368c65885b10bce385c217804525c622bc45c92cd121e211c14e8dff054e38444148dfb048e029c14a8293056e0ef470282e304a135462c68591015212da31cc6370c7238845898dfe9963026c6fb80df1b46163c2c68fa71c4a10f498986ab0a22143c7028e170032009c08a85d51c52110445782351bca10bc48788b9108e1a8c34f88b10fee22d447e80451aa2163c0ff82070b0203340d781d9048e18649a082e7061a1a0434186590e1e24542bf86e91142150420392fb19613e9e06f8da31f4e4c5e25f8e16a58b12ec7104fa789f210fc28d4f838b1e163434c869b1c4a57047024ec5844e4b1211cc2390b9e559a41ec1250d4a20f206fcf831d8a037c58982a31c853e86a1993409f231dac35f4f8f8706515a7c1ce7f1d8b037c5898ec49e8b163c2c885f30be23d127bcc02702c13dc63d982111ecf0b6c13582d29d8b0aa414d8ec49ec304ac0b04f459eca4d8c7544f21864e0ad277fc347082535762f985f1169f38fc9b18e6081bf2d3c06f8d5d0a4537962c785910be617c46fd93631c39357671d8d5d013513ee5f385711a35037e5a780df09f61e843d7872f1a5113ee27d8b4f01be3794289809b0e2e162c2c68f8f0aaa2e442c7858d0a82112c6834e2f8e2e1c847854de581363de46aecd5d0e2e34a26aec7a10f5e1cba694c44b1733162c2c78d1b026a34323b3c58f0b2217cc2f88e9d26c63d52266d4450999168e2d585a32af100462aa84332ae623343b3885710760044281463f8b1e16442f985f10c773a5c9b18f3089331fe449d40df89f62d3c04d87a10f5e1cbc24c8f351ea21c5c31f8e970c7617cc11b87170ba210cc2aa8f3b1cf2037c34b94388c7f3d4438b85d10866163c2c6859126c63cc42f8863b0aaa3cec21e93131cf23b5406f8697047650e231dc58b0b1e163469445978aba156c98b44c78b16163c2c0858d0b22340c68d8d151a1a131c26285970b2a15742ad852f0a5a4c5a24cc7af169e1e8439784fb0136126438b8eff1bc9126604d84990be617c476f4499813600fc2e992e3115e224c7bc8e2f11621fdc45c8807111a10bc3d787a10e5e163c2c68de50e3a1c4c3908f0b0a3239e42dd863b087a4c4c22b8ee70476243c24c8eab0c7e52b413895891b3918fe13884948933162c2c692eb08c215042a28499173118ee6ae92cd0136163c2c085911dbe3d9c11b890f0c8618ec31f879910da11dc98c848900aa367430c8081264a094a77fc5d30b4a17cc2f88edf0a3200fc2c7858d0b2210f498992e3116a24a43628eff26c63b5c18d8e609dff3a3418d8e3e9dbf163c2c88eab26c63d9a6f2c03f0ba610bc2c5858f0b1a37947bc92e3115e224c7178519087a4c4c773823b121e037c694d5571a6d037e2c5858f0b2212646978d290a86037a73cc58f0b1a571a717c58f0b1a16ac34b95732b8e3e3a6f2c03f0ba64b8c45a89290a3236562e9858f0b1a10f4989812d0a1e1a5c35f86c50ed639fc18d8ee289f72d3c04d8f6d1f3602642e88c6f1b2a13ec79f92e311621fdc38b934089f7026c7cd85d10f421ebc2898f7d0e5e1c5c63784330b16163c2c685911bca149c7ae9363173e3a846c8823700b6186c48d89210fba201427d9555010537962c7844b1a1936566378001000a00fc0198f3f1b22144c5cf8f7d1eba1a64293955c98df163c2c885f30be23a849b18f5c969f2d3c6378e369ab715544a54c6f855237da633c6ad02560d141824b4f8a2e02dc26048f786da4b5204dc09b1bca57a473c4529a70e252a04dcf9118ce3d1404d858d0b22365445788b911b6211c47b8d5b0a5214540268f831cf2149c02294131ec257b40b045298a5223dc2a185451b2a22e44128c671e8a163c2c68e2f0a36010c0c2843d26263bfc76f811f169e3c840de95c2969f026c294858b0b1a0d245a78145056a1b5c637857318f52d3e08f8c671e8a010c5a74d5b8a5223dc2a18d95116a23f445c882518ce3d142c7858d035e15fc6ad8e2f0a36010c21e93131dbe047c5a7cb4f029d356e0e98f210ee23e8247bcd951172211c45788db1ab601347b88e7911ee504c0b081d31f4d504e6338f450bc254ba47bc09b0a2a3e0c08e812b11ed3e9e7d082a71e413dc663395df1e8936566338f452bbe110a6adc58d18ce146c2c7809b0d56143c01085291c5e060c6ca8047030a3bfc446810f012212241388f6125d63a92633c4bf0896026c2888f830a52145c71781831b2a2e7c7b085271f22163c0ff82071bca075c0dd8bde88c3018c2fc846091ef3b7c352850091e7151c694409b91e6026c25f8f4491e73e9c04d8f451bca23ccafa88f709723dc247bcf9101322e7c7b08431086e14a42c7858d0aaa3e0c98985131dbe38bc11d831d023e00ec0dd8185029e3bfc40e87dd00c609c475248f391e63dc404d84b91e8923ce6ca809b1e8a3e4429495f50306155471785131f05026eaef95f32bea3e9c2ee92e3116a24a4457886f117214a46ad858f0b0216347c1843d26263b7c34d809b1c5e23ccaf286c491e73e447d3869b0a5215142a395e50b16163c3638c670ae6) (ReplayFast.packedGroup 6 0x43c6c48f0d029136262e9854528692fae75092e311722094457888d08c600342768beb1b622fb40d78d5d829e2fbe18c8e3e97db009c00c80cc97d7162c2c781ff040e02dc0dd81d702922fb45f585470dae2fba6aac5151d423aac5a08d949a1b011471f4b4f88963a5c2e985a901423a7c2938b4f11ba215c3f988b508c632c600092e2969f3a7c2d4844b0a4e3a5c2e98b4f1d3a028422088af111a224c23185a3001612942aa8ea08a034e042804b4f96263a2425d8db1053638fa263c13b0f42162c2c781ff040e1ebc2c6860f1d42131c74e84bd1b62075c0dd8bdf17c62f842a0856f09f62fa436b872e898f16a46aa813b0b1e07fc1038ea1098e3aac5a785111b62075c74f81bb18df149c5ef44c78f421ebc30786bb0e2e1cbc2634b4f897a3a742c7858d1d42123c2888e9f0a4e15546834b418e2e3aaa47bc32511ee3a5c4a0c2711de123de2d48319064a1e842c787af0c1e09d476587372be23bec293848f16ee52b468647679186211231dc0352a9d16a62d4863a87ff111c0a481350dae0ffc5c0463b8b1e16445a745a98baa163c2c6860f168218e42d48f59087a4c4c28a851319623b7c31d831b2a2916a63078b4101be4bec31c89411b1200dc2ea8235014210d447b8edf0d3231bc74c8767121e20fc123832d0b5216eca2247678c6a35443b38f5498df163c2c8936318dd2e7e203878291ef10d45a0860f0c7223dc28b863a91ef2d0430780df25f618e44a08d89006e17542c7859112ba22e4423824718de4d8c47b8f65173e0a740e98ebb1a5304549aa4c6f8c1e2d0431c80df25f60134754829d054e3a245cf811503a6214a31dc58f0b2218ea5cfc58f0b2231ba5a0c9411b1200dc2ea858f0b22060ca878cb12be23d645cf8121262e2d04a84832b18dd2e7e2ea83252a7e0034ac34b41928236240c180370f421ebc307950f19620cec5cf8edf0e5e0cc438b8b40973f25046c48183006e543c658833b0c1e09ac2ea80a10d5a2e7c30c867f1d523a6421c858b0b1e164414e82a91d124bec05383bd022a0a5418284f70b72008425f933c973f25046c48183006e543c65895f11eb2048419d826b1d32163c2c88921104620140a48087010606bc0798055081611e41de84eb1ee125064a094aa91ef0c4c18f8cb111ee4c5a4a0c4891c6d24e60e9943a8ecf190c4148eba8c7f0104adf45a986360c9c658931706da4ada2d3c86f0476243c17786352b2902862f585f30be202846c494f91d3218fc65885a70b5118fe30785eb0be617c40508d8929f218fc6ae863912721d9c98b8b9f063e3b7c7898c67077a3d1414e8eba8ecf53e4a6b463f8be617c40508d8912723a646ae83250b5309c498b40a1927217c42f980a1196216a418c8d5c8b5317ac2f985f10b523a640508cb11272183c06f863925f6357418994128b5317cc2f880a11962169c98b8079127216742c785910c1e4d8c6ae831906360c4c06f86391dbe3c4c97d8f4503a6145c31f84950b5252b45cc86d71dfd16a601b92e31172201c14e80871d7603cc9aa45a792720c346ae40a180f224e418485f10be617ac3d0858f0f5e164430780a1262e1cdc0c58b9f0e422dfc76f86ad0b4e4d8c22584948b4f08343d78e9907064c640108302814324e42f885f31a5202844a08ede814334a449c86ad01420cac6ae40a18be617c4af88f591a5204840c1803512720c242d385a90bd6163c2c8943326c64c64a2b80a11d22015401087fd25f61f741828097077a3a22050c5f30be257c47ac8121030600d449c83090b4e16a42f5858f0b224d8c98c94571d22015401087fd100e1f7418288b9077a2574744863f014212f43b34d298be217cc2f5860f01be18e497d8d5d1e8a34a476f92d506da3a6415394129a53183c6ae85f30be224e42f5832d288932c62c785912a5d2e7e49c83271ab925061988d5c927317cc2f887af0c1e1e8449c872f1dbe1c5c6ae89411a5218fa4a0c7170b3a1694aaa4939927217c42f9860f12822e7ca818cb0aabb1b5c2094b9f92822e7caae8d5c903f1ffc40f555d8be617c46c4859d0c1e00dc123884510462014041800d2ab92e7e49c85f10be62e7aaaeccb12aaf01040a65503830636245cfcb9f29af09c474c4c6f9e264d8c74849418c7e1674a8a8d5c927317cc2f895571eb24c5c30795031aba18e406f92fb0b3a1694a8a863f097a1d9c28b8edf29ae24e44a088db108e091c00285030aaa31baaabc60f2a06357431c85f30be24c5c390859d0b4a14542898edf0c7e5556022936caa0717cc2f893170e421ebc30787a10e6e163c2c68591030a26d4a818121023e3d64989952f9dae4d8c74655038be217cc98b81850f5e183c3d087370e422dfc2ce8447089618fa7acc58f0b223a7c9b18f58a9af16742d292daa95709b474c5457a63201540414d898b1e16446c493631ad5511631c80df25f60c9c98b9413286709ac74c5413809a163c2c8936308ee4c64748801f03a613b406653178b1e164477a93631d1d4bee2c785912b754b1696687fc9f4f016c30d85f504a535762c785911ab93e0e05382929dd7074c77f4e378b1e1644adc4e25809a1ea4103812b18ce00bc05383d503a60582710ce21061a0c7c7674e219dd60c4c7654e11900e23126fdc05b29ad37966d195c51679368e2a08547167134de2c7858d0e42))) (q (ReplayFast.packedGroup 6 0x122c035957ca9f34c4422254d7833e0f4aa64c947125d1a164988684a95722dc7d142d185a219f2a54c01f0121515e1b79455825e0c0aa22c05b2ad64b140405435ab5e4b8a41ec0af052510d621a883ca867174ca1a4eb58ba63ad237cc5870df1134e32284d2a5b7174496d4e9d844a3a726e2c9611b893e462eb8f909e9b0c6c7a654138ade52a2a01c0412a1d4fae1929586a7330fac9cc53e3844a4f8a4a0c57112814f96086946c97df01045f753c9807e4b8a9b8c5d326e11ce620f873895ef17cc57b5381883a554a99cc22518054cbe20093eaa653089c99c4ea982e23aa298cc3f5276538060228e00a62f0fb4a64531384364f225dec22d17794af6217932e92031f344804ea58b1a4af2263c4c71d494c2e9859313142e0f7c4e8531387c20fe44de530b940e28c41f689bea5f7090411f92c9881a104c95bc19f07ad3e8e2e984449f1317749714f718e1651527b2c5fb0bfa1eda43bc30d10ed3d66378836691ab166446a84ce9eab14147a2c1a10ad13c3603984789dbf08040fc81d69d9f180c23d4eab80de084a754c25d07053a76212930b12a53a6608f8d949d1317cc1294ddb9bb648fc198910e9bb70c6c18c913e9b8b376c6e249a98d620c124d3c9a71352172a71cc21b044a088454b4e258aaa356c2be8dd991f6237a538ca710a862a1a19ac2df066919ce33985ca9b6b08743e693e492bf1f344af4d8f8cb21ef43454d7f81ae198c2674d75814e0a526abc79f0f4e1dfa69bc7cf0e5d2d1e36f873492bb198caea4941832608740e248f787220e3c5d148cf8b1616346888be10aea345a30ac331063a392206dc61501b6377c73985a985523e5a06dc5a90c2a036c46785270b1e07fc103894111ee145c0eb49418a4e162c2c7858d0896341c2b88d0891ef112c5ef48cf8c2a036c2888dd91cda0aa47c44615897e036a280c121168d036e467860f01b618e428a80df11ee174c2d485011b7637646d586a5024a149c02295768a03233c30780db0c7214542d488f70ba6131c22b80a10c2a125425d8501008a4b8c45788b111b61fdc138851501424d043908efb1df23b2c6ad8efc8a0310c47248e6d1cfe399c11d85270d4a049431b85008c2b183c06f86150b52131c218894104e234dc7248e6d12ba355629386a5024a38e269bc5d3008a4b8c45788b911b6201cac48d8f1aea2e6629394fc8c2b174c2d484c708622e64a56894104e2185449088b71bfe25764ae8d688c2b174c05086150cfe162c2c8811509ed2e662d484c708ae183c71248cf8c1e036c31c80df11ee131c96a836d119e174c0508dab1b8201144cec7212869233e2d488f70c1e036c31c84c725aa0db428a85d3014212ec4ce8e511df63c1477c80450a4e18dc97188af111a224c231800b119e12924cec5a90c1e23dc06d86390a2a131c96a836d09761ebc3d08737133a39b47338d370aaa39ca4cec7210ba60284022943492831ebc30787a10e6e163c2c68b990e423bec6e085270976341c77c88cf8aaa3bf224dc33f0605116e090811f1db10ffe2c7858d026b1aac28740db898e09b447b85a90ba6010c97188b9104a04ec22b860f092a036c09a851b0b1a1aac2c7850f023a10f4989858b030a060c6bc8d751ad20c640a781bd1aaa35fc1a48c4e826b036c0c18d9081b716a422b860f092a23dc2e9804325c622e441288af098e1e842c5858f0f5e16342c88b7716f22dd45bd899d12820ffc06d811d0242047c76c81350d5a1cdc36f8fa281b7116c218814901b61f7410e81930936160429785271aae233c2af43ff8b162dec2c68b790b1e2ddc02192e31172209435d86ab0a1e04741ff49418276163c2c685710a360524355811d0a1d23de2d484570b16163c2c6860f1b6a23dc6c2849503062ddc5bc8b7b026a1b5c5c0856f1e7d23de6da858f0b1a3a2479d86ab0a1e396c08e85d5008223dca848941098d3a46090950a9d1336d409d9402928306144a04db58b52131c22b860f01be18e46e485151e76149c79f8db51c4b09b424a4db58b1e1634683855509763cd26d8c6ad0dd1365602092c9048d36260e993549ad72c4c14e8db49abb4ca40a74d0d9b5606ec7394bef864a091a5f5c90f0c6a35425a7ce73037a39525a0cb411c920cac7674b4186320c5472a4a39858a0a3a51bc5552afe55ca2d1c44b17b9131e2d487a10b16163c3d7860f169e168c74b8a37098e35ac0c18b7b16ee149c09a8e9f0a221cba51bc0df097e36c22d1cb4f0b5202843d087af0c1e174c6868beb01be18e46d88e3f046a168c74f85150e5e2d045cc45a38862163c2938a3714724b8c457888d11b6168c231890f00aa1a643528eab1d1a0d147124beb9d4234342d485d325c622bc446813b169e02842c5858f03fe081c2c68beb1a0e3424231857100aa01745ef8d6b03ae032c064809097d734342d485d325c622e4412813b087e2d3c2c5858f0b1a149c74f843d26263a34291811f17d635545f784469aab150c99d81450dbe314a5f5c11f1ab92d3e2d480a10b1e1634307844b1d2e174c5a7843d26263a3468692e3117222d441289291aaa18e4aa48eab0d563a842878beb023e36546d881bb1b1205226cac58d169e163c21e93131d1a16a42258e970ba6183c68692e3116a24a46aa86392a923aac355850f023e028422b849517d6009c00c88b9104a) (q (ReplayFast.packedGroup 6 0x45727dacfb505460aa47f05705a7625c0e9cd96b8ae030a9414c9068adff018c98f4c578bc2011462b56fd936229bc2a18a82a297016c02e914aadf7175495156f98bb2174c8d856f78baa176c2f0928cadeb00e497851b7a3a20a748db56f38d361b1ab78c6990d8d5bbe46384a0a8ff2dec5b28b5b164651fc5bc4c8987be3222ae9c7c92ba55bb61fa93de9f6b3ed414e8fb0add70e445a5521585364852ac5cfc52b163fbab74c05b0bb6247601b891d048d5b9e8d1920b053249baaddc445007256ea839c05d00b641cab72c05d00b64792b71c0411fa95b862ed8246adbf176498a56dda03e4a048cb926f27eb00e47d193f512913fee7fd829d1fc95b6e8fa829d22f55ac6b6c8bcf07d232bab36d6b12cd94e7e3e5939f27655b661fa83dd179132260c88c72978b0e4c6444b09a4ca0aa48c2489b96122f12434c89b10d2509ab36d67f2cd95b5e85782a923295b5685892070536465a584c39b16115b4e1409426ab1b08a41108b7a91ef23dcac6839b16a1333e110821b161d27e64fc8cceacc30644b3056d1939e15c453d56cf8f9610b2672cce50a8a2db2b4ac53d295d27e6b4a839b13f15b361fa8424a72b4e5434456cb82ba0d5ab64c54719ad5b1e3e58686ad8b060c88a56c38db21cc2b60c5f328455afe36c8732ad7b1f2c34396bba7364ec25cac3a52c562e52b5cc7cb0d155ade65e8d11291a304ab5acbe30a8e2c3ab59c439086e1252b58d67f0442086c58b56918e82064c2b98560a4c71e9c0d1926307ad2f165e2838f1635563647b8ca8990b2d841c78c84999f5a444da4bcb999e0f841fc8bca999f2ff41ef8cce995b2eac1c78cac913b56347ac488b88321bc41c682df0f32222c44e96af9eb207a60f483b8ad5b018c12a56ab82ba0772ac6d58d11055aa60fc859a87cb0f941f38bdaad4f209449156938f8e5a4a443c869110d5a96b0b94aea92b1e9c3cf94949567088410b8ab299671d046594bd38ade2f4ab51d11524320c648bc56a18daa0d42b4bd69716c95a7eb4f96a115be0e6454f56a1872a0e5c556569f856a2b0c1cd8a9888cb018c2325551808e024256bcad72aa20e6c1c98ad295af2b7c556838f15ad5a762398076983f150c60f4c1d8a8e151460e569b825a1462b4cd2e518ce146ab4bc39918792c26586839116112d165ac839116895a564fc839113255a4e3dd8cf2ad2328bc1c78a02a4c71ed43d9812f24c55a3e2ac92e50a3d5a362a38a40ad170f845e44d3f9a7e5a34b458ba0ad1b151c2a28d3aad1715045c956898c0611fab43c6ad06055a163e287c719dd582e5a9839116dd5486b059520ad07142429d568199b2347c1cd8b7cacff08a410e8223161959f675494bcacf73164629856f18a159e67b894aeab8b571462356778c0611da117c22f0b3559d6011801f002a097495f807699db2f6c2b88cecace72dec1cd8d1aace30e6c68154afa94e52bab0bd61d2c2d59be1ed83f107e62f32b36cb6d042e2f52b35c39b072e2cd2b34c7c72ccf1f2c68f56658a82334ab31c7b50f4e1ecc3cf8f652c5216c433e5661912a0ed2635c5d92b3910a610d83f1085231ac0e048d581c22352b2fc0a50146084ab2ec04f0199596e037847aacb3191c1495657815e084ab2ac51b0a461aac3745653887a10dc28c56518a3204b40b0564f847e090451195bf140d593600f847aac97058c1c24cc58e823312b24c06702ed591e2019646969b15045a6564785f2535a4fcc99b072627e2b22c8d71151590e011847a8853086c1f88428ac8316ec2e0867cac7f0e5415a483d87a220f41e95633ac660e12b1ec5070a7558ee100885aac730eac36f94ceac6f14dc2888494ac6b112c291563384020f5ab18c04d02c158be0cf840305e20f4ab16c6e51aad58ae11e824106fd58a62fd86328ce719dc339450b8a163d12b13d4e11aad588e1d282572c45589612b83a92bed588e17a837eac43141cb0fc53b0a6e05cc23d561d887a10e429b561b848210f435b85caac3311fc0398384ac2f4b0429e48338a0e14da0e1c74103261ddc41981c2ac2b1d0c1db561382423652b08c3bd052158060ba83849bb7376cb009611236555de02e950d1c220202804d0092aed584618e833122e5583e461958eac1b07dc2b45553aaa63462b05c39b071e32aab04c3a506ad581e1008384ac0b05947ac56038ffe1f829a5c7cd269558066ed90de9093212403f55ff8be2508a17bc35305ee1042afec54719b5113e22795fb8dce17a2afcc6e708a617a2931c13304251db63b8876d24c511962fc8464abef05d41c155f580420242ac7c5f92b1d57ce46b84ceaacf04ccab355ed84360fe44a748f191e2228aac1cfdb0632402aa1fc193287e518a7f9c3191fe54026ac18fdd063240327ecd0091fb157a61de8352abcb1414a69500986324022aefc31b21254a9608f92a49a7f35245d385431a7d57561de8410ab8f336464d838f16f957165b7839919e955361a1954caa7f0294a9f55c380960242adfc1ab07ad56ee9888086ab2b151c555558780b65672abfc5f32ad655e62fa8618aaef560c7f85567877e0c12aa9c5471a3d553e28285188aaf00542ab42398472246aa9fc1cb0199542602695089187214446192eaa953005ca54552f806a3fa2a8ac3c30529543e9a68080aa13074c0b080270199540e12b83828917) (ReplayFast.packedGroup 6 0x18ca6efc2ab20a93646bb29233063244d26acc5e10baa495a51cc5b90b6218ca4a2c23f2e7121e631787d507521cda179c2f306f918d683f920b23460a6c85d45a9a712094a2d3ce571f16395c1548f468b034b341274503883e108419e82fe89eb08841128aa885db17cc1ad861b12364b344378255001a0bb204ec09d1ce50d9611b96fe813f39e428c409d8b4e140c7b685a91b2218d479f85e1008a10bc27a82351ab2160405b8f97054e111478e88af1172201c43c811526d6020c6358309043e5424714836502f21f7404f809d159d21e602d93dd04de3a82281cb130a0516a62c885a91eba163cae845a989ea16a49ee80630136028431a8f3f0bc254049b588af11624b343fb82550c360e3413a8efc8b53124c2c585910b52377c087869309ed18d625f85a689eb13d4281c5031d7913d627a85a78b52377a27acf9b128a0cc41b2887916263db421984f50bbe029c9fb86351db6386443785a705de17aca2183af14723a8270cc3310082177c70c4635814e0cc40208b131eda10cc27a85df046a0ef414a828f0c6a16e41628ea12886243c70c54438b1e164405085f901363d742418476a7ef3cfc4a28f9b066201042ef8f9727ee11227bec5df2a765bc24a2c8791c523e5c1548ddf1133029c445c1d311030454a1d48799e3a0a9c7cb4503853a3e5a1b2c121023e0d9227ac69b0d320d9676d95f11ef907be3e086592ea205420f4ca9b153a0b7c54c41e18d32140a0b4c38d05be1d0c3dd86bd110221e44a883330eea05a444c829d076d05a635e87430f760b7c1c6888112a21dd43bb86f1128a1c8c2e78879066a0ccc02081e903c2253c409830906b21c3c44283652c0a3d642f981ed03de05a444586812d4e13d467782d915ba0aa407e44f58492183c5b783ad09ea09f4a218a9ead4f15d40a496a70c3107861c682df03c1220644088952d5d1a1e3ba87930d0d5ed60d0822d03b15ece37f8536af631b6c36685caaf5f108c33c87b6af5b3edc7e3831b1f615eae2ff8476af4706a4bd1578f808e5e3abd4c95b0ee95e9e3ad8f54af4b06ac3ad83d292b7256c45592b8af47069401757a1895e15929f3c1ab27cd1d4e3a987570b954e1e2ee9386af2716242c29792af3f233447e8578af3b211c476579b8b1216142c385831a6a119c69557998d1e35d2bbad7852eea5e2abcbc7d52e995e563eb974caf2722fc44688cb115e127c00192e2aeff16242c2977ea70f4b8c9c397918d3216142c384fcaf1716142c1978aaf1f02a4017578d814e00babc5c76b0aed5e262c385830306152cbbc88db11c95e1e47488c0af0b16242c2863709395e0e0c1854aaa6b16242c39534af0323a42a5577f8132127abbec04308864e1cbbc4dd983765de46ec8578aef706ec2bc57798b0a161c09084feaeef127cbbac89311f15dce02e845eaee31c8430f44a58c6e1292bb7c033010156662f9805b115e56649669468a69708a49a5576d88421c043db460b80ea182abb5c4090ec14aa69548268aecb5d94198831b221903e60c681ed01f1182e305847aaed31c1c29e5767887a14249b05467878a519abb2d0d5063a45c2359c6b106011abe35986af0f6d5d8e35486a70f6d5d8610c8401017a0712bafc75107ad5d76112975b87ee4ae2bacc15502b64d82babc15302b24d82baac22507ba4ae29c7c0e1271d5d4e37e86fb0b955d463c98774ae9f19944a954cb844a532a9c6c22501ae1f2c331938cae9b1bfc39754cba99603faba5c6230c524c0aba4c7cf0efd5d1e11581d6810f1bfc29e4085810e0004042574588065262ba1c15901960772ba0c4772cee5cfe30387b6ae7b3d94319572fa9d65cba008c69900215cee331866518195ce611e82d2ae6f4d0c1695735844a5c12a0ad415070904d629181350a355cce0378478ae63089495c572f99ba0f6c660572da99603f2a83c0412a0d522611e85bf0b6e5222b21c5bf2c855cae16982daae535c9c61e83f718b15c9e1f783fd19b95c963319704a7974f2c080543f8e86520a44ec219080202f4a1f41e387e61f04ae4949c83c3078c0f0889c83d322944508885112a07a41b357238dae1d82b90d2df25ca4b42b8fc6e50ec15c7636b8d36a9070f7414087cb0cca5c7416081e503d6520ab8ec86710ca225c45083bb03c24ec2b8dd42727d2235c43553dd81b6026a0a8c7cb27ba109a0a5c151000a052ab8cc7c90f7e33da674cbd519e615cc6745717806a4b8aabac0352ae90b4632382d0adf31784b7c56938f8a5a4a559c21f156558f6381963cad0b1f0cb4256238e0a588ab12c7012c4958161c9960490671c0c41953ef8cd64fbab23c0391f11142e3a9850aabef1d54b2354978e1657daa3ac757292d513620394748b2f16142cb471f88721c7a266c58909994cf6a28944c86ef108c1bb4ecfad664cf226ac4d51d9d5c56154915a93675b5453889b2adab5b544d6854514d55b562a38541134d457eb8996d4a0ff41fc15482a322bd41fe83f829d20b15c4eb8a9712a42b46c490a90c4ae2b0aac15082a720a15c4eb839057053a41f2b83c2a92e0d06b605783c7026606b2b88c5fb0cf95c3e2338f70ae1b08042b448fb91f622cab85d04f053e450ab81d58d0c0933966728cf0a72f1f249cb868a8c0b5c0cb6742d18c0a0b428fdc29d23f55c268c390a5053647f2b83c2a30556))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac06493448b6b1c041c1443d81aa20dcbb0443b807250aa21cc73f0e7a244221bd60301050cd611096ce83c75c04b85402d880e1f44a0d40258806513a00ec02d086e007421c843b087a078c29f961d0a725f2c3ce87a503f2166c2b285190a3604ec01281610dca0d341a5899b066a27e492583f714350cd62da81e32f9626e42a38a94804b10f421b81e30a365f2c0ae897903c65f2c21c843d0a7e171c016843706061464a2686bb186616d421c843d03c614e40fc961d0f3a166c3d6843b0412135c4d287a50aca058c37597cb0a7e16f44da8a0314fa0ad450a822303320b7c1b3888911064e0443d89d7066a0f6c01245bd8b6a10e421e81e30a7207e4b0e879d0b361eb421d820909ae26942c487a50aca058c375853f0a8e1f144c989ab131e265c20d874905be3d64441888510f6245c19a866b07b600944c645b5887210f40f1853903f258743ce859b02c65f2c29f802d086e00744d78a8914020e4c28c851b0d7604ec96a85b5151a1b940b089e9289a283c16f8f59110621ec1f183348b6b10f421b81e3087214e40fc961d0f3a166c4d797cb1512146429f851b25aa04ec35d843b0f4a159410085c70b6a1d7c3dd897913361ba44e6834d042e0f4c4e441e383c6261453685bd2b6e53344bc45bd83c6261450d85c30b7a16d42e389a7005a10dc00e843b087a271428c851b144e058453986e506960d341a2839b14ea0fe492192472432492c8bc8e0f249126164c28a2714be26842a284e9149d268627489a0930b261452f95b712f1261650d8437087a146428d94cd26b61b5c09d89af13d22a340b38221293a0e5452288a5104e063403c96b309da13ac26c860f130a2a14aec89a483c710dc21e85930a321aec0f185431456289c36b86df28a226e44c78a790ade1efc50d822907e6514cbe641e3887a10dc28c86bb0b8e16d42e185bd134e151c5398a270dae1b7ca288a7513ca29a42b781e31435297e4d78545151128ae2a085431369269652f8a2b13495f561fc8f5c8aa31544473c8e708855f4e3188734afa31f04a6557cf8f961a329adc15d0dbe4d6aa9cd5392e615f363a087c10eed29e64d5854314f1078e2e385b50b8616f44d38a6914ea1d040f15317a8f64c5abe4c0bd18e55f1610387b69c1f01142f08e0f1ab55afe380837ea793224c45793c8ad5b067c1e75653802623442535599a5ae15927b6c2f106fe0df43d28f6ca9f356647d148798e0221e2a15d4f901054b0e3d2879b0e65442e3e796be950317e4b564a658f4a1e0250dca65022a009416d84eb1435287e11380fc93a7089c96185989337266c50f89d2804b0b540124a65886e10ec2604a59a21650aa519c6590cc64e5a517c227272d28ae2a3854314ca5f2c52c482f905e25024bcc5c70b6a10dc21e851b12f2146250fca1f1519289e0168437003a10f428d85190dbe058250fc5711501272653c8a0f07da070a4cdc99b0ae615d453c499b939a15bc4e447d98fb24dda012c2d7004925e60ae86e8804b5f1401297cd09ee01e44bc86312d6525e65178a270a8e266a012ca2b004a1f24be68a26804b5f1450f8a2b0cc625e406b80252f9228ca012c97914565f3c01284370876594c51384c109d25542b29d65313361b5c2a38a2eaf9f5f1450f866301ae10dc21c97cd144e089c07f8819126a1a34307849514355f362748a1aaf971bfcb0e57c9af9203fc40c89351b1d5f2610f899aaf8f206407d57c58cf610e421d80ef09ad5f0e10081f903b11e263c4927f24060a748c94789af861e248d657c385320a9c909545183425142be0cc6327e6509a3efc0ef0fbd5efe16b8292af7b1564972813310b557a6af48356af775eec196942aaf775eec8718317219d5eee18a832f22ed5ee662985471669595e0c89656af6f15d410e9382816302c425b57658c0e1bfca994d91aeca3642bc6c70129a15e063e78736ab0b16c4ac24c3198625e041c7838b188d5a0e37f9682adf31eb43cf8736adef5bdcb7c91a30b9e4682bc0cb3f07122dba646c16f0a7530c66188b53072a3232ad7c4410be656baba8c23f00d610e4023978cae73074cb185595a1be0c548b94afdab2a2bf2a1ac5d30be650d2b7fd1850e2e4622b78c17508fd5abe83181bb21bd357608f8d5cad4f1bfc29d456183261582b37c21d0ae21662b2bc7490ac10bb634d831105d94dbe9b7814aac031c2cb004fa19f423e8a6c8cd91234958163ac83d69d7317cc75c553780b654daae8c01f002e54a2a9dd34d0c355466059864d052551f6bc088c09c233844ac445b38b7616cc319544389a211eaa20c00d0291442e18d832d0662442aa15d42b06320cac916542ba25a0c4c88953f784365b3c4548819044a035c05e80fca79708941fa80bd27954e569d680fa98fb0e3c30241c583220fb40e24561843a15c498e8c7d0ac14cb699686e89d0f1b5c3bf43e59d0e59bc1f28bc6a4af163ca15520b8d620c1a843c1750e16095c1c24f9b8d320484a8c4f97834a14342b34f8b8a6a11fa080d521174d03ee07d81e502013db610083d29ebb1f040c9857318e53d1e06b94e69e7f035ca208d7e9e3b0f7c9d9819128f93bf63c883b89db7174cace43e7a72a4dea0b4c3e702d13af614780ab2cad3a8636c87349ce71c0439b4e578c4a18ac2e54dc59b8a369a714d0650532421a70cc5bf0b6e) (ReplayFast.packedGroup 6 0x5cc4989897286bf0d7c48a49d5848208f41d496be92db1bacb254969848208f411f83d1079e1e94b0345a9a372451c14e91da88b3008c11e823f05020fac8dc40bb937a02f44ba402392d2008c51289d505ae275416a896900462a0c3e589d5148a29743318a6f12da0904119823d047e260c1128f472e0a5cc405d80bd01720aa415186592e0e22a44e5914322b22a2c40c88d7289a10249778d7f141a279c02d960f08b216a2537c02312d227541ec8ea7141a0f74512402393aa0b540114a63936e151c54949b3848208f4b0085c90b6e17142df96bf1365285636b873494131f24331938b18c526c6870830f22e925c6296897e928b112c26041e38c1e09f2011ca090452105c4d887c913aa29144b482d709ee00a411f801b004625f433181e312ea0f749fe94772e0a228445386590cae24c44c5868d0c1e25144c08a15019a5c4c20586e508964d7428c89711a6e141457a4a15847e06bca0584bb097241fc2be898991f611024a2c60f0b061d2448a86eb0e265c744c441e393aa0904a4e402393aa291412081e314de4ff4011865914ce25144c7944d14b615c44e1494593aa291432c8a6714de51dc4538931114222544548819114a221411487c9141629f406781eb03da251432e879f0f4e355c34687850c1e285413a96f91346151c5314a1593aa2914505823d04fa0e1c1a489e314e228544fe4a7192d2275452285c9048216dc2e2823d0b7e58041d496d514e2268a53ec9d5148a25ac1208233047a08fca7280ff017a02e405d970705520a8c4e1914322b2102402d89e305be0b949c4824e804727540f18a6f28ee229c49888a3127a22a440c8a450452105c2c18023047a16fc11f970514fa197405b80bd05a6270c34480cf040607ec956860f01fe075c03c827d068e2a3c505840d1dfa296ca058ea5097214149594efd833207d40be89a2951f090411f898f2ebe296ca488a6694df29141ec8ea71e0d078e4ea81e31e8e0f641ee83f707de4a747538a1713b227d6372976a83c7198c11487c9047a08fc05d81e30cae0aac15482a328ee450c45488a71032235c49892ef1afe1a34b0785410a864d420f1c0b713aa090411e823f2e0a18141ec83dd253a078c14f82a51d4e4ab49579159282a0d6c4fa4a0993622754522896905ae13dc4bb8a1d01ae198c4cc8547145a18c4a2886ff08965c7451886591b1e312449a80b711ae4eea4d8c9d5148a25a416b84f7130e2754a4a82d712d2090451489b1131e3a9c53d83d927fa28242b7944d152126c651487cd082e089c06b823f14223bf4baa94e5115202dc05e8819139e4bbc03c958b14f626c48af823d0a8e150c5478a6f0c624eac13e83ab0819562e2c1819903ea05f44d8549d931e3a9c4c083d927fa15c42b78973289a262aa4aca4505ae2982a44d75f0815514e3e0975ca8a328944cc854314414d6e06b94caa61725dc4ba83df12e5293e51487cd1522284411f8411139e457c2ba8a4ea56f05740eb4f5dad8e4e6cae74a95848208fc95b4a09ada22a0a4b4c4f112d1277e4ef89cf15223d7453d49df8f9619644e88a7f032631ca4b4c9d509de13a4011801b152a54a411e897b261609f41c38a45048208cc11f8a3512d2291c50c899f01ae198c11287cb2bb21814b6794cb0cb222a403e807b14a6206446b944d01fa35fc50480b92e0e0aa415185f1081245648a189df0b530b942d4530b8b6e16fca668632a53b0f647538ffb137e0fa45034ffb87ba0fd44de4c89844a5b3a54ac9d5005208fc00d80cd152a530c0fd8c89128a1eb43d39639081624cc7fd4a9589d2008c00d84ef2a5200a40668241047e4a74a4483a526162a54baf84131d4d2a562058a94a617090411e823f0402080ca0a4a959d4e4c2c54a935b128a506e3d38784a6b7090411e8209285e0e1294ec4ef09d2008c00d952929120eb494e8349068e4d6ca0281fb1aae25129adca452c861044644898f0b9200ac11e823f0a3a143c2cd879d0f3e2a3429e4c89848208fc0fb81fb19120f5a94ec01b00520334753929d0b3607ec4a29495261708fc7fd529d9d4e08fc3e98ffba616457a7c1ca3107d6281a783c3dd14153bf651483dd14213a9e120823f079e0f441018c898f4e251254ac241047a08fc3ce879f070a2a3610482d295130894b924a7d844a539c06797050cba2512522c0ef0cf625124eaca4514fa2752542c6632d7129f627682da94f30574b1a4a7589ba0b6a539c4ef05b529b63318a6984525c1252fc1150199293e05b8c88948b13ac4ea4a2b82ba0d3a513c63104f9286e3de86590ee9285616f8efd06cd263e0d5898e941f19d41694a03845a075a500c19f081a07724fcc5170a264a72175c2550b4a0baa4f4cea710a1279600e86d70f4a5d2c69b49d787a60f3c4e6c64b1f0503e610f80f8939308a43318984938b2cfc32c8b42937334745f185731a2126d62f985d50c35269602189a4935f1eb43cf872e93571bf430649a7808604844d2d5dd25c52686629895f1879266e3e095c9084d265e2ba895e86cb17e41b24993843a086c10c8adc931f090411f875b07ad263610d821912ed26163e595d692f3101ca0d49179ff6404a447c279168d171e33285c691071f3cb61487b9f6a562a41bc90b27e6254a3ddc88f10811cfe3188b468b8f092416145c3882e064c78345bd8806)) (q (ReplayFast.packedGroup 6 0x4c324b4c01d2605259e00e92be92a70074960402f803a00ba2e5c01d0b9525466f282b48fd7007445e864b2f611da6120823d074e5afa3a3c29d055241a23a2d04f0546450a37cc5711b691ba68de829b20ed171637f95b08b6f1b7c1a94553840a5f12281c225085913d633297ce89cf0f64bdd44598e9e1dfa06cc6fb01b110f697d801a886b181c7c543bb8baa2fba1cec22909e90bce0b682f286bf1f34b8c435d814e519a174c12b0a050aee00e82b700464d820e1c573038503662dd96208177106c37c401b847e008c05d828101b2006c8af80b7022a13bc27584dd12f62904be08a348037006c0cb424b89da52ba05dc023056e006c16d80bb003608fc120935f01b2457c2778a0d016e25d40118a070f9a4f8a00dc01b29ba068406480290b8a137c25b801b01760774a18876081b303641ee80d907c6276cb8f80ba81b3090411f80bb26be092c5098a0707de03644ec424b848208fc05d935f132a006c120823f01764d7c2a395b71419036605d82410db20eac1a8401b81b213c415d8241047e02ec9af801b1ff626fa00dc24b048208fc05d935f0052006c174930b08790ba627880d88497092c07982bb847e16da15cc0f30245092e1f48241047e02ec9af824a85070c4c873424d8b06008c20e8241047a1f34a3b88a9114207d44b6891481b3036412680290036297c15c424d848208fc05d935f00460a04125c9bd07ea281a0cbc02302470adc16d40d9848208fc05d935f004603645068a071ff6048ca3b88a110ca509c26f8a0a81b303640cb8115047e0fa48af40d9832e272c06c83dd137d0366141823f0046092c4e7823d237219944b38275137e3ff4a3b948300b622843a38745049a219406c82c0850708fc8ae824123da02ec8f9830d13761b941a8424d847e457412091ed047a46e4119827704ea48147fe85f30baa00dc41d89110fd60e7417494688497090411f80bb26be008c4df8ffb28ee2284432942706bd065e014801b019a048c4df823f07d225a483e4123803600a40668241047e02ec9af8ffb22bd02ee0118241005208cc11f801b049a0a0c15d843509ce1ba4066971301760d743b489510aa61f044f3828108b21d0c45088a323da457483e8865112a24f401e942729820eec3ba8967138607ac09181971e9a12a4160824b2402199cb2940bb8dd2006c01484e7019a0a0c1268023047e02ec140907d12a626fc4b4c0bd12ed254e011828113ce22844328895284e530426d89c281770a0c27386e9057609340118a0712ea02ec3e093e28dd313c4273843505760934011895105020b643744951937a15d45064769937e15d451246e989ce0aec141824d047e481c32c8a4f1505139e11f82830046139c1408435049a0adc8af9207016e03243b482db09d628649f1897a89cf008c15d8a07049a1f04141823f22be02dc06493e312e910d615d8283049a10d450384e70cb2284427793fd1419139e141927e886b0a0c011823f0502480a1afc4e713850aee3748241047e0f3c0cf898f049a0aec278835d86be15d41ae42bb848208fc1e7819f086a02dc37482bb049a1f040c783d10e76263c1418c7312a20b644ef4951a82208a427889ca8dd3090411f83cf033e0a0c2dbc029003610f6066915e86bf271c2b789ca86bb15cc53b42bb848208fc1e7818f033e25a44c78283049a008c20e8029047a006c51189f7137e16142b982bb12ee03344c680bd087a41bc1ae908c8577090411f83cf033e26fc126898f144615cc2c2896913ee0f4439d8283047a16a4141824d047e0aec903865905b228a215dc0230506093420e824105760b6451487bd0cb21de4915835f12a110d614182b9847e457a141c24d048208fc1fb84011f065ab44df424d848208fc518824d07ba0fd450b96ad13a109364b7898b049a0a0c1d58a63151613cc52942838046172412085b7047e27c41418a17050247b48ae82df0636281490489d50dd10a0e4f8824d070e28c4120823f079e067c0c789d1043610944548831050647b48ae8319038202dc8af4283849a0e1c5188241047e0f3c0cf89d104361094454898f14fe16144b48a05031e28c44e8821b13e2008c20e802b047a006c4db816102ca05140fa82b921d509360118a31048208fc5158281142e263c1e78969033e29fc0c78a0513a2161410d824d13e20e244a988a908490936120802314560a0414183510dbe09041a8834f142e14541848969140a28c40118233047a2a4c1c88517243245e48e69249248609342f08434945728c4120823d047e46e48f691f306b628144ea8a93073626da4b7c0231462090406a8a6f142e0f74140896f140a275454987c72eaa2284432889505821e4c1dd819113a229c41d28a2a94e3008c11f8a3114de285c1ee828112de28144ea915d048247b42e485b70dd227c418d920892df008c11f8a3114de285c1ee82811d66457412091ed047a46e411280d512de1074119835b04960d7416f82e9084a47cc454827504ee07d47fe9205136e065c03e95472ab129be518822500460354079841d048200a411e823f0036263c1e78969033e29fc0c78a05019a27442c283f5017a41bc846835b06ba38242124a458e761d043a1964e92a7008c20e8241047a08fc1c49219239a47cc1ae82b903e90d8645088651152107406a822512a60d840fa49e78f82) (q (ReplayFast.packedGroup 6 0xf643c183b092871a5c34c8e791cd90ec628c8e550f52162c103858d2be239e472483d30b8233246ba83b11c851b1e3af876f1dfe3952177ce5b1d0a263c09d852126e257c445788b9116a39244e0886f104a24a408f869b12860bbc36381af169e0ebca9146158c2a112c3d0858b0b1e1ebc39794ae8c2b026c4c7894d0c2a3d446e480df037604ec19885211b2a57c44c84615929a026c4c7858f0b1a37fc45c88471efe278c6f880df027634e430a49e38662037c4f14a218efe3bfa4a6ce851cb636ac06f813b129a148450ed5f11c91284655d8ab70ade2ae24c1c98317d128362a18d0e94173cec2aa8f34940f060c0c28d789177198c3e493a111761a2a4ffc0d70cc64fb24fec041284527de2ee955493c713046b58dea939f105c06b9453044a38224e5ced90a4e3b5a4e1ce670aaa39b24e0c6151c7637dc18d8e048c2b185477383191d0926fe0de8f16813f027c29149a3900a294a4c8c11f1da9263e2e885d51d09262eaf88ed4930f1b5c9ae4983ad162f3a4c0d5b316160f84586497fa1920a6c90b497d8dba1b3c2e5497799f6340c2a28b7492eb33fc681854716e925ce4798b8b0a822e0a479c54311e525c667d854316e925ae0e88852921704acb9c4897865206047cd47038e0605bc29c463d8e2e110445a88b112521fdc31e486b83561d6cada83d32a32077c9f3486985821e4ca04486787562d1a417c0bd28dd19a682a90a70636422a333c331221116de37f87328a5f0a8c8da43b7a59a1fdca8b82e786b233320cbd74d0f363d52009c19709ba004a126c7c90d1908ce2b98a6e8027008c009867f0245004e12682330026261c53983b705ce13ac4e042e7844e006c1ec802305ce02f46018817120e229ca3294771462281c3a8964e876f008c06a801b07b228344e58a251b6a1ee43e087c715162a1c3a88e8686c320acbb042e7844e006c1ec8023017a20bc601424d8466004c5398973130625d44c789810ae2006c1ec93fd12ed08ce119824c85cb0a0443494c0849b004c539801b07b2008c4b9897d130608740c882812e36509c24b886b10ce235c9c0889727de502439d8749130214bc2b2850512fd08ce0098a73004608cc52e89cb0502086405e942727e6300a119c02301aa004c00d83d90466270c77e8a1c8467006c1ec802305025f04a1380bd10ca4ea44df4013930e29cc00d83d90046004c4be898312ee162433587cd28ee4ff445488a111ae4fa49f784970466262c2b789810342263c2b389750a0a25c4a7642338036008c203940b12ea52044c040138036008c2db89a300262a2c52e8407141a0a04b8d9427092e219ca058897291a29da009c02301aa006c1ec82330f9a51dc9f188a9114220644328895121600cc009896b14ce102420389e31416520414080b914b60b0415e940b0f2619a4333805b076e12e434982e505ce5bdc98f40138046006c1ec87cd27c651dc4548819121600cc450886511ae4ff433593e927de509c9c780990026156c508401380ba10cc00d83d928ee22ac45087cd044e160c01180d5083a08cc3cc852d25d6231445f8013119654c40ca87ef049a0d840be89909347006c1ec8023143a28c42038a0705025c6ca13849710ce502c44b948b144516de2db89ff1346273c4fb49a380360f64120823d28ee4ff445488a10ade235c4328a2113fa58044d1854314ad288601193e927de509c9c7953111a21fc454049ff80360f640118a2514ba1f049f197311152228440c88d710ca242c9f7938f006608f412089ff2c0229ac54089d510a22a1c40285452b1116de00d83d9004610742db8a2514ba1f042c4866b27c65cc445488a11146235c432893d27d2509c5108a0d152a263c39d8a7705462454a31855d06c1288614080228b6f008c00d83d90f7e16dca3b93fd27c622a4450856f1032235c432890b006628442758a3494234fa49f79427271e54c446888c9100e1fccac4854325d516de113801b07b2008c50e85b7140e263c51194c52826240c4838865102e509c1518c628b6f28442db8a2c9423008c3358a450f7e160c20e86f10f3221b4b6945b7875e1d7c00d8241081a05741d585b6939f090411e960113aa28842a08a2c930f29cc4c389cf14522a0c5308a111522006c1ec802328ee4ff4454856f11ae29ec9f481a1092e159c28296fc9423006c1ec8023080e28a45089477050251e24c3c023130e03545398a8300360f645148efd8f9a36d2539c023056e29ca759c6592d792e560d08b949d5701cc755489d8ae62272753c7c92769395e36b87cf08b136d605e94e498e708ac0648c3993e2075a5cac22b26fd2a4e8f6916f053a48aa547d199063a45ba53fc0ed005d29f61fa93fc94e31414b1d946a94df064c9c288f12bd91c0e29b8f710e060c0a531c001001a053252fc5bf0c0217fc03b802e9187166c0fc946a8c3f230c540461d8c3e167430e4a53806a552a301c6032e7d293e8ce958e948309bc169401d803a395a515c01d2f61285e00e978e8ea700743a94a13803a5e8a502c01d2eb1031e00e80c693e3007461c49e7803a5d4a4efc01d2ead276e00e93f093b300745ca49d1803a59d24e3c01d2cf919ce00e8672937b0074b1349bb803a5382072c01d01c926de00e94bc932b0074a49498d803a4cfa4bdc01d280d19b600e866c92df007498d496d803a) (ReplayFast.packedGroup 6 0x3982103c7a903fe036c225858f0b1a04d428d811d004257c41038f311c3a3b5c1878a22840f163c2c882068f5307fc06d844b017608342c787af0b1a2154af883810f5204d408e8a291c2e3b540c2830f14160d6c74b82731b0a396caab881f0c7528a62c780db089616343d48135023a2154af881ff1452381451183251c9128a63d481ff14520c3c1868df69453163c06d844b0b1a1ea409a811d03fe4dac5118df69417162c2c78b2f16a2282c5a68b5494470614503c043171e22b2223c185088d1ea606d84930f52215473c86970a2a57c40ff8a071b3a3eb4510c18b007211249889588940f1c6c2ee8441116a24a47c886c506223b8a3d4c8550f5e02ec3d085150e6657c40ff80db08963b547a883110e360ad40ae87a90926036a3d4c44b0f521e842c5858d1b0a062c3bf8b149397062c58a48c586220c34742485581b6112c28d851903fe2154137844b017608343d783831d3e38fc74b92d52a02355474648558896146428d8457017608343d7824907064b5442a92eb1286272c79d835b1502214445b95011cd9215628c851b111a22bc460885701761ebc106824907064b5422b88c513963b5476c84410886168442a48c5918a1fc4467c35b150107fe05d88cf140e3b2c5118e8f03fe289477d41ff81b602ec2258ef103fe145478585dd088222e44238a071d96124c6bc80391441288e05d8a071d96233c0ff80db08963bc41398d790072110c45788b911b6211c5cc8efb0a2a3c2c510caff1ca1281e46780bb01b6112c778858f0b1a570477d85271ca25404457888d11b6124c6bc805d08c6169427e85551df22c4c25d8eb11b820a8c78248cf8176036c2438ef483ff036c22580bb0b1e16342c88135004207fc77a82078bfe11fa0ffc0db0176112c7788e0d115a22e44038043092602ec50395891af1036e3d780bb0f42163c2c5820703fe288c06d94af0e661b7ca688e0d0b1a233cb3d81d71ca20c645108eca81b702ec06d8a231dea08341378e8f0f5e0e0c3d0894d0e66145496a8efb1d96289629389432ab653f2511c26f144602ec3d78a2529a22532512c58b0b1a2de45bd856f1701288e05d87af041a0e0c3d0858b0b1e52bc39994d10dbe162c2c7858d2cf60e2c64c854319292886ae093ce941702ec3d087af0dbe1cca4fec5e12a85270e1c58c8a89f71784186958085df01240b042119a3a28345c040bb84d602ec71f821109f638dc73085f905de270c72d89fd0136174c22088af111a250c73685151bee010c505870f2865282e71b8e610ba61104457888d128639b41ff8027023a14546fb92eb0b164cec4d281af27ca34324fec27b09f5270e05d821109f638dc73082ef0a2239b4293858f0b1a341c25c89c289f702ec71f821105de162c2c7858d1ad2016c27d8e5b0a2e14446fb8e6d024200d40c194af0dae2c540d789c18106207c0a444fb817635a471f821105de162c2c784fb01361cb4a5744fb81423e84a5694d481b7163c2c897aa817702ec13b809a81770bbc05d84fb042204ec2c5858f03fe081ca5786d7119e12fc0eb40bb89f604ec17780db04220e1c2c7858d0b2227f428d81352be204740108479017652b44e040bb80821754220936b115e22e418c888d259a209476b94ad0292018c540958f0ff64bac0d981b701c202ea27dc2ef042213ec387894d8b16163ca5744fb8c1e18e428b80df01b6162c2c689b50762248445b95011b92074c46786d7098f13ec68a421185de112c13b809b098e084438786d7141625344da8921116e54044fe863901be3bac6e449fd936a248445b9501014204ec4fe851b0632262a4a6c2110e1e09dc04d80a108962532505c2110e1e09dc04d80a1098e112c1d8894d9cb61ece2e98ac08763026c4da894d1241084613b87b3042207fc10381d90c72112c50583b10896163c2c6936b16822876ae0851a94171ea43d087850b16163c72a8b4f1cfe1dc45fc8bf10a822ff23d9c2110f6609dc04d80a1098e112c17787a90f4204ec28a80df0f0a561413a8a0b1ad2396c6d58fa129aa35444e1955e941709dc10887b309d6026c26384ed0896028416d83ad056e0d641288851129b22dca8083b08f6709dc04d844b05de0c241a5833f0c72253472d8e49169e174c22080431ab915f6021936e842309dc22582ef041a1ebc1a484ed09d60eb41ac83850afa0b6c3d982112bd60b4a2bec58d0b1e570404d80a1098e1ecc10881af05b60adc169825116260ef44288c67081a22dc47f86390ebe4dc4505857c93c70c64ac049c19cb6500c76a49918c4e172a4a6c44b05de0c241a4936b07630ec478849438a4e4baa467c58b0b1a26e446785710ade2fa20f0c4a5001e07823f4c5df06365bca30ac58f0b2217fc30a46c78d321a6c50e8e6c8c2b121c23b42ef84ee026c4c7861505de1b1c09d8041097e1484af889c12b02091c7a88f4b1daa210c3b5869b0fd11b1e04d82ef0c2a263c3d487a10c721b1c4a18f2d0efe3baa4a1c09b131e185417786c70c721ea43d0877f1dd63c9c4a184bf1e21250e3b5863c8d8f12fc36382a71f591b1e196958107630a9c7a542ef898e185411b809b131e028474284bf1cb610bc177863912860ec40e98e551cfe0a847218b131cce18dc48788af08810ec604d8615097e0bbc31c87a90f420ec45108e5487633a1436387a90f42)))) (q (q (ReplayFast.packedGroup 6 0x108c14a89531c6d38ee1e1840a9c6f0f0c109420d841a335a717c39316d938ae2008b729bff062c6ff453580e614d270bce170e421c6c9414c07980e0e3c595414fa6ce053a710c9531e19387605e8bce9c2f494438b924c85db1c642e882ec9c1b18344b449d7814e275c14740a5814a0332704c69b0e2e1262702cc9107262dca6bccd79215d37fe0c28fd29bf75b148074df78f9e1e026f8c20303f607626cecdf11b3a2f3a6f8c3f707ea2fa26f5c1832e2e269445c800d100e294a6e7c7fd0b3a38aa6e4c3252a1537069288331222936ee4f388c49b57294c8704d9d880233726cac05b0be655b26c2c329233135e638c90b29ad73024591839b182935a631787d5266a21e430482689abb04ac01741118222040c1094d559aaa41942e790629aab17542ed90c498df45f455d8c6f230135461158d39833e075a09cc203041204e2686c559060205b45cc4ccd8f9e33264b4877e99531b7caae4ca585f60a340174c95882657541a94c43af720ad2616c7530ac92fc6097817697d754941a94101aa42582c0804b9d99c20e3c6514b998b6a0e0c2fe86328c7f177c31f4b0b96164d0a5c7c5550b3e1684ab985f709f92d5644988db094a003c27f4b3998822ce41c78c2c969f254c29c4b4d8d3253c25a0d7870a912cbe47485488f4328ac3d04b1387362dd225bd2ff096d2c2ea69893695ff1ac41814ac1881a4adc2084ab7956e2b0485f829b241d2b0614e82a92101244e32484b6879b1d4c2b54297879a0a5a2d6d2e50d1e57020f0c5d70c6e10cc2aa8699122616b4465885703c1041e0838212957741548c181bb21a12ae62588566956f416c8d382a322c12a568b29061054646b2548c29d22f92a3e2ba856f17c1068e0d381a3005d14d629a93da81c703a407184f6951708ac4aa4a5994b22a3c8694a878a0a5e82541c3bd25c929ee15d82d294ef0b14a8c4a7389a24d8a537c07100da084a535c5d1258d299e0e3821294c33ca418d8ecc94b701244254a5792a6056c76f4a45815e084a51bc6df0c5e0eac39a49c7874a271a518c6ff0e6d28b6516818b03064342516cfe5030a3f22126c0d7044e205c49894290499026e04d8eaa8c07026c30147eb81361faa359c09b0d65212e04d884a9453026c75e4a238136482a50ec09b2f5d26a604d89a89417026cb9e49f78136597a357c09b0d5d278e04d9762937f026cba0498f81364aa24c5c09b2ed925ee04d8f648e73026c39c46b181361ac238fc09b0e3d25be04d948692ab026ca4d4131813604c24a6c09b12f50dde04d8376923f026c990490b81362552304c09b0c11231604d896e917b026c45e485581364bda0f8c09b03e11fd604d87f48f6f026c3db42138136084a3d7c4090dca5b2a3d0c9e70e651b1e04d81c710951b1604d8eab08f512662e884990d8918e6a8c868e8b23174c971458f8d5a55322c6c88d115e4af22c5c00d2a0d148608f950a876300dca11420d99a6150c5b24207806e37ea0ffc037297e4c4406fc0371da1036e013829481772aa455285411559028600a9448813f2a6c1c48a9e813b01247b0409b813a08342c5858f0f5e02ec06d81ff1216027c9ee82490706026c050838b073232942a18ca88143026c1848207013e02ec3d7820d01b64f74124838325aa04ec06f8e511b822534710827d011e542204dc207013e145c06d809b017602847288bff1de1028606d809f27ba081c28b890b01361c8415a834d0762164472d409f9216162c2c7809f08b6146204fc0db040e027c51188c5061204ec06f80bb2be204b495597391b75027e05d80db013638bc05086c71ca23c2c778809f0d2e27da050c0bb01b6026c717898f01421b1c04f86970c36036c04d898f1242247c45b892908824b6c7a8445b889652ba1ffcc43188a15bc6254207840e036c31c818503fd081e06d8639013602ec3638ef10ba6146caf88ecb13c639420ffc0db01761e842c5858f0f5e07fc225885483ff02ec0ff89bf01b6026c10394031d9604ec2c6858f1439081e0ff80bb0f5e083406d852127ba09241c1809b137e175411a80a10c72037c28b851525aa37047788efb1d9610bc6ff8e0f0d4a22bc5f58ef883ff02ec3d7820d01b614849ee82490706026c4df80a103fe18e4485851725aa1c8410382b5061a3b540229432840f14842c5858d0dca57820ffc0bb0f5e083406d852127ba09241c1809b137e17545f783252a16211408e882307fe116c0ff86ad040d148606d809b137e17543638a23141604ec19294030a4256044c54a0b94461b1c4df80db0b1e163431c8a29064e0c345058ee69453036c04d89bf14461b1c3d780bb0f421cc42ea858b0b1a56047a88719056a057458d8b9d0ae22e8a511c6c701b6026c4df85d501763bc478580451bfe22e44238a2315fe3b2a511c58f0b1a282eae08518937f164472d86c7889625322c8c0db0136174c22080bb1ca222c43fb80db01362bdc05d8e51116a24a406d809b27ba3a1438c86c70b2125364a6890b81b602ec3d087af0e6d215639b94ae8f53224c46d8a368c2b00f412345919f2239fa103d557023a116c1a1830283ff555c0a58121137d036e30a87a903fe164406d8ed7061a398206dc59106121ea406d844b040e07fc2c7858d2b8214646338e61063e3c4c1de8ebb12160a6c6e745918f52036c2258f3126d6) (q (ReplayFast.packedGroup 6 0x19943318baeaaa751ec9eb554d86de552e1df821294b34a8c15490c689cf139c52c5547a8a24652aa1cbcb17b154e633d968896d32da42a08b709c43080471055318e6a1444bd955238f621e8c397552183a2072c1095407a80e34ba77ac7ad1de95456182964113514eee09793baa9e3432c0de9150a9c319bc3064e738fae39caa6ec75112f552fe0d09746a97b523451554ada23e461418c921e95932b3454c8543159131a663b8b3f0a8631a2a4ec68f25c9526eb4386ad258304cc09792c106014bd697792f5297519263e787308c8b191432454958fee26d2a49c39b2c7d524620083f51895523632586471cb552260229488a8231e4ca084ed188423b423b3c76725d5522e1e395a5060d3c4e1ab8f1306a54b6e01f92daa91300f4020903ea90f1e943cd872ea903100c118546f8b820a4aa34c3f9195d518e57a89da9b47368c15a5451a8a20cac189910ea8a348a418c9128a6c345c486a8315231538860fc81d4994b08fc65249cf8b12273a6dac3f51b69170e10d85c298fb088463e4bb187de2ec2520d6431c411d5633d8a4087a31d541e846b58d6a4d82543c757150d126e356849a957306a455c416f82de5a0a21ac0730869023e046808b011e004c017460984921822a24c2192a7150a652596a48b8716142e14c7d8cca31f20f7c3f703dd50261fa97c8936f58ac4db54078a8a349aa01c32b065a448a9f8d5b52b81470e876831923854e1616c801327090e061c0962b12cd4fb65b28145179d4f8e3e28cf893b758ac4ed53dd872a2dfa717cd2317020e6c66e4a4b94965a344cf4b5187360e445ab48f791ee38ba4e1c9c327ba2cf41c48b50a7bb0e3c1ca8c2ea7b753cc1c4839516914eee099821287a30be41e8494f8f82579c4a753b58dc219b29d4c5c10c9646943db538b92a614ea9c4c3df19814e163368f4aa6ff57f45b247738a3604c409a41178f7e1dca083c117020d3af675e87b6a10310143a89080a6df1f443c2536786a61014183536187820c0225bc4b70b952a2e2098a8b081903060b980c0a1031b94840535f82a6056401753518f8e109a99fd48908254cee1a0837ca56f27c495b46099ada1822547cd51081926e64dc8a8f17d215c468b5321ae9a1444b53531f88d611b4742531b840202d44b35311a0d22ecc1fb8bbea61b0fa45d9530b8b4e4dac20a53039dd23abc14c8e4c97630f741fa8bb09b8b37146a952ff8842259c017821302660e1297dc30325914bde0229054a5b7010c81952c78e0e183279ac16f1e693aae3838eaa834f02d44f881a708214b0620f8212a40b1b5cba447878f0e0a9c3c3829d24094aa69548fee909300dc4244e2983a638a42095161a2c245528dcc5f32af2545a8a1d143053a0a9c8dc52bf8baa3652954d2a91ffd47ce8f99179053a493a374c6e922a9457e208841305e20f5a842c04528693ff614e82a921093f867fe8fe105423f9a7fec29d054e3ff2771c3431b6138a61a08ee2853f457c714829f054a45a295bc1a30821225e01a8896a5530a6480f529d8bc2561a92bc46d005d483e540852506b246928eac41308220cec7755143a2860a848a351bda3fa0a649275161a37a0a648ed4bdb8c960a425e6d161179a2f1c1f58bda9c83017402d91d488630a8c1548e4086cb10c41b2520b8c961eda7dccfb91fca0aa48095209854a4292903c2a70552425a901c2a924b126fe3ea872f0f6226fa8b3d0630546459a4dfc7d50e5e5e5c3d289bea40352bcb3c860b2c0141eeb84907b05465c5283dd055053a41ea8f6cee7217e107c30190bf07861b121f2d16107c946962fe870c979b0f741fb8bcca2cb260458e516187ea10041f48cb8a2bb01dc4f850bf85220a3c2dc964ca0ff41fc66e83eb195d42063e88780a0ff0fdc1ee8cc0993b32745bf8b4907222d9283ec9e30d620d52834c3ef07f60ff45ed4ffb85f6103264ed5a7071e0e6c64e4fcd96da5b246784fadace22dd27cdcb8116ca2c3cbea8b789f2306140c58fcc9f1702bca8a4f83868e54227b2c3bd060217046ba4f5185120ef457a83849e97193c2e54f3b815e0a5279ac5090a713cc65948c1d18453cb62ee85e12dbe46d2793c5e30ef6282a74bc3d70eaa3a5a78bc28908213c4e17884109e231eb43cf87329e171d543ac801c9e0f17fcbb44f05883e1edc765c8551d953bf60ab802e9deb1e9477a4efb868e0eb271bce3714513be64f3872e97a71ec41059694818f15d45e940c18182031a773c64b1dcd3bd63278af49de3554c5be4eeb8eb656fa728c01f1ca13b9e1e282909dc70f5c2084ed999ba30f435e8cda9daf18244c74ed58306404a768caf50f6d3b368c4916d063a4342730d1871cc244821d3c701074e220a4c5c7cf13151c0e0ef8702938731144e18b6c9d971d542e54ebda4ae1c1c2e54ebb98b22e041c58c9e9d6348c418c9132957f2b0c54c838f157d38167028cf89d5711ac3064e9fa58a020a717cc8b1c5e33c235cc223153d141e35c81310a0e05da74bc7590b953a3e2118603261d3a360c581851fb53a1e38b90a295eb1c2438285ca81772bd405d4e858ea639fe509856a9cf317041834e6d856e008c33c8675145626ba324c6490f6d399e1a484129cc30c649104e5b8e4e1cac3db4e5582ba31ca728c02702ed39268d287172341390e3db83d70d621c3271fc2b70046) (ReplayFast.packedGroup 6 0x8fc7a846c783ee1b1a546cd4517ee2ff42b78bf285eb0bd457a8383131a2a325e2c39b1789301e6038c0a9837198c60d570984020824b844bc7af7606fc0de903a977302f45dc4bb187f62ec41f18bc6afaf540c104948eaf9f095c53d57cb84d6593c16d4f79802e3de2be4d6030f6d5f161f783e307fa32e2be0c15b02aa00ba6a3cbed2c6135166a285750ae2351a9e6c42127995eee88a924b0376425a31ec5d10c794d1e06d87b68f071f4c3c1530fa61e0b6a099c303060204cc9a357b984ae0b6a986cbb1261a30d2bd8d09926d64152bd7c2cf05b5500e53d82da9b83095ca4b4d858e3229aa197c32f06475ebc1918d8521a50c8e191832121c50cbe6e0940323120cbc86852c18f3a4b02bd7c325063e0c9c89657a986fe0df4bd1c79d2d515e860ef851caf1f1eb453d578784de525a12fc25f07055db65d9839b160d5da69dd82feaec711ac29b536384d60e12987d30f26c60b4abb0c6630cca2c92bafc19d01695d765f18bdf0a862c3abacd56703ad5d5e0c1881eaea70eb496894ae825b04b45a7574b839e072448f55f5803257d2ba0ce6f037637cab4dc37107821eda938d125066249c2509c41f05fd15b6509856cad0744c418c922ea5ff23f42bf4d4d8a3235342874f3193a24bfa60fc1cd2d0530762738950964f3cc460e8b27165530767988c1d183d3536b4d8522903f207c0414d459a8a3532578c66315e15cfe3e1868a964f15042a38b26a8d300e40218fc8a7134f049689540930736b4a8b43bf84020efc1c243cb86de0dc41e5855304250fb64c1938928d20ebc1f68982ae7b336469083f917c95cde22b8d7eae5f5c948ca5641ac8249eab92c71723315c6e96a81df0a3529fe35b85189233199448c467d8cfa1eda074c0e914fd5c66b63815b03b95c5e9f892e4ae2b1e7c3064a658f3a2992963c471258d5c4e332815094c32984729570b86560cb489a467d8c1219f2b84c0b512a55c1e38b96c098571c5c78f4c01966a300462a8c3d18fa30aa1e5c21307965702b80c96707095bf60dc90c0ac8349d4914926d1c1e46529c4d38919b9588696b8f44a4d71e7493543d18342159a1e7c01b07a20f3c4c69620a4d71e943d68ebc862f3fc418b8fe2a4d31c5c831507dac8241f28ced19d150148968e99269244a289493552c18f4a1eb43d88ebc94474b0418143c9a326434c0dd905681b7192c1e480db144515b63a9856c991b016c2f98c8ca18f1c6c39090c697f32fe4679840117a92fe61fb83f517f120be113882eac9b38749fe964cade712d401756df92d21e02b6ac41106823baa522c0ab14895a5e4fb943a9c5704ac4d44c8399065a5c5864c8387ea38aa44bc7190ba2225a1c9c3931905027e04f8abeada30354a6556c7a55e45760ed92ad22b95b1637292e8a9e753cc9ed8b650716321ab61c4970fbd387670e8ada8e63261c39856bd8eda499c3b79260ad7333745c0838f193d5a763e097a8ad2f0fdc58e566b87921d7237dc6fd0df54aa65c083f716c93f867f092a881db05cc07653ddad2e59ac9ee82b4888722bc22140ed81da5a72527ca4f08c1482ea8d920b1ae959ceb398cd6ad672bb41cd8aa0978302f444dc89b17822c341c98bd8ad2f5a5c66d56adaa321302281c503275a4ce298dc20926355a360fd8a0503ad2e8eb4696ad17462db2b56c399072a33c2b52c60d1e095a3615a8c4507362cf25d1c39717455a2e5b9839919f15a0e0aa81c7013600ba6a2c5731a8947ce01c80451fc946f6b6d9258a2b746f48ad91f2ac87151c68a55438d2609f29b3cb97174a15045d5534fac862dcc1f58b58a2cb4d9c1ab4c8da69e18625e5c6d10dc2172a5b1c3072a4a32324c0d64527dd0f7e4c0916516e60f7c5b147bb9796550a1d1c3a30f76091a3aec64b0eb92c2658490a2acb3182cb2c53858612104a3f5c23f0fd51bee3d286fb270959f62368076a3530d04af55163a2c6417c15191a8aceb0a2c16955e7abce45b2b38c67b0fbe03bcb9b565f95ea0e0ab2cd49708ee3c343038382a95755aca558850aca755ac2fa8a6aac9f19ec07782d2ac9b2ba405e8be2ac970574291555f8512557ab21c3f707ba2d8a386c7b70c061c32473caf506fd153e473854e8a5f419c297916aa2b70a84153915aac7f19645d5563b8c8e192c45e520989b225ca8ded1bd230d34f669e95bf2412461ab13cb7d0cb22e02b10c20305a558769dd8306a40f1b942914ddf8cb23472597c8b50e2e2cba69ed5bf240e377a364cd4d0a8a34f2361c6c90b421b0a40fc81f0295565e50388b9001a565a77ec15f1df93a1e74390a68feb0fbca72410382061fd2b05c1751515505e6bf80d7282d581e053960385925962afec6bb03de31eaaf8c8a71262575a57cc57315f1579e8be8a25230157861fb93fcabbf150c572540da6f250340f755dd87fa5756aea8d8eabaf196434455d58f26286a4a0c0bd128137066e09178ab930fbc8bc55c1a7760c12adfd09726ff45e4154924e9f9b4dfc7e655b3ad0a3522aa1d543196e0fb467c55a78fce5b02ad2c3192449431615290c4ab175b5c940558199ba335c2b78cd49a0f3424687856f1a0d08ce5f18d1104663472a75d4eb2e5e3162abcd0f706324722aafc2bb141d38366ab8e0caabb4324aef9064aab7177c951429fae260a7aaabc3c5081955564468460975f))) (q (ReplayFast.packedGroup 6 0x8ac27882d909da04241e984c11452006c0ed87611ea24d1495780b10fb654548ae85b92c0211da514cbd5042605d4a5743d389da057427885132ea506a62768215022a09ac16a81a9075a13c426f81090236212c02883d3053e51bc90043d39dfe102caa684c10ea24d741e941a989da13c4b3683470ec2006c0af838705b2137c14f827f1b3a52bc7e69167084a22a4450890910ca308c1af8599151a4cf40d485050ead192e149828f0c96535a41ec83d053d21ae3258292907b4abc9a28a288fdb084c0bb85330a3116ee58783f916c914d600d87d32dbd147e184936a842b09dc10a44e58cca5c1226ad27123150f4ea8c963286ab2ff467c840117b10a5e7f6818321bd08ce908929e82ef01cc0bb421584d6042416a8115023608543f6829706aa0eac1d484ed053e38841c394871bee137c85f886b0466288cbb485bb0d8908cea4384e7107a0f4c2dc820108ee5a9c27c823318790d5614f84d509020d5460e83ac86ab0e941aa92c700e62fc4299851e89ab0a7c26a83ad2a7652ba26ac29f05b20e941aa92c70a6a01cc26a93470ec21f6a14bc7ed042a046c08a82d509e6139461c87d72f2a11e404d8297053d30e627284f30fda085408d811505aa0424135829f045e1e7461c83ad2a7651bc786838498730a7c1d283551ca24b1a3f6c2150fda120429147ed822a1fb41d594872e925792525cedf15151fb6278821502360b54084826b0fda52bc52583a525a258040ba954b25c9292e7e683d9070e0eb420484052cda109445488d709be59b4a578fcd08ae4d74bad8a7127fa55dca3f48d58cca23523f6c4f1042a046c08a82d502120e1ca5787ed2c160eb23f6c4df061252bc7e68a4b05b21f6c1ec8457254e03cc8f68ffd10f65db4b33958d084e22a446b975b0a3a148c27c850508aa08cc61c949f00aa51fc040891d0a8e1fb4297575b98264fbc67f55e5951e104a83ed35d1a6d394678685330a39085608d811505aa042410a907d07560ea427884ed053e3884a8c82d9290e26bc6fb84d724d25d6c2738a230e0639449634e219c425794514575b989a31646298c3d18aa29a6331865914d157967108954a0fb085408d8115021209ac83e83ad09e20a7c60ed53b183a51be1b7946eaa7758040ba946f878e084a83ec215022a046c16a8109070e0e941aa93bb09e20a7c9638e2109da0d5416c8fcd295e137c3b087db20fa0c1caf2851d09f208ca10ac215075213c427696789db72adc43d805d1db5085608a92a702360b5408480f3042a0eb43878f1d1dce38dc10081d72eb53c7655b8ffd10f617c402e80812eda54ea10ac2d507560454953811b02120e1c16c80f309e213b47e694af0a4a1474a3784f90a0a09fc71b82011dbe085411984051e3a51fc4af95778a8e131a119c2331372257a31cc6391dd551be55b8ffd2aee21ea728ce5128dd2f7e5f38bdf0a8a2c3a94dd23d29fa4a6a611cd2f284e308ab35c6b12cd61eda008c637002138363bf935d1c19116622c84c0acef17cc12a445988b2244c3bf550faa1e186a98ac7910e453cb6301847c8aa75804a63847e852f11dcb3b8607015e154c3258296847b3cb498a4075847a01d401751f9a3f2460c14e9260a42346ac14e9210afcf234425057e58ec249a27c2cf85055239a2bf1d07105da423abf0c2ab1fcd55ee7fe887b156e5db4bf094fa878f02bc1e3957b2b8104ce356813285a30b443db5667ad0a599abb4c3c72ed10c5e18b8313065a4032934d06924d15f869a68084ab4b56948c557df87de0fec5e757dd83be1462bedc4b10981565666b8cff18262f8c68897db1a39551e4c394d0a8a35144aca9546ae3b261cb8e5611a7820b4cb2796769d5b1774756530da32e49bc80f81ff23b54ade03b92b69db718d47fe8edb10f52ec65d8930c97fb0fdc1fa8bfc9cf30ef473c9610afb703842e14f1d97c634646888cd7197a1d2478e46bf8ba21afabecd76d2362175c8d9576d8baa17442e791b4ae4b402c7f7831b20611d5ea699343052a1d5c2b24bd187de0fec5e852158556418a8b3d58b0e2e5c9494282a921653ff690a91671ffa4852aadc2472dc2556a35fc7170d7d5d8e209840b0ea25d22963c21327764b1abadd74908251ae61ce86b899db0e74676821f15b93c163b0840b0ea21dfa715cf051c555c56148829ea923546414f5089853a4222988c1f71d2d33b61ce86b916d9031e0638ceca3ff0a748ff4509804e14249c547039ee21c0a934d49126212bfe9349066842b08540eb966c8d73089c35c4a1394262bfa5eac1c902c12f465ec8bd50a822f4250ec709143931b6636854318f538e671c8b0cadd75bac5b34d278b06161c2c48d2684d31824134567587163242b0cc5ad0a3552963909432a4f31e74b8a4cc58e863312939d2d12c31489e58b94a516351d4e3db860d0ea5475e913927924e628948eb54dbaeda0ad2a45c7d70e6d188e4f387370c461e8209cc2d3027229eaa42c805001a020a5e2c62717952e765e28b9c8d8f081436349ff8f7a27fa9d4d485065d4b1e057948a9ea30684a6d4f278e0e5d8a33bc677258d28c63eb8a309c871f04bad40e781ce59d23aac0ef0ea935761208d5c948f004c16c8a468a0f082428341a7803e069a126c663049938fe20f8e429a1b1ab46864d459c7e0a4a605c64727512fde3be8f2697e7) (q (ReplayFast.packedGroup 6 0x2be62ba8af894c305c41be47bba496492490c8e25248d1ed628487a50f5a193c9604781915e0edc45843eb8bb210ea174cd710d260ba43c080b707d612fc4b043eb8f6a0d441f54781aa361ed43d587a3040a1dfc71442e984ea0ba43da8d6d07d60c241a387811ca63c7c6bd8c2b006e5b023c0c7a30f561ed43c087b10e5e546c20f8a6102ba1eea530ca610e2e39d414c8ebe94c33a041538fa887d71e8c3d887b50e5e1eac20f92410f02298415a83eb185730ac7944a61883e5f1453047b5816e145c2d384150a3e02dc28b841503fa1e8c2cd820b0f62145429d926b0f6a546c21092d5248249443188eaf26074f6c106526b84ee1ed621092d524d60d2c920951b083e1ed410780b7075a1c3c28b86d70b4e105408a950126d63d9c45897c50cfe1fdc30e8f1ea4d7108496a80b729ea4944184851726154946a8d8421248230cc9815241aa3608140e9933ea47f01ac0484ee98a76116a757ceaf05323ba291dd6bd24a2492c3b5924e8c831904a8b4f3b85b2589a0eacd751e760752662d47b28b130d6be283eb87d6312c1ee8c3a87d70fac1fb8c34933733144cd5239850e0b6a91bc2c504f948d6164971097ab08041028e36825304a45ea46b1aca2148a1e5c6b1079548ce91982a9054e41ba919d1db054a41da916c31b2e0d488e19782b4a3e352c44da4ce98ab20cba063c0c719d1472e0ae8352a3370d041bf51779dca0a1c17887ad0f4e58ca889c5cb131a039a84ac79d06e2284a1c8c7cb082e0e4437894e319114036935853695cb2bb4572854115d13dfe006807b2a0d3b960138017050e29ea6a3d31b1dea0e0a31dc1bd0295139e2ef80372b3d12f6035848501210b9e8bb82e7108a22dc31d950124650b9e8bb84e705ce48fc8bb8115097e48cc2f084bd245a490414e91f1014e24e48898bef04ee488a25ed177054e4902173c63b246645dc7bf8309008a12f48e585d525c622c43fb82e7201a09d457b922285cf45dc02285d525c622c43fb88af259a12f48e585f329f2545c17392228c7745dc25f84e789ce425225ec4bd058a47c431d9176897b12f484a917709cf0aa492044bd897a139c135835089cf3b9425e923509ce48b40819113233606f491d44e78612139c081c1031a8d48d625e923504d64aaa91ac1af22ee12f4916919b038e275c14c91f08c931c04324519b84da4034137923f2226466c0c0826b2445466e8bb919b2ab118ee14e9240897b09ac911826f247e45dc136900d097a444c1dd8325030221144218805112218ec91a954106b21c841cf44bda2ee3b9498b83092ab24fd441f9233112612f42898115246e48ec91c89390aaa024c2529240a62f074c0819508915b00d4acb88aca5f7060c2be519ba336052a96dc0a100ca005436381cd123d4b1e9ca8c88a53f134424a4f4b92d23d2a94dc01b0f9e189431596de943f03f450f8ceca4af585c2849256873b0e742164a5f8f8e1c8a26ad70b09a9066e101819b14bd2a468fb8a9124b549c6bac81dca42358443ef520384b60b4a7c5cd751f15096612c82daa2cf27441d6515d85b60b2c13e47318efe1cc485fc74d0e9600727c5cf8b03ad41464c682da91f723ec971503780365b1a7a8d363075930de1ee8c368183006c06092ae8d83177c19386c1048d3c768ee914706364702786d4c309ed3be6b7f87210e3646ca76dc1d7068e076a728c11900112c0e11392ba95fb2bf45814a23ace20b6a1e5c3cb144538860ef94d328c137de1d29502829f1a6c08f814e874f1d2c3a6801d074d34deb2c8f708c5f18bcba64cf995065802643c4872af930e68bd9203213116362c692ea984b58ac1bf86ad0b95308ea3397c8983b0bc414a4c01a06e412c14e903297fb522496d4bf1a62e4c4a27ad6bb09e92a3627a939b28ed290663b839517411de63e08778933f1e7ca0d4981892e4e8246ac5ff090e510a461c5051186166c3d2960c8d671edc1b886b290c32bb405e8be6907b172ca6e8d74903f01aca2f480988e214f23f6c035103d106e20d8417190d0f4e5f28ab517ba2a245e7437399fe038460942d1ad6a2f9a11cd3430981085622880528227476ca55926e820b0dcc16840b198fa267a004c009020a0f4c004821501620eac08282d50212046c425805129221302004c27700124d7469b80b0801302c41d582150226041416a83a9070e0424115896f039203cc00487ed0982546476d400982b608ac206895509da13c426f81af07b21c3c07985130972114ca699487087a002413f83bd0472149437f974d14ae587c29b87b9012617ac22b8861107a5574b928033017e202440588db0fee4a6cbb6861a90c30b64b138861044626044af8cd11812235466c498190c2560421388a911ae260460b8a29a7de34124c0c6590ade344a430c9810cb234b46778861184126066988cf3184a21864c0842684730b64106958d084a228443282392696341c2a18b7d2c4e5c4c591423999fe509c6094009a90e10f44d7822b081a25541ec870f01e65d7c32792fb2e12290477c86970f723ff443d8f1d2af62adc106976d001200dc01982210be253ec430823920a1041605883ab020a085241ec2d918010f4e11582d5107906a6040934d29f5044e05883ab2ec502c613b80b0820b013406481050226212a058c2d504d6045410a81a902ba0eb40aa815b09be) (ReplayFast.packedGroup 6 0x536174814d041e105412a8d6d0492082c20f87a303fa081421087b10b362f4ca57963d0a762d8c13e85110a260d4c25e8c43021a5d1c20593a885d3083c0a694f4841f083c12a84150a2e082c3d181fd0f621444aa2859b0a7652bc1d586d7082a107c0fe8205081a30d478c81d91371083e20f8423041e0ba47d482a9053a37b4a888ec685d3083c0a682e91f3a053420f842305520a746f095111d7d0ba613a820f12c20ba427d8d5e85d3083c6b685f3029a1084a9183ad0e2e0c241d8420f84ea359410782e91be6053473a8d6d269a3a02107cda71d02053473a85d11ada17cc12a823704161eac10787a31aca00cc73d877f1cde10c433f84b91cc610cc31b809903c239a4a938e450d3650f461395a32ade37145454431883e108c4248e632ad210c2424c6370866053473a85d11ada17cc11b81e10ed639a432d9527124a5084722414d84ee09544b082792a3e12e426f84f1040a2accba38b9d029a03cc20a820b0f6214ecbae97ab2e82372c1548f850a4e3e4c7b98b8f10912e76a8f82d904aa179420a87a303fa1ec4288859b04ee1ccc31985ff17a505364b0814d1b3e09dc559414d92c209e46af951f01e635b401a8b9d04ee36f4aba8181100620840a683251b4d31ae2938b7698530cc49354ab384aa082c3d181fd0f62145c2898ab2973b047c0908db72a4e3752559c7330b363ba24b0c4bf04a924fe5ce96eb1715169e2ed8206882b112c12a43e1a2062acc71c425587c2095420a8d5305d2378220ac25507c2370a12ac25504ea105449f8d6509f70aa46cb441584aa24fc6a982e904ea357a12ac25518d6095472682a91e01095612a89610b4d09566a982e909f6105412a83271bd9258601f8af71ad909566b685f30b4e258427d84151aa601144a482e9107e37b46db92cd06b6095249fc5a7007224fc1f08d6d084230a44b084fb082a354c1748de11bda36dc18d82ed2d8236f43878efa98530f84ac98d6d00b6169c01c8079127e09242108dc31bce03cc61480810e1e201c45c827d075a0c241a38349123a37cc96c8e809bcf169c1f08dc32ade35b401c867f286937161a38df29b8739d41548f9c98d7354c1748dbc9853016c01c85d30be6543a49fc93f184e31ac73d4c2785560aa4729493f882a354c174893e89f752946e243e184ee309c2d38d6d0842393413c8d6507c232043fe8c9d111a4b342438e5d1502250c1ad95a087c3309c13b8e4d084218c4a798631184e09e46b282771c9a13ec72985a7185200fc6e1841f0db2062c5ad8b6507c22e026e1c3090e1e3a04ac885dd0d2e4db2614c415184f13eca6b8d6d083e10846f38dc51bda370c4b08db7063609dc6de835106b630a41ee8c26828f047c0a34de789f60aa4635c2a51e4513ee2d382792a3e03cc27d8d651ada016c6358e7a89f7547c079827704f2535c2d3841f0842108c6f382a905363c04761828f004e39e427d8ee09bcf35b46e28ded1b7a379c6af83272dd121266b68d971c663c0402d8181064a2122a6bc0b7294b0ba46a9549f806a5d5aa42c7032e2d51eea3d82a705324412a3dd0e1054243328ffd1ff2dcd518622584f6a8874f6c895904b037e44ea4e0c03503062702a0dc1bb20594d3602d8a530e2e4d329f0c05b0e2e5dbc9a6d34d14d5110e3ee8442a46b060c01a9234a7b74f6c0de81b921854f6e85881bb24fd4e6e08f9560a72b4e540de81bb215d4e56b7e927ca6c7130426c89369d5b3ab47c452cb8ba656ba0d4c05d035147fe96582a723fd4c8e6c786590f7a4c8a98dcfb12fc23fba98ac66505850e9e1d3898a9e9b1e2c98a42559e9a003412a530b92d21e1296dc36d093549ae020863f2a1652144225251aa160034424524b8e0616b291ac11f0d364f82908c15d19d9444e014911297ab080c5ea50958c8e48d2676c2e925b5320601c953681df03bc90845098032142206dc79b01b51b1e10186c690d721ac6404bfd8f5a4252404c7071011299e21f8bfc8d7333b42c986b881cf19d407340cd809a03340e682e914cd040e17481028a0f082c283524980365c620d3c017034d0bd612082f49a1b178c6864c1f809a307a923d6d508254906174969681b71e9c06d519da33a118290cc4a909b613741e88d1922831414685854316f944fe0fd93f901d144d61f193d6a25b0ea4bc65123a69a294a4c8c62d1321441e3e187bd1a45440e10b821904362a7a87cd23705b52f1e5e397bb214206e488e447b8a7614e4303847a8c531b6c3148734989f314c627854316691f1687c87c50f8e335a87ccd1b0f9a336a871c29d2205413656280bd17693f7699a96f90c9d3ca61a995e92a493c7e1d28352876f450487183b71e512bde2f994a4876f438c90c8f1f226a45042ec92e326d622e445888070fee413489f83b715ee3f721dbd13f2282438c153912d053a441c03c83b6a09b486413c826f04ee3f7487c953722450ede1db92372099486678f9135008a438a6d6cdad08894136a88904d224546ae08784bd809612f21dbc26b076d413618683bd05cd3c7e25f8f1f20993ca6154904c9e3f3c7c8714af784ea09b48918af721f10ede87183b71e3e41321dbd0f90baa17cc25f91351f464daca7c88af11620c241db91229e3f0aa48a04eaf861a0b9a712d6af235535ee10181fb03ad35c69e0964f2e665842615c1750759)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416919904e802313bc008845309e2004cadb87d304ce166c26d81f703f207ec3a5877b020a1b2c8288d52820b1d2c1a4840b0ef604149988912820b0eb4205810517e60b6a3a5c0130f0a267c3a687510e9625a448982950522009c37286d7075a26a413294c69227004c16d898d1ecd099e27484bf04cd220e16682da8c13182413485cb131a193a133c2671106244c008845309e256dc3e9859b09b607dc0fc877b002632a437285110da2282c205827d0c12182c16d97b90a72263471f49138022114c27880132b6e1f4c02580912bea166c3728069097207dc99f8d472d0d220e008826707b256dc3e984f11106012c25e859b10a613a426d81f90a2e024428895f519521b9403485390b1e0df46198e531cc22894637488384ce00443bd845309e256dc3e984e91952282c87c42678022114c27880130fa6099ca178785133e1d343a8896917b635d414a80172a8e1b9412d8e45186634f2133c2670fa613c416d86010f4e0b4c0fd859a8c031f4c3c2426788a613c400987d305b6096c985414f9da2284a008c45309e2004cadb87d30ebe393472e801109de13a426d84bf0ec21dfc9ae8cc905b6096c4418e0d097a099c0a784788b472f0456b414f84b620f42f5873b061209f419d814e8723300415182a92199053e29282b70b264a9c1c8814f076e244c30085a3209644f487b80bd27c1180686f90330e2e21822d1c2a9206a41249169038829f4a9c2d1814f1cc5168e95385a31cd2180402d8253259a20fc712c9492ab518068f481bb20ed168ebec86011c490e465e185a317ce2f3c55a8be50b12198c1c846018c0239d40dd80bd27c2454273ad39b20a539a6b70884511d65e0a0a7c14f1cd20aa47d98fc71f8639be9168fb69cd356b47d8414f9cd25f647f8814f1fc539a615485db1f8e053c7db4e63a54e39448188fef2016177c0a74e25a36645cc712814e947344f486f82a92091244e7e48fdb05523eba133c01f28ce099a41ec34704f9180683381bb235d004627787d309d2114c27880130022189466440118fa6136cb5484530c6618043e996290b6628e427880132b6e00445f6883d009e500a008c4530c6618043e98a0b0e9e1d44b1484f100224d0c4898017004e500a06dce3905b500462298e5d09e21d8431985ff0c0217ac3e98a0b0e9e1e942d9827705b6166c78381fb1c72308c06d80270a1e32740088e63144b0aa484f906d213628948454e63a442496c8e88a2524bd0046af380109cbb393422987d30efe4d743a689d90fa65aa2729d04d1ca5199e7668667076e396e18c82e68ccf0c6c3334e378bb638da729cac5187a31547a38c4c80234554827915122ae45348a785d7002139467ed941b1f8939363e9877f0ea21d84adb840a9c8b518c1bf8027135138e633c92029c6f175c8c448838756220a719c3fb028a13ea0a6c14d2c3938ae0a6974a9be7053498b4a45829a29126f6c14d2019308e0a68c2281830534060483d829a20f2359c14d0d65379e0a68f2c9bc30534a3743cb829a0f2a6eac14d2a9904160a68104878f05341e34dcb829a59aa6e2c14d2979370e0a6969a9b7b05347154753829a1d4a6ddc14d268d307e0a68c1e8cfb053433e40db829a036a386c14d0e1936de0a695c08fd705343f54da7829a58ea6cfc14d2775365e0a6948c9adb0534a904645829a19123b9c14d0ee5302e0a68c0a820f05340834d69829a3af26b2c14d1c6d2fde0a68bf69abf053476b4d53829a396a613c14d1b752f4e0a68d6894df05345374111829a044252dc14d14b51b160a686c48137053404d4603829a180a425c14d109526a60a689a89417053450549f7829a27da357c14d0d5d278e0a689e2931f05344c7497b829a25ea38fc14d0e3d25be0a6896e82630534098494d829a253248fc14d123d242e0a6890a918b0534462496d829a25b245ec14d117907c60a681f08f6f05343db4213829a084a37cc1930df12f2620784fa973b12a43ef4b8fa8d61414b864b63829a0b6400992e912162f2a0e2c575043a519498481c495675444b564a8b861a0c948874a75864e0eda4b0c0bd179124966ba8238923302f45f24887957a02f45d648718f4a3b2a424c0bd18c51fee144961a8f63053472847ab8da61b8c2e547a38e6e18ac3d047798dfe51aa1c0c01905f60e0203ad3c102de01d227dd0d3225613ec1c684bf224913ee154903c87431c5c1db438d87423f4c13684fa80c717e40318045046e17642179501210a50cc9b588af0ca60a7444692cd121e1fec231958f1502509c1c682e302d6221c7ac44fb87423f4c27d83a11fa6434c02290eb2256176413a911525c644ac2ec88b10fee3ae227dc27922510e868698039225617643bc912905520a7487e8fa3115e22e4458888d259a21c440387f709f6449c1d090eb210a561cab580df01aa4c9410f93f301f90e8689582c52a8209ac1ac911503161c84bb883a10106021434180d329c91de613b9115031609bc0ff90ea8c8302f45ee44fbaa1a56242a294fa8013053400444318dbe5b2a211d03d20ae0c9484b4421afbe30f41fa8bb4883f01447b0441589be29d2185c30b082a46641549284882b0a9415591b48617419c86482a721650ba618f830b0642433a12ac5730e82228c49e86590ef1083e7a687748417107448c42058be619020fec35b2339) (ReplayFast.packedGroup 6 0x174c716876f1b25117e13984b104f6117c2328f810a2a38b2232c45d2a6a223445784b108ca5404735446588ba54d444688af08be09ec28a95011be9117e22e827308ee39dc22e847704e65404457888d08ca14a222ecb2f08b909ce597827308bb15a446487f311bd09ce0b484bb04e62234457846d117e232c2c485852f26167c24e427382d212ec2c485850b0e3934232845f08ba002c000859d25c622bc449849f1b1609cc74d48dd822a05a22b4c16909763d24bc28f32896312c40b4856911ba1fcc2328a87165e385474a876f1b0654d4023810f00d23d0c2498090965f12fc0b44a8791ba1fcc258827b0a2e237ea9a88df1e8515a62589779024a05a42b48a5d897e38522fbd5171bf115a613d851716823b4a258c5890b0a161c2b484ff09fa001425845698b12161c46e88570fe622d422e845f0b3a32c2294c26d1d4512c600685a12b36117a0b4c1690a52230c0b484db096216242c38cfa8a5305a426d84b10b12161467e44b189d205a2236d5011cc905a60b484d90a5210fc2c28583098212a468841698b0a160c2c48d2b1a4e05a4294843f0a0a146a235c5f7024905a613d943104f616142c185151a4a2cbc0b484d10a6e14e43d282010ad21364688416984f614546928b2f25a216242c28583194234ac52e94d3150e330c23581691bd911ae13d85e318ad05a62c1858904f614546928b2f0b0a34aca698cc309622a1c52e92d1194234d4236846b1dfa28ac5e581689a6b09ec28a8d25165e16242c18cfe965f16242c28eb909a2230c2748cfc9187230c3ce8b2e9a4b34942c4858709d234c626d8cfa9a4b16142c385831a4e12a469a4c5784f616242c195f90db61b840b4cc5f1a5e05a469848c1918209ea5c7c27b1683319c96a88c18b1216142c385830a2a534c9688d3509b63492294c529118209ec28b84b90a22315c5c782a91681315e2c285831ed6387c6ec8f6896835dfc46688571bea2d04bbc8f7a971f3e5471a8b411ee92cbe3cd8b8e9297068450148c1918214a247dc5171e5d237e2328e4d1d2a09cc6c148c19d063d222eed5351c9a364a294c27b0bba368429485171b8d14a62ee8da104f6161446f8dd711820d146d48db90a525402460c8c11b9a237c6eb843f0bba368413d85890b0a161c6d49501115e224c46d894b09fa13fc6dc85ab001e319cb8d84a729a64b446e984d11a49230647d888d115e230442b85dd1b4209ec2c285870a2a375c27e84ff0b42001497148fb88ca3934a9a8daf1ac209cc6f148df8bba3684463c51504f5049635281251e8117766f485dd1b8e010c2c38583089222d4474854b030606146b082751b7d177613d85890a2237746eb977911be232c25c8dd31d8237a223bcdef26e109ee23b85dd1bd209ec62b8ddd2eea12e46e9476f8b0e160c0c1947d1c99177625f827b84f639d462b8e810bba00e473488c71ce223ec971876f1172211c27348fb9d0209ec01c8e69165e3e523b7cc570bba4b8c45a88fd0b0a160c47d85771e061dbc7c18f24918f3a0413d803918ae231c7134e7198ae39c447d8e7c9c4f315c71388fb1c693a0662b8f491e7a5dd479984770976371a13dc47718ae09ec6e38f491e7a5dd425d8f3284f73a0413d8f951ce20114597c5d7131312ec7b5427b98ae26246cc8e7d008a2cbc7cf827b1e063af6193936a9313315c2ee89892f153a0623b8e69008a36a273ace81022a11dc73a4e8188ee3a0475e48fb8bba23ea740c0391d013af608a8dc69d030454734cc570bba11dc6f48ddd11f723ecbc54e638072010c6b148c78b0e160cb2381832bb5175ebc288c7089111de7348c5708ee00fc2eb92e31cc622d2734c4771cd23a0425c82a91cc93ae629c97a30a6d3a0674184769cf72a0c7694e6998ae11dc2c4952b119a398e47e978b055239c2232c5890b0e11925a0c0990b121614bbb8e6888ef11dc7a484b91eea026423b8f4918ae16242c2849f119a215c47e97911f0e144c71a8e691f2911de5a08c570bba00fc5978e631f3e3dd473d8f6308ee4e1c7c34e7b98ae2cbc7cf85870b063e2445788b5111a23a472685491b321c6c13d8f0288ef16242c285ff09a211dc6cdc50519f92d0673d8c571b363d24240848d1ec62d047cf4d9b9cf616242c38d9b1d023a0c246848f1ebe364c02e845f117e232ca9584b91edd3a0e1548e589d0312042438f429b373a042408d9a9d03315c73d87170b12161c2c18b411e5e152447288932a5612e47a94b418e2e161c2c18b409cf710fc6cdc5890b0a160c27484d91b3634aa73cc5051a4d2d065a095349ceb04646b04b2f8b0e160c5974e698b0a160cbbd4e63a7925dfa3f1c5dd1f121f8c9784e5da582528a6f7d2e72a692cbe5978f888b6f1f5c2db4c5798ae3eaa6cdd54f1a4d315e7418e631bde3d3c62b8d9a9c9b16242c397729b37366c7d281150bb6393402683b717de09dc7844d9b9bde3d3c6cd955906120a741538ec91e5604540538939076e0c64bbe82e715063e326f7c2a91bde013c08a8e4c9b37366c72e8e63855237ba72ec047021e39362c485850b060a7425d8ec91eee214c31b81af1f325e7c24e42eb86b60c341754cb38e8632ca3f4c76b0fd13916390907a9c7f3224b228d7e98df0894b964bc1adca020a512c09b08f126a6af894528e97183caeb426384c659f2133c659272d)) (q (ReplayFast.packedGroup 6 0x32942e5456d897e0b6c06580c5285e090425d856d058e0b142bd81cd25aa04ac0e3894d183e3cc22bdc2db097615b4162899f0d5a09042bd82890b9656dc35686e50b0613dc3ef84712c31160e12089911d5658622bdd71f25ca146a2b6c2db133e1ab412089eb18ce37c471c8f4a8ad30f8c1f78cb5196e151c5ac454d85b2004c33645498cda0b6a294c2b70046263227ecce516d2082e2a1854719cd01be037820a89c701bc4f644b180de2382253c06f29d9127e0378ace893b01bc41c41f580de07d223cc06f0fdd11de037883488d701bc3cc446580de245222fc77d0ef61eda126d73704991176b328cd687971f3c398436d8be61e0217bc751173d0b7e033945e85330bdc209427b9326593453e8cdd15b65194417890503d64f62139cd9d05b209cc68e8ae917c6335c05e87c129ca035c26e8cfe84e7367416c82730aea2bbc66e80bd0f9a539406b84dd1a0909ce13982d10faa1b7c317975c84e736744dc8bcf17d259fc72188a9103209cc4508895082609eca1b975c84f72ed416c8ab51c422f0cbd2896105be5854151922a84e70b6455a8c6309ba2f72119cd1d15d22f8c66b87c103e736d40f5940883cf1f5438782d9002619fc36686db0cda354c0f3855717da040c27784dd1426146c0b484790a0a08ca0f3c6db05b2004c366866d1aa61c9c387867f299a0314b8d8169183e08cc28d87a70faa4bcc282850d25ae5bdc16c81e709ba11e42ab81af186a13ec549811f03e505a636b87a70e4e0b64009816909d609cc25f851b290a13bc13587a70faa1c3c16c80130cfe1d4c119d6f723fe110445887f70c3a08cca28967a84e71c9c6cb8dc5105218320f9d1ff1fc2060c4d241698dae1e9c39387d5009a145c28a81030d8e07340f98213079605a413a849482d3040c28a82d90976145c3d386d7002619fc06297c100e226ac6e2816883e7040c3ea82d909761e9c009867f01462814be089cd09d601b44d58dbd02d35ca48eb92252c824b2c2d441258bc6278c2e5410f904a201c5318a5280df04940378043021e161c2c181830a9623a445a92e30bb205a473e410f82d2043c6b3416982d2043c0f9806f024a09ec2c385830bc20a646c982731aee061434980730e1e2fbcbce854c84e709cc14cc06f024a060c22f427382d2043c13b8d9282d301bc0b48183021e04940218591115e359c46d97791b1a2ffc184832b063235f46b98d9915060a746b7416980de049402185870b06576c2c8410f82d2043c0f9c27303e6361c03781251cbe117c0c282751de507ce139806f024a060c22f8e5e824b09cc0b48125097e3cba092cb2f02d204946c1810f821e079a092cb2f00de09ec01a81251e86396414c872d1dde0c947a481f32dc10a6613d869300e504965978e59165e01bcbc48f3903e604947a441f380de060c2c38583108a23ac2a54125853a556475b830906560c6473d8f0e80df05a40378a5d00de05a413d8125014e0a640e9851703e50a660b480a704f63de428b834d03e73adc72c82991e1d049613d81250a2e09ec28a836d1e720d140f9436d82d2013413d85151ec23ce40f9ced308d615a2092c12502d2074c00d8c1e824b09cc47d827a80df09ec0378515024a13a409282731c365e6c03784d91cf104960f985850b0e160c68481251a2107ce2c485871a6201bc2c4858509b6366a092c50500df09cc0b4806f1c3623740f3806f1c46398c6b181251c5a11740c582771c1504960378d631cc6388c22e81250316382a0f3c48900d65542092c27b0b0a161c7d188af259a236c27f8125023a380c24d835906da17da039c5e300e501be0b4811500dd01ce2ff8eec80df004c13d81e70bc61194039818b03e605a402682730b0a161c2c19501115e22d444988db11d223f42a4870f08ee3d5c2ff848700de18cc46a8c870ada138c688447784e605a42c485850b0e13fc27e800f023a16ac34b84a708ee3bcc77b806f11a911de0b4827b0b0a160c1a5963126ea06bc3af857b1311079e0f981e71f02540445788db024a2e3c76e407383e6079c13988dd093a01cc7af8f81091211da039c49d03ce07cc46e849300e512760f381f311ba09cc6c98d87090e01ce022827302d212746c98d8700de2354039406f803e01ba24ec27328be01ac23b8f5680e7362c2eb8d9880df01cc03780cc88ef004c0b4804d25ba09cc0b485890b0a161c25d9501115e224c46d84ff001e047424f802f00d63d4a236c119247d11960f9845f8b0e160caed950088bb161c2c1845d0a9507ce2c385831cd6117c6b3803908ba152c0c581f310ae39f445a844888bb16142c388e511d2236c45a84fd0b424b8a0f3c1e708ba117e1398169021e397c244881e88bb147c0f38169009a33b413981690b0e160c08780910912540445a88e904ea15243908ef283cf09ec0f38d8d1ace540445788db024a2d046b941e78ba6161c2c1803925c622bc45a88db11d2152c0c581e703e709ec2c285871cd6393c27f8125023a391c63388c10935079e2e9803925c622c43fb88b511fa22bc46d8169016e1e5c2c281e703e61e3c2c3858327ea0c2422e84ff09fa003408e85a52b3a5ce4b188619035e4bf42bc82a71e3511760b48df31e2a0a9c7c34273896209cc22e845f0bba223445784651b1a3e8c7c04465918e117c22e8e6304e6177444688af25c6) (q (ReplayFast.packedGroup 6 0x17ee6428cb68ad33b7cb4a438399220e2c5b9424d8f9a1efc9f1407180e21b5c3e7838704974d7439940718bf60e1c03884092e8650bc75489b7018a5aaa038c5fb2b6e0e1c03893492e42092a038c5fb2b6e0e1c4d9824d0ea2101ca178ea900e24abc1c1936f2f7109361c3969f2b6e1ae45d185fb2e42368ca57845b09fa15a43e692b90c3222a445382d711ae34fc12692088c330e1cadb85fb2e4252bc27582da86e3123c1b8425d84ba29822fdc3870f5e30ca2fbcc07163e30122eec191050221a22ebcf0b2669174e3c99704841f1ef42e98947041e1c8c4ac87950d09174e3de892f12ae1a1a2d5c6d713ca5d222d4c0d718dd16862e88c288b3b1c5c02083310c7e508c42185a5125254b22a4c45f2aae354a296c0bd16210e06296846484e312e426b41e789be0b6484a81e704c3045414f41e784ee045408485fb05b21eb416a82611e22137c98086df03cd098616a82d909be598a0f3d4d12862292c654416998b2196462a4071819603141c0402180420eac038402180421682038c69105ae1a4c2ce86d7097e079c3ea8d5304d60ea44e689ab0db65c6c2a48168804300841388070804309d425f81e709d61a4c2ce8691004226ac25d82d900260982010c7d505b2029c16b97bf156621acaa8885500421bfc2c281348b4301c4aa1459d897e12ec34986910bd20b5c3ea872f2f2e1bec053886b0a321abc6a642619fba28aa038c6930d221a5425d82d905ae1cd45e986df0026007c010807104ba01b41308557142628ac6b6864b1fb90e061c0802e89171f1c637447588be4cb20f3c4eb09ba182c0f39543091616a20f3c4eb09ba182c25f87d505b2004c2ce85a10dae21e41d582d70d22354c4e686db2e36079c20981d10396152406580c508ea28922cec4eb09ba16722d4d5b12eca550a2d0c72d0916550a2cec693137d164690083ac8b135aac0ae83490a3914267e28fb1054e3eea23ac60708ea1424017458780ca135a281cc130a062ba22c2d4a905be517c03280cc8b07061476a456d806e5b8a2a4c2d90026103443892c889a7010426944e194222be457d85711601134e31f8845104620fc46d83311efa4b3c2b992d2896b52a402395512a7e042c48f44af864a29d21bcc4af18590dc6246827c860734f48ad8269814e51b212fc33f1bc2526a077c11501dd053e8a1916081df0cfc36b83ad01de046c0848de081df0a7c072c6ad04821dec3be83432ace09a436b814f04be03bc1d6827706de044418184510a2e5d1c20582fb01ca046c6ea4303892a180c18140ef84be0d0c370877d0d5a0904077971b2d3215246e1425f829e1b5c370826906861df41ec83712e365a6420383bd096a097c269845f0e160de2269c4b50dc21ab4120854886f309043d6870906f23bd4aa182db291e593c0fd80eb0b364acc307907b174621ec4b9818b09fa34fc331939f060112d6276826886e314441b892d101de1b5c3be822f08b50dc635683430ada03ba0a7c34304d20464077971b2d320bec1de86e104be03c43be877b0d5a053c294845f06f2023453d414f8232090413a82db04da0234047809d1a8e19b4a4b814f096a04d2181c119092a046c08484e101365bc410942698ef64814356834306e20c0c01094552ace1df43bd971b01de0b645fb83ad0b0a0b54134437189a6117c1bc837b06e21ab41a195670b06161c077458389a61ab41a1845f06f20dec1b895670b06161e16c8bf70b0b041c13e458389a6117c1a19699077a0dc412f93dd20f5134e37085830d5a090426945838efa160c11794ae8b070d0c356877d0ef63dc4301870b08be0904ab386e113762d8c33986c502360b6a20ad64f082915b6181811b0212367a2a4c9bb0a91134e4c6854886032c6c5868397160d03be1a180ef01e2102a077c34306020bec36b83ad06020bec077877d0ef6008434984d3091e57d2269c27d05ae09a2077c301077a179c12f82410032004425c894528c21ed407784148603179c356824109a64144356834306060ef42f382410601134e356834306060ef42f382410cda0c0622f84b91de90b3650e911284bf097c356834301e22fb418182cd077a0b6c3be877b143a09045e589bb0976193a166c25f0efa0904166845f10aa19bc5e542cd81e2097c5f682410d5a0d0c18183bd0976160a12fc6ad068603c45f6830481e303c425d825f080e03c49a186ad08120c14013830118ce5ef43be877b24e207ec269845f0d660de416982db2a8613acafa40f184be1ab42048407060a0c0401080270efa1dec16683710d66308c078856d0dc2244a2b6c6ad04824ed2078c2cf01e10b36356825f0812101c180830502da0084013856d1ada161422f8383059a03c6bd784dd01e1161612f84070d5a10241828027060205b42b68d6d0af609042c1c6e11de915ee163828e8adb097c3568409080e0c14180816d004e1df43bd86d7048213042f3856d128a0de477a95f5051e0b5c505827c8adb1ab4120845f070619b4441425f8dc215b43e8897904be5c7c71e425f8ada1f444bc8c672f860904a17930b12161b5cadb89d925ca097c27597528adb1b5c356942f0ada07741a292d518ce14540ad89eb25a2160c75481dd02b627ac2c192ad133e50bc120826b04ea09dc2bd89eb2b6e0b6c14485cb08de52ba2c1d2391ab915ee12091670c1a) (ReplayFast.packedGroup 6 0x1c3c39a90490a22175482290470972412c8218555094a23243fb94fb08da4102000c869008200f453385dd254e000438784850922410439a90490be2175430d891b111a118c2938511208921b6782841281d3004c07484f690d7419401d90e090d309d49534859a1b600ec82f4733a1be00ec8314671a0b600ec86b45dda912416401d90d48b6717c4a19453f90ca22542ee447ba0260a9c48b900f0a7e12fc23d453f8612006480083191be60ae223dd36b2021108e3db93350fd61cca1b5c70113b5042e00f801502160434a9f891e829b00e42ec89e88123032c02940898f82256cbe640698b664dd2033c275023209e403387350a2e04fc27d8185091e012c044809100d2144425e8b471ce657d4b4391d7097e07741b5883903762c1a044c67104f2019c39a8511266a12e42b28517091e12fc0ee813f09f61b5c5a384f72b625d94380826d030a1444afa8b152d0e475a033c48f08f6012c0a685170a2609e470b801b003e019c035806900ca02245a7853f0b0a108a29fc15d056a4aaca579377045a1e744aa8f8e8847022413c814d0a2e385c430836a829b012c0a6848508d9053625f81dd009619c413c84230bce1444225814d09f62f7cbdd853f2729053600d8b4f003e053229fc72109f606142258b7e88f70464ae1414d803614fc23d85371bda07e43d2942f2b0a05341a74671891e12e4338827109be570a338c67b0ce2046416d45ef80364d5405381c7039a357401789d7058e07c2211c3571c2e1cd491143b1adf226aa1d1cb4d0c7d0dae13c90af212e415c2ea836b0a2e144427d8423215a0614748436ba15e425c39090b30e6a3c8485785d1212e1aec6bc830920ae0d4416e88591f76062c2738037076253641038845108621041d185ef00b2201444887f7010a0e7cbb8822506d653a49d84859861242bc82b909717fe42a435d83571af209b483785f309321a6428990ac8fdf1fbcb23483989f65a8c192830f22dd20d6ac58587218a46c22c3c2a7242909c6035858681d303a413848299a46346c5f3932f1a3d207e7cb95988ec706146e445a183061682271c76309c51fd602284488fdf22e44038c808fcb260c7d147dd80ae016424f47b5af964c3a3d7c0271dca0c12324c6310c911e662ed92588f2f2e7427b478f8392073c1094781897212523b7c04528d11d4e02180412a5d1d1e13a8bc68e6316e42d895128e5f4c9c4bd472da7fa2ca427a8ba08e3b2a3c0ee47098f8e1f046a7439187223004870829b22091bee3e98f048d9b1414a5746c7a6ba1042362c32b065a0eda083cedf009601ac4f8810709791b0e60d97048d670c9c75746af92f6180c24a46a7a7ce14c4979468783f617ee16d826f141d0e4e1c985fa8d0b440486e829d2275030e06180a70146036a339cbed10a629ea337d65913a119b656e8a9f0a8e2b7a32dc2032d1918ce29d853702e6321a2c7cbab16564e645b044d38e8e1ba209fc13f09a612fc82a44d3897e196c15c8041027e123c08c8279214a3554850909f09a611d425c909d0c6620fc1238d3d20f60c6484595f50b1d18ce2aa86328cb70ae4020813f04f2144423a85df0662196c3368843125212fc850876b1d0e1b0a336c3310082389232dc511214a49944a488410fee52c4a7d91ab24b504fe15c865b0a2211d409f827905521674932413fa30e196c288847523061dac25c917f013202dc55d865b0a2211d415c803b04f23be439a84b922fe10cc247826d228a08dc8c2804b2a5201545bf88591a462f9c3ee80112ed604fc621465b8572196c25c804b091e00ec136952900aa19b4219863701320aa48c09183228a0484ab982370fc919b6154917e8cb70ae492f812104da474413c92650076498425c81bb24ba15543d4881d11f2246c0a48579230e151c4da463391262d5476085250a4e130cadc909a88eb11d48c4462f822a029230ed50b108a00344d14475897e429c154926685730ae481d90d10552448215cc4750572124c136862e857312fc88b912121a2045430e8633053a43ec33682b88c3b13ac23ac61d223e12fc89090d1054e445423a82791fa1187625f91172242148c30e870f0e3a1c4c32d861122421a0433f865321a212fc88b91210bb2110408a88af259a10bc7038235054e0a749b5890f222a43ec184801922121a8c171846b10da19b4874967704a2017c160465b8bb2110445989270976446c31b865b0ebe434414e908521f643a4414851f2b09187625f91170c3a008489085d9088222c43fb811521a226d4874829d21f619b616282da8c3b448486884bf222e44742ec844111621fdc4da90e90976446c08a8aed1c0e0a7487d826d014e0b147e88c1510d63e845bf80d51a2a18742f685ef030e05f434185968c9715749c042b9a1a2540445792cd223e3f44874929d057255aa319cfd1087e11d415391148c5f122488c848f222e4484874911f00c6434223ac47522420aa4317903a88eb1a4c23a90fb053a448223ac5e32242445c2f0803904de43a422482a9115e22e481d888d259a211c053835d048e580c18488bd00e611d488c86a7241e4baa317d0d1222e4dac14e90fb065e199c1848019877a35d40538f650b8215ec18295671b6e00640b6811112d50f5601f8039008a3ec20a6c5c1040208244a9814d051a0f5230cc7cd0fe90e4e5a2839b0725)))) (q (q (ReplayFast.packedGroup 6 0x11b416a81e7165222f439d85d729062d72236cba116da1f2c4d68aa908da5cc459488a70d9624c4aeb8ba489eb533465443b38c8a1302117c7c12572229c49884f50766198c592416d975213d4596412582da08bc6d3812501e61a1ca61422f803609dc31287250e521e8a092ca6104ee006c312826f0c621c9439485e30dbe08bc612812503ce027a117c6df14c209bc318872914c608bc04f4a639b4e09dc2f18b992d7e08049958d0c94c309dc31287250e5229820b6c6250e4a1ca413b816d14c3456c69e9607084505b6312826f0c621c9413b85e314c22e64b5f8c25040205b46d3932b0dbe1562530cba10c1e298436b8ba516da270c53189a91551298e312801b12fa369c064829e94c32e843078a6105aa2db44e1966d16521b643328c831d662e92530cba10e4a09dc3078aa914c253445d24a6193522db252ed7612ba5292e34e847a944b1cc43a688bc9427004ca8e840b05920a2409246f18de221d2462c3451b611b2e365852911892846889951c90eb297c43a8e128a1b3a1428696f2940325cc69741fd9fee408c0fe90048b4f5b8442288050b4e56248ef49fba8f613ea4fcd17926d6490a4f6c8e71865275e33189d693cb035c4edc663260a4f0a3a9c75321a927667ea83192009275e3e1868c88f73f9423d8fb88f3317843cc49bf81ea070229fc53f1141132e26584570f011e2e3c587930d19171e2e396910aaa503a4dbc5572aa126ae34793c70815268e4668102933b2d945f88b5a931b17cca194829880620a24c4cbcf17d2503c5f0498397621d4493444838bca120c79b497bace213da4bcc6d720fa1b5c009862b0c4a333213dc6d70d26521c97442339b3a09cc119827b12be2f3a4b5ca0103ad09a6086826892c30ae47e48c81219522b627091a31fde22b487044e1a6d615b4270495b83be4b94a4b93f0893f38444a141b18362127a30ec5db03061874b704679919a4d5233ac6751e2219e451543618aea0d824abc21b0ae237f20f1c1e3267125562a38d1c924732541ab47058a5e0aa48444491abea517c71582ee8777046425e4305a36a248c864803d092209e4951804b077609d493394b104da47acb60830b05360c2425786b3242e04ac1de830505fe1c147549528924712fc248c27925464a3c24891b4877746d41dd827925450eee1dd928f0923011411e827524ce26742f9826d23d50eee13a9267023212f424894b125264a8c4a694fb1236248c446884707760edc13691eb128627e24a6c5db2df524be6ff8dfa924f347c1cd8cd8922b0b64778490f84ee5e1a485c6e50f0520a69a288cd0049199e37f93331ea90c463338829064e0c4247dc511157123e65c98659172d23c6b1f8ba691d70edc0c0903091d3129c495458f8b1e2e9a472c2b7004626ec22f48e1816e31ba0a0c141086d171e98988f1277d029602785c7014a0f5a46fc3d71b024cfa46ecb3d160e15d45a148cd84d609d408a81d30036071c0e6804d02ba2374a66859b0fb21e7c16d8527119923760ae811504ee074c00d81c7039a237c16d88dd2c9e238246fc021075a074c00d84eb11be59e2466c3ad12ce2332470c8d511bf031460f48dd809a12ec05385ef058e580c04d84d711ab13dc25f8494919b281410947e78be61f9ca1948cba10e0eb2096c027025901be54a806f053a0aa484148c98452089c56f48c789a21302460c5c1234a191245fcea9136d22ce1ec94992f8921ce5fb80688163008c4fd95c701622862384d0bd2fc642e22c3c5872dad19261d486488bbb05ccb3e419b8402066a060c1f90181149e00b85268b7f299c2ee403b8b7e00ea2bdc7cb0e1102ae055857a90e30394771456d808a15b2314c1f717a90f1e10183c68a0f07e428341a799525d8a014c029034d07567c581d4833706740cd40c184120302311c6290c450f1e0fb83c690d708fc6e2486985e20df2188c3110652433a414c3b705ce0c3c333466990522bb2018c6690d6600c4833482fa8225c121b0c82f28ca07ac1b0890490b302f49d08857a722318a131c17504c520de33288368e671964107421d880208742ba865904ce1e4cbdb46fd8dda1192350c3f5017a0aca34ec183057119c67228ffc8c4309f403c92ee8c2f21ec83d81810721171e053965c8a13142498d82a9054a407a293c027014e29ea27fc0d526725394409878d277113868f09287204e563c9628bc0872f524c5d5839716850e36192831f07191296194832721c1121602382691b1248442f7446d81aa08943e5973109ea228430788650b8e09f20f1c665102620644328935262a1a3412481e287ab5714a498b3f072e2e9a132d2b9276256ca083cb1b072a2f62037d0c30536484a01dc5af0b72099447340318622414a002c6fd0c425382001c3d51c023fa401990588003299c2ee92a7091e00044348a670bba4a9c03c800500061c3c23693350e6a1ccc28886d710b200c401d90611aaa21ac25c856520ba155425288d1119a23243f888570fee356c28084ff20a6169434e86a10a4a149c1208671023209b4083806b2b72379c82784db0f7221cc30b84e12f8e01ba018c00110d600042368a670bba4a9c434873521ba40cc018851110b2001425c90d90c6e1554ab988cd10ae13fc08c8527247e19c2236c279254d00069538279000221a4020803d14ce177495380030062) (q (ReplayFast.packedGroup 6 0x22400d85e300d2189c0cd89690c020c820cdc069091a022413c81250d2601cc641819b03850c86a8e81b500d21234044801b04f20494349807304de09dc5e280e728761454372942f0a6e489c27e895107e2066c69e41c3836a0494034848d04f21a4c039826f04ee070a107c1b500d21234044801b04f2049434980730bc609bc13b820e838714540e1420f8a2a06e40e1c47b22f645148be91810072127a0dac27704f206d423d82b9006a060c034848d024a1a4c039826f22f6461c8a585d9285506d6034848d011209e4092869300e609bc13b819b036a3fa486a914b0642527c0de919e836b28b40da8fc91fde0c842ec857d037a3faa0dac76f145a06d445c92e30bb22f0487088030642208431d91ac836b1dbc5168825100e54dc4b0832129e2052a0cdd18b231a465c5108fe682db19945274069824a05b464e819b036a049434985e32a2617f4044827904de09dca4b837f17322f7c16e81f9280a01a44628f6d07da24bc0c3c99d170105b60cd81b5024a1a4c2f195130bfa022413c826f04ee11ec0c3837f173207e4a028069118a0c247b6816d05720f7c01a924f0c3a45e20dac089024a1a4c03995b7045a01a40ae96ab2f865ed425f84a329be04d20c3c1c304ee09e423d819b024a1a4c35d860f036a061c1078d1f19b6261433183c589b6340a107c27704f211ec0c381250d2601cc39880890036178c35d860f0a8a083c66985151bd9083e43a86f10f2a261464d41c384f2049435d860f02da06d65b28b7f1692333c378419b824a178ca8985fd0e62022400d82790d2601cc35d860f1f9a59e4a5796951bda1454be1966d033605b40e18b7e833759e464e4089824a1a4c03985e304de09dc30783d9011206d470c87312a2658a45fb819b0bfa1f6c1a687b71f9a52bcb4a8e5d03f208243978025078a59b44dc82d30d0a1cb40c291f8836b13b413b81250d2609bc1079497091a022435d860f0d7213cc0da84d9096633bc65386f11a9112ce35c84b309c22bc44c244e189662614aec879510ea34ba259ccdf16da33c4645968513ae5324a5c41b58c1e0494349808907b206d49fe866d09c213644ae852a836b183c09286930112123413b826f041e525c27986b900261aec2ca84e1082e4de44548afd036a151c3788b52836b2064092869300e620cc26c827704f211ec1379497091a34cc6558ba701ae318c0b2818303ea02dc15c81b5098214544c88bfb0a7212cc52b45958c1e04943498089091a09dc137820f292e13cc35c86bb0b2a19b44e489850f2a21d426c8af28b2b09dc13c860f024a1a4c044848d04de083ca4b84f308f61ae435d84d90b2a02dc504951d0a5626143ca865d10ea149c5c589390d3916562ca827704f2183c092869301121234137820f292e13cc23d86b907b201cc35d84d90982125c4f2852b26f22a344c288a50f2a221443a8b8b194605f41b48833024a1a4c03982770bc6189c5279357152114ae5b3854719c113ce47b810115ae1f2426c893f01ae28249d389da89c32dbc67a854719dd083e107808907b21a4c092860f043713f469f87cb09da136435c93b1114e24c4346866312e62e1c1cd8d2e841f02241ec81250d261aec30784fd1a7e1f2cae788a5114e251c498868d0f2a198c39184d914010226044834d09d2066e349812510e50226274819b04ee178c092869304de083ca4b827900e61aec70c873117ee397464e816d0111066e2f181250d2609bc10780732b6e08b42748e190e62544cb1480691bda3c1c2018511041207540cd972a841f04942f1821b091a1a4c5fb845504ee09bc43897a909e2386425f83d904f201cc2368a03041d086e09285e30436595409285e310e21a4c5fb877d2b6e13cc313859b0816284c00993108437086c201840509d213c409285e304ee1a4c70c826f10e21cc447383d9041f0f8413c8693024a1aec3078c9d02da083c5be446d8402080c95b421b824a178c438869304de09dc0cd80132a3a086c5fb877d0ef61b4c4c897a918162304294864e843710442f1819b2a3a0c2436a852909d20494349826f00e6547415b827904ee1cc4492809114f6047410d936b08da496474684e088db5b6c14e85db0ec643fa10dca2d2c4e22b20cdc2790d2604942f1811509e6014ca898bf70822066c501420f88da086c7ae820f16e1086e10d865916e5083e7ae820f16e511b63ca879308da21d43998b7288db2eac5b888f12d39086e47888f90dde21d20e1c6f1169106e66d8958513d902265878b7d16f22d945c0821b0112441c2dd81c281133e6c5bc8b65170206e40dd8088845f1d3ca2541258d261ca4092801304ee1c9431287a3045e18c4a8e85fb0eaa07ec786416d84ee292a092c12504f209dc36f822f02da09846f9842390f6062c83d422f8c4a1c943948277047e369c3d1416d824a189413c863104ee04540f387eb0c2d0496318872504ee183c092842305aa2df411794d10b2659b4641852b151a11b40b6452b96e60874586422f8c620494211860f05aa2df436b822f16e62664590939916b23c2c0f388bc845f1b5c114822f02da0fbc295422f845208ac26f80c9045e13d61ec9345269d108e09286310b2613dc211951c88db087458244238c4a1c9439482770eaa19ec21141258c62049427a8ba1135a0f6431282790e4a09dc2f1860f16da) (ReplayFast.packedGroup 6 0x1fe31283cb144a309a015c4f100fe116c00a800f070e020404283cb25361f3c4c3802b0b9227540d3950522c902160408455002a046c084800f070e13c408c8085082649a44258323125e237493f408581021154312826f002a042427684df0bca003c1c384b909e2046404280990cde5afc7898e8505e20d041f6927f1396407a04cc4f1001e13b403f80812cda183c16c820d0422390c45389312bae571a042c00f09da0b643b480b081030054007838700e24b0c0408241239610f2040c119097e13b426f807f2f56046c1379249001e01c422a85e5070e12e4236974715820574a798d47077a5afa03fc07f09da003c48794f280ff179427681e7001e0e1c25c84df04de525c00a807f0c4a1bfcb0f92c30a263ca4327961b06a501fe08d8109001e0e1c08c84ed09be12fc137949705aa115430784b905b2386424185f7127e0404344892b10ca509cb69827f07260984b84840508da084a007c00f0e1e12fc25c84df09da13c408c8081073e120c2fe807f001202142898633295d021693090a5057206ec2b482d080ff09dc03f4081801e1c3c25f84b909da13c408c80810a2e01fc2889753069216242424081801e046400494b0801f12fc25c8119010201fc27682770a2e12fc26f84f102320b64079800f20ca412c6aa8fc503062df45ba8b7f16f62d94928971d2e4e29b2007c4bf0a2e04649538277097203cc007902f1fde39447ed902b053602647ff80bf0212046c408825f108a5594805400f897e13b428b8119254e09dc25c84df01e6003c89e90e10baa06a489b80850c162104a4a90f6810b13b428b829b220a12fc26f8949054a0c2427d95e502360b543be91ec801f0214005800f01324a540dd89c0810b03cc0c180851002203405f81af27b60d2420986d716fd01fe28b80f32026497485292610572026401981bb017e203c40588210ffe160ca20807e810304640049013097e4294019926709be13b407984d324ca461c2ef829b23fa138492d805d010224743fe8d3d06120c6c137888d244247444a18a8324bd138625f84df09da5eac64385ff2cb60b540b9811b1aca34f2269c0330ba24f840d491d10c16496a259d3671a821b22258c4fb0306142224fc6df0e391216a2182d087e34e2429b92d10a721c1c100898e87bf1ba4269874480ef130403b937c821b0434242439f8bca544a17fc44b137102ae09591a9077a073c0558de105fd0c8610893fd0ade2de42a18d06860331b45a141478306051a125c0e52bdd086e1a389a2841f1c6c0c5839e83fb1c4438a87190961043e0c1854b021e23b20f1cd3d0e4220d20e1c6950fb506e616c81b59a3e151c5be419b9362461a092c325061a4442083c7cf049502261648dba80ef19345074073a9b60c041cc810680d3047c21b401581120c2413b81250d2609bc03b9497025a0054034848d0c1e13a49b584f301120c2403b8525002a01a42468279024a1a4c039826f04ee11ec3cc91cf24a600dc3b3824681130494349807300d201dc044883326ea09dc137949718661c0c246942f0a6e14f428a82012f864d4c5d8883913f101de096801500d212340448279024a1a4c039826f00ee066c27e8d3f017606d418486e50372489c0e1803726d6169c641930c83871f2c9e541b986120054034848d04f20494349807304de183c0dc818503164e349b581fd068a3f520dcc01500d2123413c81250d2601cc13782770c1e11ec3cc95d900fa091c9b5883f239e555492941b5824a04b40cd80bb0d2613f403b801500d21234044827900e609bc13b860f12a206d4a49847b03060ae47bc943b1a7906d669f84fd0f96489c1f8930d0bb64f2c10d8e410876490a03bc077033713a40344077825a1a4c16d8125025a02ec3498d3f09fa06bc044807304de09dc15b819b016e12ec03b8951036a0fbc0389245239a3d1c527407780d2189c0658089003609e4092869300e6178c137827702ba1b541a793cf2f8637c44c881370a1e01dc28641b5824a1a4c69f812d0176183c27e89a900d2123404482770bc64cb428a8951072e36c41f787ba833702240dc81dc825b13b4034401580d213b40da8515025a005c00a81b50bc60494349819b0112006c0398ded0a6e070ca1795848387006c77e412d836a09dc2f181250d2609bc0cd949725aa070c0348089003601cc28a812d1e4e2d3c0b096a11421066e03484e9024a01a40da81c30c1e09dc3498279091a066c1078115016e178c13784fd1a7e02ec31381e3164e040ca1d86d52225078e3e580d503c5083e27484fd1a7e1f2c27684d9098202ec24b89e511e6501a0e1c19b036a01a40448279024a1a4c039826f04ee183c274820f0642070c0ad811b206d0c8610781b500d21234092869300e609bc13b8525064245ec8a2918722fa163482a432184ee049413794970641083e3078277024a1a4c137807300d206d40cd84e9022a070c2929497041e0c860ae8c32841f01a42468279024a1a4c039826f04ee11ec8bd9145230e45f401c92eb25ce11220e1c6b9017613f469f815d292645148be89852bb205b20cdc1b50336070cadb815d041d070e092808900d206d40cd84ed2a3a006c13c869300e609dc0dc804d0a2a03145a797c109fa03ac4e8815d186657244a841b98112006c09285e304de09dc69e807102ba06e20cdc06909da))) (q (ReplayFast.packedGroup 6 0x3ca0eac2d909da33620dfc65909da067416a80851b3a3cec60b8cdd0a8e2a34691860f10cd067627884ed1bbe0b6427884df05aa02146108d4b17ea34b4677931305ca22a44508ccb11ae21949f49427092e0a8cbea868f1a8503ce1fb93fd0aea2f92042c085023206741a48008810b038c038808501e613b479d40f381e6067608a96aa81e70454007811908060b545598422810b038c042811902ba3a32042c11501c601c411581d5033a02140d481bf05aa03ca042c0e300e2045411581e5010a100ca5041e581c601c427882d917422e945b681bf05aa0fdc594882f0cca25940f2932312561cec43293d32e89021616c934f27fa0b540428b6e83ab038c0388115045613d40d481bf05aa03cc14793fd24262c841408b58837f13c416c8ba1174a2db45ae82d5287e2ca20d4c403268903ce08a80e300e20b640798ba90ade2e6c0ae94be81e708ac0718071022a13d40798b2116e64e642de8b5881e708a42728a6d09be2c92071c0e3022a41ea071c2d5022a003cb5640b587ba554a058c0e3016901fe32c8ce2801f01fc25f8119001e006c05880090a2e0d24079971d2bc902c600a8008801f01fc13b80b1023212fc0078fc1037e03cc276807f070e13c4b8e81a90306090482341a997022c3c5b2899716f5003e0df80b101e61c3c229807f001e12fc25c81a904ee144436f86d703aa1a3c616881f07ca103c2f590ab215e423485684330c6e173c11d86a52871075627684f1137106fe03f811903ce01fc08c8009097e08ac07986df04bd02c603f811903ce02c40df80f309da01fc1c384bf09e23b7c5ca81dd1aa20f640d486bb04ee1cac36b9321041a08444af899a816301fc0df822b097e516c079800f09da13c40588241172a354413086df0b125dac28782110b820aa4151876b03aa45aa130c4bf037e090411580f30352097e36b896a848301fc08c81e6816301fc08c80b103cf145c00440b181e601fc08c81bf097e3b7c05896a6837f03cc22a84ed00fe12fc25c84df09e204640d4851704ee1c9c39585110dbe1b5c0f381bf26425eccb0f938b2e12180c47d9557162a260c25841bfaeba26e40df81bb0d1e2f220f3c0f303521b5c36f851100fe1cac39384ed04ee1aec22a8387001e12fc25c84df09e209040f3820d2eba105c3e083f92bda265c45088a3127a1ddc3c887930311090607981a90dae1b7c288807f0e561c9c276827708aa003c25f84b909be13c410881e7a6425eccb0f97090c06555c4c182a9232506a63d8807e81e701fc0d484ed001e12fc278811901e62454ba983090b120024168851706921b947eb8d9d0cae12c41e4925109f506a608c80b18a22002203fc07f0972137c27684f105b202c4b2c8d372cf20834aa382110352079c4cb85432eba33ec685895f1392341c3079335278d079e27684f109be02c469b96592cf2551c108800f05b2196468c41a989da13c426f80b11a6e5964b3c95470422003c16c81a90cb22e820d4c4ed09e201fc26f80b11a6e0834b2c96792a8e08443e08417001e0b6416a895f26f21d9445488a111ae2df45ba8b7716465cec1c093ee8313129c2328cbd0e821a3c5c840b180fe12fc26f84ed09e241ec13f82d5016204b616c8b7b19ae304c68c8cff28f20cd2058c2d500fe003c25f84ed023202c43af812d0a2e0ae47dc81831e7504b627684f100fe003c32c89150ebe0b5425f907b097248ec3b68735258618a4270856b025a144cbd98321041904b6ba38c948163046425f807f20f6003c27680b10a2e0ae47dc8d3d023604b40c186291dce09f46af877d1e7502c608d8109097e01fc83d827f047e046400784b909be13b42788d3d07b235943148ee70ad602c41e5935d295e24547e695cf114221940d4818908e906a6ae788a7126208a425f860f0c6626144e48a8d0f1613e428981d7175e158460c418984fa2c2412487170d020afc60a40b1897e01fc83d8d3d1dce18a411f811909be13b427882d9042211542298ac112a605cc1de828d2582141c2e580b10fb6282c33e827c8163189439a407f80fe13b416c95c70162005403f82d50c1e0624961974909da003c32c96b88313003c26f84ed09e20b642fb893f020223dc33280e10f921a34495886505820a845468fcc816301fc2768c9d023201fc26f84ed09e209f43058b472a624c0a03fc4ed0352079c16a80b10e023aa4b1585e500fe189430784df1a6e12e422a8e8508aa13b4278820d048205fc0c4839509be13b427882d904be314c72a959484bf150c6858d072e76574a120c4ed09e2084410684df05b256345bd8b7d16f215bc52e41a981621c04b1584ed001e0464bc08ea90e6a145c22a8b4718e632a4934892f1e7502c627684f10133137c058402b9a062c4c668400f89be13b4278800f070e026401580b109e2137c27682d9113624fc08086632dda3f32015c099001e0e1c26f84ed09e200ac0ae80bf986602c6b2c96788057003c1c3802b0162046425f82d5296201c404c82d91d1a35442c740b1801e08ac04c802b070e13b427881190a220b5413e83f108b50266015800f070e12fc27687350a2e026424f84ed001e0e1c01587350a2e046426f80991d1a4cd425c84f10dbe1444a7985652cb23dc458a929118d64a6204cc3872df24cd4750898b29e502165908b7327322d62040c4e50d85) (q (ReplayFast.packedGroup 6 0x45dc05794ff12f500ae64e8257070e09f41c38c9d005605ec12b82b70456079cb3980651eda0a540dc41e785aa52a20bdc25705e60b5413e82df0092540c43482bb0f5a523ca548294805732741c3825705aa370415b822b0b7216c40bd827d00f20b7ca9985852ce60df44348341068a59c429a830b005620d4717871919b6046c576417b856e08acb39806502f61d3448541b9870e32740dc806502f61b94b0441b984ae0bcc16a827d28be0124bc78ea8830f0e1c64e82b7015e008c6e082570e6209e400a829506a20d5c6b882f50b9a179414f8187009a1e944e3417b993a095c1c380651eda0adc05782d51b820754717817b03ce2dfc5b28aa116fa2d6cb13822513521d0c38c969c82f7075449391071c5e0e1c64e8f6d03ce196427d818102f600ac33d964f2ce20a549a185b9203e09c423e417b82f62a24b59417b8cc6336c6698caf2e7e1bbc4744065870e327412b82b7015e0b540ea835907b206e411d827d097a570c25a8ea904ba019437587ad05e20d0ca4793432ce200447898a031296063c71781fd124e05ec8838659076e44dc87b91391c6244ec8ce84c509c507f65b28aa116fa2dd4b138a8882f70754493817b0cb20c1411f8cdb19a232bc6598663083207f211fd6b3139e3eb211dc257056e008c39885e511ce307417a41b9856e02bc01181b9056e008c1c38c9d04ae588c16a827d096a08ec1788343047208fcbeb95fb0a5108fe3d6948f0406280c363423b84ae0dfc1be8f1f0f5a080410486e70dca280ca478f1711cd06e61c38c9d0e6209e400a835305e20a541a982f1037207e411686c72a0506e612b82f30372540c3ce87a50f5a5f3ca4782030122578c8af41b9840208244b383770f4e58b4048915e815f0e1c64e802327ba588c16a8dc104ae007ca5480af0f5a1e9ca9c85292a060dfc2e6820104fa0b2400a85e5030e0d04b16915f018a280a0c3cc9d06b20e1c0a791ff0f063f8401c81e71c8227a412740af993a095c1c382d52952039c8bb801705e65f3c05781f9037209f42f28924815f327412b838705aa52a48bb801705e65f3c29380e71b82291411d8c9d070e0dfc0c380af295209f400a823f14063c4a11fc0111249061e16e80af29520d04a5094050a122f7c0c5818684771e743d2837b15ea09f42f1835306a205743bf8410845735ac64e83871b82529a0f3c3d91eda41fa0f2c0d50f1a19ac6688db517b9075627794af09ba32741c38d36837f5b6468d8cbf15da30545f3947701aa14fa0dcc2572cbd067616c8d0315da348c66d811b844a514c9d692ee8233035406b8c0c822b0d441a9935f082104261798ffb28b903ce5688acd0ade2b2a077d69d0f265c1466340e390720ba415c832b062a45b2064c5df074502fe2ef894c810b06440fa400f86de526a004c0bf0232002405f84df09da003c04284f101de164436b800e817f003c07184df09da02142789547017d0306260951920f50206260893720f5003e060800f09be13b41c3808509e2083469b94f2801f003c278808501820e5416c84ed02d2137c0ce400f810a13c416c84df001e2d0c4e28b3d167e2cdc1fb8a6c801f137c060808509e20b641c483ef001e30c44e18b5714d22d2a007c0810192137c27680c104560e1c00784f12cb226ccb3c8d370e023aa407983212fb606844ca40f389e22dea040c08524d213c4b3680c1021203cc26f8115010231ec1ca8ba4822b021427882d9148103ce08480f309e2021406084df09da0e1c1088d371d75042627684f119ae0b6466c81d505b207945eb40818cb20202060c00f022a130404280c10826045416a94908183137c27684f105b2030468c8cff0cc6335c68e86592e05030608a800f09da046c08484f103ce030450c8b652b02150cbed81a119a6295c10940c183ce08ec2b782d909be13b40df85430a8e08fc0dc8d130182342a11fd379114e24c4451893d0cb207bc54286890d76340c67e8cfb0c1e065a0dfc4df09da06fc16c8f3b16fa29b45ba423b801e0454260849704764de445488d709da137c68293e905aa305a11dc4ed19b9079e27681bf269633740df934b05b2137c27681e7044633645198cd083cf13b45b241bf8236045404283d9268a30d20ced72918a630f462a8a6d189904b61438c228183021437f946b0a0a0304a69840c8133151c5994085837e13c427689151f9a021416883f5276622a4484819d0dca1f2ca57966d001e026498e966f2a9e131c2a38b78813306fc27884ed013209fcb3982d509be04b20dfc3ab0132067411f86d9079502660ce80990db20eac9ae910a8133026408a84ed023206fc64e907a837f00241a4829e813313b40ce962d09e20e9404c89d5074d03ce278966d05b213b426f80f30cb2079a0cec115037e13c416c823b1a960214b368cef09be34b472188a110ca067413f942704bd067627880852cda06740df8bf904760b646a58bf519de390c454889f0b8e350c4508895174204641208ccb2982097e16a8c20848356d492391d50c2d08ee26f84ed09e202140df8bf9033a59b466b808189e20b5404041bf833a0214278966d037e079427684df03cf08ec0f383f714da2f7211dcd9d14da34120f3c57507f220ba0f2c4ed179e075610e8cdc837f0b6404281d4833b021416c819d037e07560ea81e509da34820f2c2d909da) (ReplayFast.packedGroup 6 0x8433f83a9070e076c13d869309ba075c0f38d1d030e2dea0f3d3791152079c46b93e9092e4f1c26083d10a22521a0edc27b0d260b5c66b8021062a2f3c161958128ea28dc10683a903b50836333820c85870b6456d822703ae1a4c26e8cd10cd6035466e93591206241c432881705864bbc124807906460eac13e432385b22b6c11384dd19a233749ac81d71206234c9f4849710ca509c06a87bf13a60c545e797290546504c9c18cd50e764f1a18ac2d915b60d8466e43078cd6109474e88a90492206431041d785ae0c1c33f82d718120fdc0eb84ef1825075e9fe806505ae075c608856f060f09ec60b41d780ca0b5c0eb8e57182d075e03282d905ae2af45238361175a2c8c2a181b9181d061e032802109ba0b5c27782211c86228443288a911ae206448483f70ebe291c0c393fd0a8653140eb8307181e06e460841d780ca0b6452381d703722b9a183c54300ca1a44010822101aa4aec03c818b036a092413582bd04fe41ea0dac06500421a4c26e82d709de09f41d581b528ea076e7108639081a5c520dac0650faa291c67e8d072da64fbcba686ff1976115c36d96a4830f235c1108c99182633fc0b2942727024fa4b69827f092e32f4037868f0aba34420bdc015146105e6a26840701e21d82032c179001225e40328ef082f3019468c81b51a2634842b795e119b101962788aeb02f201945f28cd92cd2136c68080d71b6901960c381791a3e33645be822100ca384c454881902f64bbc26d8d0082f705e468f8cd92b6e34845be80650442384c452887d115206d46898741045a59a420b818302fa136c68080d718de07d405b817b031e05740ed8c5507b21af44a782a9067105e6a6681b51a262df466c83151a4205e41838d00862b291c90290bf2e3906d60da818709b6340406b8323062a348466c973d06690c561a281b51186342c3a7893306290d160da88c31a160d14690874f240a0c521a2c3d9030e0c8c0da84db1a02035c66c83358f822464a724323836a230c68594cd062b347c2a28b7c836b336418a81b507ee34820dac31507b234643a7893303690c5668c83150646348425491412ae10c8e18a81871a32089c3e692b911522424a32921917c90c56ae6818682f32f9410b857303261f041fc9313001222a4575881901ae512497781790b850c1e11087c10ebe5cf495c88a917ca2424a3284db1a310bc600a827c85d70a9c15290ba85d3059437a84650d460d9a0a4d753075a33e4a57412180564f7201ad19705d64644174851709f604840338fe7030600d48c984bf20ae0f240a484b9103a1ea48c742e985d64644225801b2332464c3b0876b14a20ba42f284b9231e07842aa85eb185a345a174d19923261dac175844b0ec2464434c806d2e5e1afc691893b0e6a1fdc53582e885d70bac28984fa85d7019c7f3813b030614448cc91930ec21dac25f81dd07922c72174c26b228d0b96006843a80db01b405b883480db42bc03684bf24d905c649487e880db05c48ca928100da4daa150c18b07d5015641a838700aa05c63c3928082230d642c040cd830613ea02ad195021a407401b800926aa0b9494081cd038e015453791d9232a176c926806d048e033441f9229259a21bc1ad824f05d60adc1d79510819b161c004810d014e01346ae9355039a071c537827c80db161c053919506120a8402689a3249a0c341939229250635741e392d502e204449aa80cd01e24da4036836b2b090a861848587232a13eca28832506620f1c92692830d5a0a84a2b811085430c94926826b23b20cc49418309097e49b493e87f5115e4b3446d82e9056e12ec93a82a1203a016c129824f0b4a0d6428081df24f50ba6b0380a7139a0a4c16d8d5326de5612172c04d0bdd0b562f08dea854309d44fe924c853733a4071428f844e31e4977427189d601aa0ced17321220aa491e40c1a0920aa489e406b89de0b64a5480c1033a012416f945f0b0a01aca5794290a721e9428a92e903aa34f47158232833b030416c82d704da13bc03c819d051e09c41ec85f715ae23dc5818817114e51dc7e6428f85360b640ce84b501820b5ca5484ef188641ec14795190c52520448f95c309810a6e16c819d096a030416b826d09de0a6c83d9519027e130214dc30904e230ca0cec0c105b209b4afa84ef05360674184832f2d0e09c6a4b94ae833b03040ea829b05b213bcafa826d0182310c1ab86ad295e525c18380c109de52bc16c82d72bea52a4009807922b634f4b0195192ea2011c6d9908104e23f345a7851113f20fdc0ce895525510a6e06084ef069e038c62140c180421a4c16b84ef0b8a21e414d8b472606030214dc69310f21cd42e284ef168e145c981813e851b18d47fe8af707bd0a061a589a284c3004c73f93c70aad097e0869355119a09f212bc3432bdd09060c18c8c847f179c438423b858a54f20f3ca3516ea33fc2a389710372340a0ebd5df154106e60d08779267a07e49fc418780122baa0bdc0b701ea075c0c781f4815f002456d406583aa5a02015c0090046075416d40238056327412b82b704560e1cb398023030e05ec03287ad2335008e64e8257070e02bc15b822b2ce6008c1788f6d04ba3bf4032417b856e08ac1c38c9d00561cc4057967304ae0a540c3948f00ca082499d40af993a095c1c3802b05aa370415b81d5003e))))) (q (q (q (ReplayFast.packedGroup 6 0x6fe0048ade836b0024570419b80122b2a0c3c009154d004e004801282f749a400d412583063ec2064c3310191048e6ba86472415021620c8084820705ec2db40fd9cc204940cd40458a2e04fa010c06d00ce49bc8ed804515ee09d4927401b8a12048c00d81870612040a00dc1870612006c80f802101fa01b409189a3201e01c439080050cb2348a091c4bf202a03f40368fe70baa011497188af259a061c18484fb071a0cc418c900f2042400c28d8081026e048a0cac6590009061e7f384bf26d6405200dc4eb203e03f40368fe70baa002425d84bf2036405c80a9501115e22d496688fd030e0c2400d838d09f6403c19883192042400c091813717da40640d789a70aaa2d542a18578824703f4036800925b65a1c7fa83590be6048c128401b897e03f4004801b009a3f840538853183e12520c3d36b1fcd010645a854725fd00860108009008213ec33c8fe080833f9c010870f01fa01b4020826b1fea12fc2f99433202900860108fe101fa046600490f881fb3f9c08c80fd2029046600a90211fce3af413b900e80cb002416d4005800a019207ec4bf1f760aa480f40f7a4ce0c6c91040958a5e1c144bf408189d60012035c0c5046227da019c22d03422daa016c75b2c5d001616b806b0fb2001416c8187000a00b460a8c130a8e2c8a016c2d9000a02540ea802d07b206fc45480331142219446b8693295e149426e8975044a0c1c9c793ef075a0d6430f406b85b2001404a802d07b213bc3e2806b27fa2ba40f98be280d70b6404a800503aa00b41ec81bf1152242401984ef0816104c34a886d01ca18e403586910e721bac3e284dd1142105c04080f7110e02f40f28be10ab61192035cab500d62ba2040c02d0066025408c869510da020426085170d7600140ea82d907b206fc452894708161a4420987390dd613bc0728639098e297c26e88a911ae06d407e909d0d26355433f827504d64a9c0ca8d951f7d06d644393e90c822b8a0cad075229a0aa48f34081805a00cc04a81190d2a21b435d800503aa0b641ec81bf114a251c205869108261ce437584ef01ca18e42638a5f09ba19fca8c84b9010218d413592cb07bd046605b82d9000a02540ea802d07b206fc45489090066102c25d84dd09de1a3c07bc7c50a0603f455a806b92ae2b9a016c033012a01acb948421005a0fbc61b406b806600140ea86930cfe01b4035915b04ea09ac7f0814f036a03762ea85cf232d01ae16c8005012a07540df88a310be2284432869300da065405b803304fe01ac15985cf01ba2af4a1384dd15c5037613f82d9000a02540ea81bf1142219445488190d2601b405b867f044a037406a80f7036a0af206ec0b7023202540028c150f8e0754637406b832a09fc16c8005012a07540df88a110ca1a4c03680b70cfe01ac8bc827d201e175401b824901ba2af460a87c718de046626e811881bb0af415f80d501ba17b4ab641bfa6a210941128aec832b0a7c0198693032a108403681d703b617540df869300da1754002867f04ea09ac7dd81b520dd075e0198421000a0754adf4195806600140ea81d717b64dbcb9495bf03ae0a44349827f00660014b94958500da5db40ca81db8d2601b433f81da83af00cc00281d50d2619fc016972900da56fc0eb81db806a09d41358003231650d48a341d78d265ca4036827f0baa06560ca81bf85521a4c03680050cfe09d4135901f23b606d6ade91b8832b1a4c03685d5012a19fc13a826b1f7641bc01b92bf09fe55fa019c4dd000a0b642778033030f2bb45748547154100ce16b8095044a00140ea81950ebe061c3e081192fa231bc01980b72d56100c34a8693000a02540ea81950ebe061c03c84ef0cfe06d40df81a128ea3b6c14881f903f60a7c7fe878f069209ac1c8976d04820f7a0dfc7c107ee109c450889511522424b5b947f298a590a0dac6931a7a09f4a57907b0d2208ec77393cc81fb089408c8c6f01fa1f1c40b8be7114e5b320cac4ef036a1e940df8195081250ba0dfc00503aa0b64b628232836b00140ea82d9036a08cc16b8005012a1f140ea82d9037e2f8c57480bd0a0506fe04a82290fa20b5c00282d90d221ce43db81bf0e9e151ca3f41b593ea065600281899a4625545c0418785b213bc11940d9843e2d9204ac00519b62d9427796c8800b13bc0eb82d709ba09ec0ed8187070e0ea41d580d905b21ae420e867f148e26844af802115d20dcc67f8d1d19322decbe8866b0f8253bc1f9816500fa31bc45288a91142228c74e888511ae07d4432893d04920ba49f493ef031e025416084970c86115c260800508a606241e687911a224b840ca8364830f13bc349873503b609ec34984dd03ae19fc52382d90dbe1b6cb9481870b7206d4288837910f217141908ae919fe314c64c822507120c1a0dac0210faa0ecc3d287010dbe008416b84c12e365464964829e830f19fc52386db0faa1a4c4f3873681b309ec1398021030e0b6435c83ab07520e1c0ed827b0d261f5426e81d705ae5ca421288a9114222540f380d911ae33fc6888c9916f64fa40b2864a81b30e1c0ed82d90cfe291c35c827b07565ca421288a110ca22a446b8909030e0ea434987d509ba075c19097970a4a1bfc06c86db10aa15342e5827504d653840da8457298a28a20f3c3ab2e521034b5b829f255e2acc9908320830f) (ReplayFast.packedGroup 6 0x3a604080e887ab02041ea457b810215ea061c0810185161604085848af302042bc4569810215a20b4c08102d1155e04085568a9b02042a6454b8102152a29ac0810a690f4e04083d28a1b020428642598102096227fc08109fd13de04084f689e7020427946b9810231a2080c08102011aa60408b988d4b0204618435f81020d7a351c0811a7d01960408064868b02041a2433981020ce234ec08117751a660408b5e8d2b0204630469381022e22348c081174d1a360408d3a8d0f02045fa468581022e8233fc081167d19f60408cf48cf3020463b4675810233ba339c081172519be0408b528cdb020458c466b810231fa334c0811735199e0408d488ccb02045b7465b81022ea2325c08119ed191e0408d4a8c8b0204638464380b6294a320c44b18b118ee2f9805b2246186a31cc3730c6f193c16c4633845a513a314c36506f90b9e18982e68c471d0c14245a99a0608ec66d84f50b51129625784a5236918863858dcb2c010a4e1ec8292862f0c5c00d40ff81a603fa30fc2c725911826a1684051e09180e17590588bfb41ac18c90348b971c5c18544eb9f8e0fe41548ff082f7104c0bd438fa3520ef41a0807108190af604d802e80d3060c0344293ae4649a2138cfed046f0aa47e141e1a0f616fc14641318e2e07ba085c38f057a2a24649403f897212ec23d84892dee011401f92e3115e4b3483d951914ee0adc0858131055241b4ac7909a826319340f0917c8217496cac791d0807f00fc97b4045808a09e423d4045808a11ec8bd8d5924b230e48de82a7008e0434053826924860ae40d7827103a2042c032802f058e04c46cf925524360c64b0941e181660a4c53b82b72b1e4512022c4b908f609e4022826d027e00f427591852312460c8a2917f046e17cc0f0937289d711ec09f803d097e09e4022826d046a13ac851906d214e427485085f303c2144c84f44eb855200f21ffc331057100f623d827924ca09b48e885f3027e123c28b94b1230e12fc852803d28460c242488d3c8647047421b40998646312c3048c45187a168c04c432387fe2ecc19184eb188e172c30145fb88ae3cfa1ffc5fb299a31142fe8b330c3e0ffc00985431881187e2fd94cd188a17f462583231666087c30184eb1466311a2fdc2b50bf618262748c3c8bfb2cccadb8c45187a168c2fe4603987e136461e45ff85b20bf427145fd8a8e0ad2275c4eb1879026604c82b48bf7026462245f790ae35fa2f7c5712651036e28680da8bdb35b426045e5860a23aa2f1cf91266d04ce07281328bc31c5c535426381d6098a06cc22501b10fe6182903084ab0fe412a45498e4e15222bec6930af90bd617a84e28baf2264714452d8a5a0b5a18ec31d246914fe0c08dc88407080c29f45cda1c6437a2e5c0d70cc6511a2e4cbe3017a09ca2e3cb0f017a0afa283c66304f511b6032826d141d0ec61d883ec8717431c74340098a0e002214cc157053107961b28212835b08c40d68212813f11b404f8395071607922e2c0352315170e440851a8b83527440f44778d521d6416c441d883a035423b446988d249e22ded1590546414a2b6c76f0ada1d4a238c4710fbd16ee189910c80d72c445868f4703b50026004806a814b00240524179801205e20dcc0090cf103ce00480f28027004c0dc40db8012036a130c00904c10456009811484bf002412f41fd801207f204fc009013d16de00992568b63002433445ab802619d22d3c009136d168e00985aa8b2b00244bc459180122322248c0090921163e00488d48b1b0024826458980261eaa074c00901d1161e00985d68b0b00243da45838026196a2c0c0090ce515f600485fa8af300243cb457580125472181c009060515ae0048584896b002425a456980125182078c00901e11586009860885bf002416f455b8012168a2abc009110515560098e0c8a9b0024729454b8012244a1f0c00907c114fe009913e8a73004c4c841a38026068a29ac0092f710f4e00483d28a5f0024a2f452b80122b92286c00922b9140e0048a1e8a03004cb8042598012096227fc00914450e76004839c89ef00247b344f580122182279c0092f9513c60098cc889df002435c44ed80265f02272c0130c45138e00988e689c3004c79844df80263bf226ec00917d9134e0049240898b002470e44bd80262f2a25bc0131d2d12c60048556894f0024564449f80264e2a242c013096d11f60098d6888eb004c98f40bb801202ea236c009157d10f60098af48867004c3d044258026295a207c01312f90fc60048992803b004c00e43ed802628aa1f2c013142d07a600481e8879b004c50243cb80265d9a1e4c01313e10f1e00989de87670024b4f43a780122b5a1d2c0132c2d0e8e00989bc873f0024a9f4393802626ea1c0c0130e3d0dee009899486f3004c99e4377802625b21b9c01312d10d960098966868b002427b4231801208c219cc00915550cd60048ad086470024561432180122b1218ac00915990c1e0048a98805f004c01742e980122b6216dc00915390b6600985ca85af002455142c380122aba160c00915dd0afe0048aa0857b002456a429180122b9a13dc00915c509ce0048ae884830024563423b80122bb2119c009156108360048aa883eb002455241f380122a6a0f3c009155907960048ad283b7002454b41d780122ad20eac009153d)) (q (ReplayFast.packedGroup 6 0xfc03c936b0089010e02180e104f22c22070c04300f2011401f8195054e038413c936b00da0c2400c94ac81c3010c01f827923f5010e0ca82b9007e01e4022936b06320c2414e82a9054e122413681970086018c8fb921d00324912021c197236e473400c91be807f01e402281950572010c8c38e4b0bb24b8c45788b51162223496688fd0fee09b413c9145230a17cc6e893410d021a0c389848922fa563c540846125d603840b58541230613a432c803f0afe15dc8bf83f10b2d065e83680632135065603c8045032a022c0db82a926d60a740cb830904da09e46f9906d1612018c24481b2836f01e402281950bb21224249917d230a17c422087b3115e3be444685152302250c1369144836747dc086909a832b01e402291872a0222bc446819504da14548e8925f1286068e244925a832f0c0c8ad8d3d014e13b20cad18700f20114a8088b10fee09b413c91d123e249920c6c1a307ad047e08f8446831341ec192839082fb12ec03283a300ca05d4038858309ee41ea0bac179268505ce038907a82df1d54032416d896254e42c0416780ca029c06280c30822104c25b83c105f214a431b41638da618e20a1c0b105a904f61a68df281f30b0c32c833881eb065403b40d58cfe2c1c59e8b312cae2cea05ccbb9062902c622288b9100e05140db81b32b761f74041407780ee2e02042c2b700c901de03b80751a3a337471796b9072a1c04b1c8c5880ef01d468e82c1000a33743e58c89115220c403b8cc120fe02145f494cd09b605b46914085843e06bc05e81910822070409d81830036169c3a3407780ee0b046ce800519ba2fa405e8f4702c501de0028cdd0f9601dc03a8d1d058208b40cf8065010a327c1d48d230a8a343c0ba8213019e23842c1408580ea347403b8359045a533441483ac80ef337403a8d1d0582001403b8be91b3a02f407a407781620214160800519ba322445389310f96087c032807701f2341406b94bb18de0aac05c813c816302141608cdd043e01d468e83d90162100c0328077027a035c06a413d99820b040028c8911421f2c20b80751a3a11e40cc8d1726ee1e6c9e394e5268602dc83d40b197d20b040028cdd191222a4418821f14aa294405e80b103d6034406982a30306050c09e8443008902c600287cb1b6a0b02042c1670826059c160821f016211ec0c1817d010a0ae403a8d1d045a067c0e98065299a41ec69182c7050e151410984251a1d059e160821f016211ec0c1817d010a3374b9482c1000a02e45f493f702c7341407cc07509b6347205cc0751a3a08b49a280751a3a001407c82c0810b0b040028cdd191222a403a8d1d198253ac0428be9081a02e407cc0b701eb3d1c06ac4db1a0902e616080051912228420b80751a3a425c5de80f51a2e066423c40b198b20b040028cdd19123d6c05894eb017204ec206829a817301e44548819114a209c15c80f909224dfa058cf5b18b201d468e80b105720bbc297822d033e247a058c0751a3a04ec0a28be9045a067c69c891f1b65021e05c80d118dd01de0b1816502ce327c687870b1bed01d65c080050f920b0466e807500ee28340438173182e5ae4b6840878b26084403b80050f920b0466e807501aa5894b5c92c726b6011405b8d05087e231c058407780ea33745c0808701a901d666e8417170203541608005044e01e446c818912be4de445488a1141a05f440c8865031a327c1458c1700ea01dc05b80bd01ea2fa423c80130b06345c0cc855d19824f0c682826b0cf605bc16980ed1dca09dc14484ed005e19dc1f6807c80ef035403a83ab18b200141608227170233740c493791152206450688a110ca063464f828b182e05bc44a8831030601e42c9850318c6033c0f58d05054619ec03b82d301da09dc13f867710d6065c68b913519823b94276802f00fb1154291407784d601d600282c1044e2e0466e818926f222a440c80d5141a2284432818d193e0a2c60b8831114a22140be818300f601f403c870f0b26295452882b90b5601d42818c63019e07ac0688d050546057462c807704920da41b187950dee0b844c286050fc2173c3fc407785a603b403b42a397d236740e0407782ba13b4b9480a71dca103484b407597020b040028cdd0312060c15c822726f222a440c80d5141a2284432818d193e0a2c60b86ff02fa105c05b80bd01ea2fa423c801302b60f3468b8199198241ec143849f074a01d428980768517300ca3882a318f9063616080050752525c6e082492e9e305a0c4c18b170105ce1608005292e37041248837182d02164188191137e021206ac593031102c605b86ff0b260b0400282270a7a528cbd98163040207e40b98d1709f202c44dc8be91d4e064c481890d083a23bc60b96c30abd02c61bd84ad0981021e506816f000a1f242c982c1043e0e1c4af9379258e532c14788a5016e07b406a8d05104e305c0c6813b03762fa476f8087101258f423980b10a46130425583ec8163114c22a82d9079200bc255828b01610e6e37f8221819603142db416d858208841cd842d114e24c44508865114a221468280d71c7e52ec63784570546509c2a2960f1a1e52d47b88c9e8233198c0b6408181020462236c08108d9036e04080da8163020405840ef810203ba0fec08103f916c604085b08b1f02042c746bf810223c2132c08104c9) (q (ReplayFast.packedGroup 6 0x67c0ee81a102b60de418041ef81e60cd404980b918c6204c46993a116860c0424b8547128a0e6c15a419f81e60cd4632819f115201d405c82ab28ee026203ac07501e62d0c0f781fb01721f242a38301056a004c101893509b252ec6324203866a067c101407583f601d40cd80b92e4650bc15a85471bca29c459d8571160e06de0be81b683f7066c0fd9723188507ee079807683df03cc049833480eb03cc05c819b03f607bcb91807483df07ec05c81ef044e1f249bd9425045626820fdc0b903de28bc33180f3033607ec15a97230407136463241fb817207bc9bd890d11560f9c3909379013107be079819b01720cd4b9182b503bf151c18341bf82fa502a0d9c85d108e0a14aac82b081e703cc3af81b3064103ce05c821d0ebe13640df824104660c1c331822304ce03cc253854700260ad20dfc75f036619640cd80b901320fdc4d48a892e6a136459b86610a8e112c3d9926e836706cc32c80b9037e077cb3d93af054a46b20efd67b218506fe0d98345098602e405b84bf097659ec32c87c9044e099c1f3929513a63b14945865f01a25bbc7d141b3868a024c0cd84a9034606ae9ff87a703424f442549475276e3e5c282820309ae4f046ba8414834706840d581dc812702e41138093177e19640d18bb713fe22ec05b8497128a0d120d1c1a30127024c05c932f09b201d2049c0b9265e27cc4f780bd0f92066c632866310b2035c6248c63141217dc24b89d30cae194c0b488131036183c22b857111a6190463a85c1128a1254347804727ca09a461d8261012610641f4873b283e2a4c34f846a8357159c28984c0833f02e43e482271212206446b859918c64e8405b8497128a59ea0cdc3d9017202643e694771152242440c88d7033e104c20581ab037e066c1198bb70366318c24b80b7128a16320cdd66f0336212462e41bf81720264a3b88a911ae206434794d3092e06cc72b82b50a8e150418380bd037e318c34a41bf90b2141462d41b384661a749d08bb683570f6405c8099033e51dc454890908164edc05c80990f9a068cb3784d918a1068e26c8bb4833f068c135827707b202e404c806527fa06fc15a971d033e313c009967a833f02e404c83d928ee068c032826b04ea4ff40df82b504ee5c741d48387114e24c4451893d056e06cc0cf86b9060219640f795d71b1e1744330861b0932246c34d92cd201655ac8e4419f83460ea413b971d036610340cf827504d601940d5828705920b1c2a485dd09da58d20d5d71d081a4b24b0287a70356521a0d9c1df03664f520dfc0b90e1e0eb46d188cb25da0ef44f581fa83470f6405c8099034606fc20693fd03f70ad405c85471b465e9ca7b41bf83460f6405c809928ee228444a80651886101c15a83d9017205f4a0581bf0a8e368c59d8b310726239436886e127ae1c1c13f8638837f02e46d1935d036f08844a241a38b2a068c1ec80b9013251dc4538931114624f4032840d03f606dc6e081bf060107ee05c947711522424114866b0b0e1ae4a628f550c8906de1ec80b9013251dc4538931114624f40df81b700e906fe0f786bb0e961cd20dbc0b9013201942d5840d0b0e18c4be986bb03665034964830105120b140d5ceab07d9068e1ec80b9013251dc45488d700ca01c420681a30c6206ac2c397d303664b2414482c52df21a9404f84e507da0ec42348eab08ae2ce46bf8543166d06ce0ef92d50896146a0d5c0650a6a1c04b5f83bd2df25f5a0d1c40d00ca53cc29a96bf0b6a0ef410485ab05a502e605c8387035502e633c83150132089405c86050cc6317c26c8c528173314c22581a30cf2196463d80b7017205f426041a3862a19e404c81b30d06314c63780d7034506ce6298679062a136404c95d918bd06ae59e8c53013219e418a8065056e06ac61789c31912229444281b3056a52d42a281a32c1e38fa0d9c3150cf23224451893d0c625f4c50a95fc8357019462981ab0a6a370403c8a2712a106ae04c8679062a087c0cb8ba30356205c45393b107b25c8ca298c7a83570c5410f92ef0347136462f4197807e11ea0cac003156e3ff42d98634831f55ac02d8e9e82671eb41649632802313a400840178fca4552008c01709b601941d18011002a1f4cadb940503ee07e40fd8133058a063c300942d0e9a24920c7c6e10dae1b941ec877b08160a245f9847d18660eb45ef89770a9a063c15c849104f9063e00293ed028a4fdc15f4133802e1b8437295b71c72523c1b9813311be180200fcbeb0a39005e3e995b70022136c00b802709ba116200bc0110a46007c3b0818f2b6e005c00887d30efe18242f485550e9a2494278826d01b5007e3b0818f04de007a0c7d5b7068e1bea00fd5b709d200443e9801f0e62355c37d860902be249453d8574803f261ca6740178ec213a426d860b002256dc0c78017003e5744abe8523107a1ac20c7c4db00221f4cadb852311021162007c209001d05ae05b89fe82cb05ac0b28bd91d4a141427e416582d633c40df867d032a05ac6788b71041606ac65b8419031e1d3c0b58cf10b2206fc33e85050aca125c2548ce101ae198c266816525a2323a0cad39d277a125c42c8ce082d713a466d40e19c0a2d446564043891e148a01fc079008a00fca8088af259a065415c843f0086038418480fd06620fe413691d12e360d6454081a281c3) (ReplayFast.packedGroup 6 0x1ae137853504d601ac027802b0162285439a933525aa4b22058c02b0012066c29a8c3300d7013c0158009001a0d1c1a6819b00ca09bc39a89450045017630190a8809f002414f802b858a0192004c05d097e002400a800d00564d94032855704d609b416582c504b6125422b804f016213a426c806b06860652035ceeb09de0f6405b813d0242035404c941700d62e1c5b385ef1709048651685e3053a03f4746936b2379013e0e888f50196013a058c41108161b8c0b1402b80120054136826b010209b41358009002a00340158fdd0162036c20740b18012005402e826d04d600ac99a8a150a1a0654964402b8056004c0048015097e5bdc02e826d04d602dc29a813d18660ae448b91bd0ada37ac20d80b123f100ae02e826b00120d340158121057100ae1368009002a09ac25f96f7061200ac48b91bd03060b94503405d84d60172071c34f01c6004a02ec065058a096c004826d0a6a12fc0068fe1025e13bc8ff915b002a5bdc05b818b01aa026421d805d282e06dc64e84d9127d06de7ee83ec825f0194162915b00220194162825b04da14d412c84bf0012005400684e929e6327407a83090dba1b3c20787d72dba15843ac907e809f03141bb4009897e09ac00480f900ca0b1412d826d04de143429a8259009a003402787350bd2456c7f0818b193a13a4767849508ea1d8458a8788809f03e40e681f1003d0026136826f04d60964286800903a635b40d2812f009d007e065801e809f148c027801f818a00ba004c4bf003e0134317826f11160194162825b0a6a09642ab800d0bd2059c31c837314fe00449ae8008803f0194162825b04de09ac29a8557001a06dc0d295f9003e1474b0d83c10c9d06de0d285352f4106961a98311002506560728535082601be0e8949a801b12ec0ca8a77097218d4037819b070e09b430b92a710f60e4413789fd1ffa5bdc21d800d1d6a26940dd8da50161065613681a5002629dc25d826f1ffa066c1c384b90c6a000c0ca8a730a4a108c390854e832b18d47fe887b1f4622e44038003156e06541cc9588834b29dc25d826f1ffa066c14f84b906120d3404a871904da067e7fe863500061f8a0cdc26b20f506662548344830f12fc29141698912183207cc32f01e70d5c00940d581aa03cc33480990d0a089c07c865b298a243445594530cc903e606a80f30cd203e4336807102f21a6408d816900ca10240cc87490d0a199448088a1112a0ee416e801328b219bc89690870d4505a606a80f30cd203e433686852e4650bc34885410ce606dc002411b87b20f8cb8f801281f31a1404c80bd0df21992079c0d50d0a026433287cd01e619b405e83f52e6222a440c8c6302361a4a079c0f30cca035407c811b89b2001207cc0f9037e196a07cc0990d26035ca3a850b0d0a10ac08d88a900f2235c2b48345098214e424b84ca81e7035434286650f9a026405b80f30cda03e434980d718de539403883f70cb503e626c81aa81e702dc06a86850cca1f3404c83f52e6222a440c8c630d264edc2548699097e07140798e570cb503ce351850515720f442e140d589d2001205cc3472335026604c82c3002208340ea80b9012629f40ed4099867207540498099030e076c12a9312817302640c3809303b615c42b9820d00220b0a04cc3390132136c16b86630126076c00882c3080203e40ea83e12e090266106809303b60ce404c821d0585026604c86e51cae4d7453880ba813302e4161833901260afc22580990cae08bc06a885b0a361d5c0d2963102c2012431a95bb1f69035605c82c31cae141405d40998132024c0ed801307f6083419c8a6d03a902e604981db041a087419c4093857e03540df80f9058602e400983fd0126083419c81d514da136416b40d581aa0afc19c8093041a1f2405c8013030e03cc16180710dae5c8c3e782f707b20b6c0ea8649073a33140f940f38ebe03e4049820d030e15bc3a08093041a02e400981d509de0fcc9c140d58172004c0f380d505861af4049820d03aa0ecc2a095cb03ea061c0d0941d03f24fe41bc40d5812602ec038809303ce13bc0ea8e131142225405c801302f20b6c1ed93ab030e4be416e81e925be232c03240b983aa27d416183f701f20ce4049820d14da026616b84d9057d024e27482be80f723340e9835080270264049801301aa3132009c0130022316400280b913522cd44ee89e10026004462c80f3000a02e4a2980d70cc61f2c112841711522284453881911ae24c497784cf297601ec2f886550ca250e430d873d1236119444686f308c503ce05c80d5189a001433189dd13c203cc38787cb044a105c9ee8b3519124d6c4c28e3f0c0a228430986110ca21514a8687f308721bf448840f38026004403b40d589b6004a05cc321012713a40094075a66a005496140138172066c03a80990126151c15a97230cd64e941fb869d27fa1ae42b780130c89024e33f8075833602e403a9723056a077c0cd80752e4625440498079033601d4b9182b50172310c2a38761285e0054b1b84d908ae2cdc06b930701321c8471f4093833601d4b9182b50172310c6f285470ec2112c183942f044e29c4049971b01e614f429b820103f2145427c81d926a60352079c30708ae119c79f8b3681270c1cb878f710bf62cda03ac07502d2136407983350126066c63281ef016e)))) (q (q (ReplayFast.packedGroup 6 0x12fcb27861703f9013e31586250fae005403280110012533414c815f0866557c208401d80d200540138001002203d400480f9003a465c927801b23b6013c942401d80ca00040088077001236741fb907f2e52336cafb815902a6557c00e4069801209f4013c001002203d40048277004e09d48178ff91fde17542f989b512364b3403282b72b4e0944184835902f653341d64027804e08ec000801100ee03d40028cdb07ee00f654483c4804f00041d5801100f2019415b972900d2533420940018012009c2ca80f500ca0adc000827704ea00f47f791552362016c058956b2fb25bdc4288517100a36aa01ec0270b2a00041d5827504ee019415b972900d2103400980f5048a00f4064821b01ba1aec18d80fd10f657bcb9240fd8012037caf7819d0162472206ec27500ca002406e80df0592152495180b123d5037e0048ffd01620f7a06ec3f910f61cac393812c807b009c00083ab0026091401e82750b2a09dc03282b72e5201a41d480f506320cc406e80fd01620fe406f900a81fb00248f591c901bf1cac39386b51cda1eda06ec40d00ca48f495195ef0d6a126c7fe8d5303a20b3c93140c980123f6c89e80b121ed0006013803d0b2a019415b80f5035e0024000801504f2037406d81a501f2004c20180fd01be11ec8e882b924ce016c064863f24be20fc088952481bf00f40d780270b2a03d4000801504f2037406d80fd00ca0adc004810707f247ac2f2805b040e373c06f4107807a06bc013859501ea000400a827901ba036c07e85df020e3f6c5f7884510463a340a541078bbe00242738845100a041c87b81810b164faa083c0372a6d03f606d80091fde45548c390e100b606043f640dd8b2a03740ae80f781ea461c312862b00125ca4a7991972d7e1aa420695ef041215f42ff40dd802a165403b80f502ba004cb948045009648ec19392848097004c0e995ef20f60c9c04a40458d6603da000c027007a002413e804502ba009c01e800904fa011421880dd004e1654004827d008a0c2403280f5096a000402595ff12925b0442291e5116e0eeca8091e080973d6c1848ffd059203f402583bb01d103f69b5928c81bb009c2ca800904fa011407a91b121c2461c004915500ca0adc06e86df060903766c2891b12424b3445b958f25b2469c1dd91a2808b01942ca80f50012004cb9480dd01fa041caf78044820f465c92780e3864a13ea06ec00905be15ac2da849129e634f201ec027007a1b5c03b80f50d763674002966d001a174cb4e400d801a001201ec03d04ea09e439a802681b712948c383ff24cd02c603282b70be63e9a01ec027001200f413e83ab00ca0a4c15b81a700d30024b91806d003603d48cb91db136a17d4ab5403d8012183c00a8277020e03d403b803d2476367400d9285232e476c027c05b2b5500f61ec800500ee1ef407a80092cda10442098309005626e44c491ad205a47a4950805b0bbe24741f3889d1a2100ae0cc868e804f00140048d1b0476009c015803d009e13d4263874f289601a413e860f0e622824681816f276e0a52034c4f517ce00143e48a4d149208ec1c380b12e3e004c66d84210b5218649d993cb010e13cc9db81eb01a6001c450827f197e10a4034966081630e1c27a8be70476089c00287c9149a29241ec8cdb0b524ecc9e58db5010e13cc9db88a9114207ac069800704fe32fc4188895038201a41da404f804e05e465f811b000a346c3e4823b0012019466d975511422254a5793ab1a2a4f5c13f8045ac9e0d1201ec0270476346c002800900f200f40bc827500ca336c15b822b008a0a3c963843f1a0602dc46384fe807b001403c8d1b0f9208ec5f393cb19b5009e002823b1a36089c03b80f5009e01e49c98c1504ea336c013822b07ee29b4963856f007a340c05b8d15118e15e2035c9a919b5013e2d8807701ea346c11d8227000a013c1ec941319b6345453681a11a061b349e8404f801203d42d8807704760014027815d19b60fdc4d491db003613ec06e863a809f16c403b80f51a3608ec113801307fa504c1a28d15035606640d1402b9a36009e11d8227000a1f249bd942519b608ac4af400d979e087466b40098056009c274826d0012066c00686bb04d609bc7fe87190e6a108c5bf402989be004a006c26b005200ac004800d28620252014c02b00120254014802b0012003400a86ad009e09b42f380db05b20a7c7ee823e809f005401580270b2600242df819b1ffa18d41c88721030a1542014c0270022038c13683d900120194162861709b613a40fe4027816200ac004819b04de3ff409780950e3209b443d806b0722225c13581a5254e019416585350242013c0068027005245943af86970d6e1b048b140b1805600240358121061209bc136812f03363ff404a8719027a18d443d8391112e5db412c80b122c614fc08e8455005d02c6015800900d609ac137826d025e066c7fe80950e32185c0d28259026e1cd4058802e827b025421f819e825f002400684c100ca096c2ab8121005600342f381630242155c09789e30d9e070a097c06504b6179c16c802b0012066c137826b024200347ee844b00450486035804f00560024006801300ca155c13585350596096c0cd8391061e0ca409080950d5a039435a94550826193c2f685e705b104860c485bd01f902c6029844d16fd) (q (ReplayFast.packedGroup 6 0x1b9400941218012041400a8835216213ec07b851700b9041e3728106823b002483d809507be21ec3f7863482372d1c0094119a8ee3d1c45480b711ae26044a24117891a03fa089c7d70756533443640e980a203a2088d11300c9043eb49857b049a33c200bd1a3002e46c207fc00100c9032e1b7833b081a104c03282fb01960aec6b640d7836a035c9d084970d1e32e420c8191093902d603680b5003503d6b7b91b122aa468c7f78dad2ad503b65e8801281b3086410b809881a703549d1809881a33fa41549026816b002408940af91360e9c08080e1265e23da006c009001a104a043c18f23b901f6004816c80ef01dc3648ba480ef196406a868d0a8a199a019c03b0c52588c889402d81ca095a015c10100e2009632c80e080470d1c91b400d86920bc2003d111219e0aa481c400594b246ca000c00d00020fdc03b83ef00260f64b8f4001801a0f64057800700021c3c15b802b20fe5ca46ce95f7000a00b4ada875b059200cc0e181990af21a9c3864005801a0adc000870f0046001c057802b1b3a5ca483f807707b200141168829004a06a491d856b00d5001603b8cd50e820364002800119ae560408b871707cd00ae0158179010d00ae00883450986335c00080050f861314bef96b1179e0ebc0158cd5032659bc2b88903120a0f9c5178ec513a623bc42f87930cbe03442b181b32fcd00ae008802a801b02bc000870f0046001400480b5001a004466b83452c9e09fc03e8bcf274615c466a819927f6117203ec011068a335c000940102f201f2006c001000e02d405780d900ee034c0068cd7068a504c66a81a127a21414b3240d380ee00043878023000e02d405780d9000a03b44ac80f5098a27fc06940f596ca164c03b800500021c3c2a28cd3118633543a08a1b0d761c5c76c86bd2c9612fc07a815d027e52da07ac27704ea01b48178347021e28e2076c001000e02d400287c3126252ec069c4db19a102d600280010e1e008c0578c89000e034c03b80111146217c00483452c9e09fc35080b502ea0b4205ac0010e1e008c00380ed016a497493b9297069203fa05ac0d300ee004400280010e1e008c0578c891152228c42f800700120d14b27827f0566229c49886890c261f0c345865f10322a2406c82b72b5223443f88847016a0c2407a91db23a203fe0698077002200043878009068a0524b2740f5aad603fc74440ed800a00043878023015e32244538931000e1c5c34440d3800e0014000870f0046034a05ac2b30c2a0aba057c00700021c3c0118005015e02d4139801100ee034e1fb9351114e24c4451893d02621a2205ac0010a8e0262003c0010e1e008c002800901ea00441a2964f04fe001ca00817901a609cc057829105d208a405a40d381ea05e4008800501b2034c66b8d11197a02d605a96ce81a703d40bc800100fa021c2a383dd16b5021e08d8cae80fb0364008870f1f9a0014b678547114222545bc93d716b5001e07a801100021c3c168800701ea0044000870f295d001e07a8011024200043878023023259b40888009068a130c00282b7000e12e425d819909a212b479a8f7100fa4e8c2b88cd5192e5b3c963848b0a8e229483981ed07d62214a598a4f216901f600280010e1e002466b8d1104ca4b1c0c988a900f220c407681c1005e04ec029400781ea004409080010e1e008c08c966d02220d1400287c30fbe11c423993fb025e335c5218a3f1a220994963848b010e01f40c988a901a6001c08e8831086e060c0e0412f81ea0484000870f0046046408880050f864e8c2b88cd5147628f4963848b010e01f42a380d3000e0c8a090c3d92e3e108203ec0f5002200043878023023259b40888009068a593c13f80052d9e4b1c24583f51152228445181eb01a6001c418889510be0704156813b024234449eb8cbd050e0a2401784bd00f9048611a83f5000200143e180870a8e250430e8a3d02810466008870f04e602bc0eb895f0ae214ac148874f03324f12088c00101ea00441a281110b92151c2e3411185520aac05b80092c9e000438781750fbe130424183bb001209f400880010e1e002401a84090291042e0d083788047008c9ee410787f6004a081c0fd2ad64b3441f95592956171207ec0092466451a07bc14d2ad5037683882a923c1036e81f913305524352064d231211e0aa48b84097801209f2049c2eb00ba0aac8d1406b80120bc2034c3512556004a027c15d0025012e138902e807b00441a2402780ce00762e290a9055249ba000c00109b6009c00e827900ca0adc000801100ee03d4002803d1b3a0fdc83f80af19a251cc06c816a807b00248cb806d23b6019c2ea87e724dd009e00e827900ca0adc0138001002201dc07a800507b200f4081804b2b72013c25a87bd00123ff483d83df156e17ccac78119109a4b34345882d123624b44da8d850c3624f483291690eea167c04b8622809f012c000802707b200f400e827904fe522c38083d900f2004403b80f5009e01a405e94cd07a501a600280af04f6198c9ef815103ae042c049404f800a0acc431885f103224b407d85071b1d012e26d8000807b000400880f5000a08ec01e8cda803b009c000801100ee0014034860f003a012c035823a8097005400880f5009e004c20980db01ee012c022404f809e0f6400a806500220024a6685231246) (ReplayFast.packedGroup 6 0x222cbeb879d08b1019e2ba80558042025a016c0550a4603941a1802d01965c6a016c52306860154135802d04ee5bdc01080672a023ff443d836d07bd019e291802d0c690156291801500aa148c1a18013005a062202ac02105e203941a184130a1a14d403740498662396a010c2750146004c07f8079032e02bc054831f00ce09b413c80550042043412191ff15ee053a010c0ff00f2065c0518013015e02a418f827900aa09b418683270e420124070802101be01e40cb809d00e24b5435f84e9292e524c27e40e180f242cc15483f8809303fc051801300f2065c18f80af04f202a4136830d0042012406fc2a92119012613c87352df2022c0248d5d0d5a035e3d78064815f03fc24780a301ae37cc02480af01fe01e40cb826d04f204a40098065256a090c06f86b306fa18a41bf803b03f2039c3d684bd1dca2b0206fc38f0519035e07f808b04da01e40cb80a3002612bc00a80af064a0c3495a824301ae0064053910d15ee439a00cd49700ca006443880e52c9e16bc084847f07ca492c28d40d7802606241258006815f028c07f8631015e5be450a807504da031e045804900ca104c2068ee5011e357430f896e815f03fc31896f9142a028c0098079032e0c9c18f826d011a02bc04fc0b7002601942098527299a0dac277809f0d4a03ec40a8817103224f44538935276257741c140af81fe18c450a80a3002601e40cb8325061a0624af7800681530c7c07140a7951652b2051c0ff09d203fc225830901fe4dac051806504ea01e40cb808b04da09e426f815702ba57e407382310912029c12f852713ee0bd429488332c91029e073815d168e5f6c053971f038602bc07396231eda0bd43ae82cc814f0d041a6870909c6156a051c27501fe123c07f84e901fe122426c826d111e09e4021806509de1aec03c8197089e1b9436a810f0a52028c1d3810101c224fc32c92f4814713bc0468f7105e65f3c27e86a30966023c053828707ee1964bed80ee80bb017427d407d80fa0cacad2407d8b7613ea02ec3192381003602e80a30096008c07f80a9001a12fc25d858f00fa002413e8281035e12c426e851b0186581c0638eab0a62141443581c30f6e048c31084770dce0eb2063cecf026a16e4bcc40c38012053c7f0810729aa47fa03ec0a301fe012c02e80a9035e163c061804d0462019403e93d50a66134a061c18700b90036004804b015209f40d7805d0046003477f8186815306bc02e804b004603fc00a862d022e09dc05e8187009a222c31780a902cd02f611e800901f234a40a78fe122b647fc02d818b0875017605180bd0096008c07f81af0012019415b80c304ee031c73381050a1220d4ab58851116e3e8c2b4805c818f09dc6aa80650206025420884131dfe0b1c1e183bd06120eac11881c3042604b421a84950f021a3c06f82ff2181030e032800904fa0bc41b886310c5a040c08e8413192a10448d483090512138c05797b08147136407f404b80f2008c07f80bd043206bc13a803f00960d7c07d83612796204c40b8b730c96234c26c8ec519c6031c0bf80d6809703fc13a8079007e009cbe986bb004606bc5fc80bd01f6205440b8819127a229c49a804b2632514c323404b99e6575433a4027804600240d7810f015e4f2ca4b84fc804703fc05e8009043206bc0138065008e0f64011807904ea023413c97d301f6205440b882b114e355c2c0838b091e028c061826519e1008e02380270ebe03fc05e81af025e168c011811704ee012c0988405047104c600995eb0061012e13b81170239008e004827d1aaa025401180132bd65574bd6804b02622bfc058904e8263004c03282b7001204c483c80f7217a04ce465845a8263002438b831b016241aa025c00520c60c6c0ce40239aaa0254004827d00ca0c24011833b01be0014831819d00960c7406040dfa54e002406f8fb109d639bc7d940df9aaa019415b800901be02c481a904f0c3a41da06fcaff1c4a20fc966956b0e2e41e204ac87b012a3ff438b80de825f009c6ab802701fe06bc032812f001216042268522825f00242938880820700241858509020a040c13b8d55106a048638b80b082070024082850904fa34f408b87ef00b9011e3b0802781fe06bc013804701a70d24205827500ca1dec072877d0dae00540048231075a232c50e813308be0dd406984950bce144428b8bf308a204e2069c0651d1e161471d8212808f011c013877b01ca1df41ec86d7002a03fc05e800904fa01e401f8065011a03ec2478815102e20ac45380a3018623dc5d196230c521b8c16640c38a8e51dc4a0816519d5028e07f821901aa130426c93b1092e2d9c42c8b6c808f009c3bd80e50efa1b5c00a80ff001206bc052827d0ef6011c25880e504d206349f280a30816030c2368588814b12c400a8065069209d41d688cb081628740528ece804f06bc01380150012267c069810304fa0a04719812e820f3f840c189fa8207002408140d3804e06bc4cf800901a6040e023858100c9034e06a802701fe005426c84bb0dae02f410c858f08ae505c5c38b8b0a822e0c372801307f6034c2b893fb1709009e05e80151aaa00240828835035e019411882b7020e415c0818243004e14240908145031d009e184829f00ca0b1c13a802714b60e3469e410380ca0adc41a81032b4e142413a81e2825f))) (q (ReplayFast.packedGroup 6 0x60c0248521245d01260028007030602641848021001615b4b708845100a176c52985a100ae016402d8f7f000a03640038049016e002c13591e31d260d240d891d2800f002c002827722620c24010856d2dc220fc966826b000e43b2024c04900bf147c002404980920176005801c809300141a4800b061209dc135936b000a0c24010856d2dc221043fb82a9217242f42f09070801712fc00580210a12002c08b883500920014184955910821fdc005826b00ba0d2c02f82a523b61784942405d800a0c24aac88451046175401b802d288601741529443000a0c2401684fb1d3248aa02fd0c90bc241da02ed093028e412a024c00500920d2c005826b05520014184955910821fdc153906f0bc242ca024c049006e0014184861c8093002c15384fa801712fc08b800506920d1c1848021254e3894421892900160124016802107f240bc7ed9549201501260058117004208dc005800506920c2408b834700424a9c712884312520aa401680211f8e3ebcaa48fb6808b20fc9668006801700141a48309022e0d1c01092a71c4a2114411802d0016011491e92a522790116005800506920c2408b834700424a9c71288410fee2114402826b008a47ac32183b6808b1684044400b800a0d241848117068e00849538e25107e4b34135806505520adc005861d0181002eab590790b3a40d2003c0852ad500160028013005a011400592ab002a001a005c013000a011402480211be601ac0054049805a0c4400a80a6808b0014010860f012d00c650a93352591002e016803105520112003c06d063e0c4c90f400584d609dc00980870192001400389a30091001e009802d000e268ca284007adee268c009802d00fa033402e4005819209dc04396f704d60e1c009802d004208d410d856d00ca0adc00280ab017e030c06d85f300c610bc25d9501131a421445788b70ca61a04966889310763a2412882e30dda002c030805f200e0d9c25095f311110016064821b010e00141358277002600b405896832a0222bc45c92cd100e001c10d8065056e016c1278a5306b244f41d685cd2c0e1522058c0c900ca0084043821b0ada02dc13b96f7000a09ac00980b11f4603fc1b684950976032c18c90f721e643bc14e8e0f21ca43c41ae9607058e26ac06e85310a66117c6b6841281bb1aac287877303a21372065c02d21ce3a2c0a191c48163004c13580870192086c03282b7004215b413b96f7005a3ac48e1805b016255aca22957f031e03fc428865909d2201447f800d14a6151c2bf912e8193021c002826b04ee032c064802101fe037443d40c984ee09ac00280870196008406480ff01ba3ff2064c27704d6021c00280cb00425bdc07f80c9019a0f7c06ec51509824a7c58540cd86da5402064c0211c0200b40648515019a037403282b72ad602c40c788510a8a238ca7e40cda5120aa485b40cb802600b401080cd0195036e016802113b10336b7b8013005a036c066819d0632030206dc02d0bfa0aa4abc40cd80ca0adc0108e01031e0db40c1950101b50176016805d06560a0a02ec02d00b9032e06182a91f5e0c647db40c3805a0084ac140bf805a00847f98fca815700b40108fd8809300b4010801b06560c4c7e74007a1ea0c648e3400584d609dc0038005134602fc009802d009200842b690091bb60edc6c8831b21ce028e1b692e2800b09dc003826b0042380405f80130146001427580ab25c60db48f582a920f102ae94782a92179028e0108e01005a0c6c064819d0e2e26348e482a920d5001e009826b04ee001c05589a3014502ae05f802d0092008410d90091bb60edc18d87170162439a003c013015609dc05f826b005a00840038835062e3c74090830a815700b419682e6800f00b413b826b000e02ac20680510152073c03280c3290e26bc1d4811325923b9416382890f1e25bc6a28177089603a2061c40d000e073c028802d11960eb4057859b08b502be3ce879f1dca1402055c06504ee0044b8e8132815309dc0b08413024e5c749ae8f50800f004c0168049076e0c6c00340a380260084362801b00da13ec033803706624774042818e813b024c14f40898bc243da016c02d010f0194225800080df045c02a4067819a006a016c065000201bc0048067002a00b413b86270c5a14644ad87fb25c901be033827700ce00540168357061200840ae936b017a0072033c065056e00b402a826b00de019c04392d5075a1cac3938089004247fc0a7810703fe3f82043c0130486008404e89a30d8a006c27d806d0662060c043409d8042007441a8509295648ca049c2c71bc1019e02a835900de09ac01680931346019400084e900ca01541b7826b00de000401683590126019c010851b2d3204dc25d868f0b5a030c13182c7003e06b2049c021003a20d428487e52465019e00996f70042024c4d18067106a14241b692328127008436284d5003613ec03687e506624772037c055067e0cf4291406780420c2c2849647003b024c00e402d805a0d0403392d52fb9019e032806706de00b40378067005a0d0405582772dee008410d8eff01ca0252037c3cd0f1d019e02a8015005a0d04bee802d00aa005404e826f01fe01bc033409d86822a0c28c406f8c5a189c016812b0eaa01bc0e481d3039e05cc0ad8ac12abe17fa037c3410816104c17e91130a52) (q (ReplayFast.packedGroup 6 0x1e1d3800d1135000e04b800181fe09d4002800b00020c2400188cd04d6112cb7b8007003658d425d8df1001e1c3c1d4971b28a2014c9b0400f8d762334be1800106125bdc2b6800f075a0d6400b801f285e03c47a8401f86120eb40328387186a070c347801f2c0e1884010401f806e523a00dd4cd045a4ddc1d684a32f8618cc3ce968f0709001e002844b092a115c0058003119a15b413580b700020c241ec81d10396019428d84e901220314b1a84d901360adc2778381003e03d4067820907960b1c09b8ecf000e17ac30383ad11ca1c3c00d802d007a50cc7f4401b81320354a0b94e700fd000e01a800b255a112c26084d9092a006c135815b02aa000418496f70006003c01c9363016619340d0802f08de12142f4851507da3d14b1083ad0f4a49ca01cc17d09ee00de3d388b2806b002c2258495003609ac00083090392073c04d84ed09b2130405680b30f1e01941698e6d18565a2200dc26b09d2112c24a8457001600041848387042a0774b1a84d9098235ec1ec86bb092e01940be896b081a07dc00d93630592152408583ad06b2005c010c6a3096613f4a06807680370014032838709ee19743d38e6d07ae043c16e833310fe21f446b88a50992109c6708cdf0a8e2d9a007c00500da006c2e2400b8016000418489a3000a0084005813b00020c241c3803505ba04ac5fe803700225c8c3b0966d04621aec2ac800f066e1d4443e8785114a14543dc842d0a7613f201ac0350042002c0008309006e5c8c3b0942f1ea2145436886e10402082442d93630a9500de0008309006a000cb7b802104d60014934817b00da01242e240358042002c00092b1000a41a401a40218016000418480390042107c07291a90089008601c800b04d600041848037014212543af80010612168c1d683592c0200843bd877d0d5e23d2010c00500065bdc01092e3115e4b3403282b70082094412785f300b63fb2020c0050082454a022d6f70129005e00280171fdd00de00580010612014428b80a8804300147f491a122923924102400b84d600041848387004200dc02280b700160044b918231075a015403284dd01261d844cf8559283213da02ac00506b251449b0960101761a8c27e92c70fca0fbc8a34053800a15b44c68fdf228e432ca788dea8037006c024c0a3228d011601b802104d60004184800b00225c8c11883ad00ca0adc04e8005061251449b096010a1203b407e80f70169002e01b826b00020c24934806700ca49a415b800a806f000418480370826168c20587512c6a1df407280a4806f00dc0108053092a09ac00083090072102c03280110462168c6ab935d10da0eb477283bf015e0bec15e40418c7a455a01cd385000100860028001061200842888039006a0a4c93483ad00224b445e84039804200de0008309082600440694021800a00041848021090200041848413002208c4205806504d65c746ab935d075a3b9401b82c708a2138201bd64f0ad100b6002829680435f9401a400b800a171400d80390041000613a801304d60194005834b068e0cf40168001008206e4466971f006d01060ae834706960eac3b083550b9620d201bcbcd089e0f3a016c00500da171400d972f233200e43f1400b80ca0004002801300160a5c01b8065056e09ac0168067007a3fbc7e48fdf097e15b47f48feb131a11240de8771008100f60028065056e060c87090cb0b9e17ccab58851259a22dc48d861b0a8a1114b0790d50902435a01bc06500020014009800b006e0a5c03282b704d600b40338005007a0aac7f7403d800a060c87090cb2ad6214422588b7257a4352016c00500260a5c19d8349005a3f7c7f18ff10be63822016c005052e060c01690cb2ca60eda01bc005006d002e032826b000213a400580010092011401e84ef016e035404c84bf09b2125422b941716ce0fdcb8f8b8c8093002c0248349030d002e00580012d5601161a48a7880170004022800b009300f4b8f8c828017035404c83d906760d2400584d90a5a00345868119162d01162748000807b00148a380050b8a535400d4037824a40ca005c00500163ec2016c005052e060c1d04021800a01b400d818f228d002e002903320ce414cab19062800f50540758552800b0084005800506120114003936b204e00b42438054805b0014184936b001600840169005092a09bc00a8037205240940b8884e800f008400380970092001c002802d04de005403481a500f6013444c839f00ca05bc2c087a7007a175a024c02100aa045c005805f01a23ef201bc0070042002c23d802d1fee401446790228017011402a826f002a002c01680050612001c01b823d048e210c448936b24b248c48f0928f06b6083a005c00506124dac02280372dc2210c448800b000e00b402a826f002a01a4154829d00ae22640244055800e0152024c02d241a46ec8f7804923e9015e01690bd20e2426484780498e36062c43b4045800e01ba005c007004200b403581a4800f0014184936b001600840039027006e0014184827704d65bdc94691e1008a091a003c05f04ee01240038005068e002c135825f23fd01260028007068e0172003c00506124dac002800b061200842b696e1108624a4003804906920a9c00d4049805a0084802830920521a6c4b19024800f017c13b8007000a0c2400585db005a) (ReplayFast.packedGroup 5 0x1010a00140018117002a09e413780ff0c620024003847a8013010402b800f0cb2004c008807100460152001c005001a03fc001800904fa00fc02080570016004c0088071008e0152009c0592d1500360028735142a5be403a80ff00060034009804900ca002e32c83fd0015004e01f802d010222cc834400d8a6a5afc2da82f10d5a014c0468364800b0014000c2770001001607f84e90009001e019801f004a591c45792cd2b1e001a002c0ff000a065c00d80850056002413e82f1004a045c00f8e3700b600cc8f996472b3a22bc45c800d259a201c97d825301060ae42d296f51d5a151c32c804f0d0d001e2438034800b004c07f801b0012008408b862d002a189c002807100c2001c01e801702222994018805c802f00dc01e825d022200a2002c117001e189c3168017007a00e408880f3090e001405e81cd038e013402181e4800b142400e80050541003e0138019005e1fbc00740398c4e18b408b803d0a7204442918063006e1e9412e837d00be080401c83d68043002400d827c8027004c07f401b81fe13a403380ff007e09b403c808509de00ec47b83a7020200843e4802725ea293c244801a807703fc13c826d007a0114047804b00760144088843d02d1019e13c811a80cb01941ca967480cb2dcc1c48b5680271cfc00940638172004a030d2070025017e08a801280bb22fc009405986120e5a02bc30907a90156184807280a70c2406b40518a520192025c0e700c9012618486a4808b0bcc009404380260f1c0324005800a452a020c309076500f60329623002500ee227801280730a2403240378682004a01ac00522f900ce002917a8063057c009402f800a468a016c00522f100ae0029186804f00148aa4025800a451200fc0052311006e00291a6803300147f7400f800a46d2005c005232d000e00083d9000601e401f806504da02340078019142a1cd403a96f90d76031c04f800b003657bc0f0401b942a103439a8031051212241d84019801e000c045826d00ca000401f807918660ecc6e0800b003237cc274802700e601c42068109011e3b9414395390ce218d455b8ffd07be17e43d940198016000c000803f001e0ecc619808b04da019403c80430036009c0398071081a04240478ee5050e1eb43d381e1003258ca00dc26d0022104c206822d1a720064bd4400f80021cfc001808d04da0194000803f001613a40078341069a17a400f80330041003e27496f70612023401f80430686003c00d8021874e012c015889a803f00148d8830522ea0bb48aa401bac4600ec31486e72225005e0128100801f00148ba91a3023e4382005c48f0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39330 : (runProg 6 (evenMask 217) (s39330,get4 s39330 0) p39330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 17] [30] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [18, 24] [30] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h84 h86 h88 h96 h102 h104 h106 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z6806,(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4456,Z7436,(R u79 Z747 79)⟩,⟨(R u22 Z1520 22),(R Z5421 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2624 113),Z6118,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3572,Z6937,(R (R Z164 u20 20) u36 36)⟩,⟨(R u22 Z1025 22),Z4708,(R Z7730 u118 118),(R u22 Z1025 22)⟩,⟨(R u104 Z1845 104),Z5586,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2860,(R Z6230 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3756,(R Z7078 u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1283,Z4900,Z1283,Z1283⟩,⟨(R Z2107 u42 42),(R Z5765 u36 36),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6486 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,Z4030,(R Z7232 u82 82),Z579⟩,⟨Z1390,(R (R Z5020 u36 36) u76 76),Z1390,Z1390⟩,⟨Z2401,Z5990,Z2401,Z2401⟩,⟨(R Z3225 u118 118),Z6663,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,Z6838,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4530 u96 96),(R Z7576 u118 118),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5503,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,Z6140,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z213 1),Z3614,(R Z6978 u110 110),(R u1 Z213 1)⟩,⟨(R u22 Z1085 22),(R (R Z4741 u36 36) u76 76),(R (R Z7851 u110 110) u118 118),(R u22 Z1085 22)⟩,⟨(R Z1894 u38 38),Z5628,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6280 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3799,(R Z7116 u118 118),(R u1 Z415 1)⟩,⟨Z1300,(R (R Z4955 u76 76) u96 96),Z1300,Z1300⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5787 u36 36),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u44 Z3091 44),Z6524,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4084 u36 36) u76 76),(R Z7254 u82 82),(R u79 Z648 79)⟩,⟨(R Z1419 u20 20),(R Z5051 u76 76),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2511 49),Z6031,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R Z6704 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z6892,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4574 u36 36),(R Z7632 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5536 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2718 49),(R Z6174 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z275,Z3647,(R Z7031 u110 110),Z275⟩,⟨(R Z1153 u24 24),Z4814,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5671 u36 36),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2987,Z6340,Z2987,Z2987⟩⟩,⟨⟨Z465,Z3849,(R Z7172 u118 118),Z465⟩,⟨Z1320,(R Z4977 u76 76),Z1320,Z1320⟩,⟨(R u44 Z2248 44),Z5862,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3127 63),Z6558,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,(R Z4150 u36 36),Z7321,Z692⟩,⟨Z1480,(R Z5116 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6056,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z6727 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,(R (R Z6913 u82 82) u110 110),(R u1 Z102 1)⟩,⟨(R u84 Z953 84),Z4638,(R (R Z7683 u110 110) u118 118),(R u84 Z953 84)⟩,⟨(R Z1788 u36 36),Z5563,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6200 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3703,(R (R Z7051 u82 82) u118 118),(R u15 Z320 15)⟩,⟨Z1238,(R Z4858 u96 96),Z1238,Z1238⟩,⟨(R u104 Z2063 104),(R Z5730 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3008 106),(R Z6442 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z506 u76 76),Z3883,(R Z7193 u82 82),(R Z506 u76 76)⟩,⟨Z1361,(R Z5000 u76 76),Z1361,Z1361⟩,⟨Z2318,Z5955,Z2318,Z2318⟩,⟨Z3182,Z6592,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z726 15),(R Z4383 u36 36),(R Z7360 u118 118),(R u15 Z726 15)⟩,⟨Z1504,(R Z5152 u36 36),Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6090,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3319,(R Z6749 u82 82),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z6815,(R u1 Z7 1)⟩,⟨(R u79 Z751 79),(R Z4474 u36 36),Z7443,(R u79 Z751 79)⟩,⟨Z1545,(R (R Z5454 u36 36) u96 96),Z1545,Z1545⟩,⟨(R u113 Z2635 113),Z6122,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3578,Z6945,(R u84 Z173 84)⟩,⟨Z1064,Z4716,(R Z7757 u118 118),Z1064⟩,⟨(R u104 Z1851 104),(R Z5600 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6236,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3762,Z7095,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1288,(R Z4908 u76 76),Z1288,Z1288⟩,⟨(R u106 Z2113 106),(R Z5775 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3062 127),Z6491,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z584 44),Z4042,(R Z7237 u82 82),(R u44 Z584 44)⟩,⟨Z1395,(R Z5033 u76 76),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5996,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6668 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z6847,(R u65 Z29 65)⟩,⟨(R u15 Z768 15),(R Z4542 u96 96),Z7585,(R u15 Z768 15)⟩,⟨Z1629,(R Z5510 u96 96),Z1629,Z1629⟩,⟨Z2687,(R Z6156 u110 110),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z227 65),Z3618,Z6982,(R u65 Z227 65)⟩,⟨(R u22 Z1095 22),(R Z4747 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u102 Z1899 102),Z5648,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2943 113),(R Z6288 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,Z7125,(R u65 Z437 65)⟩,⟨Z1304,(R Z4962 u76 76),Z1304,Z1304⟩,⟨(R u44 Z2192 44),Z5826,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3108,Z6530,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z659 79),(R Z4100 u76 76),(R (R Z7281 u82 82) u118 118),(R u79 Z659 79)⟩,⟨(R u84 Z1429 84),(R Z5055 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2517 49),(R Z6035 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3255 127),(R Z6710 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z6898,(R u65 Z63 65)⟩,⟨Z917,(R Z4581 u36 36),Z7637,Z917⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5540 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R Z6184 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3663,(R Z7036 u118 118),(R u102 Z288 102)⟩,⟨(R u88 Z1159 88),Z4820,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1998 u40 40),Z5701,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2991 u42 42),Z6347,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z3861,(R Z7178 u82 82),(R Z481 u42 42)⟩,⟨Z1327,(R (R Z4981 u36 36) u76 76),Z1327,Z1327⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z5869,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u63 Z3140 63),(R Z6563 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4172,(R Z7330 u118 118),Z703⟩,⟨Z1491,(R Z5128 u36 36),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6064,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z6731 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,Z6917,(R u65 Z117 65)⟩,⟨Z969,Z4676,Z7688,Z969⟩,⟨Z1797,Z5574,Z1797,Z1797⟩,⟨(R u63 Z2824 63),(R Z6210 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3729,Z7056,(R u79 Z341 79)⟩,⟨Z1247,(R Z4864 u36 36),Z1247,Z1247⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5743 u96 96),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3013,Z6450,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z524 15),(R Z3935 u36 36),(R (R Z7200 u82 82) u118 118),(R u15 Z524 15)⟩,⟨Z1366,(R (R Z5006 u76 76) u96 96),Z1366,Z1366⟩,⟨(R Z2344 u110 110),(R Z5964 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3191,Z6607,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z731 15),Z4408,(R (R Z7393 u110 110) u118 118),(R u15 Z731 15)⟩,⟨(R u22 Z1508 22),(R Z5156 u36 36),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6095 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3324,(R Z6754 u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z6819,(R u1 Z15 1)⟩,⟨(R u79 Z755 79),Z4502,(R Z7483 u110 110),(R u79 Z755 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5468 u36 36),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2652,Z6128,Z2652,Z2652⟩⟩,⟨⟨(R Z189 u76 76),Z3585,Z6968,(R Z189 u76 76)⟩,⟨(R Z1071 u86 86),Z4726,(R (R Z7792 u110 110) u118 118),(R Z1071 u86 86)⟩,⟨Z1860,(R Z5607 u96 96),Z1860,Z1860⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6252,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3767,(R Z7105 u118 118),(R u88 Z393 88)⟩,⟨Z1292,(R Z4913 u76 76),Z1292,Z1292⟩,⟨(R u106 Z2170 106),(R Z5779 u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3075,Z6496,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z621 15),(R Z4070 u76 76),(R Z7242 u82 82),(R u15 Z621 15)⟩,⟨Z1401,(R Z5043 u76 76),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6016 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6692 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R Z6883 u118 118),Z35⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4550 u96 96),(R Z7595 u118 118),(R (R Z810 u76 76) u96 96)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2693 84),(R Z6161 u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3633,(R Z6990 u118 118),(R u65 Z238 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4754,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u102 Z1906 102),(R Z5657 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2953 113),Z6304,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,Z7134,(R u65 Z447 65)⟩,⟨Z1308,(R Z4967 u76 76),Z1308,Z1308⟩,⟨Z2229,Z5834,Z2229,Z2229⟩,⟨Z3119,Z6536,Z3119,Z3119⟩⟩,⟨⟨Z677,(R Z4110 u76 76),(R (R Z7290 u82 82) u118 118),Z677⟩,⟨Z1452,Z5103,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6040,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z6714 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z6902 u82 82),(R u65 Z70 65)⟩,⟨(R Z939 u20 20),(R Z4585 u36 36),Z7642,(R Z939 u20 20)⟩,⟨(R u106 Z1753 106),(R Z5546 u36 36),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2755,(R Z6188 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z302 15),Z3670,(R Z7041 u82 82),(R u15 Z302 15)⟩,⟨Z1168,Z4825,Z1168,Z1168⟩,⟨(R u104 Z2004 104),(R (R Z5709 u36 36) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z2997 106),Z6410,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z485 u42 42),Z3873,(R (R Z7184 u82 82) u110 110),(R Z485 u42 42)⟩,⟨(R Z1336 u82 82),(R Z4987 u76 76),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),Z5882,(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨(R u127 Z3154 127),Z6568,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,Z4186,(R Z7341 u118 118),Z711⟩,⟨Z1495,(R Z5142 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z6070,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z6736,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3555,Z6922,(R u65 Z128 65)⟩,⟨(R u84 Z1004 84),Z4686,Z7696,(R u84 Z1004 84)⟩,⟨Z1808,Z5578,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R (R Z6219 u82 82) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3735,Z7062,Z349⟩,⟨Z1262,Z4879,Z1262,Z1262⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5748 u96 96),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3025 63),Z6456,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3974 u76 76),(R Z7217 u82 82),(R u79 Z555 79)⟩,⟨Z1371,(R (R Z5010 u76 76) u96 96),Z1371,Z1371⟩,⟨Z2352,Z5978,Z2352,Z2352⟩,⟨Z3197,Z6620,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z738 15),Z4418,Z7422,(R u15 Z738 15)⟩,⟨Z1512,Z5182,Z1512,Z1512⟩,⟨(R u49 Z2597 49),Z6100,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,(R Z6763 u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,Z6833,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R Z4514 u36 36) u96 96),Z7567,(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5483,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6134,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3593,Z6972,(R u1 Z201 1)⟩,⟨(R u22 Z1081 22),(R Z4737 u76 76),(R (R Z7838 u110 110) u118 118),(R u22 Z1081 22)⟩,⟨Z1885,(R Z5613 u36 36),Z1885,Z1885⟩,⟨(R u49 Z2920 49),Z6260,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3774,Z7109,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1296,(R Z4918 u76 76),Z1296,Z1296⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5783 u36 36),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3086,(R Z6518 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4078 u76 76) u96 96),(R Z7247 u82 82),(R u15 Z634 15)⟩,⟨Z1410,(R Z5047 u76 76),Z1410,Z1410⟩,⟨(R Z2478 u40 40),(R Z6023 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R Z6699 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,Z6888,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4568 u36 36),Z7622,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5530,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6166,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3641,Z6998,(R u22 Z250 22)⟩,⟨Z1141,Z4764,Z1141,Z1141⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5662 u96 96),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2961,Z6314,Z2961,Z2961⟩⟩,⟨⟨Z455,Z3842,(R Z7150 u118 118),Z455⟩,⟨Z1314,(R Z4973 u76 76),Z1314,Z1314⟩,⟨(R Z2237 u108 108),Z5856,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3123 u108 108),Z6547,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z688,(R Z4120 u76 76),Z7296,Z688⟩,⟨Z1470,Z5111,Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6051,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,Z6719,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R Z6907 u82 82),(R u1 Z90 1)⟩,⟨(R u84 Z949 84),Z4628,(R Z7650 u118 118),(R u84 Z949 84)⟩,⟨Z1782,(R Z5550 u36 36),Z1782,Z1782⟩,⟨(R u22 Z2768 22),(R Z6195 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z314 15),Z3688,(R Z7045 u82 82),(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4839 u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5714 u36 36) u96 96),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3004,Z6428,Z3004,Z3004⟩⟩,⟨⟨Z502,Z3877,(R Z7189 u82 82),Z502⟩,⟨Z1341,(R (R Z4991 u76 76) u96 96),Z1341,Z1341⟩,⟨Z2302,(R Z5938 u110 110),Z2302,Z2302⟩,⟨(R u127 Z3165 127),Z6580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4374,Z7350,(R Z720 u110 110)⟩,⟨Z1500,(R Z5146 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z6080,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),Z6745,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z6931,Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4696,(R Z7719 u110 110),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1813,Z5582,Z1813,Z1813⟩,⟨(R u127 Z2850 127),(R Z6224 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3742,Z7067,(R Z375 u40 40)⟩,⟨Z1268,Z4894,Z1268,Z1268⟩,⟨Z2083,(R Z5752 u96 96),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6464,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z567,(R Z4008 u96 96),(R Z7227 u82 82),Z567⟩,⟨Z1382,(R (R Z5016 u36 36) u76 76),Z1382,Z1382⟩,⟨(R (R Z2370 u38 38) u42 42),Z5984,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3201,Z6628,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z743 79),(R Z4428 u96 96),(R Z7430 u110 110),(R u79 Z743 79)⟩,⟨Z1516,Z5189,Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z6107,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3337,(R Z6777 u118 118),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,Z6807,(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4464,(R Z7440 u110 110),(R u79 Z748 79)⟩,⟨Z1532,Z5429,Z1532,Z1532⟩,⟨(R u113 Z2632 113),Z6119,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3574,(R Z6942 u110 110),(R (R Z165 u20 20) u36 36)⟩,⟨(R u22 Z1027 22),Z4710,Z7731,(R u22 Z1027 22)⟩,⟨Z1847,(R Z5587 u96 96),Z1847,Z1847⟩,⟨Z2870,(R Z6231 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u88 Z382 88),Z3758,Z7079,(R u88 Z382 88)⟩,⟨Z1285,Z4901,Z1285,Z1285⟩,⟨(R Z2108 u42 42),(R Z5766 u36 36),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6487 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4034,(R (R Z7234 u82 82) u110 110),(R u44 Z580 44)⟩,⟨Z1392,(R Z5030 u76 76),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5991,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3226 u110 110),Z6664,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3418,Z6839,(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R Z4534 u96 96),Z7577,(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5504,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2681,Z6147,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3615,Z6979,(R u65 Z221 65)⟩,⟨(R u22 Z1086 22),(R Z4743 u76 76),(R Z7852 u118 118),(R u22 Z1086 22)⟩,⟨(R Z1895 u38 38),Z5630,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u49 Z2930 49),Z6283,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3800,Z7117,(R u1 Z423 1)⟩,⟨Z1301,(R (R Z4956 u36 36) u76 76),Z1301,Z1301⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5788 u36 36),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3093,(R Z6526 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z656 79),(R Z4090 u76 76),(R (R Z7255 u82 82) u118 118),(R u79 Z656 79)⟩,⟨(R Z1420 u20 20),(R Z5052 u76 76),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2514 49),Z6032,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z6706,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z6893,(R u1 Z44 1)⟩,⟨(R u22 Z881 22),(R Z4575 u36 36),Z7633,(R u22 Z881 22)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5537 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6176 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3649,(R (R Z7032 u110 110) u118 118),(R u102 Z277 102)⟩,⟨(R Z1154 u24 24),(R Z4815 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1977,Z5683,Z1977,Z1977⟩,⟨(R Z2988 u42 42),(R Z6342 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z470,Z3854,(R Z7173 u82 82),Z470⟩,⟨Z1321,(R Z4978 u76 76),Z1321,Z1321⟩,⟨(R u44 Z2249 44),Z5863,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3128 63),Z6559,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,Z4158,Z7322,Z694⟩,⟨Z1481,(R Z5117 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z6058,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z6728,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3533,(R Z6914 u82 82),(R u1 Z104 1)⟩,⟨Z960,Z4642,(R Z7684 u110 110),Z960⟩,⟨(R Z1789 u36 36),Z5564,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6202 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3704,(R Z7052 u82 82),(R u79 Z328 79)⟩,⟨Z1239,(R Z4860 u36 36),Z1239,Z1239⟩,⟨(R u104 Z2064 104),(R Z5731 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3009,(R Z6444 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z512,Z3885,(R Z7196 u82 82),Z512⟩,⟨Z1362,(R Z5001 u76 76),Z1362,Z1362⟩,⟨Z2319,Z5959,Z2319,Z2319⟩,⟨Z3183,(R Z6595 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z727 15),Z4390,Z7361,(R u15 Z727 15)⟩,⟨(R u22 Z1505 22),(R Z5153 u36 36),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2569 113),Z6091,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,(R Z6751 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R Z6816 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),Z4482,(R Z7451 u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5462 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z6123,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3579,Z6959,(R u84 Z177 84)⟩,⟨Z1065,Z4718,(R (R Z7764 u110 110) u118 118),Z1065⟩,⟨Z1854,(R Z5604 u96 96),Z1854,Z1854⟩,⟨(R (R Z2883 u24 24) u40 40),Z6241,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z390,Z3763,Z7096,Z390⟩,⟨Z1289,(R Z4909 u76 76),Z1289,Z1289⟩,⟨(R u106 Z2115 106),(R Z5776 u36 36),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3063 127),Z6492,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4046,(R Z7238 u82 82),(R u44 Z585 44)⟩,⟨Z1397,(R Z5034 u76 76),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5999,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),Z6670,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z6861 u118 118),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R Z4544 u96 96),(R Z7586 u118 118),(R u79 Z786 79)⟩,⟨(R Z1630 u24 24),(R Z5511 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2688 84),Z6158,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,Z6984,(R u65 Z232 65)⟩,⟨(R u22 Z1096 22),(R Z4748 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u102 Z1900 102),Z5650,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2946 113),Z6292,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3826,(R Z7126 u118 118),(R u65 Z440 65)⟩,⟨Z1305,(R Z4964 u76 76),Z1305,Z1305⟩,⟨(R u44 Z2193 44),Z5828,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3110,Z6531,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z660 79),(R Z4104 u76 76),(R (R Z7287 u82 82) u110 110),(R u79 Z660 79)⟩,⟨(R u84 Z1435 84),(R Z5056 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2518 49),(R Z6036 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z6711 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R Z6899 u118 118),(R u65 Z65 65)⟩,⟨Z934,(R Z4582 u36 36),(R Z7639 u110 110),Z934⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5541 u96 96),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2744 113),(R Z6185 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3665,(R Z7037 u82 82),(R u102 Z291 102)⟩,⟨(R u88 Z1161 88),Z4821,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1999 u40 40),Z5702,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2992,Z6404,Z2992,Z2992⟩⟩,⟨⟨(R Z482 u42 42),Z3864,(R Z7179 u82 82),(R Z482 u42 42)⟩,⟨Z1330,(R Z4983 u76 76),Z1330,Z1330⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),Z5870,(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u127 Z3151 127),(R Z6564 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,Z4174,Z7331,Z705⟩,⟨Z1492,Z5136,Z1492,Z1492⟩,⟨(R u113 Z2540 113),Z6066,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),Z6732,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,Z6919,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4678,Z7691,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1799,Z5575,Z1799,Z1799⟩,⟨(R u63 Z2826 63),(R Z6211 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3730,Z7057,(R u79 Z343 79)⟩,⟨Z1257,(R Z4865 u36 36),Z1257,Z1257⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5745 u96 96),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z3018,Z6452,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z3943,(R Z7201 u82 82),(R u15 Z531 15)⟩,⟨Z1367,(R (R Z5007 u76 76) u96 96),Z1367,Z1367⟩,⟨(R Z2345 u110 110),Z5968,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3194,(R Z6615 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4414,(R Z7397 u118 118),(R u15 Z732 15)⟩,⟨(R u22 Z1509 22),Z5178,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2594,(R Z6096 u118 118),Z2594,Z2594⟩,⟨Z3325,(R (R Z6760 u82 82) u110 110),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R Z6827 u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4506,(R (R Z7484 u110 110) u118 118),(R u79 Z757 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5469 u36 36),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2658,Z6130,Z2658,Z2658⟩⟩,⟨⟨Z194,Z3587,(R Z6969 u118 118),Z194⟩,⟨(R Z1072 u86 86),Z4730,(R Z7796 u118 118),(R Z1072 u86 86)⟩,⟨(R u104 Z1863 104),(R Z5609 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6253,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3769,Z7106,(R u104 Z394 104)⟩,⟨Z1293,(R Z4915 u76 76),Z1293,Z1293⟩,⟨(R u106 Z2171 106),(R Z5780 u36 36),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u44 Z3079 44),Z6500,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4072 u76 76),(R (R Z7244 u82 82) u110 110),(R u15 Z622 15)⟩,⟨Z1404,(R Z5044 u76 76),Z1404,Z1404⟩,⟨Z2454,Z6019,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R Z6694 u110 110) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R Z6884 u82 82),(R u1 Z36 1)⟩,⟨Z811,(R Z4552 u96 96),Z7596,Z811⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5519,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2694,(R Z6162 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z239 65),Z3635,Z6991,(R u65 Z239 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4757 u96 96),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u102 Z1907 102),(R Z5658 u96 96),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2955 113),Z6307,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R Z7135 u118 118),(R u65 Z449 65)⟩,⟨Z1310,(R (R Z4968 u76 76) u96 96),Z1310,Z1310⟩,⟨Z2230,Z5835,Z2230,Z2230⟩,⟨(R Z3120 u108 108),Z6539,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z678,(R Z4114 u76 76),(R Z7291 u82 82),Z678⟩,⟨Z1465,(R Z5104 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z6715,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3506,(R Z6904 u82 82),(R Z87 u82 82)⟩,⟨(R Z940 u20 20),(R Z4586 u36 36),Z7643,(R Z940 u20 20)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5547 u36 36),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u22 Z2757 22),(R Z6190 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3680,(R Z7042 u82 82),(R u15 Z305 15)⟩,⟨Z1181,(R Z4827 u96 96),Z1181,Z1181⟩,⟨(R u104 Z2006 104),(R (R Z5711 u36 36) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2998,Z6411,Z2998,Z2998⟩⟩,⟨⟨Z491,Z3874,(R Z7185 u82 82),Z491⟩,⟨(R Z1338 u82 82),(R Z4988 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2295,(R Z5887 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6571,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z714,Z4188,Z7343,Z714⟩,⟨Z1496,(R Z5143 u96 96),Z1496,Z1496⟩,⟨(R u49 Z2544 49),Z6071,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),Z6737,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3557,Z6923,(R u65 Z129 65)⟩,⟨(R u84 Z1006 84),Z4688,(R Z7701 u110 110),(R u84 Z1006 84)⟩,⟨Z1809,Z5579,Z1809,Z1809⟩,⟨(R u127 Z2846 127),(R (R Z6220 u82 82) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3737,(R Z7064 u110 110),Z353⟩,⟨Z1264,Z4881,Z1264,Z1264⟩,⟨(R u104 Z2074 104),(R Z5749 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3030 63),Z6459,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3978,(R Z7224 u82 82),(R u79 Z556 79)⟩,⟨Z1376,(R (R Z5011 u76 76) u96 96),Z1376,Z1376⟩,⟨Z2358,Z5979,Z2358,Z2358⟩,⟨Z3198,(R Z6622 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z739 15),Z4419,Z7423,(R u15 Z739 15)⟩,⟨Z1513,Z5185,Z1513,Z1513⟩,⟨(R u49 Z2598 49),(R Z6102 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3331,Z6766,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R Z6835 u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R (R Z4516 u36 36) u96 96),Z7568,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5484,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6135,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3594,Z6973,(R u1 Z206 1)⟩,⟨(R u22 Z1082 22),(R Z4738 u76 76),(R Z7840 u118 118),(R u22 Z1082 22)⟩,⟨Z1886,(R Z5614 u36 36),Z1886,Z1886⟩,⟨(R u49 Z2921 49),Z6263,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3793,Z7110,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1297,(R Z4919 u76 76),Z1297,Z1297⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z5784 u36 36),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u44 Z3087 44),(R Z6519 u110 110),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4080 u76 76) u96 96),(R Z7248 u82 82),(R u79 Z645 79)⟩,⟨Z1413,(R Z5048 u76 76),Z1413,Z1413⟩,⟨(R (R Z2503 u108 108) u110 110),Z6027,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3248 127),(R Z6700 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z6889,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4569 u36 36),(R Z7629 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5531,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6168,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3642,(R Z6999 u118 118),(R u22 Z259 22)⟩,⟨Z1142,Z4767,Z1142,Z1142⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5667 u36 36),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2965,Z6316,Z2965,Z2965⟩⟩,⟨⟨Z459,Z3843,(R (R Z7168 u110 110) u118 118),Z459⟩,⟨Z1315,(R Z4974 u76 76),Z1315,Z1315⟩,⟨(R Z2238 u108 108),Z5857,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,Z6548,Z3124,Z3124⟩⟩,⟨⟨Z689,Z4134,Z7297,Z689⟩,⟨Z1471,Z5112,Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6052,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z6720,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R Z6908 u82 82),(R u1 Z91 1)⟩,⟨(R u84 Z950 84),Z4630,(R Z7658 u118 118),(R u84 Z950 84)⟩,⟨Z1783,Z5560,Z1783,Z1783⟩,⟨(R Z2774 u38 38),(R Z6196 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3697,(R Z7047 u82 82),(R u15 Z315 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4849 u36 36) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5715 u36 36) u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u106 Z3005 106),(R Z6436 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z503 106),Z3879,(R Z7190 u82 82),(R u106 Z503 106)⟩,⟨Z1343,(R (R Z4992 u36 36) u76 76),Z1343,Z1343⟩,⟨Z2303,Z5942,Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R Z6586 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4378 u96 96),(R Z7351 u118 118),(R Z721 u110 110)⟩,⟨Z1501,(R Z5147 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2548 49),(R Z6086 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3316 u96 96),(R Z6746 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z146,Z3564,Z6934,Z146⟩,⟨(R u84 Z1016 84),Z4698,Z7720,(R u84 Z1016 84)⟩,⟨Z1814,Z5583,Z1814,Z1814⟩,⟨(R u127 Z2852 127),(R (R Z6226 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3745,Z7070,(R (R Z376 u24 24) u40 40)⟩,⟨Z1273,Z4897,Z1273,Z1273⟩,⟨Z2096,(R Z5762 u36 36),Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z6472,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z568,(R Z4010 u36 36),(R Z7228 u82 82),Z568⟩,⟨Z1383,(R (R Z5017 u36 36) u76 76),Z1383,Z1383⟩,⟨(R Z2371 u42 42),Z5986,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3210,(R Z6659 u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),(R Z4430 u36 36),Z7431,(R u79 Z744 79)⟩,⟨(R u22 Z1517 22),Z5190,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2621 113),Z6108,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3341,Z6781,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z6808,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4466,Z7441,(R u79 Z749 79)⟩,⟨Z1533,(R Z5432 u96 96),Z1533,Z1533⟩,⟨(R u113 Z2633 113),Z6120,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3575,Z6943,(R (R Z166 u20 20) u36 36)⟩,⟨Z1049,Z4712,(R Z7732 u118 118),Z1049⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨(R Z2880 u40 40),(R Z6232 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 Z383 104),Z3759,(R Z7080 u118 118),(R u104 Z383 104)⟩,⟨Z1286,(R Z4906 u76 76),Z1286,Z1286⟩,⟨(R u106 Z2110 106),(R Z5767 u36 36),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3057 127),(R Z6488 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4036,(R Z7235 u82 82),(R u44 Z581 44)⟩,⟨Z1393,(R Z5031 u76 76),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5992,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6666 u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R Z6844 u110 110),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z4538 u96 96),Z7578,(R u15 Z766 15)⟩,⟨(R Z1627 u24 24),Z5505,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2682 84),Z6148,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3616,(R Z6980 u118 118),(R u65 Z225 65)⟩,⟨(R u22 Z1093 22),(R Z4745 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1896 u38 38),Z5641,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),Z6284,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3810,Z7118,(R u1 Z426 1)⟩,⟨Z1302,(R Z4958 u76 76),Z1302,Z1302⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨Z3099,(R Z6527 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),(R Z4092 u76 76),(R Z7256 u82 82),(R u79 Z657 79)⟩,⟨(R u84 Z1422 84),(R Z5053 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2515 49),(R Z6033 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z6707,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z6895,(R u1 Z45 1)⟩,⟨(R u22 Z882 22),(R Z4576 u36 36),Z7634,(R u22 Z882 22)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5538 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R Z6182 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3651,(R Z7034 u118 118),(R u102 Z282 102)⟩,⟨(R u88 Z1156 88),(R Z4816 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1989,Z5698,Z1989,Z1989⟩,⟨(R Z2989 u42 42),(R Z6344 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z471,Z3858,(R Z7176 u82 82),Z471⟩,⟨Z1324,(R Z4979 u76 76),Z1324,Z1324⟩,⟨(R u44 Z2252 44),Z5864,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3137 63),Z6560,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z695,Z4168,(R Z7328 u110 110),Z695⟩,⟨Z1482,Z5125,Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z6062,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z6729 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R (R Z6915 u82 82) u118 118),(R u65 Z115 65)⟩,⟨Z961,Z4644,(R Z7685 u118 118),Z961⟩,⟨Z1791,Z5565,Z1791,Z1791⟩,⟨(R u63 Z2815 63),(R Z6203 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3725,Z7053,(R u79 Z331 79)⟩,⟨Z1241,(R Z4862 u36 36),Z1241,Z1241⟩,⟨(R u104 Z2065 104),(R Z5739 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3010 106),Z6446,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3886,(R (R Z7198 u82 82) u110 110),(R u15 Z518 15)⟩,⟨Z1363,(R (R (R Z5002 u36 36) u76 76) u96 96),Z1363,Z1363⟩,⟨(R Z2342 u110 110),(R Z5962 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3185,(R Z6596 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z728 15),Z4400,(R Z7368 u118 118),(R u15 Z728 15)⟩,⟨Z1506,(R Z5154 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2570 113),Z6092,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,(R Z6752 u82 82),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z6817,(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4498,Z7452,(R u79 Z753 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5465 u36 36),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2645,Z6124,Z2645,Z2645⟩⟩,⟨⟨(R u84 Z183 84),Z3581,Z6960,(R u84 Z183 84)⟩,⟨Z1069,Z4720,(R Z7766 u118 118),Z1069⟩,⟨(R u104 Z1856 104),(R Z5605 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6244,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3764,Z7097,(R u88 Z391 88)⟩,⟨Z1290,(R (R Z4910 u76 76) u96 96),Z1290,Z1290⟩,⟨(R u106 Z2116 106),(R Z5777 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3068,Z6494,Z3068,Z3068⟩⟩,⟨⟨Z586,(R Z4064 u76 76),(R Z7239 u82 82),Z586⟩,⟨Z1398,(R Z5035 u76 76),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6007,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z6671,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R (R Z6879 u110 110) u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z788 79),(R Z4546 u96 96),Z7587,(R u79 Z788 79)⟩,⟨(R Z1631 u24 24),Z5515,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2689 84),Z6159,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,Z6986,(R u65 Z233 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4749 u76 76),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u102 Z1901 102),Z5652,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2947 113),Z6298,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3827,Z7127,(R u65 Z441 65)⟩,⟨Z1306,(R Z4965 u76 76),Z1306,Z1306⟩,⟨(R u44 Z2197 44),Z5832,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3112,Z6532,Z3112,Z3112⟩⟩,⟨⟨Z669,(R Z4106 u76 76),(R (R (R Z7288 u82 82) u110 110) u118 118),Z669⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5092 u36 36),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2524 49),Z6038,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R Z6712 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,Z6900,(R u65 Z66 65)⟩,⟨Z935,(R Z4583 u36 36),Z7640,Z935⟩,⟨(R u102 Z1751 102),(R Z5543 u36 36),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2745 113),(R Z6186 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3666,(R Z7038 u82 82),(R Z294 u86 86)⟩,⟨(R u88 Z1162 88),Z4822,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2001 u40 40),Z5704,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z2994 106),Z6406,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z483 u42 42),Z3866,(R Z7180 u82 82),(R Z483 u42 42)⟩,⟨Z1333,(R Z4985 u76 76),Z1333,Z1333⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5871,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u127 Z3152 127),Z6566,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,Z4176,Z7332,Z708⟩,⟨Z1493,Z5137,Z1493,Z1493⟩,⟨Z2541,Z6067,Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z6733,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,Z6920,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4680,Z7694,(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1800,Z5576,Z1800,Z1800⟩,⟨(R u127 Z2834 127),(R Z6212 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3732,Z7058,(R u79 Z344 79)⟩,⟨Z1259,(R Z4866 u36 36),Z1259,Z1259⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5746 u96 96),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3019 63),Z6454,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3959,(R Z7215 u82 82),(R u79 Z550 79)⟩,⟨Z1369,(R (R Z5008 u76 76) u96 96),Z1369,Z1369⟩,⟨Z2347,Z5970,Z2347,Z2347⟩,⟨Z3195,(R Z6616 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z735 15),Z4416,Z7412,(R u15 Z735 15)⟩,⟨Z1510,Z5179,Z1510,Z1510⟩,⟨(R u49 Z2595 49),Z6098,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3326,(R Z6761 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,Z6829,(R u65 Z19 65)⟩,⟨Z758,Z4508,(R Z7486 u118 118),Z758⟩,⟨Z1553,(R Z5471 u36 36),Z1553,Z1553⟩,⟨(R Z2668 u36 36),Z6131,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3589,Z6970,(R u1 Z199 1)⟩,⟨(R Z1074 u86 86),Z4732,(R (R Z7813 u110 110) u118 118),(R Z1074 u86 86)⟩,⟨(R Z1868 u108 108),(R Z5611 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6255,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3771,Z7107,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1294,(R Z4916 u76 76),Z1294,Z1294⟩,⟨(R u106 Z2172 106),(R Z5781 u36 36),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3084,Z6511,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z631 15),(R Z4074 u76 76),(R Z7245 u82 82),(R u15 Z631 15)⟩,⟨Z1406,(R Z5045 u76 76),Z1406,Z1406⟩,⟨(R u44 Z2466 44),Z6020,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3241 63),(R (R Z6695 u110 110) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z6885,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4558 u36 36),Z7604,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5521 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6163 u118 118),Z2700,Z2700⟩⟩,⟨⟨Z244,Z3637,Z6992,Z244⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4758 u36 36),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1917,(R Z5659 u96 96),Z1917,Z1917⟩,⟨(R u113 Z2956 113),Z6310,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3831,Z7136,(R u65 Z450 65)⟩,⟨Z1311,(R (R Z4969 u36 36) u76 76),Z1311,Z1311⟩,⟨Z2235,Z5853,Z2235,Z2235⟩,⟨(R Z3121 u108 108),Z6540,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z680,(R Z4116 u76 76),(R (R Z7292 u82 82) u118 118),Z680⟩,⟨Z1468,(R Z5105 u36 36),Z1468,Z1468⟩,⟨(R u113 Z2528 113),Z6044,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z6716,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z6905 u82 82),Z88⟩,⟨(R Z941 u20 20),(R Z4587 u36 36),Z7646,(R Z941 u20 20)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5548 u36 36),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2764,(R Z6192 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z308 15),Z3684,(R Z7043 u82 82),(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4828 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2009 104),(R (R Z5712 u36 36) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3001 106),Z6412,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z492 106),Z3875,(R (R Z7186 u82 82) u118 118),(R u106 Z492 106)⟩,⟨(R Z1339 u82 82),(R Z4989 u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2300,Z5890,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6572,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R Z4330 u36 36),Z7344,Z718⟩,⟨Z1497,(R Z5144 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2545 49),Z6078,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),Z6738,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,Z6924,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4692,Z7709,(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1811,Z5580,Z1811,Z1811⟩,⟨(R u127 Z2847 127),(R Z6222 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,Z3739,Z7065,Z354⟩,⟨Z1265,Z4890,Z1265,Z1265⟩,⟨(R u104 Z2076 104),(R Z5750 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3031 63),Z6460,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4002,(R (R Z7225 u82 82) u118 118),(R u79 Z557 79)⟩,⟨Z1377,(R (R Z5013 u36 36) u76 76),Z1377,Z1377⟩,⟨Z2364,Z5980,Z2364,Z2364⟩,⟨Z3199,(R Z6623 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z741 15),Z4422,Z7424,(R u15 Z741 15)⟩,⟨(R u22 Z1514 22),Z5187,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2607 49),(R Z6103 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3333,Z6768,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z6836,(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R Z4522 u96 96),Z7569,(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5495,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6136,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z207 1),Z3596,Z6974,(R u1 Z207 1)⟩,⟨(R u22 Z1083 22),(R Z4739 u76 76),(R Z7842 u118 118),(R u22 Z1083 22)⟩,⟨(R Z1892 u38 38),(R Z5615 u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2926 49),Z6264,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z3794,(R Z7114 u110 110),Z406⟩,⟨Z1298,(R Z4920 u76 76),Z1298,Z1298⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z5785 u36 36),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u44 Z3088 44),(R Z6520 u110 110),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4081 u36 36) u76 76),(R Z7249 u82 82),(R u79 Z646 79)⟩,⟨(R Z1415 u20 20),(R Z5049 u76 76),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u49 Z2509 49),Z6028,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z6702 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,Z6890,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4571 u36 36),(R Z7630 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5532 u36 36) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2713 49),(R Z6170 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3644,Z7000,(R u22 Z261 22)⟩,⟨(R Z1150 u24 24),(R Z4803 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u102 Z1957 102),(R Z5668 u36 36),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2978,(R Z6336 u110 110),Z2978,Z2978⟩⟩,⟨⟨Z460,Z3847,(R Z7170 u118 118),Z460⟩,⟨Z1317,(R Z4975 u76 76),Z1317,Z1317⟩,⟨(R Z2240 u108 108),Z5859,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3125 63),(R Z6555 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z690,Z4142,(R Z7305 u118 118),Z690⟩,⟨Z1478,Z5113,Z1478,Z1478⟩,⟨(R u113 Z2532 113),Z6054,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z6721,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R Z6909 u82 82),(R u1 Z92 1)⟩,⟨(R u84 Z951 84),Z4634,(R Z7665 u118 118),(R u84 Z951 84)⟩,⟨(R Z1786 u36 36),Z5561,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,(R Z6198 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z317 15),Z3699,(R (R Z7049 u82 82) u110 110),(R u15 Z317 15)⟩,⟨Z1235,(R Z4855 u96 96),Z1235,Z1235⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5716 u36 36) u96 96),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3006,Z6439,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z504 106),Z3880,(R Z7191 u82 82),(R u106 Z504 106)⟩,⟨Z1355,(R Z4998 u76 76),Z1355,Z1355⟩,⟨Z2304,Z5950,Z2304,Z2304⟩,⟨Z3175,(R Z6588 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R Z722 u110 110),(R Z4381 u36 36),Z7352,(R Z722 u110 110)⟩,⟨(R u22 Z1502 22),(R Z5149 u36 36),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2549 49),(R Z6087 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6747,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z152,Z3566,Z6935,Z152⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4704,(R Z7727 u110 110),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1815,Z5584,Z1815,Z1815⟩,⟨Z2855,(R (R Z6227 u82 82) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3746,Z7071,(R (R Z377 u24 24) u40 40)⟩,⟨Z1274,Z4898,Z1274,Z1274⟩,⟨(R Z2104 u42 42),(R Z5763 u36 36),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6480 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4018,(R Z7229 u82 82),(R u44 Z574 44)⟩,⟨Z1388,(R (R Z5018 u36 36) u76 76),Z1388,Z1388⟩,⟨(R (R Z2373 u38 38) u42 42),Z5987,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3216,(R Z6660 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z745 79),Z4438,(R Z7432 u118 118),(R u79 Z745 79)⟩,⟨(R u22 Z1518 22),Z5192,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2622 113),Z6110,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,Z6782,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z6810,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),(R Z4470 u96 96),(R Z7442 u118 118),(R u79 Z750 79)⟩,⟨Z1536,Z5441,Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z6121,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3577,(R Z6944 u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨Z1063,Z4714,(R Z7739 u118 118),Z1063⟩,⟨(R u104 Z1850 104),(R (R Z5598 u36 36) u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2881 u24 24),Z6234,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z385 88),Z3761,Z7081,(R u88 Z385 88)⟩,⟨Z1287,(R Z4907 u76 76),Z1287,Z1287⟩,⟨(R u106 Z2112 106),(R Z5774 u36 36),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3061 127),Z6490,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4038,(R (R Z7236 u82 82) u118 118),(R u44 Z583 44)⟩,⟨Z1394,(R Z5032 u76 76),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5995,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6667 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R Z6846 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z4540 u96 96),(R Z7584 u110 110),(R u15 Z767 15)⟩,⟨(R Z1628 u24 24),Z5509,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2683 84),(R Z6155 u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3617,Z6981,(R u65 Z226 65)⟩,⟨(R u22 Z1094 22),(R Z4746 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1897,Z5647,Z1897,Z1897⟩,⟨(R u113 Z2940 113),(R Z6286 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,Z7119,(R u65 Z434 65)⟩,⟨Z1303,(R Z4960 u76 76),Z1303,Z1303⟩,⟨(R u44 Z2191 44),Z5824,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3101,(R Z6528 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),(R Z4098 u76 76),(R (R Z7263 u82 82) u118 118),(R u79 Z658 79)⟩,⟨Z1424,(R Z5054 u76 76),Z1424,Z1424⟩,⟨(R u49 Z2516 49),(R Z6034 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3254 127),Z6708,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R Z6897 u110 110),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),(R Z4578 u36 36),Z7635,(R Z888 u20 20)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5539 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),(R Z6183 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z3661,Z7035,Z284⟩,⟨(R u88 Z1158 88),Z4818,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1990,Z5699,Z1990,Z1990⟩,⟨(R Z2990 u42 42),Z6346,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z480,Z3860,(R Z7177 u82 82),Z480⟩,⟨Z1326,(R (R Z4980 u76 76) u96 96),Z1326,Z1326⟩,⟨(R u44 Z2261 44),Z5868,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3139 63),(R Z6562 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z702,Z4170,Z7329,Z702⟩,⟨Z1490,(R Z5127 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6063,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),Z6730,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R Z6916 u82 82),(R u65 Z116 65)⟩,⟨Z962,Z4646,(R Z7687 u118 118),Z962⟩,⟨Z1796,Z5573,Z1796,Z1796⟩,⟨(R u63 Z2821 63),(R Z6204 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3726,Z7055,(R u79 Z340 79)⟩,⟨Z1242,(R Z4863 u36 36),Z1242,Z1242⟩,⟨(R u104 Z2066 104),(R Z5741 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z3011 106),Z6448,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3903,(R Z7199 u82 82),(R u15 Z519 15)⟩,⟨Z1364,(R (R Z5004 u76 76) u96 96),Z1364,Z1364⟩,⟨(R Z2343 u110 110),(R Z5963 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3188,Z6600,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z730 15),Z4406,(R Z7375 u118 118),(R u15 Z730 15)⟩,⟨Z1507,(R Z5155 u36 36),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R Z6094 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3322,(R Z6753 u82 82),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z6818,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z4500,(R Z7459 u118 118),(R u79 Z754 79)⟩,⟨(R Z1549 u96 96),(R Z5467 u36 36),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2647,Z6126,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z186 84),Z3582,Z6961,(R u84 Z186 84)⟩,⟨(R Z1070 u86 86),Z4722,(R Z7768 u118 118),(R Z1070 u86 86)⟩,⟨(R u104 Z1857 104),(R Z5606 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6248,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3765,Z7104,(R u104 Z392 104)⟩,⟨Z1291,(R (R Z4911 u36 36) u76 76),Z1291,Z1291⟩,⟨Z2135,(R Z5778 u36 36),Z2135,Z2135⟩,⟨Z3071,Z6495,Z3071,Z3071⟩⟩,⟨⟨Z618,(R Z4068 u76 76),(R Z7240 u82 82),Z618⟩,⟨Z1400,(R Z5042 u76 76),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6008,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z6672,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R Z6881 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),(R Z4548 u96 96),Z7594,(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5517,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2691 84),Z6160,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3632,Z6989,(R u65 Z237 65)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4750 u76 76),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R u102 Z1905 102),(R (R Z5653 u36 36) u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2952 113),Z6302,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3828,(R Z7133 u110 110),(R u65 Z446 65)⟩,⟨Z1307,(R Z4966 u76 76),Z1307,Z1307⟩,⟨(R u44 Z2198 44),Z5833,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3118 u108 108),Z6535,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z671,(R Z4108 u76 76),(R (R Z7289 u82 82) u110 110),Z671⟩,⟨Z1447,Z5094,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6039,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z6713,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R Z6901 u82 82),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z4584 u36 36),(R Z7641 u118 118),(R Z938 u20 20)⟩,⟨(R u106 Z1752 106),(R Z5545 u36 36),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2750 u118 118),(R Z6187 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z300,Z3668,(R Z7040 u82 82),Z300⟩,⟨(R u88 Z1165 88),Z4824,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2002 u40 40),Z5707,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2995,Z6408,Z2995,Z2995⟩⟩,⟨⟨(R Z484 u42 42),Z3868,(R Z7182 u82 82),(R Z484 u42 42)⟩,⟨(R Z1335 u82 82),(R Z4986 u76 76),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),Z5872,(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u127 Z3153 127),Z6567,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z709,Z4178,Z7333,Z709⟩,⟨Z1494,(R (R Z5138 u36 36) u96 96),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6068,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z6735,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,Z6921,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4682,(R Z7695 u118 118),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1801,Z5577,Z1801,Z1801⟩,⟨(R u127 Z2837 127),(R (R Z6218 u82 82) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3733,Z7060,(R u79 Z346 79)⟩,⟨Z1260,(R Z4867 u36 36),Z1260,Z1260⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5747 u96 96),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z3024 63),Z6455,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3971,(R Z7216 u82 82),(R u79 Z551 79)⟩,⟨Z1370,(R (R Z5009 u76 76) u96 96),Z1370,Z1370⟩,⟨Z2351,Z5971,Z2351,Z2351⟩,⟨Z3196,Z6619,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z737 15),Z4417,Z7413,(R u15 Z737 15)⟩,⟨(R u22 Z1511 22),Z5181,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2596 49),Z6099,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3327,(R (R Z6762 u82 82) u118 118),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z6831,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4510,(R Z7488 u118 118),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5472 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2669 u20 20),Z6132,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,Z6971,(R u1 Z200 1)⟩,⟨Z1075,(R Z4733 u76 76),(R Z7817 u118 118),Z1075⟩,⟨Z1871,(R Z5612 u36 36),Z1871,Z1871⟩,⟨Z2912,Z6256,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z397 104),Z3773,Z7108,(R u104 Z397 104)⟩,⟨Z1295,(R Z4917 u76 76),Z1295,Z1295⟩,⟨(R u106 Z2182 106),(R Z5782 u36 36),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u44 Z3085 44),Z6512,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4076 u76 76),(R (R Z7246 u82 82) u118 118),(R u15 Z632 15)⟩,⟨Z1407,(R Z5046 u76 76),Z1407,Z1407⟩,⟨(R u44 Z2467 44),(R Z6022 u118 118),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3244 63),(R (R Z6696 u110 110) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z6886,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4566 u36 36),Z7611,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5522 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6164 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z247,Z3639,Z6995,Z247⟩,⟨Z1129,Z4763,Z1129,Z1129⟩,⟨Z1923,(R Z5661 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z6311,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3832,(R Z7143 u118 118),(R u65 Z452 65)⟩,⟨Z1312,(R Z4971 u76 76),Z1312,Z1312⟩,⟨(R Z2236 u108 108),Z5855,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3122 u108 108),Z6546,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z684,(R Z4118 u76 76),Z7295,Z684⟩,⟨Z1469,Z5107,Z1469,Z1469⟩,⟨(R u113 Z2529 113),Z6050,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),Z6718,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R Z6906 u82 82),(R u1 Z89 1)⟩,⟨(R u84 Z948 84),Z4626,Z7649,(R u84 Z948 84)⟩,⟨Z1765,(R Z5549 u36 36),Z1765,Z1765⟩,⟨(R u22 Z2766 22),(R Z6194 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3686,(R Z7044 u82 82),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4836,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2029,(R (R Z5713 u36 36) u96 96),Z2029,Z2029⟩,⟨(R u106 Z3003 106),Z6416,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z495 106),Z3876,(R Z7187 u82 82),(R u106 Z495 106)⟩,⟨(R Z1340 u82 82),(R Z4990 u76 76),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2301,Z5930,Z2301,Z2301⟩,⟨(R u127 Z3164 127),Z6579,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4364,(R Z7349 u110 110),(R Z719 u110 110)⟩,⟨Z1499,(R Z5145 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z6079,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R Z6744 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z139,Z3561,(R Z6930 u118 118),Z139⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4694,(R Z7710 u118 118),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1812,Z5581,Z1812,Z1812⟩,⟨(R u127 Z2849 127),(R Z6223 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3741,(R Z7066 u118 118),(R Z374 u24 24)⟩,⟨Z1267,Z4892,Z1267,Z1267⟩,⟨(R u104 Z2081 104),(R Z5751 u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3036 63),Z6463,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4006 u96 96),(R Z7226 u82 82),(R Z562 u76 76)⟩,⟨Z1381,(R (R Z5015 u36 36) u76 76),Z1381,Z1381⟩,⟨(R (R Z2369 u38 38) u42 42),Z5983,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3200,Z6627,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R Z4426 u96 96),Z7425,(R u79 Z742 79)⟩,⟨(R u22 Z1515 22),Z5188,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2609 49),(R Z6104 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3335,Z6769,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R Z6837 u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4524 u96 96),Z7575,(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5497,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6139,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z212 1),Z3613,Z6976,(R u1 Z212 1)⟩,⟨(R u22 Z1084 22),(R (R Z4740 u76 76) u96 96),(R (R Z7849 u110 110) u118 118),(R u22 Z1084 22)⟩,⟨(R Z1893 u38 38),(R Z5616 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2927 49),Z6272,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3797,Z7115,(R u1 Z414 1)⟩,⟨Z1299,(R Z4953 u76 76),Z1299,Z1299⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5786 u36 36),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u44 Z3090 44),Z6522,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4082 u36 36) u76 76),(R (R Z7253 u82 82) u110 110),(R u79 Z647 79)⟩,⟨(R Z1418 u20 20),(R Z5050 u76 76),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2510 49),Z6030,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R Z6703 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z6891,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4573 u36 36),Z7631,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1712,(R Z5534 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2717 49),(R Z6172 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3645,(R Z7007 u118 118),(R Z269 u38 38)⟩,⟨(R Z1151 u24 24),Z4813,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5670 u36 36),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2986 u42 42),Z6338,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z462,Z3848,Z7171,Z462⟩,⟨Z1318,(R Z4976 u76 76),Z1318,Z1318⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,⟨(R u63 Z3126 63),(R Z6556 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,(R Z4146 u96 96),Z7320,Z691⟩,⟨Z1479,Z5114,Z1479,Z1479⟩,⟨(R u113 Z2533 113),Z6055,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z6723,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R Z6911 u82 82),(R u1 Z100 1)⟩,⟨(R u84 Z952 84),Z4636,(R Z7676 u118 118),(R u84 Z952 84)⟩,⟨(R Z1787 u36 36),Z5562,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6199 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3701,(R Z7050 u82 82),(R u15 Z318 15)⟩,⟨Z1236,(R Z4857 u96 96),Z1236,Z1236⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5728 u96 96),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u106 Z3007 106),Z6440,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z505 106),Z3881,(R Z7192 u82 82),(R u106 Z505 106)⟩,⟨Z1356,(R Z4999 u76 76),Z1356,Z1356⟩,⟨Z2317,Z5954,Z2317,Z2317⟩,⟨Z3177,Z6591,Z3177,Z3177⟩⟩,⟨⟨(R Z723 u110 110),(R Z4382 u36 36),Z7353,(R Z723 u110 110)⟩,⟨Z1503,(R Z5151 u36 36),Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R Z6088 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z6748 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3569,Z6936,(R Z162 u20 20)⟩,⟨Z1023,Z4706,(R (R Z7728 u110 110) u118 118),Z1023⟩,⟨Z1817,Z5585,Z1817,Z1817⟩,⟨Z2859,(R (R Z6228 u82 82) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3747,Z7072,(R (R Z378 u24 24) u40 40)⟩,⟨Z1282,Z4899,Z1282,Z1282⟩,⟨(R Z2105 u42 42),(R Z5764 u36 36),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),Z6484,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u44 Z575 44),Z4026,(R Z7230 u82 82),(R u44 Z575 44)⟩,⟨Z1389,(R (R Z5019 u36 36) u76 76),Z1389,Z1389⟩,⟨(R (R Z2374 u38 38) u42 42),Z5988,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),Z6662,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4454,Z7434,(R u79 Z746 79)⟩,⟨Z1519,Z5419,Z1519,Z1519⟩,⟨(R u113 Z2623 113),Z6112,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R Z6791 u118 118),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39330 ok39330)
