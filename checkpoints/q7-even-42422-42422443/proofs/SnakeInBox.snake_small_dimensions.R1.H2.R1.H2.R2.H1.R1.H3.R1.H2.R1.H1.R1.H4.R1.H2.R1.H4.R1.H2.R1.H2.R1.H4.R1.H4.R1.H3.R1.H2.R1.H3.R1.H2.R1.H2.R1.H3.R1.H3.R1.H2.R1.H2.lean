import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s35904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 9003074038853966594068) (lf 57349)) (node (lf 6510092321) (lf 1080971125167358006) (lf 6510092321) (lf 6510092321)) (node (lf 15906611397) (lf 9298023799943902789678) (lf 15906611397) (lf 15906611397)) (node (lf 16175177901) (lf 1004410480989077554) (lf 16175177901) (lf 16175177901))) (node (node (lf 5033517067) (lf 3490135) (lf 7748515307749944885286) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 1008919577168183374) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038939215052822) (lf 8043645209526441345082) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415221) (lf 1099000919121363032) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422724115) (lf 136352529055779) (lf 129757942218856) (lf 3422724115)) (node (lf 64324987412517) (lf 864770298124697616) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832853149) (lf 8265123242996786741326) (lf 14832853149) (lf 14832853149)) (node (lf 8255332443) (lf 134149546344456) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107127819) (lf 927836092177694764) (lf 6107127819) (lf 6107127819)) (node (lf 565315) (lf 9150666010240467468316) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1004396185324437524) (lf 7047274535) (lf 7047274535)) (node (lf 8658067577) (lf 9002956940865608237068) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3424567) (lf 972875381952888868) (lf 1335435)) (node (lf 1368227) (lf 1080966176089964602) (lf 1368227) (lf 1368227)) (node (lf 16174932113) (lf 864790089333997620) (lf 16174932113) (lf 16174932113)) (node (lf 16175194287) (lf 14764728412) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 3228003) (lf 129753781469226) (lf 9887652990688889487364)) (node (lf 11142112669538808283150) (lf 1117012562409111619) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120901719) (lf 1116998268757803072) (lf 8120901719) (lf 8120901719)) (node (lf 1117027414004498612) (lf 9002641686692668473352) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1946329107) (lf 107212047974416) (lf 8117540277710028996676) (lf 1946329107)) (node (lf 11437512784544503480342) (lf 9150566924451595370512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12987084341976450695256) (lf 9298276029010826690656) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732019293) (lf 8560235080896750436360) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127537679366701088780) (lf 819750800632234030) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 8855256905078282829868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161895) (lf 1044916484390510612) (lf 7584161895) (lf 7584161895)) (node (lf 17249018049) (lf 1062930883167944724) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1044942872669356068) (lf 9463472261)) (node (lf 127005338427527) (lf 981890282822516800) (lf 127005338427527) (lf 127005338427527)) (node (lf 981902380672499858) (lf 8855364995867386429492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192107241) (lf 1004421477313478724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973579) (lf 3506545) (lf 7969876243231931924530) (lf 1140973579)) (node (lf 16174669997) (lf 7084252365015470014480) (lf 16174669997) (lf 16174669997)) (node (lf 104575551798932480008470554) (lf 9298140903429819285568) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781975) (lf 972852292208590856) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 878301993364799516) (lf 9002983994349209714758) (lf 5838921751)) (node (lf 2040001) (lf 9297933718055750565916) (lf 2040001) (lf 2040001)) (node (lf 1876163) (lf 1004410478170505224) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 9395535884) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990878240020267148) (lf 1080971124630487086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745221) (lf 1116987273641525292) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355549880548) (lf 108864469516324) (lf 136355549880548) (lf 136355549880548)) (node (lf 3293453) (lf 115458653700116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 1062977062656868388) (lf 13355835527)) (node (lf 58827831877675) (lf 113260637044808) (lf 58827831877675) (lf 58827831877675)) (node (lf 6241853461) (lf 7084387493895012302902) (lf 6241853461) (lf 6241853461)) (node (lf 7852679219) (lf 990902975072010314) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 3473789) (lf 118760544075846) (lf 1187857)) (node (lf 63225878454323) (lf 6715425569931664982032) (lf 63225878454323) (lf 63225878454323)) (node (lf 1810525) (lf 1135024762163740744) (lf 1810525) (lf 1810525)) (node (lf 16712130777) (lf 7305676339897124077576) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563942549) (lf 1080971123422527516) (lf 8707836095766389784658) (lf 14563942549)) (node (lf 532543) (lf 927827290380369948) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 105012755988492) (lf 7047258149) (lf 7047258149)) (node (lf 115457138689183988937637950) (lf 118756651761676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564833) (lf 1080962877555081268) (lf 1564833) (lf 1564833)) (node (lf 15772377291) (lf 9298239971626505338924) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930667) (lf 134153237332004) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359007) (lf 8560181044298291658772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3359023) (lf 891803990382395428) (lf 90119)) (node (lf 15100813469) (lf 1135014320695902262) (lf 15100813469) (lf 15100813469)) (node (lf 61028197556295) (lf 8265069182209072152622) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 1099000916571226162) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624254603) (lf 3490139) (lf 8117513239619590307878) (lf 13624254603)) (node (lf 59926403964965) (lf 1135020366734786638) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415303) (lf 927843783054786618) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329300533) (lf 1099000919389798492) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 878296495001272336) (lf 8117459212916736180292) (lf 10134659219)) (node (lf 1387172460461703188) (lf 8265006115321614434320) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 139103322218653) (lf 8265123247394833252438) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599027) (lf 8117450172732132589576) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 981879287706239020) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 882786897200971796) (lf 16577798375) (lf 16577798375)) (node (lf 8658034801) (lf 8560280119092047478796) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 13556596772) (lf 7158066364012550996100)) (node (lf 3020201989) (lf 1135009371618508858) (lf 3020201989) (lf 3020201989)) (node (lf 16175079569) (lf 8265006135112823734324) (lf 16175079569) (lf 16175079569)) (node (lf 16040911023) (lf 15571083368) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246859) (lf 3539303) (lf 8707746001783609655338) (lf 10537246859)) (node (lf 11745452199) (lf 1080987066810892384) (lf 11745452199) (lf 11745452199)) (node (lf 6510288969) (lf 8265069192104676802624) (lf 6510288969) (lf 6510288969)) (node (lf 8121147495) (lf 81372987424776) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 1008895936393117712) (lf 8560280149878373056580) (lf 10182836931262867980292)) (node (lf 12282290327) (lf 9298167898639304491024) (lf 12282290327) (lf 12282290327)) (node (lf 12987084341976450662432) (lf 1004384089891045384) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025499227619436) (lf 8707836055084459556872) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164982626875768844) (lf 864786796906020910) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118211393151111) (lf 7600923344060025405484) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 91265840758820) (lf 66528037642313) (lf 66528037642313)) (node (lf 9482761497348356702400) (lf 7748380189865518874644) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 1044943972181000228) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1008911880586788928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241853523) (lf 8855401024664405458996) (lf 6241853523) (lf 6241853523)) (node (lf 1974511) (lf 1062957271447494724) (lf 1974511) (lf 1974511))) (node (node (lf 3154239499) (lf 3408249) (lf 8560181060790966075442) (lf 3154239499)) (node (lf 12953428113) (lf 9297861653864642740240) (lf 12953428113) (lf 12953428113)) (node (lf 138003542139091) (lf 9150666030031676768320) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 1098953083654012936) (lf 2039929) (lf 2039929))) (node (node (lf 1761431) (lf 878307490923020316) (lf 9003056051943247773766) (lf 1761431)) (node (lf 67623924949035) (lf 7600869292068403839004) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 1004418174752014344) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703836) (lf 945832893064970252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270351) (lf 1135014320159031342) (lf 270351) (lf 270351)) (node (lf 12101532535098123534404) (lf 9150512896649229615148) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315742763) (lf 115461539381284) (lf 7315742763) (lf 7315742763)) (node (lf 3440913) (lf 129752305074196) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7453250308979743342630) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 123151745351715) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852499013) (lf 7600923349557583544374) (lf 7852499013) (lf 7852499013)) (node (lf 7718199347) (lf 1004421478253002834) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 127556905664586) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 7896017190651223769104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369947) (lf 1135026961187029064) (lf 8389369947) (lf 8389369947)) (node (lf 136905641238745) (lf 7305712368694143107080) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319049) (lf 1135014318951071772) (lf 9003056058540317540434) (lf 1319049)) (node (lf 1581247) (lf 1080949679992668188) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 9396019212) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 134149814779916) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 837769597188259894) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 810743595270570030) (lf 1810635) (lf 1810635)) (node (lf 110016824881924623630630956) (lf 14966636582) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522847) (lf 7969939277134040809492) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 1098969576328445988) (lf 1204357)) (node (lf 12953329809) (lf 107214866546746) (lf 12953329809) (lf 12953329809)) (node (lf 16040714439) (lf 7896026217641687826484) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 13288333382) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3375457) (lf 9003001991155533185062) (lf 13624369291)) (node (lf 11611234445) (lf 1008923977362178134) (lf 11611234445) (lf 11611234445)) (node (lf 9076798002144061571270) (lf 1135009369000837178) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 630578717038575624) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 819744752043212816) (lf 8117477227315245695044) (lf 12013723795)) (node (lf 134702322573461) (lf 963849490866438160) (lf 134702322573461) (lf 134702322573461)) (node (lf 778331) (lf 9150666042126304673878) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 7969885227341442498568) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 1080958479508570156) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 8043591158634331406380) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 909808494965243924) (lf 16040911015) (lf 16040911015)) (node (lf 8657969217) (lf 9932406804) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 15570108452) (lf 2483101701)) (node (lf 1368103) (lf 105557948653632) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 927840484519903284) (lf 5839151123) (lf 5839151123)) (node (lf 62129856946281) (lf 16376389748) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537279629) (lf 3309933) (lf 8707836073776157229098) (lf 10537279629)) (node (lf 16040452263) (lf 1135030264486920288) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930391) (lf 8043744292016778559552) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798647) (lf 7969660047360073564168) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 1134996725959720976) (lf 9003074065242245660740) (lf 10537312389)) (node (lf 1499317) (lf 7084324429206577840156) (lf 1499317) (lf 1499317)) (node (lf 9445746397716005191840) (lf 747672311309844488) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 14020102025498824900700) (lf 8707908112678497615880) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 88521223348365) (lf 927848737299611694) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 8855301941074556616748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820872) (lf 105015306240036) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3219847) (lf 97866467393556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 990907372917112868) (lf 2617319431)) (node (lf 7046750217) (lf 1080969474624847936) (lf 7046750217) (lf 7046750217)) (node (lf 6241804357) (lf 9150566944242804670516) (lf 6241804357) (lf 6241804357)) (node (lf 1974509) (lf 972886377539240006) (lf 1974509) (lf 1974509))) (node (node (lf 9731956871) (lf 3506553) (lf 9003056040948131495986) (lf 9731956871)) (node (lf 105564794618000) (lf 774698305577123856) (lf 105564794618000) (lf 105564794618000)) (node (lf 120410684874907) (lf 981897974504865864) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515480) (lf 7305658325498614562824) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10134659209) (lf 963859940924637212) (lf 8560262138778398425162) (lf 10134659209)) (node (lf 138001260109995) (lf 9150395794262824747036) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 1044940126038065160) (lf 1925283) (lf 1925283)) (node (lf 1056879) (lf 1062926485121433612) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 864790095440904244) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 8265123224305089069100) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 118753631862820) (lf 16846266603) (lf 16846266603)) (node (lf 3178773) (lf 7748515297854340235284) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4899020805) (lf 3539279) (lf 107763280150566) (lf 4899020805)) (node (lf 129204361732267) (lf 131952334995528) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544308438262711205956) (lf 1080963973643829302) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16443662515) (lf 1062964968028889170) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971768328) (lf 3506559) (lf 134154512400466) (lf 1224996691971768328)) (node (lf 102816619585683) (lf 9150395787665754980368) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321693) (lf 1117024657037197384) (lf 6510321693) (lf 6510321693)) (node (lf 17249018073) (lf 107761266884616) (lf 17249018073) (lf 17249018073))) (node (node (lf 972865490509791368) (lf 878301994438541356) (lf 9003002018643323879512) (lf 972865490509791368)) (node (lf 1581121) (lf 8265069172313467502620) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1004421473555382284) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 8560172032700990390284) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 107214598111286) (lf 1826967) (lf 1826967)) (node (lf 15906611403) (lf 9297969756748374245422) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314358828) (lf 1004418176765280294) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309861) (lf 9002956945263654748180) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 1044928579017981988) (lf 1204359)) (node (lf 303139) (lf 981886984287633466) (lf 303139) (lf 303139)) (node (lf 1843407) (lf 9297978767246163886132) (lf 1843407) (lf 1843407)) (node (lf 7449731119) (lf 14093639762) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740152582155) (lf 3490145) (lf 108863060230186) (lf 24740152582155)) (node (lf 129753983303820) (lf 1135024766928781398) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798001593970114710) (lf 963875879145504832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 7231754255613330292744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 8117513256112264724548) (lf 14161436819)) (node (lf 30239992635415) (lf 1134986279256653840) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 9150666044325327929434) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 9002902895471056437256) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 972858889748545556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050849) (lf 945837291111481364) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 909834881834975268) (lf 4630618117)) (node (lf 3691307015) (lf 963875879145439267) (lf 3691307015) (lf 3691307015)) (node (lf 102158438020456222074355730) (lf 1116991671688036404) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657386792662171752) (lf 1004413780731969604) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11610988677) (lf 3408241) (lf 120958225186866) (lf 11610988677)) (node (lf 131403384938639) (lf 1135039060579942512) (lf 131403384938639) (lf 131403384938639)) (node (lf 136354476007638) (lf 9298122889031309770816) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130775) (lf 801715503818375176) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 783715955829489692) (lf 9002956972751445442630) (lf 810733704834072708)) (node (lf 2039991) (lf 8043555121041219354652) (lf 2039991) (lf 2039991)) (node (lf 106994141370981130044981282) (lf 12818907144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 7231790286609372577804) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 720662262378037388) (lf 981891932828155950) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 963864884029227052) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 1826852) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 8560090972305744085012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 1062968266563715108) (lf 10134560903)) (node (lf 162734700527624) (lf 1135012667535654947) (lf 162734700527624) (lf 162734700527624)) (node (lf 5570600981) (lf 9298167918430513791028) (lf 5570600981) (lf 5570600981)) (node (lf 2105585) (lf 1062958370959122502) (lf 2105585) (lf 2105585))) (node (node (lf 11745222791) (lf 3375485) (lf 120959433146436) (lf 11745222791)) (node (lf 131954281660560) (lf 8855211853688846254096) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191345281055680184474) (lf 981902372551442504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 8707610875103090622472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14563860617) (lf 1008892084880695324) (lf 9003056054142271029322) (lf 14563860617)) (node (lf 1126004372998078634) (lf 8043645193033766928412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8929278100447367282850) (lf 1098983321566609416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007711) (lf 93467883945996) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 963877534721294388) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 8855446056262632734764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 127556167467044) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 8707745989688981749780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1812045835) (lf 3359063) (lf 120957419880486) (lf 1812045835)) (node (lf 129205167055019) (lf 138549404860488) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106587207) (lf 8855401025763917086774) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315699) (lf 1044953867785855064) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187981) (lf 102265520676922) (lf 134154915053656) (lf 1187981)) (node (lf 8929061900174174208146) (lf 8264961079325340647440) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101305051) (lf 8265105228598277226574) (lf 15101305051) (lf 15101305051)) (node (lf 8389615731) (lf 118756383326216) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 878307491996762156) (lf 9003056064037875679324) (lf 3959660571)) (node (lf 1441222253865320480) (lf 8855419025868775440412) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 81370236092436) (lf 16443547845) (lf 16443547845)) (node (lf 1958111) (lf 8560181039900245147660) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 981891933365026870) (lf 4362346525) (lf 4362346525)) (node (lf 1613965) (lf 7896071250339426730030) (lf 1613965) (lf 1613965)) (node (lf 15906726061) (lf 1099000915765919782) (lf 15906726061) (lf 15906726061)) (node (lf 3457321) (lf 9002983966861419020308) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 765703198936973348) (lf 90117)) (node (lf 1319069) (lf 1116992774085738550) (lf 1319069) (lf 1319069)) (node (lf 14832672909) (lf 1008901980485648430) (lf 14832672909) (lf 14832672909)) (node (lf 16980484325) (lf 909824987639660594) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3359067) (lf 7969876236634862157862) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 1008919579315667022) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748167) (lf 8265006138411358617658) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 1044956066809110620) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570207763) (lf 734172510832263184) (lf 134155988795496) (lf 5570207763)) (node (lf 64324987412501) (lf 7600923328666862616592) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 9150593980134220103758) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332411) (lf 7305793433487435923464) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107389979) (lf 927848737165393964) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 9298239962830412316700) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004400583371014164) (lf 6912794663) (lf 6912794663)) (node (lf 8658067569) (lf 8560262104693537964044) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3506487) (lf 1044932977064558628) (lf 1597579)) (node (lf 1400995) (lf 1080971125435793466) (lf 1400995) (lf 1400995)) (node (lf 1974497) (lf 7600923348458071916596) (lf 1974497) (lf 1974497)) (node (lf 16040943823) (lf 14967079004) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997285959254020) (lf 3260771) (lf 7305793452179133595690) (lf 9887652997285959254020)) (node (lf 11142328850567594852366) (lf 1117012567442522202) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348809) (lf 1135012667535720512) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 666607514057605128) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3556941843) (lf 927848735286345744) (lf 8560262135479863541828) (lf 3556941843)) (node (lf 12282388647) (lf 9298140877041540218896) (lf 12282388647) (lf 12282388647)) (node (lf 12986944728738600517664) (lf 9298276037806919712880) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 70926889492573) (lf 9002956938666584981512) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10478164982626875818004) (lf 878301994572759086) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821732469624815622) (lf 837764093523214380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 1062930883168428052) (lf 8121032807) (lf 8121032807)) (node (lf 17248952545) (lf 1098959680723779604) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 1062957271447273508) (lf 10000343173)) (node (lf 819750800901554310) (lf 981890277923381312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089988771729391762) (lf 9150512901047276126260) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194349) (lf 990899676335603775) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973575) (lf 3539313) (lf 8560172053591711318066) (lf 1140973575)) (node (lf 12953444497) (lf 8043483056850111528976) (lf 12953444497) (lf 12953444497)) (node (lf 104576584825608357357961242) (lf 8855446067257749012544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 990866690986508296) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 837759151358033948) (lf 8560280150977884684358) (lf 1237139)) (node (lf 136352328237236) (lf 6641611578635998052380) (lf 136352328237236) (lf 136352328237236)) (node (lf 1876131) (lf 891817738707189768) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975724) (lf 882782497342259212) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489035404) (lf 1116988376039227438) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166948361) (lf 1135001672419442732) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 108858027065380) (lf 1925227) (lf 1925227)) (node (lf 3326221) (lf 118757188632596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 1099005860212703268) (lf 11208417415)) (node (lf 32438747488267) (lf 113262784528456) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852466245) (lf 837769591081353270) (lf 7852466245) (lf 7852466245)) (node (lf 7986896979) (lf 1044946171204460618) (lf 7986896979) (lf 7986896979))) (node (node (lf 9346855575561) (lf 3506557) (lf 120959567364166) (lf 9346855575561)) (node (lf 32439284424723) (lf 7084360451406527102992) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510321755) (lf 1008926169741606984) (lf 6510321755) (lf 6510321755)) (node (lf 141303956283625) (lf 8117333079141820743688) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220745) (lf 1116982328255512604) (lf 9002984000946279481426) (lf 1220745)) (node (lf 516155) (lf 963856087936204828) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 76972189581324) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 120955675049996) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 1080971125033140276) (lf 1826977) (lf 1826977)) (node (lf 14698504331) (lf 9298276000423524368428) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930661) (lf 134155384815652) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440927) (lf 8707754996888236507156) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 972868784883023908) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 864793393975787578) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339945998) (lf 9150666020136072118318) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 13154902084) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3539291) (lf 9002956955159259398182) (lf 11476787339)) (node (lf 59926403964941) (lf 1135020368882270286) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441649815) (lf 1008908577555415098) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 1062977062656868447) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 878297594512916496) (lf 8560181070686570725444) (lf 10403094675)) (node (lf 1387172460461588500) (lf 8855301925681393827856) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16980353181) (lf 9150566962934502342742) (lf 16980353181) (lf 16980353181)) (node (lf 16980599019) (lf 8560172030501967134728) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 981891932693938220) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 810742495758942252) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1004410478975811604) (lf 15638257863) (lf 15638257863)) (node (lf 8658034785) (lf 8707854071681992327180) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3440955) (lf 14093533220) (lf 1089541)) (node (lf 6778363941) (lf 1135014320964337722) (lf 6778363941) (lf 6778363941)) (node (lf 131956429406352) (lf 8855301945472603127860) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040714415) (lf 15838576735) (lf 16040714415) (lf 16040714415))) (node (node (lf 11610988683) (lf 3211625) (lf 8117459198623085019178) (lf 11610988683)) (node (lf 11745452175) (lf 1080987068958376032) (lf 11745452175) (lf 11745452175)) (node (lf 8120967257) (lf 8855365002464456196160) (lf 8120967257) (lf 8120967257)) (node (lf 8121147479) (lf 7231790284410349322248) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 1008913528579162128) (lf 9003002007648207601732) (lf 10537312403)) (node (lf 16577388711) (lf 9150666003643397701648) (lf 16577388711) (lf 16577388711)) (node (lf 15101305049) (lf 105012487553032) (lf 15101305049) (lf 15101305049)) (node (lf 14020102025499227619420) (lf 9002983960264349253640) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86322065875085) (lf 878307492130979886) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 7896071249239915102252) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098345) (lf 122606686879780) (lf 8121098345) (lf 8121098345)) (node (lf 3162371) (lf 8560036929110215540756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 1098987168514752548) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1008911876090257472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973368901) (lf 9150548929844295155764) (lf 5973368901) (lf 5973368901)) (node (lf 16175177961) (lf 1099000917779185732) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154239495) (lf 3424633) (lf 9002902918560800620594) (lf 3154239495)) (node (lf 16174817453) (lf 6641602564839673528336) (lf 16174817453) (lf 16174817453)) (node (lf 121510733439131) (lf 9298239982621621616704) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077785) (lf 6272640657369000624136) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 107212853280796) (lf 9003074066341757288518) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 8043591149838238384156) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892515) (lf 972852292678778888) (lf 1892515) (lf 1892515)) (node (lf 1153060609204256988) (lf 972854491231846412) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 516129) (lf 819754099167117364) (lf 516129) (lf 516129)) (node (lf 12101460469257547055112) (lf 8265105209906579554348) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8255266891) (lf 115455096930340) (lf 8255266891) (lf 8255266891)) (node (lf 3457297) (lf 134150351650836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3440975) (lf 8560054953404329705510) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 123156241842248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241689621) (lf 8265006136212335362102) (lf 6241689621) (lf 6241689621)) (node (lf 16577896691) (lf 990907373118521426) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224988445433233416) (lf 3408255) (lf 118761349382226) (lf 1224988445433233416)) (node (lf 92487031319405306755432466) (lf 8043591143241168617488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241869853) (lf 1080987063388209224) (lf 6241869853) (lf 6241869853)) (node (lf 16712114409) (lf 7969795155348894924808) (lf 16712114409) (lf 16712114409))) (node (node (lf 14563942537) (lf 783720904101576748) (lf 9003074072938827055186) (lf 14563942537)) (node (lf 1564859) (lf 1116978477548503068) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 14966423564) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 7305793435686459179020) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 878304194132918326) (lf 1826971) (lf 1826971)) (node (lf 1941707) (lf 8264952088618760306734) (lf 1941707) (lf 1941707)) (node (lf 13429734148749317144620) (lf 882796792805621798) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178789) (lf 8117513229723985657876) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 11408850980) (lf 1335429)) (node (lf 15100813457) (lf 927843788759089210) (lf 15100813457) (lf 15100813457)) (node (lf 13893165199) (lf 8264961099116549947444) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 14966898758) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3408225) (lf 8707908129171172032550) (lf 13624500363)) (node (lf 15906218155) (lf 1080981571400237142) (lf 15906218155) (lf 15906218155)) (node (lf 8191327264458147414166) (lf 8265069188806141919290) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028069) (lf 6124949611188743929864) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 878301992559493136) (lf 8707773037675025088580) (lf 14161207443)) (node (lf 16443154581) (lf 1008885487811231760) (lf 16443154581) (lf 16443154581)) (node (lf 778327) (lf 8855446081551400173658) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 8117459179931387346952) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 1080971124496269356) (lf 14698111115) (lf 14698111115)) (node (lf 6778593349) (lf 8264952087519248678956) (lf 6778593349) (lf 6778593349)) (node (lf 16577781959) (lf 1004413777510744084) (lf 16577781959) (lf 16577781959)) (node (lf 8657838145) (lf 882786895388770324) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 15838576676) (lf 4630585349)) (node (lf 3691372583) (lf 107215269199936) (lf 3691372583) (lf 3691372583)) (node (lf 7718264915) (lf 963869282075738164) (lf 7718264915) (lf 7718264915)) (node (lf 70926084186217) (lf 891820484734795844) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11611021453) (lf 3342701) (lf 8707908131370195288106) (lf 11611021453)) (node (lf 96218744414351) (lf 1117024659922944112) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101272279) (lf 8265105220901695832128) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 8559955857719852957704) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 1135014318145765392) (lf 7969939304621831503942) (lf 12147990677)) (node (lf 16711606453) (lf 774704902646890524) (lf 16711606453) (lf 16711606453)) (node (lf 843877) (lf 1004393985495842824) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 9003056017858387312648) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506840682645) (lf 963865988708352046) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 9150449846254446313516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 122607492284452) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227907) (lf 7231925398996240449556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 1098993765584617508) (lf 4764803079)) (node (lf 7046733833) (lf 1080971125838446656) (lf 7046733833) (lf 7046733833)) (node (lf 7852499027) (lf 9298140896832749518900) (lf 7852499027) (lf 7852499027)) (node (lf 17248952553) (lf 1004421477447696454) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745239183) (lf 3539321) (lf 108864805060676) (lf 11745239183)) (node (lf 131954281660588) (lf 7600833256674315042832) (lf 131954281660588) (lf 131954281660588)) (node (lf 138003407855771) (lf 1008919572671742024) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872496543863466164312) (lf 7969741112153366380552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237141) (lf 963877533110681628) (lf 9002983996548232970314) (lf 1237141)) (node (lf 138001260109979) (lf 9297969746852769595420) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 1044909887320743944) (lf 1990851) (lf 1990851)) (node (lf 1056863) (lf 1098955282677268492) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 878307492533633076) (lf 778267) (lf 778267)) (node (lf 50033081278475) (lf 8855419034664868462636) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 122610042732580) (lf 15906726059) (lf 15906726059)) (node (lf 3293461) (lf 7969876226739257507860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4899086345) (lf 3227987) (lf 111061815083046) (lf 4899086345)) (node (lf 102815948431499) (lf 131954482479176) (lf 102815948431499) (lf 102815948431499)) (node (lf 12544308438262711205908) (lf 1116992771199664182) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577880275) (lf 1099000918718709842) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187983) (lf 3539327) (lf 120960775323736) (lf 1187983)) (node (lf 6863008549520194945170) (lf 9297969740255699828752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057693) (lf 1135039055815114824) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712016089) (lf 108860778528776) (lf 16712016089) (lf 16712016089))) (node (node (lf 1269787) (lf 837764099630121004) (lf 8707908156658962727000) (lf 1269787)) (node (lf 175926223028256) (lf 8265105201110486532124) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638241477) (lf 990868890211549196) (lf 15638241477) (lf 15638241477)) (node (lf 2056383) (lf 8707745985290935238668) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 927848737836482614) (lf 1564815) (lf 1564815)) (node (lf 15906463885) (lf 9150404811357684154414) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091627) (lf 972868785353195558) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326245) (lf 8117540251321749930004) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 11945787428) (lf 1335431)) (node (lf 319523) (lf 981891933633462330) (lf 319523) (lf 319523)) (node (lf 1974479) (lf 837768491569725492) (lf 1974479) (lf 1974479)) (node (lf 16175194347) (lf 14966997074) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 3514795) (lf 118758665027626) (lf 15944059559941)) (node (lf 1433647) (lf 1008926174237950042) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 981890277923422272) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 7305541231908302716936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 864770297789153296) (lf 8560235113882099269700) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 7896134284241535614992) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827031) (lf 9298239996915272777818) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 8560199052099731406856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944730714125) (lf 1135014320024813612) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 7084369473998944649260) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1004421474092253204) (lf 1908841) (lf 1908841)) (node (lf 17249050817) (lf 972858889278357524) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 945863679390810148) (lf 2483200005)) (node (lf 6912663591) (lf 963875884313002048) (lf 6912663591) (lf 6912663591)) (node (lf 120410953375891) (lf 1135006070465953844) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200723052) (lf 945863680263340100) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11611119757) (lf 3441009) (lf 127555295051826) (lf 11611119757)) (node (lf 8781505959233624260750) (lf 1135043458626453624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 8265123235300205346880) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 9127100424) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 878297595318222876) (lf 8117540278809540624454) (lf 1237015)) (node (lf 1581237) (lf 8264916049926136627228) (lf 1581237) (lf 1581237)) (node (lf 1892581) (lf 9127583752) (lf 1892581) (lf 1892581)) (node (lf 141304224719069) (lf 7748299120674179547148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 1008901984982138926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745223) (lf 981879282807144492) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582820) (lf 107764957872164) (lf 131957033582820) (lf 131957033582820)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 1098997064119549988) (lf 11208302727)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 7852417045) (lf 9150666023434607001652) (lf 7852417045) (lf 7852417045)) (node (lf 1990771) (lf 945866978798223434) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3391869) (lf 127556503011396) (lf 13892706439)) (node (lf 131954281644176) (lf 9150359758868735950864) (lf 131954281644176) (lf 131954281644176)) (node (lf 9224371956933029675162) (lf 1008923970718318664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554777) (lf 9002758780282980319240) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1777815) (lf 1008895937198424092) (lf 9003074068540780544074) (lf 1777815)) (node (lf 1126004372998078618) (lf 8265006121918684200988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 1099000913752653832) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 7231889365801174908940) (lf 974959) (lf 974959))) (node (node (lf 1319067) (lf 981891933230809140) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 9150593961442522431532) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 127550328922148) (lf 15772246187) (lf 15772246187)) (node (lf 3473693) (lf 9002893894868871446548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2885787659) (lf 3408215) (lf 127554489745446) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 138551552344136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215151174) (lf 9150666024534118629430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 1062968266563772504) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187977) (lf 117660831105059) (lf 127558113624156) (lf 1187977)) (node (lf 8929061901273685835922) (lf 7084387473004291375120) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 8855401038958056620110) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615723) (lf 120955406614536) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107144219) (lf 94568939323436) (lf 9003074078436385194076) (lf 6107144219)) (node (lf 1581217) (lf 9298140883638609985564) (lf 1581217) (lf 1581217)) (node (lf 1099008067021611204) (lf 122605478903828) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1958079) (lf 8707754992490189996044) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 1008906383028650038) (lf 6509830173) (lf 6509830173)) (node (lf 1941725) (lf 8043645202929371578414) (lf 1941725) (lf 1941725)) (node (lf 16175177957) (lf 1004410480452206634) (lf 16175177957) (lf 16175177957)) (node (lf 3506473) (lf 8560280123490093989908) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 11140382756) (lf 286725)) (node (lf 10805813393) (lf 1116999922186387510) (lf 10805813393) (lf 10805813393)) (node (lf 1062970471896088716) (lf 1080959575597318190) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906676909) (lf 972875382422962226) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 3391835) (lf 8560172046994641551398) (lf 10403029131)) (node (lf 1417261) (lf 1080977173353726030) (lf 1417261) (lf 1417261)) (node (lf 135804250415315) (lf 8855301948771138011194) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867061) (lf 1062970465587028060) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422740499) (lf 878287698908119056) (lf 134156257230956) (lf 3422740499)) (node (lf 64324987297813) (lf 7896071233846752313360) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980386013) (lf 9298167932724164952142) (lf 16980386013) (lf 16980386013)) (node (lf 8255266875) (lf 7748515291257270468616) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361555) (lf 963864889196724268) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 6641611587432091074604) (lf 614467) (lf 614467)) (node (lf 108203214782563847118569510) (lf 9932890132) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658067553) (lf 8707836057283482812428) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3522871) (lf 13153894436) (lf 1335443)) (node (lf 1466531) (lf 1116994973108994106) (lf 1466531) (lf 1466531)) (node (lf 1843345) (lf 7896071253637961613364) (lf 1843345) (lf 1843345)) (node (lf 16040943791) (lf 15570108479) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3309923) (lf 8117450191423830261802) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 1135026963804553306) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769431) (lf 7896134310629814681664) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748852) (lf 6124985639985762959368) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29139004465157) (lf 963877532305375248) (lf 8707836088069808390212) (lf 29139004465157)) (node (lf 12282388631) (lf 8855446040869469945872) (lf 12282388631) (lf 12282388631)) (node (lf 106390194929471084095537184) (lf 630578720997998600) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727329366109) (lf 8117540244724680163336) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875817996) (lf 837765199141748782) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217821735768159698950) (lf 8855274919476792344620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1062972117538930708) (lf 66528037642341) (lf 66528037642341)) (node (lf 17248952513) (lf 91269397528596) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 1098986069003108388) (lf 13221568645)) (node (lf 1035927981531652258) (lf 981891934036115520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970752647314) (lf 9298086853637220974644) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175194345) (lf 990899676537126980) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 3252619) (lf 9002893911361545863218) (lf 3154255887)) (node (lf 16174817455) (lf 8264843985735028801552) (lf 16174817455) (lf 16174817455)) (node (lf 104576584825608357357895706) (lf 9150593972437638709312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1044909887320260616) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237127) (lf 878304192388087836) (lf 9003002008747719229510) (lf 1237127)) (node (lf 1531963) (lf 6715425576528734748700) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004411577682149384) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975708) (lf 891789696731217932) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270363) (lf 1116999921649516590) (lf 270363) (lf 270363)) (node (lf 57729259970569) (lf 8265069181109560524844) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255283307) (lf 122608834625572) (lf 8255283307) (lf 8255283307)) (node (lf 3375377) (lf 120956211920916) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 6567806593440074252326) (lf 13355901063)) (node (lf 58827831894059) (lf 117660831105096) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973254165) (lf 8264979114614571089974) (lf 5973254165) (lf 5973254165)) (node (lf 7986896947) (lf 1062960569982378058) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143082815497) (lf 3539325) (lf 127556637229126) (lf 18143082815497)) (node (lf 63225878470707) (lf 810727102596153360) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057755) (lf 1080983764853276744) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283609) (lf 8560054936911655288840) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14563844233) (lf 1116999920441557020) (lf 8560280157574954451026) (lf 14563844233)) (node (lf 516151) (lf 981870486714122268) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 122604942032908) (lf 7315693637) (lf 7315693637)) (node (lf 2105591) (lf 127552744914956) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 1135006070465912884) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 6715425586424339398702) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1004400584578973734) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473695) (lf 9002902902068126203924) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 990883183660941348) (lf 1106053)) (node (lf 1581217) (lf 878307492936286266) (lf 1581217) (lf 1581217)) (node (lf 12322920488879339913230) (lf 7084369478396991160372) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211051) (lf 13154115652) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3277149) (lf 8560262118987189125158) (lf 13624270987)) (node (lf 59926403915789) (lf 981902379597906006) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 1080966172667084858) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 1099005860212703295) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 810737552788455440) (lf 8707755023276515573828) (lf 12013707411)) (node (lf 12148170901) (lf 9150449830861283524624) (lf 12148170901) (lf 12148170901)) (node (lf 1135030266232520860) (lf 9150593984532266614870) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599003) (lf 8707745983091911983112) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 1008900885470511148) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 7600869300864496861228) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 891794096455729172) (lf 15638257831) (lf 15638257831)) (node (lf 8658034753) (lf 8707908114877520871436) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3473723) (lf 14496235556) (lf 872488965)) (node (lf 3557072901) (lf 105557948629027) (lf 3557072901) (lf 3557072901)) (node (lf 1728595) (lf 9150449850652492824628) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 15839518828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720901) (lf 3178861) (lf 8560181056392919564330) (lf 86321394720901)) (node (lf 16040452267) (lf 1117015865977405536) (lf 16040452267) (lf 16040452267)) (node (lf 8120901705) (lf 9150512907644345892928) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 7305577260705321746440) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925139) (lf 1080971122617221136) (lf 8707908145663846449220) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 6641602571436743295004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821465) (lf 74773166325768) (lf 17248821465) (lf 17248821465)) (node (lf 14020102025499227553884) (lf 8560280116893024223240) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 121506572230805) (lf 107214061240366) (lf 121506572230805) (lf 121506572230805)) (node (lf 963883583311200390) (lf 8043645201829859950636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161865) (lf 105014769303588) (lf 7584161865) (lf 7584161865)) (node (lf 3187075) (lf 9002758786880050085908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3162439) (lf 1044946171204288548) (lf 882786900221427845)) (node (lf 2617548809) (lf 1008913531800387648) (lf 2617548809) (lf 2617548809)) (node (lf 7852466259) (lf 9298122882434240004148) (lf 7852466259) (lf 7852466259)) (node (lf 16175177961) (lf 909835982755938374) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 3449251) (lf 8560262125584258891826) (lf 5301985295)) (node (lf 16174653585) (lf 6715389541134645952528) (lf 16174653585) (lf 16174653585)) (node (lf 138003542139035) (lf 9298276011418640646208) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943320) (lf 91268592222216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 927831143905607708) (lf 8117513259410799607882) (lf 14429642887)) (node (lf 11585104751532957843482) (lf 8264952078723155656732) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 1004421473286946824) (lf 1990891) (lf 1990891)) (node (lf 1056891) (lf 990868890009763852) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 878301994975412276) (lf 778273) (lf 778273)) (node (lf 12101532535098123534344) (lf 8855401020266358947884) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7181262891) (lf 122609640030244) (lf 7181262891) (lf 7181262891)) (node (lf 3490065) (lf 7305793440084505690132) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1140924423) (lf 3457359) (lf 97867675353126) (lf 1140924423)) (node (lf 102816082665643) (lf 123151745351747) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852498965) (lf 8855301946572114755638) (lf 7852498965) (lf 7852498965)) (node (lf 16846332147) (lf 1004423677276291154) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784716) (lf 3441023) (lf 120960372670546) (lf 1224996691971784716)) (node (lf 92487031319406406267060242) (lf 8264952072126085890064) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725718605853) (lf 1117015860944044104) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114393) (lf 8560090965708674318344) (lf 16712114393) (lf 16712114393))) (node (node (lf 1777825) (lf 810742501865848876) (lf 8560280160873489334360) (lf 1777825)) (node (lf 1564855) (lf 1134992876326420508) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 1004418175020449804) (lf 6778560549) (lf 6778560549)) (node (lf 2056439) (lf 7748515293456293724172) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 864791194952532022) (lf 1237135) (lf 1237135)) (node (lf 1663117) (lf 8855247898978539700270) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314407980) (lf 1004410480183771174) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195173) (lf 8560235087493820203028) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 882798990016725028) (lf 1597573)) (node (lf 15101075617) (lf 927848738104918074) (lf 15101075617) (lf 15101075617)) (node (lf 16040714383) (lf 8855256909476329340980) (lf 16040714383) (lf 16040714383)) (node (lf 7449960527) (lf 13556768842) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 3440993) (lf 9003056034351061729318) (lf 1155085)) (node (lf 130303739125901) (lf 1117010368419266646) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061571222) (lf 9150566947541339553850) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028021) (lf 6272523563778688778248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013756563) (lf 837759150552727568) (lf 9002920942854914785348) (lf 12013756563)) (node (lf 134152566751380) (lf 1080943082922901520) (lf 134152566751380) (lf 134152566751380)) (node (lf 778319) (lf 9150593986731289870426) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 8560181037701221892104) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 1116987276527599660) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 8855247897879028072492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 945837291984273428) (lf 16577781927) (lf 16577781927)) (node (lf 17249050873) (lf 891794094777729044) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 16375513124) (lf 1409392645)) (node (lf 3154436103) (lf 927847087293972544) (lf 3154436103) (lf 3154436103)) (node (lf 6107586579) (lf 1008905279020531764) (lf 6107586579) (lf 6107586579)) (node (lf 13577380161132323242088) (lf 1004411581708681284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293049477) (lf 3285391) (lf 107764085456946) (lf 95118293049477)) (node (lf 131403384971431) (lf 1117024662070427760) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711885015) (lf 8855401031261475225664) (lf 16711885015) (lf 16711885015)) (node (lf 16712130803) (lf 9002677715489687502856) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925125) (lf 774708756574732316) (lf 8117513257211776352326) (lf 12147925125)) (node (lf 1581239) (lf 7600833263271384809500) (lf 1581239) (lf 1581239)) (node (lf 876645) (lf 1004396184519131144) (lf 876645) (lf 876645)) (node (lf 139105067245789) (lf 666609713080860684) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682637) (lf 963877534318641198) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964805) (lf 9298023798844391161900) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 1564708) (lf 136905372803301) (lf 136905372803301)) (node (lf 3285391) (lf 7305712375291212873748) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 990910671452045348) (lf 4765048839)) (node (lf 162734700544036) (lf 1116998271643877440) (lf 162734700544036) (lf 162734700544036)) (node (lf 6241804309) (lf 8855446060660679245876) (lf 6241804309) (lf 6241804309)) (node (lf 17248952553) (lf 990900776048754758) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 3187075) (lf 115461874925636) (lf 11745222795)) (node (lf 131953073684624) (lf 8043555114444149587984) (lf 131953073684624) (lf 131953073684624)) (node (lf 138003407790235) (lf 1117005965339246664) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710259417176) (lf 8117315064743311228936) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14563860629) (lf 981874339434151964) (lf 8560280153176907939914) (lf 14563860629)) (node (lf 138001260044443) (lf 864776895194464284) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 1062924286098661384) (lf 1990819) (lf 1990819)) (node (lf 1007735) (lf 91268860657676) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 107214463893556) (lf 188431) (lf 188431)) (node (lf 12175328519692063694914) (lf 9150566939844758159404) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 120952655151140) (lf 16040943787) (lf 16040943787)) (node (lf 3326229) (lf 8117450179329202356244) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205138888510980100) (lf 3293523) (lf 115459861659686) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 136350381572168) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308438262711091220) (lf 1135007169977581622) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16577880243) (lf 990910671653404760) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 89619861889040) (lf 127557845188696) (lf 9731940489)) (node (lf 8929061901273753084066) (lf 7084369458605781860368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8389369885) (lf 1135043453861691464) (lf 8389369885) (lf 8389369885)) (node (lf 9445854497302812360920) (lf 111059801817096) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1946378259) (lf 878304193461829676) (lf 9003056061838852423768) (lf 1946378259)) (node (lf 175930450911294) (lf 9150548916650155622428) (lf 175930450911294) (lf 175930450911294)) (node (lf 16443613413) (lf 1044912086343999500) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 9002893890470824935436) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810629) (lf 837765193034842158) (lf 1810629) (lf 1810629)) (node (lf 16175177963) (lf 1004421475300212774) (lf 16175177963) (lf 16175177963)) (node (lf 3375401) (lf 8560262109091584475156) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 882803388063301668) (lf 1597575)) (node (lf 352291) (lf 1008908582051905594) (lf 352291) (lf 352291)) (node (lf 1695889) (lf 8264979113515059462196) (lf 1695889) (lf 1695889)) (node (lf 16175194343) (lf 14497079384) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740152582149) (lf 3539297) (lf 120957688315946) (lf 24740152582149)) (node (lf 25841409253391) (lf 1008926176385433690) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510288983) (lf 1008911876090298432) (lf 6510288983) (lf 6510288983)) (node (lf 9298276040563618513076) (lf 7969624018563054534664) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220629) (lf 878307490117713936) (lf 8707809066472044118084) (lf 1220629)) (node (lf 11437512784544503578662) (lf 8265069165716397735952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827023) (lf 9150666047623862812768) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 7969939270536971042824) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 810743601377476654) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 819749695013699628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 990873288258060308) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249018097) (lf 990873288056274964) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 972885277557686308) (lf 4630683653)) (node (lf 100617059360903) (lf 963877535526600768) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092909203) (lf 8043708256622689763380) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723048) (lf 1004418178778546244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 134152364916786) (lf 6346382602072256233604)) (node (lf 12953444525) (lf 6346382602065745772560) (lf 12953444525) (lf 12953444525)) (node (lf 51133398278219) (lf 8855419045659984740416) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 882780298319003656) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 878300893853155356) (lf 8560262136579375169606) (lf 3691175955)) (node (lf 16711688373) (lf 8855211860285916020764) (lf 16711688373) (lf 16711688373)) (node (lf 1925349) (lf 14966390792) (lf 1925349) (lf 1925349)) (node (lf 141304224653533) (lf 8707529812508821061644) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990879889489084564) (lf 1008913530592428078) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964745) (lf 1008900880974020652) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093924) (lf 107758515421220) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178765) (lf 108861583835156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 1044956066809085988) (lf 13355786375)) (node (lf 32438747504683) (lf 1135012667535679552) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241853509) (lf 9298239976024551850036) (lf 6241853509) (lf 6241853509)) (node (lf 8255348851) (lf 972888576562495562) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892968591) (lf 3416479) (lf 129755526299716) (lf 13892968591)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1080981565829988424) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130805) (lf 93467615510536) (lf 16712130805) (lf 16712130805))) (node (node (lf 10805747849) (lf 1008913529384468508) (lf 8117540285406610391122) (lf 10805747849)) (node (lf 1126004372998013082) (lf 8855301932278463594524) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 666609717040283660) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 7969759128750899150860) (lf 974943) (lf 974943))) (node (node (lf 1319063) (lf 1008905283517022260) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 9298167914032467279916) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234301610) (lf 129755190755364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490077) (lf 7969885233938512265236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 129753513033766) (lf 5033271307)) (node (lf 8633913991695816810658) (lf 963883583041880142) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103366625961301253300994070) (lf 864793387868880954) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 1062972122102333528) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 119859854393379) (lf 129757136912476) (lf 1319057)) (node (lf 1482805) (lf 837748700360425488) (lf 1482805) (lf 1482805)) (node (lf 123709890977949) (lf 9150548944137946316878) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615707) (lf 127552476479496) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127827) (lf 94562832375852) (lf 9003074085033454960744) (lf 6107127827)) (node (lf 2105537) (lf 8855446047466539712540) (lf 2105537) (lf 2105537)) (node (lf 1892455) (lf 747678908379611156) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 7969939272735994298380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 1008913531129298998) (lf 4362346513) (lf 4362346513)) (node (lf 1810573) (lf 8265006131814288850990) (lf 1810573) (lf 1810573)) (node (lf 16980517101) (lf 1062972119015325738) (lf 16980517101) (lf 16980517101)) (node (lf 3522857) (lf 9003001981259928535060) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 882796790993436708) (lf 548869)) (node (lf 12953329821) (lf 1135007172595253302) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 1116988373153153070) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 1004421476105519154) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 3473755) (lf 9002893904764476096550) (lf 11476770955)) (node (lf 24741897609229) (lf 1117005970372755534) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748119) (lf 9298023806540972556346) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 1098999263142838335) (lf 8121131061) (lf 8121131061))) (node (node (lf 5570453523) (lf 774708755769425936) (lf 7969885260326791331908) (lf 5570453523)) (node (lf 1387172460461703204) (lf 8043645186436697161744) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101304989) (lf 9150666037728258162766) (lf 15101304989) (lf 15101304989)) (node (lf 8255135803) (lf 7969876220142187741192) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 963877534184423468) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 6715425585324827770924) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 14966489108) (lf 16040927463) (lf 16040927463)) (node (lf 8658067521) (lf 9002983962463372509196) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3359035) (lf 13288128548) (lf 1597587)) (node (lf 3557138469) (lf 1116999922454822970) (lf 3557138469) (lf 3557138469)) (node (lf 1974417) (lf 8043645206227906461748) (lf 1974417) (lf 1974417)) (node (lf 16040911055) (lf 15570821224) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049483) (lf 3342691) (lf 8560172049193664806954) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 1135026965952036954) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526426882121) (lf 8043708263219759530048) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 6567707497755597504520) (lf 2023543) (lf 2023543))) (node (node (lf 3557007381) (lf 981891930814890000) (lf 9002983993249698086980) (lf 3557007381)) (node (lf 16577388723) (lf 9150593946049359642640) (lf 16577388723) (lf 16577388723)) (node (lf 12987084341976450695200) (lf 666607518017028104) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 8560262102494514708488) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164980977407000588) (lf 878304193596047406) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023109831) (lf 864785691287486508) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161893) (lf 1099000914557960212) (lf 7584161893) (lf 7584161893)) (node (lf 17248821441) (lf 7231871355800711905300) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 972886377069330468) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1008911876090232867) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 8265105214304626065460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194345) (lf 1044942872669577284) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 3375481) (lf 7969885250431186681906) (lf 5301739535)) (node (lf 16174669969) (lf 8855139796094808195088) (lf 16174669969) (lf 16174669969)) (node (lf 121510733439179) (lf 9298167925027583557696) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 1062924286098178056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1499287) (lf 864780749122306076) (lf 8707908146763358076998) (lf 1499287)) (node (lf 32439015923739) (lf 7084360458003596869660) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 909801897895477256) (lf 1990887) (lf 1990887)) (node (lf 1153060609606910172) (lf 909804095509135372) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270359) (lf 1135002774548742190) (lf 270359) (lf 270359)) (node (lf 57730333745161) (lf 8855364991469339918380) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742795) (lf 111057050353700) (lf 7315742795) (lf 7315742795)) (node (lf 3408145) (lf 127553281785876) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 93469628776486) (lf 13356032135)) (node (lf 90068884532267570048622626) (lf 119859854393416) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7852466197) (lf 864791188845625398) (lf 7852466197) (lf 7852466197)) (node (lf 8255332403) (lf 972892974609006674) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 134153707094086) (lf 10035172900632860393480)) (node (lf 63225878437907) (lf 7600869285471334072336) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555816989) (lf 1117012562409111624) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018101) (lf 97865662087176) (lf 17249018101) (lf 17249018101))) (node (node (lf 1777813) (lf 1134996726765027356) (lf 9003002015344788996178) (lf 1777813)) (node (lf 516143) (lf 1008892084880998428) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 1004393985764278284) (lf 7315693605) (lf 7315693605)) (node (lf 2105583) (lf 129751768203276) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 1135014320561684532) (lf 1269903) (lf 1269903)) (node (lf 1663173) (lf 7084360467899201519662) (lf 1663173) (lf 1663173)) (node (lf 68726792429613) (lf 12819152934) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490079) (lf 9002920916466635718676) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1062940778772611108) (lf 1138821)) (node (lf 1843361) (lf 102265520717882) (lf 1843361) (lf 1843361)) (node (lf 13893198023) (lf 819754093060210740) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 14966882372) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3318163) (lf 8560280133385698639910) (lf 11476885643)) (node (lf 1351139264859242508) (lf 1008923975214694486) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 118211661586583) (lf 1116994970222919738) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 5460866824533992112136) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161191059) (lf 878300893047848976) (lf 9002902928456405270596) (lf 14161191059)) (node (lf 16443154611) (lf 9298023783451228373008) (lf 16443154611) (lf 16443154611)) (node (lf 794719) (lf 9298167937122211463254) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 9002893888271801679880) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 1008913530458210348) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 7896017206044386557996) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1004411578487455764) (lf 16040911047) (lf 16040911047)) (node (lf 8657969249) (lf 9003056020057410568204) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 14764703780) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 105564055601216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6107619411) (lf 9298023803242437673012) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 16375513183) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 3244397) (lf 8560262121186212380714) (lf 95118293082253)) (node (lf 11745419407) (lf 1135030262339436640) (lf 11745419407) (lf 11745419407)) (node (lf 66526963769417) (lf 9298086860234290741312) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986896983) (lf 7748299118475156291592) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516339626131) (lf 1116999919636250640) (lf 9003056050843736145988) (lf 99516339626131)) (node (lf 12953510069) (lf 6715389547731715719196) (lf 12953510069) (lf 12953510069)) (node (lf 15101272225) (lf 122604673597448) (lf 15101272225) (lf 15101272225)) (node (lf 14020088513050675347548) (lf 9003001974662858768392) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506572230797) (lf 927837191689322542) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 8265006130714777223212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032777) (lf 93464864047140) (lf 8121032777) (lf 8121032777)) (node (lf 3195139) (lf 93468420816916) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3211591) (lf 972892974139195428) (lf 1105927)) (node (lf 7046750245) (lf 1080969471201902627) (lf 7046750245) (lf 7046750245)) (node (lf 5973368853) (lf 8265123228703135580212) (lf 5973368853) (lf 5973368853)) (node (lf 17248952557) (lf 1004418178912763974) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956875) (lf 3473785) (lf 9002983983354093436978) (lf 9731956875)) (node (lf 16174817425) (lf 7084324422609508073488) (lf 16174817425) (lf 16174817425)) (node (lf 138003407855819) (lf 963883575726948424) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 7231871349203642138632) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 927848736091652124) (lf 9002956974950468698186) (lf 14429905047)) (node (lf 102816351084699) (lf 8855247889082935050268) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 990866691188293640) (lf 1925315) (lf 1925315)) (node (lf 1056887) (lf 1044912086343516172) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 837768497676632116) (lf 221207) (lf 221207)) (node (lf 12101532535098123517960) (lf 9150548925446248644652) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040960235) (lf 118760074313764) (lf 16040960235) (lf 16040960235)) (node (lf 3522833) (lf 7453367392674450538516) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1140924421) (lf 3490127) (lf 7969795171841569341478) (lf 1140924421)) (node (lf 96218878664843) (lf 123158389325896) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852302357) (lf 1008906378532159542) (lf 7852302357) (lf 7852302357)) (node (lf 16443662547) (lf 1044950569250971730) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784712) (lf 3473791) (lf 127557442535506) (lf 1224996691971784712)) (node (lf 133603213615283) (lf 8855247882485865283600) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389402717) (lf 1135030259721961544) (lf 8389402717) (lf 8389402717)) (node (lf 17249018089) (lf 9002812823478508863496) (lf 17249018089) (lf 17249018089))) (node (node (lf 1777801) (lf 819749701120606252) (lf 8707854113463434182744) (lf 1777801)) (node (lf 1564847) (lf 7896134290838605381660) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 972854491702034444) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 7969876222341210996748) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 878307492667850806) (lf 1564823) (lf 1564823)) (node (lf 13624713357) (lf 9150395804158429397038) (lf 13624713357) (lf 13624713357)) (node (lf 13429788191944845590572) (lf 909818390569893926) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227941) (lf 8707809040083765051412) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 972870983906312228) (lf 1138823)) (node (lf 1335331) (lf 963877535123947578) (lf 1335331) (lf 1335331)) (node (lf 8781650092016033906830) (lf 9150404814656219037748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 14966931530) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 3473761) (lf 107763548586026) (lf 15944059559947)) (node (lf 15906218125) (lf 1135024764781297750) (lf 15906218125) (lf 15906218125)) (node (lf 9076798002144061472918) (lf 927847081589669952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641205941) (lf 76974940848136) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161240211) (lf 878304191582781456) (lf 7969939303522319876164) (lf 14161240211)) (node (lf 1499191) (lf 1116971880478736400) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 9298167939321234718810) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 8707754990291166740488) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 1116999921515298860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 9150395803058917769260) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 1004418175557320724) (lf 15503777959) (lf 15503777959)) (node (lf 17249050865) (lf 909808493555646484) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 891820483057057828) (lf 2483134469)) (node (lf 6912598055) (lf 927848738507571264) (lf 6912598055) (lf 6912598055)) (node (lf 7718199315) (lf 1080962874132201524) (lf 7718199315) (lf 7718199315)) (node (lf 13577380161132323242088) (lf 909834883244310596) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 3375473) (lf 118759201898546) (lf 10537246853)) (node (lf 131403384971407) (lf 1135039058432458864) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950553) (lf 9150548936441364922432) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 765686706262540296) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 878296495806578716) (lf 8560235114981610897478) (lf 99516339626117)) (node (lf 16711688375) (lf 7895981168451274506268) (lf 16711688375) (lf 16711688375)) (node (lf 876647) (lf 9127321608) (lf 876647) (lf 876647)) (node (lf 139105067180253) (lf 81373255860236) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572181645) (lf 981880387217866798) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 927836086473392172) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 778276) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293443) (lf 7969795161945964691476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 1044953867785797668) (lf 9597689991)) (node (lf 162734700544008) (lf 1116999922857476160) (lf 162734700544008) (lf 162734700544008)) (node (lf 7852417093) (lf 9150593965840568942644) (lf 7852417093) (lf 7852417093)) (node (lf 1974505) (lf 1044943972181205062) (lf 1974505) (lf 1974505))) (node (node (lf 13892706443) (lf 3219847) (lf 118760409858116) (lf 13892706443)) (node (lf 1080969475363537040) (lf 8264916043329066860560) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 9224371956933029675210) (lf 1135020364117164104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199448) (lf 8560036922513145774088) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1237129) (lf 981891931620196380) (lf 9003002010946742485066) (lf 1237129)) (node (lf 855786745484361882) (lf 7600923335263932383260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1597603) (lf 1062972116733624328) (lf 1597603) (lf 1597603)) (node (lf 1007727) (lf 8560036924712169029644) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 927848737702264884) (lf 778255) (lf 778255)) (node (lf 12175256455500754599946) (lf 9298140892434703007788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 122610311200804) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 8560172037099036901396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79174032212100) (lf 3424597) (lf 118758396592166) (lf 79174032212100)) (node (lf 129204227498123) (lf 136352529055816) (lf 129204227498123) (lf 129204227498123)) (node (lf 1761367) (lf 8265105215404137693238) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 1004423677678944344) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940489) (lf 89620667195420) (lf 129756868477016) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 8043600150440423374864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12839492374438441861148) (lf 8043744299713359953998) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056315) (lf 115457848393736) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 864785697394393132) (lf 9003074076237361938520) (lf 1946378251)) (node (lf 1441222253865320480) (lf 8265123215508996046876) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906676933) (lf 105013292859412) (lf 15906676933) (lf 15906676933)) (node (lf 2023615) (lf 7969885229540465754124) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 981884785264377910) (lf 2214830097) (lf 2214830097)) (node (lf 1941701) (lf 864786790799114286) (lf 1941701) (lf 1941701)) (node (lf 16980484331) (lf 990883183862710310) (lf 16980484331) (lf 16980484331)) (node (lf 3424553) (lf 8707836061681529323540) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 891810587452260388) (lf 1204363)) (node (lf 417827) (lf 1008913531397734458) (lf 417827) (lf 417827)) (node (lf 16175079631) (lf 9150422829054728552500) (lf 16175079631) (lf 16175079631)) (node (lf 16175194319) (lf 14496292952) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 3162467) (lf 127554758180906) (lf 24740957921293)) (node (lf 61026049810471) (lf 1080983770423492698) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973401673) (lf 1080969471201968192) (lf 5973401673) (lf 5973401673)) (node (lf 1135043461982863540) (lf 8559919828922833928200) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 29139004465171) (lf 89619861930000) (lf 9002956971651933814852) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 8265123208911926280208) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 8117513223126915891208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10477894764999764770828) (lf 878300895061114926) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98530627489893313900199942) (lf 8264961094718503436332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1004423673115541524) (lf 62129454243913) (lf 62129454243913)) (node (lf 17249018081) (lf 1044916484390027284) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 990899676335603748) (lf 4630814725)) (node (lf 127005875364007) (lf 981890277923356707) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113218) (lf 8265069185507607035956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200706664) (lf 972885278027612228) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 3482023) (lf 7305793456577180106802) (lf 1171471)) (node (lf 11745468561) (lf 6641530507245635469328) (lf 11745468561) (lf 11745468561)) (node (lf 67626072694859) (lf 9150566950839874437184) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 891787497707962376) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659603) (lf 819744752848519196) (lf 8707836089169320017990) (lf 5838659603)) (node (lf 2039989) (lf 9150359765465805717532) (lf 2039989) (lf 2039989)) (node (lf 1990885) (lf 882780300131205128) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 747674506507878412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 1080959579020197934) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259986953) (lf 1080958476085690412) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355549880550) (lf 122608700391460) (lf 136355549880550) (lf 136355549880550)) (node (lf 3244301) (lf 111060607123476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 1098999263142838308) (lf 11208351879)) (node (lf 32438613270539) (lf 1135014321366990912) (lf 32438613270539) (lf 32438613270539)) (node (lf 7852499033) (lf 9298276004821570879540) (lf 7852499033) (lf 7852499033)) (node (lf 7852679251) (lf 1004421477716131914) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 134153572876356) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 7084333429808762830864) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956382669815962) (lf 1117010363385823304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 7231889363602151653384) (lf 16712130793) (lf 16712130793))) (node (node (lf 1319061) (lf 1080953531236483100) (lf 8560262143176444936274) (lf 1319061)) (node (lf 9224227823600260169882) (lf 9298023790048298139676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1004384090159480844) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 97865930522636) (lf 909407) (lf 909407))) (node (node (lf 1319055) (lf 1008913530995081268) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 9150666019036560490540) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 129749620613156) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 8117459186528457113620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2885804043) (lf 3473751) (lf 134151559610406) (lf 2885804043)) (node (lf 8633859947400709554314) (lf 981897981551394894) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151126) (lf 7896071256936496496698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566579) (lf 1098997064119550015) (lf 8389566579) (lf 8389566579))) (node (node (lf 1204243) (lf 123156241842243) (lf 134155183489116) (lf 1204243)) (node (lf 29140480991253) (lf 8043618164838932889616) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353243) (lf 9298122896727891165262) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 129751499767816) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644171) (lf 107213927022636) (lf 3959644171) (lf 3959644171)) (node (lf 1597507) (lf 9298167905236374257692) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 1004393986301149204) (lf 7047274567) (lf 7047274567)) (node (lf 2105473) (lf 8117513225325939146764) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 1080963977066709046) (lf 6509830161) (lf 6509830161)) (node (lf 1941645) (lf 8855301942174068244526) (lf 1941645) (lf 1941645)) (node (lf 139104396091565) (lf 14966734898) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162411) (lf 9003056024455457079316) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p35904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c24945318a2e14c226fc51909bd136e28c84da89b3146426c44dd8a3213721d9c38b076549fe1c7927ea4c3088c93045578aae4a328eac51b23a947de11291f6848f165c12352c98a8e1a723fbc8cd0fed220644d88809043233441052c784da0d5a7d6c18903713ea67d48faca58b0aac045827ea587017c06a921085731df415c81f48767019c2cb83b2a5830894387870905f5035606c80d500514afe2a4801d24214af628787930a494aee95d844d08ce118c7e852bba576116c22b8fd2a5773fa4237911688870e3c2214fa9a5763ea42379080a577116c22b8fa6a57313c494952b783f24ad60bc81a2a567116c88c52b188de116c88d52af8f16144c954842f1106221447488dd112221ec92081c708fd4ab63c584ab09e24a840fd92ab913a068c3efc8410fbd4a4e1009292a553060c383842f09854a9e3878358a4e349c481d8f9308aa40fa294c50f0a510e5e0228396a54b146c28b84b88c3b16342de461b8c3a186c2ac52a3912a232e46688caa543143c0fd84f10a494a7e65a842f19794a767548e97033a3bea13ec2a904f94a6e7ed9127089e447a94ccffd225611648b3508b8eca1db43a044438cf6110a843c7970bfe1d0a7d6cfad2116116484352979b4e39cc22c8e4aa52b3f2c878845921bd110e08c8442a527143c3c98525240a0de2260c17b085e1302948c38d0bb61562947c047052217c2946c549003a09221adc36b06b54a2e2e4807b0a7209a4453880590662012944c203250f07940de5285821e1112941d28308a2112481e5283a09e117481d528180b6092293fc5190a3610fa93ec5950b221df293dc26d06b10ba610f82e8a4f3113c22c8f06a4ef0e3c0878442a4eb116487652738e1e0d6a938d2711f3211447ce527188d6116482851fb8f2e47ea937c38f088549b61c5858b075d49ae110858d0489470606283650c261e3c904863d101347044045269818a0a92933c2050a16498a1aec36b06b949961b5870f06b9498e0c481bea4c3176c0498280a4bf1e04342872aa4bb18a43128558a4b7087403d826aa27b44f489183bf220d44f61e283b9227949668df87bca4af1e0c3955255829212528dcc3850b9a46e4928525383b607940b85251843a02041354849911e21223e9c88f0fa5493e32a86470ef949361128145022209242a382f68fab20cc3ea524b9e3e3cbc22b8f08a49315142a3871aa333165c8cc5247824e068a922c56f0b1a484a921c7730ede090415d52418956149291fc51310d221b447488bf0f8a21fc07681c7090148f63cd8746a477184c1b380c5054548e631d923791b6237445c43778f0e0dda91ac50f0f1e149a919c5670b92087403d91e704d248c68df87eaa45f484c3ca877ca45b0e2c28e851b076548ae36f86ef0ef948a60408268902b235440a5227a44e15ac2b39130a44f410c2b19044a44b0464223431f86ca0c7a3ddc033072a01d43dd8844a2ff0d848bf522380660e52123c22100ce0ac4123522186c21e3c9019209243f20d490ec8e91011068628785270342486e449921991ba1f62900c6ad2401485e31e9215a38221a2909c70b0e121562908c221048d46661109198a41f1c342818746a41b05ec262520b8c2618f2904c61304660a92903c50f040245fc2939205907a226644d8898a4070d948bf520186ca08cc30982a503aa0c828ffc70703060d2a8fec36b0e2e47ee30d877ca3f314641b587190ef947de33d811905ed070e33585590d6e1a820e0c1c103b6070a8f4c53923d217ba46bc58300aa0e8a3f6c7ed0f77235c3dd51f581ee01da8f9c70f0ef947c645787eea3df1c942f751ed8f5a210a8f5c5410a760eba8f4c8ad11aa227a8f3c219006e0a3411751e58b8e17aa8f1c0bd035606c40fa51e1872a17bc8eec847115f231445747ffa3ba1ffa8efc0fb00ed217642e91dd91aa210a8edc017001e01da8ecc6790e320be28ebc56b060a08ba8eac6c5029e12528e9c0ef11b623743e351d190ba23543de51cf8db21b8c3be51cd8daa207c47488c68be3021c05e45ed8be214d42f651cb82be054c0fa51c98b8e17ba8e3c71706b147162ac862d0cda1df2085c087055209fa084c10b021207d23a5c51d0c56105a3a4c7490ec61d2a8c8c225062246428ddc007000646ea429c88f10a5470e3b0863d11ce470647488b6909b235442e47ad8f5a21328dfc8d50ffd46f6427885e800b001400185c904d122ae0a481f4902f15fc1d047b18f6222aa3dac7b5102d213e3d8884ea377171c1ec487390c2231443951b987b246de3dc8802a34f00cc018802d0056469c7a191b587120e5a8d9c5ef2363217446a88aca35f1e0c31e51ad8cae46ae37585bea353195c2dd4865821a04e23dcc7b910c9469e7a185731e9d20064628800a34b043c09c51a381e2468644b87cb917e1f2a8cfc14b029a00a28cec145028600a28cdc0c501dd46660338248a32f209c47488d886f30d841bc519581160aac1415193861a043417b46a5813e039a34fc6a50a7e1a7a8c8c10d0ce20bda8c7c1dd03ca06fa8c6c76b0ed206b40d981f4a317077c0f381be9e230edc1e283c11e2146267af8f4106023da28c3c10d0052154c17c518580be018c0fa5183808e04e28c0c44b08ba3faa747d1811d1e00b40188f349d1f460475180371d1d4606017803500763a428bfc20106ed) (ReplayFast.packedGroup 6 0x4ca29b2c201258d4bd697a863aa6c71fcc4255361a34214a29afd21d0f894d761078530a6b70334206535983f213cc96353578e32137a9aac17503454c1e0fd809f25964c1c44b81d10f9603b2906c6ff02f20d8c279878503f6143c4488893104e486445a834d0696068c0d2872d0e56483403d85c90cc204042f588ad237e205444f826905d21ac430b88a2a6a7137462183d1260718449815351883230e46218611018e10341df863ca69f03149a6c379261e03b29a5d2f70c754d2639693478fbe23929a2c1830e0e0d327aecf5d051a42c23edc1a50fb603b29a1c07324814d060c184c4a67f077c0f68170a67b016c908533ba5a6149a99cd30f06f14cde0c584dca66b1844205533380e603ba998c59707614cbe0bd84ed265b1bf4262532b89e24b1a994c3dd09b94c9e2b39325851a479c8f885eea60f07ec983532389de4b1a984d30908154c860e8931f850e0d3298ac783262a4b2a975c42515e207dc03992eaa63b07dc20c92eb18861f3430888c10c794c6e0ca871909b918fe3ba84968c7318fc3a88638a63307e498b53159126225c45a88bd26294c5e3c88378a62b1cb43ab863aa62730e403980ef018e106c62152e9883a4ba461c531184ba0a8a987c7cd10794c362548528a6171e4c1bc530987a21012983d2cb24360692963c793258d4c160a38342a607031c20553018ae216f297fc8bd0c794bf60bc81a4a5f710642118c4318b6031c97cc6110736103297bc83f11854bd69708528a5e70e6c1e652f180b201da977c17b0dfa4bb621784c2a5d703bc063841918854ba662192e78b5a4b96308863ca5c7149c970c89911814b7e92680eea5bb21a43e252db8b5a482a96cc61905494b5e077924d0c791f6e3e587daa5ab1bf42615237a46e1cb2969c72d25a322d444952cfa34203ba963c379107a226429352c3872a4abe42487e6a55320143f4529b91462242945c18b18a1016602b805903e949ee00587e6a347468c965526981da18ec926c7cf118522fe37e88bea48b310c920c0c701dd48ce3c284f30a4920c6418889ca453046433d82f8a447003400c8138a41b1cac2b1872c85730dbc15c51e3808e478a903c21d251547861c091e0a4071aac95741a183f606823ddc3810f7547ee11092c2a3df4aec94d44c18a2213028ebc78b248146e62b191eea3370d8490346a583ee1a928c3c225230d23ce1b592c691e3144495448ef8e1647ea476c081237109f6110827c91d70d9c93448e986de49ea46ec1472499236e110924486ef0d841bb48d5851a48ca466c381244523162e69228917f144490648178706205a44dc03b23ad223e3c99202911301048fa410b8446042a151c3670545099e10e826684d708741354269843a09a2420c1fd2335149e2878526873b0e0c1ce43a387060e8a190c36506410a961b382a485430d9c15043d9870a0f6218ec36506390a9e1b382a6845f086411742ed843e0bb2175c21f05d50dd61b0837486e70d841b9439587020e521cfc383073d0e861c183a0874b0e0c1d24439870e10e2262c5110989102e28a840a8fc721043f1483f908220fa418c8411061209642088249027210440947fd90821ff23e7c8410f9d076644d81d88fbb226c3ee486f913621ba42dc89b11111f3644d87cc9067226c42d47f390661fca3e1c8330f85002e447800a8f83223c3e04875911e21d245ec8bf117921b645f886c90b322fc42c480f917e203a3fcc8bf0ff121de4668876903b233440e487d919a21f242bc8cd10ad22d646e88da910b2374442482991ba20a2403c8dd100d228e47488a28f6f23a43db488391d2220a43cc8e910f121a64748868904f23a4413481f91d2207a446c8b51119218646288608f7f23143df489f91aa227a3d5c8d50f551d86477876091cf23cc3b048a991d61d82453c8f10ec1229647687609147239c3b045859152161229cc8a30a7122864508538913f227c29c47e9914e14e23f3c8a50a7107663f381d88fcb1f940ec47e38fd207623f0c7e303b11ede3f081d880171edc00547b38f66002a3d7c7af00151eae3d5800a8fb307ec2878527112623743ec81790346236c37f872b112223a4413830306954b3620783e486970d8c1a5434d86c60d32261c511098511ee289847a88ff144c23f447d8a2611f2240c5130901103628a840c87af0e141eb43db870a0f6a1eac38507a9149628785248a43143c29045238a1e148a8c0c46523014b1611192c4a57b080495e52a786d64a9a1cbc389072d4a061109280a4ab146c92a529184464a42939c36b24e5499e0589266a50b0e3c94252cb83fe48d28bfc79322fd49462e69250a487036492152258cf648928f3c56723cd47ae02e91eaa3b308948ec51ff86c647fa46bc38311ad4a362b991b4a38f0dac8e342bb86de0aea20bc51d082d09ee111827a84ff088c13f44d78a32135a1f2c38d07c9464e1129192865b0db4196443f871e10fa1afc36b06bd0d661b5835886af0dac1ab424984420922122c2210489092e110824a8503088c140519584464652179c22505e50bde11282f6888f0e3c2234441871e1102121c22104850ec61c583b08933146c24c44978a36125a24ac51b09290bee11282fa85eb089417a42f9844a0be2141c22305050ebe1c583ae87570e2c1d543ad87160eb2222c38f0889124628d84908927)) (q (ReplayFast.packedGroup 6 0x120c93b542d8b160ec2a15c50b0e8d1dae3b58342a85315e41cb54278ae60e5aa12c65705b1508e33792848ed71dac3bb81670de950861b6836f283f016c121541d86c61bfc451541b8f224d360fe934c887b151c1d7843d093119d633c8674a8331bfc3965417841e05242988765092d505635584a70d99504e2d48638a72303349c85411829205c29c2c4e50dfa1e140fd93b927094f260ff80c7279214a2a07c0b1040a06fa26dc1950e32136a9ddc7852775503606780d10051502e3cf9402a81305e437f834aa80f1b0c19654058f0a13942935403841214c2a00c79327fd30b60ff8c2ca7ff07fc29453fd8d66050419053fb84ba4de29fcc4f303494fde41488a8a7eb19f418a53f38c2218ea9f8cb3917ae139c5a04b3989ca13cc59c52e58b564b929f7c14f09314fb635586d0a7d706140dc4113822e044c0fa53e98b5a0f329f3c1bf24c6061c14053e586d606240fa53e383120d729d9c14127654d1612e9344a7c30d349ee8378a7bf0d349eec829106d4f6e2e9827ea7b3062493953d78a12082493145c182f613ac92345bf8b7e14ec2e053d58f0607fc277939aa7a74e149e8d1a101d91f963f280eca79f010405e53cd83f64e129e5c6fd0e594efe27793bea793102c9e3c86d112d4f1616f91fea787043417953c1829e125a9dfd25725a24b2a9dec149092d4c562779314a77714949dcd2d10e55209641288e6a6771e1499d53b7871e0e3426c53b5831206f29d9c6b3063d064e1f1819309b94ec634581271ff94d463c181f70bca49a604f926890d74d4443553af80d603ba96ed2dd01dd4eb637f86fd19294eae9a381a4a69305e437f934903494c562f29314a75301442c0927aa743011c05e47d989e61f629c6c0a1270f1f0c42553558016200a08fc11f26a94dae3d8884480b3010c02c8028a6d343e47e1846f21ad4d4e9688524a653033412d938ea6273bec83c824d205d4c363869328a61741f41269032a5f748640d252e9831613f40df524d84fe48fe29e854d0d41316e2b886a098af080c0df4c43910a224a61cc379034a1f7441e4c2d818e03b2578c1490931072e578842715e210940e54c1784da49925f7c8090c752e5e0c281870051072e62b8c5b182e07240e58201185a2bc43c782c317de2e5c9744c1798ae2bc420e8c43182e03345f78c5b0f1e0b0c61692e9118620fc9854c1798b62bc461c841d188648fc60b930b185948fe308878f107a20ec44c886f117a14a420683bb0c79305e578878f05862fbc9748367172f22dc90e9209066a305a578cb9708462bc262fc18b037d312e337927696a316b40398639249a03c23f2c7cb0fc92bc65a88b9704122bc428384191872310c0638c5f0e9e1dfc298849b02ce12cc0e08c4b012a4bec1cd923e98bf316c5cb84191886184461c8b510a0e08245788c5f03fa30b43d38531096616b4625863d242a4bea62fcaf1172e106462180c718b6184461c8c518b5a01cc96b4c1f831249925cbcc5115e2315c0ff8c39172e2fbc1628c2d0f264c4c3e5889726192e5e5788c510836310c0638c3926a62e5c32b86510cb2315c0ff8b5126d24e1c3c28c5f0a161d1c3878c1f26d64c4a9c3c1ff26194dae3e2825d243a4e3a9b4c619018e224444b921d10d21f2c9c7840d01da03bc14583bf22014d4e5788c51059630b462b81ff2626466e3e5883b22fd31468cd8c5718a213bc62f82db16a2081c3cd935307fe483c9b5535389c206fc0c5936a98a32e5c62d82db15e24b2c44b88bd1122220c0ff8b5126a6177c2f28c5f0f36142c90787470e92314437b87090e1e307c0c184c507a24da404a9386a6d310142bc86a0a6a718e42d68c38a517184c0628891112e48743e588bd24764e34076519b98ae316c9458c5f27420af4616878f15e207fc5a8850b06f2466c41e886f26d6062c9b4870d26a54e869d082d8a74f1d943b68746a74b17bc9d1c7c311654e865f7928b18be315c62d878f15e207fc5a882070f364e0496584e1273f02ec3039263037e1d1c0c3939d8e164c8e1418298a517315c57881ff16a202ec94582bd264630b2945cc5b15e22fbc16c878f03fe081c945939ba7024b2a9ccc70f0e8d4e5e3c3934ca72b17f43a353938d7a1df29c8c619081519d633a877ca71f1864151538d851618ea9bdd2cd08094cae41e88990a511ee63dc87e6a63b00e405153078bb20a0a945c4e109ca4a2c0df52eb8e1a13ec3a35245818a03b25a8caf116a24c1c211924518b630e461685ad00e61e9c10a92eb263a1f143c1886918be4bec2828c4b096614c2983cb5115e207dc62b930718be4cac32c8651262630e49bd87cb112e4e262548522a657315c9c4932b18594e2e3ba82baa713316c57884f10f1e07dc293938117de0af45cb809f270f468c0398c38a60f07dc2798785270a225c3e5931318b64d649c08c2d17de0af49838b96a70b13cc9c1c7850a4d4e0644b88bd0f96224490e80c50c26482c475825101dd49162118c5b03ee1e449229316a6ff181c387879926fb14143a3537b89c2139c3a3870d18a14cae5788c5703ee4caa9bcc1790dfe0d329bbc579236922ae28d88aaa6eb1e1c9b9c3790e5a4dc645a883690b3216444b536f826204ac014536d84ba0d329a8c87d0901491641d88bd107a21bc3e6841926a249129b5c4e318a14da638693678316) (q (ReplayFast.packedGroup 6 0x93c6bf85c900f6158410c82531a52016ca7983e91c5953ce1c391bf113e09a4334829b1b060c8c1215439812a0a62716cd9f0b9200dc2b087bd115a38b4a1c54e1967234d44588e29071a146c28c92251b0653841f38d8aa9c3537c01b8561070253cc1ca8d8fa9c20edc6c754f38b920864421884b237e227c3f9925b05c2479aa77c84b299b1f0ca2a4b399a6a172445894a91c2e37f401b8e290ac22ce40cc94cc967334d42e488b12952385c6fe80371c52158459c94cda8721f0c42588b30bd6094c2d6839507ce53e259cc8b11c2e52a404a82991671346e68d84e71a3d38b627a85ee967352a46fe87710ed2145c28c83e90e8e388c59c8bdd09ce2f5a59cc5170a3213b459c8bd09a6b22c4a548e291b0252a412981631a6937f614682871bf9385e1f588b1a99a361ca7694ef1c5a385ca7985c71c52156ca7e871d0bde22c442494fb29e953f6a668d8729da53bc7168e290ab653cc70b807d29f6145c28c850d0332028c3e1884b29eb0fd46df94f529ca34bc0b28dd2a9f738a412981631a7953e60b18d40a9ef0f1446654a38332528aa7ace2929de5334a768e2d0b8e01f4a79855b0a2e14641e288cd23c2212c38e87c30146066428654f3806e00e41fa8dbe8087010c8ef54f182661432a77d4ed1c5a0a346dc54ed87f65332a75c5d3050153a62c0857f29cf36ac1d98dc4a9cb0f041ca54e386f2481495e5387a70e0e52a70c51b0a3a0f141d6805d1a515336a668d86a9bf146c28e85810afe35fc1d98d8ea9bb2dac2738ceca9b700448da54cda99a388c0b3948b29b6112422f8e72a9b73a042298e68a9b3031c0ff9361a6c203baa6bc05b06460aa412154d58a8e0eaaa69d48b1c79534608682f8a99f0c046ff54cd9c52361ca598e23299611442248e411b7e094c0b78d40a997522470d54c98ba61822a63d2e10c7553162b08037045d0c46338810d06220be2a61c323232153063288608a37b15b48de54bf8d9a229646588a4a97b1f8c44e8522a97701542c183a0a9734a8c36a522d80ba48b2a5bc51b0a32110493f80110a7e46d2a5ac6ed254952ce2bc94b1809646d2a57c51b0a3a5202a56c29b01c20b42a55c54d088d52a628c851d294f024c2ed83e4a94b19c417c54a38e3a1432a50c0170179527e46586d4a93b1dc43b48746a71f03349c7549b8bfa10aaa4cc3ff0e8d525e0fd93f70a4d040e081865f24f552560bd81a0a9271e4430881fd29234bfc1bc548f8f1e4b2c9fbd2e10c791efe3df87b2a78b1c1c9fb93c4a91b1e441ba52ffa5fe20ea9b8d3710e5535b62258d6d2917146c28c9484a91319bc93f548790920e52a42c10f0881520e1c79224a90301741d654038f0a1cc2284c7990a12500aa3fc719032a0d729b9c7870dfa4dca998c067266151f628784ef0d06475c95186d0a3e71e5c8f9547b822649ba75cc34505012bf603e8afc9d4f3a9c18083031d453a9e75383051d7151e638684d6a8ef0aa49ed54758a8a4842a39c2a9242151c62039462a8df01f4050546d82da056c0fa546b8316137aa34c2030371518e03e83d8a8bb15fc1df805307410f662e383d8a4b71724145925aa8b30c8c124544d8e1e1d0a8bdc52b22f5508619182f6a7df05242495397876a0e52910c6990e8547c636293eea37b00fc11751b380fa171c8d983d89bcf00dc0188e989bbb09cc0c8835684c307cc1b68369049e09341a181630dd6354212fc26104be08e610d8239047649ea61cc1f91871373e2ba86a28fa71fc43e981289b931bb434f4dc1907e234a6ddc78d0da2234c6d8c83f06f136b63c683789aef14f46b0c54d0d35350e06281fd272d34ae2e485ea99130b342dd4bf590421f2257ec4bd07b50b9e8f885ea83e7379ca10944d28b207ca125c07d07b107ce6f39421049607cc695802d1ac1092ea2e81f328c60fe46dd41f39a8636ec1fb836b06de379c1b682450a8a090c00b82831a8636b4027944d1bb2092c6e08dbb284234ac1df83f91ac201eca2b8db1043e0e0c2be877b03e637742ad85c905160f9c20b82e70c5e109c21185eb17ea2bf2173c21f06de0da416c9469084a1ef41738d7698c746f41ec4bf585ce22b257ec36b06da0dbc1b48afd18fa318c5fa8c8b19121864475921f111d0b9e3d582e7113d35de1b5836d06de0da463e8c6317ea322c6468c89019a48826a1d44d1bb20dac1b78de706da09142a28243002e0a0c2be85470032013c2af824b2842350c1ca88450f62212c3e188430f5a37046d683a308ee51a431785b11b9e35dc93784591b9151a61b7836905a60b6414280e1016651546b04dcf86da0da4364834302ce0c4c6e786cb1bc1519e337926ea8cb15c48da5463807e00cc69554618a9a0a0a429c8530fcd517e3ff83949a870edc1e28d42a8bb50846f3545b8a9a1a72a2cce2704a634e23b5c36d06d21daaa2bc36b06da0dbc121801905f6151c122545580f60282a29c5db01260a0aa28c5c9113d5136a268de6a89f17341ec47af909e1eba125c36d06de165c033824aa89b0db41b7926aa89715fc1ce544980ba0ec2a23c0810b9a0f6aa22c07d0145510e337869aa883046433d82faa87f012c9465437a86e0282a1ec81311cd50ce1b5836f286550ee33882f4a7474e8c051543980f6028aa1bc7bf0fdd50d60db9182a867021c13d5431877e15fc02983a2a85f) (ReplayFast.packedGroup 6 0x21528e6d1cd27f9543e40f8320a613226443785210a5213840e49308aa1b3fd417f90ccaa17221441b53ab82261112777c17b27564f2a753c6f30b7d06a67538eb505fe3bba0d3c1a7038a06a2910c76f0ece48823ecc7850fb1412e0318248a03f0d042df4f95a0963e54181901eaa131e2ca70550780ce4842a7cc06329f154167538ec8aa070de46e086d4aa031ab49124f119e4e3c4478354ff9e323ccc1db8f0ea9fb3f5c7448ffea9f71e0434286d0a9430034a5054f986520922a7bc20129d94bce3e1946e90f312cc9de485587364bcc240887910a9216642c8528805f00bc75e54f587361202a79c10d05ed44361df83c5221953b63c994e9a65645fa94dc7072535539e00f80bca9cb044c22354e1895e52e429454df8d5a1b52a6dc05d24d9535e9518528914b229436a54cb919622ea31ac897117a18d215ac2b50c59530e345868717c552d602e83aea953005c13f547ba91251ea903c28b240d47862b291e09d7307f475c4d6d89c635b2a4ac03929c94e5e01c9396a44b1e0491253f983f64fe29a7c1fd269d4ec627a93b0a40712949014e39822a38e2709c1fb1c2535fe2738d7ea3e70dac8f9426186260982a43c56523914b1e0ff92c6a5df13ac97744c189d613028ebc50f23ad48261b392089b2715b46c95451851651426f3c03f1bcd505e2599416a8fb07e41bb52e984124ba2986c4ff26194d9e2809366918b0874462410b8522042aa39c55f29ed514603d85c904d14f060848138a6d71b149e052c38ae21ba430e52978b0e16243be527f8ce20c3c350522d8b1a51ca912c4ab28f947d6356831ea34709b4a3f515fa2a245b425e915ea30b15242a085b6a1a301941d6443d8032052c21e50cb8b1e0eba7dcc77b0eea146c0a684971f6b01840fa4eb986e6487c4754e8988d211bc7fd4e779cee0c0417f8fe49cef3ed418290ca9cdb39b486883051f7139b618082ff1ffd397e93e9185049138e60f581e91c5b19d417c4e1784420e2c2cb92129c27139c29243b3894a0eca703c42f09d63faa184c2df0611188e31185589c0317943c1863a9bfb031c308840c9bf708543d385309bf3021c1404df58ece1dbc3a04df18f2a1bd26f6c611291d3696227846708ca36947254d7f82f61ec26b6c49d11e2310c2914d3383f6068a422c1ff28091ec60fd81a48cbf07e497e43b38f164fb2174c305060636ca044cd7f0112522417483b31ae239a41fa859b1162115473b43b381120fd4711844929950ba61fc80899afe1f4c1c183b30b36375c707855f05d222c432f94ed291634cc3d88d711ba639f47348e07043200fc33492c30b86171c0448e5e8f63166c174865f1162383c6b6859b05d2197ca458d7f1c1e1f4c6eb8df50b36157c01f8395108a1ec46f886c90cbe11746f684a1036e37f26fac44b1b9937c62af83b30b6218bc28b851d01f210aa6f6c44b08ba39b2699c59b05d2197ca618d329b570c3c17b4da5a91238f26bfcdb904a635fa6c0cdff05fe36e26bfc16f1a79359e020805b23e934ce6998df502de357c6d54d338b36359c6f682e9116234ca6b3c59b05d2197c2258d7e9a670fe46b3489b8432226c91888c490330aa41ae42e985d2360469988191b4a094c6a04da5a91211641298d4890330ba4a44881908ca11640b78e6890330ba4a448d331c7a113c0b78e4085d336042b082191a661f4c1c183b30a36146428e88191bda392c182845b1c7a0e3c912844124fe380407f801f0032151c32d854d07ca38e41298d4125020c5c90882e90f6a14e415485cd1bf520666c0803b0ac234cc08e87d30a36146423783b7252e37e41c79225088249fc70480ff0032151c32d82ff10320ba418b82489033521c40c4d819a6636046df8d9f88de378a6c0cd81291237326c0cd3308b236fa699cd330a7e49fc2bc83f51b3d34ce1fa8d331b0252d46cfcd9f1d12116c7364d9f88da11547394d818a361464a6d84409a6734cca448d811d12119c73b4d8188da11847404d339a66118422a8e689a6739b42278e769a531d0c28647d38fa6146c28e94e68fa71f4c699481586460d0a3e9d4af1c2516063e9822e85d7205410f889f05d6170c75c43b38afa16042bf8d29076648b46c04d8f86460bdc00c94589b0315fc7094d2984a634a2699c2530767146c28e8d45076634ca6bfd48b1be1357e12782531a6534a628d851d29d12ce6043827e8cbf22c46af865f07fe3692424c5750d41197e4588d5f1afe38a44588d5f0cbe363c6cf465f9af608646c08b391b4e197c71494df0ac20e143f388491a52362c6c9c03f072934a645883f91abd2ce64588d5f1c522ce46c78d290af2362a59ccd811671022628c851d01120f926c0c5c70b92364ca548d809a53363c6c58049809246d259ccb391af622c46af8e291a52367e1fc8d8a9a5334a46bfc3ed1b2534a61fe82190ac2537c1c3803f072a210c44f86691b0621346cf84bd07b602046c0824f04a635fca6b8d288cbf146c28c865f0cc2365ca418d829bfb22c428b851b0a32337c5b18cd919b61e2ca4a4dd787760edc7204d5783fe468a68dc21d0ab651425c1cd1b170522c64588d86967352246cb48b1967222c41f48dd71aae0f9c6df4d57a91611446e64d35a6d60e5259cce291c2e2ce46d2816304a6355a59ccd35116252a470b8dfd1c522ce4a7094df1b2e)))) (q (q (ReplayFast.packedGroup 6 0x11447914ec39daa3b0c1278f2c9e373d3c1268f568f7b51543de87c1237e1fc446294c51e3549ee02a927aa0bb3a4c1438eca9d273a4c1278e9e9e7f3d3c1288f3ea01b4174128900cac33400c1268253050e3d5a7d4cfa9049a586280cc5912031588e2259052abbb15a4831500fa01e0944830500980a2014c80447eda37a4d8c6c94075806201d43f6822ea25b15942af90608ef715842b3856d22591de63bd877900320194aee4eb5ac463aac75784571d69588eb11846f08b23c8ab11cf0f08b63c12b10c45920a5587e421884d07b55876820900704a23af2765cee5049e3b2ab0dd61b1dfa3aec1278eccac37586c81882512009586e126825320f558667d4825120c64ac47cf5617a0763e4c22d9044ac2b12b424f8a94ac270c4c0b856118b565722b07c5870ade16eab06c4a119b5582e57884b8a2ef1a648bb56098ede1d9c3a1922122ef1a4430d516b97624d945ec506b804a08949538196a0330ac4169832f0489400e80c825104a6400a80cd019049a41aa74ace9505123a42859c28721653d761448f5ca263112c2318f22a23b45ac8929131089a44728b5d1770896118c8b55177a2ee115c8b055b98cf656e2b03c03b1d554e962e4828b00f64e9405052278aca489ab02c6990af5580e3b787670e8d58063c793f6a5ff1e4497f9318abff05e461c55fd9eca0a348184f679ece42841439032ab931e34ae48378abf7044c22055f98d56540aafbc25d271d57d6a8f85a927ed57ce2d4863cabe31dd42c795552b3557be3bd8779275557b67f584571fa957ae0bd84e71a6557a6356831cabcf1e4431d55e5aa3a4b869708638abc7487415255e187723de297ac78f25e9577e902917e8c6f1e4431b92f7262d57760cb81f483234a9c0c89272abb709b49f153478dfe05e49a355d98dfa05ec27684c2a68f4d1c39655d785f60c52aeac76f0ece1d0c910869124b920c69e6883126f156c63ba95b0a9af1e2c25294d70765574e093830aaba31dec3bc85d50506567404581f4ab9f47d40e7834aab9b1a0c25584ef27754b46968925eab97126451e55c99b821b4aabfd57f26f1571e3488314ab5b1e34ad64c09818e031460453ed9b824fb28bdd17b22ed4df6303937cab8b0ff46fd55c389ca2d62ae0c2010a5156fe1d78498ab7b181c91e55bb916a1c9aadcc119088956de3569502a6fb1dbc3b3937caa270154a8955b583fe5422ad9c3a900d156c62088878ab5f04bc0dc42a7819a0a9aad6c781198d4d4e2799352ab3b023cace485990b20f32ad5c6a10e815606ac08e6cab5319c417b55a78f161e3466155038f1a540aad2c0d100d131e635586ad18f1568e8908f25077244eaa86d50d20ad5686ad083c1078e3bc2ad0d0db07863bf2acfd0f521ae0f1477c559d8baa0a0aacdc58f0755084e1098530ab2b14ecaca559996be139c66055978d22421a3a7d5530e9d56163c6879119e132de65b84a12b092dd62518b74ab2b14f43165593a25645e41db9144ab2316a47969143077244a2ac7c085010607d2ac6c00d001e037aac5c061075d44f6355839b227a1202ac4c5d504fd561e04781f49f731d9c3ba84b310f23ee42985585893e328265bccb7095a32627dcc58f1f71559e52f8a37147a28343c086830a2a1aacab35583878a3a72ac0c67d0da555fe8cb9418aafb04ec196529b8a1e4a6c7094f9589e63e549fc557ba9961b4aabcc97f12f61562abac39b2aea14a2abbc5870b7555d69e3935aaa4f006c1d74fb9aa4e3ee2ab9c1f906f155c62779292aadf07e41bb8dc12ab555b62a3854d0c5906460c8827eaa6713d4a99524782f2491aab5d2a30da555a63b787670e85559ea0e86ff2acb236439555638a264bbc37e9561910a22a2aafc5870b6d188e3138622aabb0bbc1ad555b8f021a0c36850238f22408aaacd549177212845e055578b52537aaaac495092205341d75553871e0e2c2485551844a0e3c33d8558aa9f0724206554d932a265c2ac498f931a263c2ac554b8ece1dd40a484b50dea19bc24a5021860640825e7c7070306130a5e5cbcb17b6128c5e74bcb895e129c5e55549893e12b45e75547a0920ee4820474fa33e125a36bc66f0d411b4e36b874f0da53ee6a5a83ab075e504400c8fb9035a04e2aa2c18b0889550e0c581baaa831bfca9fc6830e5554f606f81f4aa7707ec56044dd89fe13720a5c49702961242a9cc08b04fd54de67a8687187521ae066814110d554d637e817b2a671cac9a3d347034554c634581caa0031a2c8005353a6a65062435c39b0d6621aaa97c5af079d4cde28193368f7f1efc05155058f1614a273bc01f0032037a0a7c14f065906a67368e77077e06a29e2c14108fd408e1b293c49f2b486c2924e6d9cda3e548119062835306a4a82502386060c14811482586ca1acc41293fcaa5b3b141808eecaa571e14277852490d721ac206414b829611127eecfd31fba0edc7fa552983ca0cb2a93c00d075d549616e91f4aa4707ec97e418f89ba135c0c7926eaa4322d4464551f8f1e14a2a8ec78f0a413e567368f9e9cef39dc7ca551b89f6137289ec1d508193c4689e8f10aa330f141df9036aa2f1dec3bc8775065a0d3c0fa55158f1e18d4294471f8e3e228aa89c583074954460ca818d088944fe89283b7227d3dee7c68f73076e3dea8a3cf31225a0ee48a348558282) (ReplayFast.packedGroup 6 0x58ce94b85b6ab5714f42a695aaac63494c0dd560d8aee46d2253c4a72c1958be3cf84b70a6145a6228846922d15896098812b06de03540fa818726dd56ae38595aaac43549c95894fc90ab088415d420990aa141c10496211bf555ee93082baa9ab07f4a27538b8b5255ecaf95187a7160cb2104d6252c5e0dbc42a85070412145c29887650ece10640e0812b0262461caa9814910f24954a6580d511564f940c58187250a4dbc2a6853f00ce0f948da82bb080a0a4c14051878846141c42a962f08320704b189186a93f14ec8da518782660824298879f0eca142493192e9037e463c8c5949f030e0d0c0988133230e088411e936ea30f0cb48c394d129aa01a2b18c50710aa058c0e0562f8a0e58942118dfb2c5b109416c562780c20eb2a4fc69f07160e24aa9949f14f62754b138a66ac5707f41bc562982660702b13c68b09d243fa8acd15922f212f48b4562590aa141cb10c167038157ce3c495f2a87b14541b38619287a0a92b06c6110f1216a431e88bb118221f4b0652878b524a1aae4c1fd2b91585689484552235583e440960d90de44f2b00c1fd2672039a6b0c5751ac21822ac0c66f087d55262a385b6aa4f3ffc89754cb8a96549aa4fd1852c2a3c424bdc97b12fe00a242ac0bb0162141c21188551bf60b6a42ac0bb0162108c42a8ad386760b6a53ac53b0a8a182242ac41902ce02ec42a84b3096e126c5698a7517822ee45db8b8b0f1216ac34386ab0c224a1eaa4863c94eb2b4c05b80bb084602c442a84b70b7e12cc24d80a90a0e082428b82db07f229d46188c330396184435587890b5618f4a4f88ba94eb58641b48227250e29d453b9271233a044c0fa818b08814a1e1138ad58b5640c2569c0b70176108c0588855096602a428382090a2e30dc5398a71177e467411382db2c320da40fa83f903160614220927090ab108c25b85bf0966126c05d80b10152141c104851705b60b543d3833b08320ffc1fc96012c1a05bc0b3928705b658641b482d52c4207d419a818b030a1104b078749247a19f43b782bb0462215456994cb00e616b456a54cbab02532c5ef558180e616bc56acf0b1e4211447964ad3ab022b4c56a94cb15b12b563088ad495a7532c569558195b6532e113927095ab16a43c49581299618f242ac6f7039621545778ad515ce2ba457087890a2218444124855ac4a30546248c4118f201cc2d78854ac4b16a436988d30ffa01cc12b560f8d3e06a4b0781caac4358641b493e503ea0cd40c282f2ac33079c0de560f9d6a583c3419294ac1f01cc579560d86d20aac156960d0a8a15342ec877d066a1b1ab06c28103124f940aa81bcac03566c99883ab21a20eb42a2806127ca0a0415d55f580ba01da57fc6070e912bde0fb809f1ddd2bae2e8860895ab1c343878aff0e120bd45758af705be0d0c15e8ad52be3089c80d55ef8f1257d2995c78d040245fc257932aa7c316d42d99212901709743c8861310160a8c0e481d127c1202e405921d105220d41a681c5262d02260448e28a6971e449a58374ab5b162c2dd55a78ade15142e8922b0b71525e3c79496ab2f45d41df9140aabf1e3c3c28ccaaaa316b431c5549a9961b32a4ac55f29294e5e2b29396a407138c90142b58baa0ad2896c56d2259546e3c595acaa0f1e24ad354ef8e1a546aa63c7092b2d4d6e30c935a887b1af421e53378e1a4cda9cfc5972a0d4056285939e99bf4054676849d19bd4d8eb00951e8823104486546418c82583a971d36323cd4aa6a7783949ecf48847b35015895658327adcf5b051a0a2c80a4f5b9eb60a247a1522784ae1fdc41c50b3952610bc54f4f8da0c242cc7c65221a01e3d041448f58a01f0a34807516ba0fa40cc1279100a163023c1a78115032d18b60ab81f48b0f161c3165093a3de4aec232844b1fe1423e8188f65050e427a83bd0f520ee093c816505d8aee0e5a7ffd16908b23ffa7d5cfab201b58847d14fab88ae11bc7cc4fa7a0e2409412790da9ebb3e4c7d3824f1fad3b667ae8ed88f7b09347d547798ef21ef4910876f0ece1d0c34a955f06624034b0d50198f1e531ca8e500d857e1642761cec3201a094c126908e8b2316441225017a0ee3be4126902c9f0b173495488c49e631e3c971863a8f7b181c3bc42b58b220ad23bcd05d0ede1d9c858833b084a0b4c31586290c4a03cc07e9093203216fc798905d2c06138407c80e10eea0fd41f4850b09fe581480b8f8522d616b43de87791e224ef4aa447bd85361c7417e87750972056c0b3955109323a3caf78691244e57c476287bd1dc957c680193a51e353e167c28e94a02f424c2df8f3120ba580c27090172bab2e9c9b28bbcaaa318ac1c590cb00365752798d05d0ede1d9c79890b18d2a1d0a798c5bf1e611de6af887792aa24a9a3bcd0cb002e1de2849c2ad05a53b4e7938ed3049e3b0280bc0f91d2a40647c2500f8516404a7c2d0032c320a2c79f4f31a0ba40647634e959e623a527aecf5d202e0a2c7a54f3185160a3475b4ed9a1623e1414390589d8f3b1c8499061049a3cc2763d00f1d8e093c76c500f84a6403aaf3d08d049a415aacfd5a12b3d513ea279316a0bb4064b07961a8f7b41743de8e929d373a6c1db8e9ea98b1fcc117544fa5ee579a7f5c081289d3d5e227846122cd3d3e233845f089a3faa791cf61205a0a1c84d4ed588d2)) (q (ReplayFast.packedGroup 6 0x1264206839b152112feb898389071a12a427784e3154e1e5c2fe84050e8e025405880bb08361c3c493898b14fe286c25f8a45058a26e412e935e8c97154c2a0834106761a8225fc79302a35004902962a81d3108c1c6838f12ba03a427784e312d251e44ab40e988462574254838907160e3c721841b129e03a48ae913b2b4611641cd8ff312a6054424940e99c86108c4ae8427120a07fc2548523112e1f2c448838b071e03a489a84591fbe059478983c50cae450a074c41b129e031c4ae81ff07120e2c1c6838f076e0ee41cd80e912a602548f884051282192c1b29165097e4552721c42312ba109c48281ff0952148c448838907160e341c79121223244248888e43097e106c4a744bf92ba143c1c5838d071e0e6c204895323e212d44a089652c161e2c356876d1146135c25f8956ae27062c9db4f0987120e2c8948f09077e4422871c3890716436487183b91df55c461c4838d08094d7e616935f271d1d2e06e874aae1f080c09981bcae1b19dc21f570b84064f92aa1c2032a855c262568cc48e7b1c3422247378e7a1cdc3be54e18d5a538299dc4f303f64cea862c09107c93ece7d990c48ba3173c2e8877caa7b563ca9e57078aea5c1633786a29f6f3fe47cd83011f6d5b5eb6b8f9aae071e14279957ea8b714f4a2d5701a07a413c22c8f9aa25b19bc222477b8ef644b4821855b20814da69b497011f76118c7e5570188ca119c86f544d8f3651327c3cfdb08be3f527becf811efa115c7c356ff8bb20d6ab7ec6b909293fd62378ff4adf700f41ca56f99fd646dc46256f782921ae425a8494adeb07ec2738526a7d3547c44a885727d154160ff9504829f1b140a750c5a18a4112b79c40f0b695bc6b2f8444addf151c29f85b6addb195c2df56eb8b1a46a2b74c301060a3ec285ecfcb05fe42f2b73d0ff08de4362b72c4a10da95b8e8d89668adc313c49b256dfa61e03aa777c4ed1ddd50ae3cd942aadbb14f42a686a2adb70224b2a53938a364e4aa3ac67505f5042e3e39219033d03c61549475021503ae07581c901e159063c488391076232c45e96410da95b663a192a705260642b6bd6d708da118482d56d7a0be119c82a41e183c207bc0b854998f0e05ec2768c38a7af1c3c3cc949927ad5b560fe92dd818e4b746fe56d38a4e310c26253dfa63205e49ef56d18eaa0d2aaaec7132ab95b3e387923c91c3238445e8e00ad9b177c3a156cb8a76151c35154a9848a090c2a294a8a5c34b8496543f383164cdc281920f07e606fab64c0731e4d4eae06e965f27555b1e2858748ab0f09ec0459586ad8b1c343a356c38466031430988eb26be03bab60c6132d7f1e3c9fb9642a5171e3c9459642abbb088c14c50c59f66431417f8fdaa20f157caee4f818896118c7c0481b9036441ab5ec54b0a8616e2b5dc5450a7a16da42ac22310a95ae62b9858b0b7942a65cb81b89eb73d6c8549043050e3dcab5bc6eb0b7d5ad61198b86ad670b4c21382d0ab9f0dac1b6830d05e5543e37493009c73051c1b68e38a9f7051c1b686c51c731df4196833106a638e2435c61910d55386257878b0b5e08cca6f94e1118e071ca87527b843649ea9c6d38d119945062b7864d0c11206e8a0845722650c2616f86ad0dfe1e0434295cf1036231c46c830929f6118439555cf903e209cae756b189e607ec9dd56afac86481498b56ad89d223c2b55c6b909212216442887aad530dbc314877cad4f081405781bead4b162c1d556a382925a8610181709b0b3884706846b1b095a7e2bc869a9cdf1144737569b832a4d5c221969aad3b0654b4dc71906b536c66d888e4ad3339c422c8e48a893162ca2456979b821b3ab4ace4928523552b49c34105b15a460f68498a6af06549ab47118e221c542ac568f85524e7ab3cc5150a2259e2b46c4691ce95a2e01c967310ba0e52b44c4831c995a1e321877cad0b1e74b41c6b90de95a0602295f4acff144428785010a0e338ab3ec29b05a959ee8d9868b23cd59e642887ad10c2210c1eb8003072959ce28a85112ce559de00c926eaceb145428885c707a9512e28a8513289559ce03e83d6ace3014c1cf566f8a162bfab36c4cb088a110435e93bcacd3171c1ed56658c2213c4a4b55478d921a0c34f91749f0b12d4b1f421d843a3e12853c68d0d26188a851c36d0d761df22dac0672cd916ce2da85b30ab13eceb32830506023eca76fd0a3214e0efc76f4f779ede3ddc1db8f82aa3359a4a8c9546835305bc0b381a8acdb165c1d7566ba46208bab34cec51d7a0edc75f56678d82125ab32cf9306064072b31c5450a7a16f2b30c67505e954dea9b95318d0654c2b2fc6770ce61df2b2ec6bd0efa19dc24c565b88a640eab2cc45720a13e76234846f1f39595e2c68248a32f465c1a65521aa42497ab2ac66d0cd61df29f6c1fd0f1a4fb41bc565383ee027c0d256518dfa13a4393526983ee49a2999c1fd26654ee69dc8520a5b3033496c564f8c3208cc475564da43220dc1b9564b8f2253a610094e8ac931adc35a8558a67307f499c52d783fa031c3c8861125ad591e19f85beac8b51bc8e89462a6734ce407756438f1e4ffa404c5ab0f1203149058809241159063ad863c891f123c03283b0ac7f1ae424b563d8c260314628563b8a7614fcaaa814b088a00641d756398d0e1a0c61d56378756566cb1ac5930ef9) (q (ReplayFast.packedGroup 6 0x12f415f84bd058e12f416189790ef2297c52985e5097e28dc30885410a9e18243ed893d89c2141c5268a33095240623bcc4bd05860e2c1c7877923e228f425f8a37058e238452986110bbe1094526878f0c7628cc46085ad09520e6c437954f2a291de625e82c312f2034c00e85410046153c1c4854907160b1c124893d24ce0a0407d82bb146616ec3bc9519044e274a49eca5312f215042a783890a920e3c52f86090bca03ec76391850de646ac88e48e187120e34058850b08091f6e0589710897b12f44f187db12e20b1447085071279266eb7490bc927b12fc21548e1858a154c18b802706760bdc47084bf129e24f44b080c70c220af449b8227133625740ff878f18a2252a4cdc93d0aa6009c2a08389002a0e3c282896902721a8c345900d1f65260eb9381b892e312f44f187db0676260c4b84997865609224b8c2bd12e20cd42a98541141227341a0869d140a1a14113903492e30cd44b849838a160cd44a047db897a278c4cb82bd0fb525fe1c5838f0966124a3edc8e1097e1f6c4c180c7133607dc16289930c221e0c628897e8fb70b143ed4eef871a0e3c508935714cd1f6e470809f0332008c00a80bd03ee138425f838d071e1f6c54280c701da1f1c90c965325fa05ec5119357153d1f6e470809f03ee138425f8eef1e7e2a2c51580c702f21f6a79fc09f03ee1e0c2f2934924ae2852777c38f071a4d5c470833b013e07dca0289e713b61e0c2f28eee932f12f44f188e109c21414b9982c50332008c00a80bd097e154c2a0854f0a923cfc4c18993131e37b42d58341132d3cfe25f838d071e027c79f8a85155630b43e392192a46288c9ab8d7f153d3cfe04f84bf003a15241a08335230a5ca41248f1b1aae2a0c55680c70c2216acafe92689e373cfc1298f1aae670af425e490f93fa47c454849098d4e228a470c4bf1246243c49582c5057a1414484892d0c22138449987830bca13e449388e12795400609c86a3024e4002487c90f058a24b2487c90f068224bab98c5df0c755cbe2f29418ae5b244c8f88924921f13844878905097e248c30892df8b56525a487c4bf12461454270838d071e4b7c4898365121e24bc3c586ad058a24b430894b91122228c37b946b124e1bf42858932a9731e2c29084af1241243e162833d121e142c499892d0a82153c15e89090c1217941139032a5bf4b7c19b892ea5bf0e2c1c791f1124a1aac252878b058a24b42d594b90a41278e25e89e3058a4b7a9fbd3f70a414b7e25f92df125e461449689210b52248c1c5972b07362494a0b842aae570e241c5838f2286442c2289136a5bf12fc21582152c5d278e25e92df13c55ca6b948aad0f1e2ad2b94c7890f162aaab93c18905f54b7e16284bf041210aa4f1c4bd004600544f182bd01792d464a091f112a5278e16289e32e2215042a782bd0c11278eb8885df097e009c00e8023002a181c2fe8b5103ee0cec4f189831326031c4bd955100e64b7aa5ec7cd01dd278e0fb809f13c650161138f4096a35c443038937067624f41138389071e40ac8128451205d278e4f18b5113a94d461c6838f28f11f669e687d92419495e063861126a1428e27a84ef12b91f7e1c4838f1116220c3ef88d90346495c08e8683257612dc52b4af787160e3c35686ab13de47c451e47cfa1461ae44f78a3d093a0504a5e44bd897a1f3c16089788f9f12f42118a4d071a0e243e7891d097e28dc57b8a330952101404a8023002a0a1405e9713148a138c9c4c1ff0a46225c3e58c2c95ef177c30085fd12f2297c57b80e914652bde2798af6a6775c4c52247cf87f61f3a57bc1ff0f0a149c4499219071a0e3cb298af7267605cc52286f709bd3a562808a450d0659423e7c4bf146e247425e8423149a07fc0638e950a16140452f8a45280a225c3e587cf01dd3a5625e82c11d293dee27093889d2b252448e84bd004600544bc80bd013e28cc4bc891d003a0e2400a838b0cae01dc7bd951900e63a541548e92ae43049c3459532ac43154c0138541071200541c781390d42588227ec4fd2e2557be52b8431895e57ba09fc13f086211fab8ec20f2c5d5c5e35c84b12aa512f625f8a3714a6184448e80c7097a297c3c187cf2e2e2934b938c5114651f3e3e7891c897b0e341c784bd2e3a291225ed723123a12f43e7c073146512f652984bf146e031cb908a4d097a4cd443887cf01de5c9e0fb97258412252225eca530a8215241c78505146616ec2d68f2d097a3c82b91c01d002a01dab90d71f148a07fc07787cb112e138c965571f871a0e3cb8ec70d09fe135ab8dc5012e2512fe31584beae33283437e935714895c5e06381ff01de1f2c44b92cb108a4f342708a452e26252225fc38b071a037420b40e9884612fc074571587120e3c90255a387120e3c7ef911908b63f527efc38b071e50041db913508b23f7aa00d16508b23fea902d15d2242115c8b85155871e12a4256849f155a44eeb7b8a909e271e5c3a3870f0046153c1408f13221343f484e8289205d3c4e94989788c970e241c7915d224211647f944bf897e192a721c0bb0809192e1c4838f21b243b4871844b08b243cc0b28fc4897f5c4c1c4838b071a0e3c25f8a9d0a2213a455887970bfa10149d387470e920254058841b0e1e24ac5418a1f018e0d8c0c1864b149a07f407687e5269a1f1409d875110d2) (ReplayFast.packedGroup 6 0x45541c4838f23023f54828c44f22313c7e24d951522aa502c78f8a912e262a3427192569e3f126c8aa940b2e265a4424e8a9d085e0ce48aa801d0a920e3c124908120a242240b1824d1e3d420624d8389071e1174941908102c60934782569189364554a05971307120e3c24e9181153a10bc7e8846122315456af7951504122a42b0fc4491fa157be24f84a114ed54562558a94a677080c7d65155a67654548aa8a6eabcf0d841b384bd1379572e54e9357143d55d63088613150612fc4de5515893a55d299dd575093e144c282850709f229eca8a933b25de12840bd888b14ee0ce44f8842508320d940a0892114c607dc06387e2aaeb126c7fc9553152255d42838952aaeb554c548842314ca2a4c282842508322a644928a7d0f0607dcab3c0c70c223142aa9c4a914c9553e878844b21bd548e285895caa2b127c4a553d1826654c299dc49f14cd4c2619a9192a5a70cd417b525786824d9439351d7889e119486a51a987120e2c1c790d508f2434a849ca1726ae2a32837c78706e940660fc817b0345402e37e87870e553fe61c5838f27dd3dee04f8c389e7f07ac3be49d9851a40b24e6c9cd23e22762621c0f7279d192e2ab816307120e3c621864b08aa11ac88b4e959efa3dba621c389071e3f4c7f484511fe52fbe32882da95ef06241ab4a5fa1c20edc87a44398a26144421c4a5780ee155a529d11708aa3f4a526c55701f65c8c2ab4a3385961c9a4eac0fb0aaf15041c485490716155c8d48f108aaf15042a489d50aae28cc8d48a45abce094c51ec251201528ce76985410a9246a24eac331205a3be44ea825321ea15042a483390b7927562a9802705ee2754126855720dd27564ea82ff1f86275418090f913e2275416f8a110aa6009c17b8a32946f1e7c9ae4a338aa6009c2a080150d464f6409c4a0d94ca10bc7774a098c26184454384bf138927be2b2828b0bd6477446649d386821c9a4d5c0810b9a587a4bcc389071e4aec89389719ff211648b149498eda1d0a48eca0923e22a623efc36506ce268a3e7c1992e3e1c9c3cd8369097a154c013801d0a82008c2a783890a9200541c5838f00ee16f4788960b0972083419d876d23e222ac17b86a12db2065a393c72714be25c425e89ab12f228dc0668619123a29343ef894903f628cc254850f0f9e0d9c1c5838f02f6139c291889110d24d6c3db839b027628f4213849914a61ae4af74979883a1f3a3efc7cf0fbe1c9c52f87cf12f2499c5064979897a26ac06686190e4e297c48e8a4d0f9e109c4708a530bbe181c3c7897904ba2fbc151493d89c6475a48ec4250f9d22a6b4884168f9f12f416c84bd13562474062872714be0d9c1c5838f0f2e406445484e10a1613fc2828949148a29340fb817b0a22106c51b8a331ef6224443487b7081a04ec1cd8a3d0a3647c424c89ef0eda1dd43e794e114ad22a63938a5f0bfa406425e89ab123a03141b3838b071e4d44b888423148a293420d851103fe138c51b8a33115212a44a4852302f6224443487b7274e103409d839b2b9522a604a891d0e4e297c25e89ab0046153c05d827f12f2307c9af825d141920a624d90928ef307fc07647278e4e20a4526877912921384272933a8e4f20a452687850e4e24740ff8527112222a44148a4d123a07fc25e89ab0f0a143c92b8367071e4064451841b0d4e2bdc51b8a3325a6295caba8c42915320a45268727123a12f44d593d514a51c9e39385df105229343c2850f24ae12f44d5836707120e3c454842714a6184c79f841d146628dc254852126122244453886915ee4be46218a5691531de405889488e4f1de44549019105229343c2850f0ef2252492b84bd13560d9c1c784e127a23a543938a570d16274c49e88911146310c359833313dd24f62708829149a1e1449e8a530a4e07fc213891ca7a3138480c8829149a1e142879257097a26ac1b388e311b2226445185210d4e4b4e24d849d2aa628f2806c0c513c707fc9e88526927b278c25e89ab0c261de449e894893c71de4454c94910522934b898a4509ca1e1492b8a3309524b4c2904829ae4a1de68068a4d0ef207dc4f14779aa461de452b878124ae406425e89ab06ce2bdc8068a4d2a9e22a4414940905ba239c0bc8f3f071a0e3c3f1813b2a2a28f40a089ef2ace291427c84d70eda4afc1965567897a26ac1b3877914ae2bdc3c0925720324034526954f11ce548c0bc8f3f0fc65c64a8a83450e3a13b4ab35719a01a1064526554f8a2a106451b5523a01a2934a918a3d12ff05244bf55238ef2295c3c09019097a26ac1b38af7071e0e3450693572ac62912a8ac13b12fd495e1c6838f0dfe5c62806d0190ef2295c3c08af7097a26ac1b3838d071e143c0fd84f3201a14944488899114e5074b8c5019897a26ac309861914a6106c51b500d895228ca79fc4bd13560314066891d0fbf107451b47798ef229340fd8785071a0e3c3ef9357141a05e437f9721067e274a3efc779149a0e3c52287df18875bdc51e47df89e607ec3c2849d25de310c29247798846294cb8b8a3d0fbe29143bc89e3884a24723efc4f9276e076cb17477989da1bf40bd81f70fbe4bba25ec4bd05861de24b8d71f14891de625e84250ef11f6e27d93508ef329343bc894909e207ec25f8a37097a109c52986110f1e48d45198897117a294c2d6863c8ef3))))) (q (q (q (ReplayFast.packedGroup 6 0x10ce3bf878b06c61ab494d86190676275a1bfc1510efe0e2c1c7972906fe2aac54f920309c62a4c8f88521112a224444b88211196487445e8433097a48044e044338efe4a4a1bfd7290e3a0d8c0a8877f06fe10cc47e8a9d0322143c31d8a7f097e10744dc89270c2607fcb21928b2d82224497a859d0b4a228c381870523d118ee287819106c61dfc308863b243a228c37b890912ae07ec27892a11126486492389db2aa61dfc95c49098c2224243bf94e89213142c25e8727137256f40669311131518ee308877f112222dc950964312ae249cb9888e088670d8c38384330a225ca4aba8151121e228c45b863a8fc710bc9e2463baaea57cc5374433ae521dfc219863b083a1f8c30886131362138c47dd29309791f8eb94815109c616ac3bf93f68d53228c44885208c771c1c288836302a2480c27191a90d5a18ec4518891297118ee3088613124612fc485443383061c1c1b181ff1ada05443bf96431122220c0ff85110e3a138cb6984c308661f8c47d863b0d5a228c308861314fa12fc4da463b8efe590c44b88bd112207fc1bf8965114618eca4786a90b8e16948f496af251612f487647e38efe590c44e889103fe0e2c1c7890912ca228c353849902761f8c06280c7125d25963088613125f27cc25f90ec92131dfcb21889103fe1ab4451861312125abc25e49098efe590c44a88cb2aae26b2422c33b133d11d695c872683230e2c1c786ab0d5a3fe20a8cf09155a143c484889102a25ca455a8a0912f2064445186a70efe0e2c1c7847483233c2455688451546138c0c884bd12ca4b1c4974965832212f44228aa30e0e289c37e8abb1212227441f8151156a499c98c8964832321145518f09155a138c3bf819125261c9a0c8c9c5108a2a8c3838a270dfa2aec37b890902a22ad45048f092e522ab43bf85410a9e1e6c502892f0592499c0c8896503f64bd493f96cc940b07fc9c0497986c20d9c25e89c492133c2455688451546138c0a8972912031dfc2904845908a5c6c4b248459e122ab4b8f8abb071e0e349ab8a270dfe0d8c0a88ab514125ca4287877f07164a8444888a30d4e11d6b058a4c82a33c2455689010efe0dfc1c6838f0c5e05449ab971f144e2aec37f878508ea14044b281fb254205e444893532e423e5441393790516483223acf09155a0544b8f8abb09de154c2a0869b071e0e343bf838b09ae2814b8a415188362a1c0a884bd138a18641b38aa3108a2aec37e8f09155a1e1423a84e30efe154c2a0869b2e2a143c1c5838f0a42582c484889082a3211455d8f09155a1dfc0a88427125d211623a8f09155a2a8c271841b150e1dfc1c4838d0bfa10142138095271224ba23acaa30aa6150423a850b12ca211435095531e122ab4271841b150e07ec4bc88970f96109c49780c7266629da4bccf09155a1dfc291484592ca05ec7848aad09c61dfc42289790bfa1e5c1c5838f0e8628163b6960a908b3c24556896503f61dfc0138015023a04e419d872725564af223acf09155a2a8c271841b150e1dfc2a985410d362aec28686fd084e24bc23a8845152a2254448842f10fa220c26181cf08fa0e6c53b447587160e3c8f88a050dfa3c2455684e3125e211444a889110ee220c23a84c302e63f3c1fe94689f9f1dfc08e93d108e511d67848aad108a225443b889106ca1bf43c284e31f9e3c2455681ff0efe11d422b93ba88eb04743bf93d108e93f3e20d8a871e122ab4287877f07120e2c1c6838f12f23f3c22d8459222a443c20488a31fcf1a9cb054fcf8efe25e420d8a871e122ab4287838907160e341c795a32c161a9c45184091f9e115c7f355a387120e2c7f284571f993c2621185530a8229dc8c297230d362aecb8c8aa309fa259427a84f90efe0e241c5838f2b265c54ad1816524963c241e283b92e555c66b8c8a76ae4729dc3ed8aa32e331064543877f07160e3c4bf8a95073610bc899852b226a13ac1048964ab6b16bcada48a987160e341c7876d0ede22a2b17c77f0da21b4c3568a009327177c30385fd2826264a922c77f2a0a225c3e581ff07120e34b8c89ad248a4a2c04a962f14e55c663bf9505113a5c4641f917f09794b4e2a980270a9e4b4c0c84e138f16384ab6cc0c7018a253c25f893aad230a5c0e0562f8bfa101248ec38b071e1aac48e528b83fe4a2a500c9f10b522802af7c38d071e228ca0e86fd2b9527361c5838f0d561ab44e655bb83fe4b3a905d37128f905463c2815093eb1ab44fa5201a41629cc90089f0a4171dfc2d7920b29be2802aa9c33b0e4d502e48795e70efe55d42d494be921f0e2c1c786ab0d5a243a9a8c5130a222a324f9c38b071e27cc8f88a7ca3530e2c1c7972ca2ab0b2439343b38f161dfc1c5838f0da20ecc48ec6ad123943b61c5838f134647c44da4b5187160e3c35586ad16a142263bf8a4ca10302ec0e04ff9951a47c44fc4f1fab76224a3bfc49b1ff2126c8aa940b146e42243bf90ed15611dfe844849b22aa502c51b8f1f12ba1dfc0138389002a0e3c9a88a9d085e13ac88c908108c604e434a9166a1db126c8aa940b146e3c7c3bf838f214646a422590ecaa2b1e7c298540babde1dfa92bc70f0e89422624e877f9e3e254c8aa849b0aa615041c6838f2aa62a446fd820f0a621c9cb17877f0ec61e640fc8a9509ae2a6434d8a8d09ea1a0c7ab9534a103) (ReplayFast.packedGroup 6 0xe3c2119167230a564c506491d87160e3c8f884b891f745141fd914a8fbf232caad43b38fbe1dfcab883b28fbf1f7c48e877f02a20ecc2778927112a232c393955b065e27323efc77f02a20ecc2778927112a232c1bf87df12f227aa3efc77f02a20ecc2778927112a232c4bc838f071a4d5c3bf83b309de27e447d81510f160ecc3bf84ef124e1bf484488990a3e259428a838b071e1f7c4d186191fce229a48ec77f02a20ecc2778927113a20fc448921d112a232c48e896506fe154c013838d071e0bf48bf84bd12660bdc4bc89a313d64d5c4fc938512824ca457b49338efe05441d984ef124e227441f917f066a1c9a1d9c91d02a21dfc1c7838d06fe28ac9ab8aa709c6249c44a88cb076524760a8868314f6262c2138933123a56d24c5ca7b0efe05441c7838d06fe28ac9ab8aa709c6249c44b88bd12ca2ae430895f292cb25941bf8151071a0e3c4c589b1143e579c4878ab108364d5c3c08aab14de2a74aba85a90a221bf48e149b1931626c425f81510efe272420e841b12662ae453d89b58b525b024d8c77f02a213bc49388951196259484481510efe0e2c1c7960b0d4e556a4c5c96506fe05443bf838d071e2a2c50a8a8326ae13bc4938a7f112a224443e88cb1106262c4f986ab133f10bc23fc47f039e4b524c5c77f12f31ab4aad4965929e154c2a0869b06fe05443bf838d071e108c20c8a85230a2a2c50a85a90d064d5c8ba8a7f0a5645624a7c41914c524de1c5838f126e11a422b9134926f0e2c1c7913908a24512497c389071a0e3c888914d08ae455a493c78b0a4110ce3bf838d0866455a491c6ad0da1192e3cb870f0c9524060c48553004e24049ec490984fe307a480d70f05ed21161c5838f142e47c44f546a98eda1d12325c6510e8510ce295915286ff0dfc10486a886ff0dfc1c4864b02a21a0c2a985410d360e3c94a864b02a210cc34185530a820dfc34d877f07120e2c87c90e721be059478083b912951aa6354843302a2192c4ae868321461e0437f88452b9a1cac47ec1c5232d211621981510c96257442284bd12761c9c12e893705960b244b093d512091aa632588fd2e26240454e84e90d5124060a8864b0f021bfc3bf868309de4ee247ec4e10a02054432586a909c21bfc34187810efe4ee2422c6ff04025732354c64b02a21a0c35486ff0aa615041bf869b07120e2c4878a9d13fa14440c1830913be2114261932d11fa2aac20d8a8312021024887845902663f92480c7810dfe0d8c45188d92a8123f63418781281629ba422c6830f021bfc44195648d530e2c1c791f126a2054432587810dfe154c2a0837f0d360d8c1c686830d522a444878a9d2d5a10bc42d914f2272229c20495751506106c55546a98c960544341838b071e47c418b87810dfe1aa45468183108a5734395820111b212f4413936d21d9211632586ff02a2261cae681ff0402455449246a9a6a2192c0a892030d561a0c3c086ff2b9a1cac0ff820111b2249c25e941d083a26e430c8a7e8c97192c1bf84332e3625a2325c37f086625a432582091561192e1bf8aa70a2210cc4b4864b02a224741b1878b09c61aa4448889d11465c4442289c88d531e2c480464b871a0e3c37b870728d62a9a219c8fd08660dfc0a883630c961aa455881fb0efe1e2c29288932432491caa989e691fb05441bf84330d522ac40fd877f0f160d8c32594e2908b18643098a8b08362ae2354c15106fe10cc47e86a90f12211247ec38d071e1bdc3838aa709f2135a354c37f08661aa420c8a8a8d530dfc21986a9108b108c55c46a986fe10cc354842512651aa628a815106fe10cc48e83630c22229c43780c712fe2a6497c8a7a8c9724743bf838b071a0e3c27084eb09e22a9c55893b709ae106421181e50eda1bdc5458ab90932145430887891532229cb078a7a886713d4219459d907e51f2219c5530a820dfc34d81510d060e241c792950dfe05443c086830e56238c3ee8199004e005408e8139256e554a1bfd71f06fe10cc2ce81510c96108c282879909d625fc422820f0d5214c2422c7070a220d8c5398a650f121844355956111e11aa61bf84330c961414211897f09d646143548fdf02ca438a354c15107120e3c88c91290b5242ca325c59d06fe05442828423230a192c10489611296254c2d4839b2e55192e4bf837e8c770e241c686071c8516761bf859d08321696104894e8b3b10cc1bf81510efe0e241c5838d071e1674275850508462a148c28a630b5256448af912902ca3f7a2cec41906fd11d62178a7c886705442198a9f06fe141420c918514ce29fc2d4972b073625fc546443388460dfe0a8877f06fe10cc54e878b08ea262c166892703fe14a444e883f22fe28ca23ac78b083629fc23a8427124d11d63bf93ff1122227490e883f2c5612f4afb89b888670dfc1a28027003a008c2fe841b084e10cc25e872701be0da423a9089032e12e410688aa886710cc5378427125605443bf838b071e07f452684b923e227f42d795b6886717f43bf8389071a138c219850b080a02ec78984758a161dfc1c5838f28561db4b05864a8867138c0a8878b08361c1c28883630efe10cc5a8894f252612f449d86190d5110ce3bf8433257212f2219c4e303f61dfc0a88e13112648649239203083611d442281510f160d8c3bf843313e6186494d833b1399)) (q (ReplayFast.packedGroup 6 0x15242dd80e907120e3c15f86ed02ce4afc2abcfa91d6912fe00e862f01d210ac25f969288670d04074401d8c761f7c390801d0c6a152412480e90efe0e2400a838b0fc6206c40680770aae1bb4379843329fe24ac3ed852b0f9e24da406c421058e10a4406843313f9203642282331019211621989bc901b10cc4de80e9071e2a0c96c880d10424ff489d481b81d227c44908421058e298c4d680cd0c3208cc152880d243a208441a93fd111e2994b8b8a6e8fc71c9c3f182cf12411f8e39384bd003a152412480e90efe0e2400a838b059e244c03b890b0aae08cc3798ed11dae0edc767463b8fbe03a449689d301f603a43bf8557096e18ea3efc0e1003a18d42a4824901d21dfc00a80770aae1bccb0d47db8efe155c07486f307123c2c767824f1d791f3e390838f076e115c7904721803a18d42a4824901d21dfc035855707120e3c37686f302ce3ea231dc433155518d619c80e88b4b1acc3f14475876610ce3bf94f68813141451b43b393a603a21bfc76f0e8906461e290ac82a31a1c9f640e9881203a40c8894b02a2109c5394151883a298c3088151076629bc1bf8eef09d64b7a0c8c0e908120ecc0c8895d02a2109cb948aab2aea16a431e81510766243c3bf88bb1186232c41f86cd26321a1c393833b13bd064623a83b307160e3cb0581910b4a181c219863505860cec969463587160e3c1d984b923e21d940c885fd02a21e2c387877f0e4e570444a88cb2c5e19f41fd87448b4b109c0a8878b032210cc38783b30efe0e2c1c784750972582c8f887650b4a1384493889511961d0c33e962e8b4b4e640c844758efe2752219c41d03225c7c1d9837f02a21dfc50f89451436284450a8e13112a224443e88cb10d210cc2138a2288670dfc1d98a1f02a21e2c3bf86112aae44f4422440981d20ecc0c8837f02a21dfc1c69337083a499c4708427143e286c5088a23142a177cb9484e32a3a16a4308863481d30ecc3bf838b071e10240748a4d097247c40c8837f0a1618ec480897481d30ecc0c8815101d229bc490850b248903a614281990322142c07483b30322008c2a7842b097e242421944098812241423a83fb076625744a581510efe541444b87cb112a232c0ff96d907160e3c2d2960b275e155a2d2c76503220dfc4a2870f02a20ecc4ae878b16a21dfc3a1867d0b5e1b3223ac3b312ba24144a581510efe541444b88bd03220e2c1c78475149a264c9d3960a88eb0ecc4ae890502a21dfca828897117a06440118389002a0e3414280bd080a177c2fe941312c110261d9877f003a005420484b914ad10261d981910a820e2c1c6838f029212643b287750eda102423a83fb085612fc20b843303ce1d0c93f835a88eb10241c5838f029212643b687650d4e47c40c885fd083613841d9837f0efe007401184750b4a12f439380df06761f3c9698a108b4b06443a184e1076605443bf867d0b4a4a4c2d78a6e8b4b07e40a8878d07661dfc36688d11132249cadb89fc88eb0ecc0c881510efe0b2c39390870cfa11d446888990f9a249c5418a6f125613f6063933288eb0544393878d0efe1b42204c38b071e052424c876d0eca06449ca838b071e052424c87750eca0ecc1c6842b097e22a420b81e7081210ce1d9837f02a21dfc50f8a111446245c4da89a688130ecc21584bf0322008c2a792650e8e181c13f43b392fe0ecc20481910fb605441c78419129e141421185a514fe2a148c284eb0b524592204c3b303221f6c20c847514fd0ece0c887db07661094282842321664614204820902a216a41bf838907165cacb10839b0676250449289530e4e13ac96b806b2b2110261bf8a0c87670ecc0c8837f004e00740118015071e10942828eef12422844104937f017a252c4bd84eb013e3dfa1d9c19106fe0544011801507660e6c4a08a1726fe10942828423130e24949eb91851526254c05e85a909d6027c7c443b3871e0e2c3bf91330a5644d40c887db02a2108c1049185226e16a454f84eb12c106461bf815107160e341c78965076606445158ab126ae2a9c2048a99085e108c55c918514f616a41cd9136881306441d9897f156106461bf87210fbe13d427e81910e421f7c27a820912ad06460a889650a2a1e0437e877f0aa6150434d86830e4213a446f81912ca2236440d84330812228c35688fb22e2247449948fb82a21dfc2a985410d361a0c39084e903220fec8bd47218322054434187810766259428a85530a821a6c1bf838b071a0e3c50f95e7121e4d5c54e84e92ca223ec46c95ef081224bc1fd915a83230ecc1bf838d071e1f7c27495cb0fbe13a439084f502a21a0c3c089650a2a154c2a0869b06fe1dfc21191851dde13f40c88a9f0c2216a474694be89fb0e341c7935709fa2512499c151071a0e3c211852b230a28048ac47df8efe154c2a0869b02a21a0c3ef88df0866259440d84090f0214544bf89790dfa1cac49988d911461aac4fa497992ca0dfc4a0839b1ddd25061c6838f212524ce3ef877f0aa6150434d81510d06237c2198965103610243c085150e562364472883f11460cd410487272ae62d4246fce7f0a563a1a40dc77f07120e2c1c7881b0a5645123efc1510d061e041d9837f0efe0e341c78a1f121e4d5c54e86fd0e561f7c46f491d82a21a0c1c5838f23e2247429585530a821a6c1bf83890716) (q (ReplayFast.packedGroup 6 0x252c0e549658442088c4b2496b858e08844e789e9044e08cc8024969858e15542a1822113320d0419d89950d3a25b419a868512de08cc83f4965a0ce093480949618026006c03b85430a960d042de891292bb250c04f891492af0b1c2aa85430aa2152c4839579018a07fc07787cb112e4ffc25783412a99254e163822304ba3b724a7c65705a9252e40489ca928b0b1c119833513f5245e2a1854b1226215619b85b886ef0d042dc42c790aa0ddc07d82c7122d24ee2d5863c923b181c04a95dc90ab24741bb8855127610aa4a0c1491f0924ee110865711f6586a49cc33f14a924de1a096bc926712aca95492f8d4e0cb2496c0c7267124165288793156e28844c885430aa21824111895f1ece13cc482492b92562a6c275895a925713c42718954923b109448e492588460b6a490c5430442152c47d85bb2c35247647d8423122f150c2a585bb12270884b0d490f818e1cba485c1fd262d24062d5802291f7006c009807691e33c6c7498e9090ab03743158854910b221447847e384421f3c7aa87df849e3d923e7c22104460a1c833824f213d0dde1bb87cf0bbe1f8c4d48651137e107421289af13761844100944e86ef1f8c1bb82d08f9f0ddc3f182d104460ddc4b580f91ecd0dde1bb890111f624e41bb87e31352088c3c987df138e1f3c3cb85ff134a0a6404a95ff09c2139c3a3870d136d1f7e3f189a90f2623ec49c81f9044a088c27987df134a0d7c1ac89b70dee52649ba80950bbe57723efc7e3135223ec49c81f90fbe241604a95fe9203108c4dd48fb86ee238605d86012bb91f7e1bb87e3135257742ef85ff138e1bfc9ba47db844a167687f902f060242e21bbc59d06ee1f6cb3789388fb70ddc3e789a50b3a1f8c4d489bf0f2208940fc87df062a04743ed47df933a049c1bb87cf134a1f8c4d481f9137e1e443edc379107a1f7495b84e106ee167457f43778b3a26fc3f189a9138e238449c81f906ee2674482883d106a20ec3ee8827117a1f6c4db835f134a502441487df11f626ea414c11d060620a23edc7e3135207e44828837116a20f442d87dd107220840bd84ed0dfa242492f81a30986270c181842d06725bdc4d093b313650dde4e387e31352238449c81f90b3a26fc1128377107a20ec3ee88bd062a04743ed89bb11f626941af89b709da406247dc7e3135207e43c88179033e0254aee84190bbe4fcc4d748e1938e26fc47d899d0fc626a4a4688e11202269437f87e313521e4441b88b50d161ca247dc59d044a04cc18a459d937e23ec4e3867d0fc626a43c8859d127224044d288e10dfe1ca4472883f2919167647d89c70cfa1f8c4d4890b136e1674484490b8fc626a44df88fb138e19f43c8835f134a1bfc27a920a8b3b1674472490989da402a482c7e306ee26a2480c22504462bda47dc22311f602cc303829891f71f8c16c48e18446177c46fc0bb05311f8e3f1833513411f8e1a087e3134a089419d899d05be237c4df82cb2be225aa46fc7e3134a270c16f82250c5e16acb5e90ba9187195c2dc48a9ad7a2b52447d6bd108b058cb0d431fada20c7a40dc7832e5d1f8e19d8225044615542a1899d254e271c3f1881b0d4620a611290bd2069206e4e387e30aaa150c110816306821a74406d07f206a093478047e3933a1a141a089c286bf06541af47df89e607ec95a95eb1a6626944db817306bd1f6e27981fb023a088c19d89a906ee20f43ee92b52bd62694a3f89b68f9f089411192a68eff0cfc351473186820cec34f472f8f1a4ce2393c7310e9a1cba390c78b29bd1b9624193308db70d6c1ab85d9167118ee15482d28c6b1b6c372877c8aa733bc5b384ed19c5153e3ba87670de9152635b85988a834aec8f7882912e114260ef9618897f011403b44bd8f0e4dc41ba4475802a1c4c38b85b28867160c93d43b3926201cc53c438f88c6113488c438d88be1174224911e871713ac27a84f11a2d0e260fd81f903ee2c221afc22504461c641af40e983f207dc48c402789e61cb2011c7912921007600e8ef1077e436a00ec3b9076e3bf200ac4750efe293400a80e9096e0cfc4ef401581d2274c00a889d107e523400e401581d20e3cb7b84bf050a0bf400e862f004e15042a78015004606641d983890c125c7c2048a91153a04e409383fb1c0d0e260748549211203a41c796f700460ecc548838d0332005417e84bf004e04e42198a6f024e0e24b8f8a9d1c0e10bc1fe8f99051a3cea1c4c0e907120e2c1c78fe31fde3f6437986ed076e115c7ff43b3803a1dfc1d94433803a1dfc55883b38f1e4a821c6c023033212fc14282fd003a18bc2a980270a82153c00a871d0bca18248004023803a03a43bf80230f060e3484484b712ba428c290438d897e008c00e85e508ea0ecc9a582092ae9008e01180e90efe25a41048ab129ee274a011c0e90efe008c1c6893b097a53dc4ae8409896e10221c6c02301d21e5400e877f071a4cdc28483410e4e53dcaba843326961c3c2ef95230e8d10ce0748339071e5bdc9a8801d2aea26f45488a9d143e27f425e86b32045008e25f8285003a03a43bf80230a9e0e3414d827f08661c9c3c894f706ea20d44138635266e307c2848a9d268a287a284c4b70a1118d6074895d0a9312dc84444bf8efe293407484b70efe29342a985410a9e152423a898f02de12fc00e862f0a82) (ReplayFast.packedGroup 6 0xb4c3c3842108460dd44c088350c32033411a95e284d7150c2a58c8904421cb2074c2c70536221c1694081922e0b1c14d822305a20b64470860105320254040894712ce350c4814081858e0a6c48b82d105b2088c3008299012a18bc01380e9010224c4062826b0766039c4b283f1288e46c42f643b3922e296c3e5883b06e509ae1638081126203141a28a29122e296c074829b05a20b6411186010532025413580e70f8e4864275865e84d70ecc040c917068a0b1c14d82d904420204135806b046d09ae1638919018a282c074829b05a2088c16c86010532025407387c7243213d497e4081922e03a41a282c705360b4416c82230c020a6404a802728fa526441e87cd1002245406280e712ca17340409447236e09aa400d47d106a209c41e87cd0fba526448b80e9070a0b1c10b84c502f2108ca04937909e6067c04094471252040443080c501ce01bc03687b28fbf1f7c7a0472d81f6586a013c8bf004d08de32b961a804f0d1448b82c70536009c4bb899912e626343c3917f106a48744b482d1046a4b6411b4235a43a0b1c11a8689a71e08de2108980846b089411082c7046625bc4c6850f053e5074353822d828e0cb20bbc6a72af904960c585012d4d009e0138345122e05dc52d89471416292411682c7053613842728a4103162384092422d922e296c3c286ff058e0a6c1108223045a0a642ef941911c6216c9a08a410316140483c902f2d4e093c16c864d21f508b61638095015e403448c4177804e0d140bb8a2912ce2abc9b2917f106a138411a8095045a5a9c0c584e3154908d63c9850f058e0d9c1128221044608d48c78f551eb23d7c119829f0692281c49788a2846b1e4c16380af269e24c20bbc0270f0e0dd441b88b502ee08d405d823687e308849854235804e1e1c1ba8837116a05dc11a823789de256a11ac22305321e1c1ba8837116a05dc27082250442463c0e0822d059a5a9c11a832d0d76223a11ac18b058e088411a823307d641ca11ac9fb09ca27da116c2230532245c163829b0c020b620bbc787004e0d14163822302ee1cb42ef8299012a4d944ad80af1a8624a20bbc6ff26ca2872092d40f05b1009e1a28917058e085c1f888bf12da009c0e8817902ee05d450588f9143a51f42798839107a20d441b881d0fba487445a88290eae1bec37c82a5054608cc11b823504d627a440188010662002c45089cf045a1a24092830a90531e1c112822312c21cac2ef867d053202540d3811d1051009e48b834507e222fc4b689a3107a238ca3e8a49004e486444993cc804f088c5058a490dfe1e149fc894b004d268e44c8917068a0fc445f89a3279a29224d1c7dd12da0894111947d106e22d44d08a1d09e64fe46998095023a0a642ef94030cfa20a618a89cf2dd220a480d49a189ea13124b6c22512ee25cc4c6878728fa1bfc0bc84f3107a20d441b87dd104e22d469994090e560474181867d062a25b24cec2c704660ce44b74969858e0a6c16948bf922e222e21182c7053658b2443c2c70536088c438c29901660b62262d47d106e22d43c38179044650644a58c3887e3245c52d83f126ca2abc211891714b64d9455782c7156e106498c8a89107a21bc9c843f1922e296c0fc822504420fc4503814f152e131455794ed094629e2262c91714b6131420c8a88898b07e4163939110e220fc1b943f1922e296c0fc82c7044208cc8398373106a487496c8a8909d60f745524345922e0b1c112822306be0d641ab89870dee05cc0c483f114b6281c552896703f208cc1a28887133a1312443c2c7110e222c407883f25b245fc98b8a89155e107c55b4345858e0fc44c38a0704660d1445f8968933b0b1c14d84e7155e264e212842305b125a6110822320ce401483e92510ace46fc45691c8917f0d141f88987140e088c1e882c70466266448b8221052e419c8028f5524a249644cc8037058e0a6c11082230c020b640709455014201f483443f1922e0b1c45f823307e122fe112822306ae06241ac86f7130e0d7c4f6896f13ee22fc49f43f184424014112906d130e245c1f882fd06020bfc83f8fa506861bac42248bf83f213b4a4c894b26e90fc648b834506be08941118357031208848338173058e0fc44a389550f0e0dd441e883510b6487496c84e911da4cb21f8c221200a088c8338345117e41f427a907907e21004839907124a248c48de496183f24dd245fc4f5122e0d141af822504460d6437b835703120884833906d200a25842ef8299012a05cc45f8a410f0e30e245fc221122e0d141af822504460d6437b83570312419c836900512c2177c14c88bf012a05cc0d280b301d122fe111822120ce0d1416387d7243a220c96c88ed117d25864bb8989126a13b40fc9499097a4dcc01b83010ad659ac92d491792c20b2448b8968931f0cec4b682df20d9245e48b85430aa2258416782c90c120b1c1108223046625ea4c5d0670512401248bc9170a8615444b082cf0592182419a8a0712de17944bf48558a8608842a5822320ce404c1278855213d25fe11082231ece41f481980f5049a3bfa48bc5430aa2258416782c90c120b1c111899112fe08cc4ff8f6701ea245a4c3c2250442088c1ac83570eda54a24bfc221044625ee8339005051241f24bcc1792e4125d605d8971840e317a4a5c5df2871243648682c713c2)))) (q (q (ReplayFast.packedGroup 6 0xfc420182c7068a0b1c14d833505a1100e0098021017a08941118027254e25cc38e82c7053608848368f550bfa41f42b3932505a20b7c19a896e87e359f416342d7803608941118027254e0b1c0108221002609744a18a1d05ae0a1c14483f1017a24547b38f55018a0a7c3288a210f1e49a21f8c02707e217f44bf43f1844a088c01392a70a86152c07c83f114160dde1bb87e287e30b1c14d837105a50b5e163825d0042004c16b80f901790b5e1118027058e0a6c7b385fd05a602061128223004e4a9c5108221200a0b1c11989e9066e22a4512401b8036020416382d705960b3c4c68907018a25941f8881105461d444ab43f185960b3c4838965058e031449a81fb29790b5e00d808107e20b5c1108223128a419a1f8c223058e08848338855068b08cc4b742d7803608941118027254e0b1c164834514422454309878f2476487445b973105ad0d1616382250442088c1a0833b066a5af4486834504660b7c83243458446280c4ff85ab213d0b5e00d82c904460a6401382210a960ff43a488fb05ae46ac80142d784463b7200dc2d7003603a6074802680370b34111801b0026259403b8edc85af0204163829b12ee263416882d30f260dd441a921d0d1109ae01382cd01d3181c074408181020a14163829b04d60b4c11190130442419c4b2824f1dba427c07a864d1ecd09ae04082cf0446404c11090670a86152c092c24f06ee427a040c2850042004c05e8285004e0b1c14d82231ece17f416a4027858e0a6c48b8027050a0b440928081068a09ac01382c705ae10a41f8825d09ea250a1f8c5430aa2009c1428609024a0d141358917044642842f28a2112be29449bc93dd28f90b5e0928081068a09ac0138917058e100c262825d05ae0fc2262c94309e62872201c94709e6292216bc26b024a0d1416b802687e304941a2826b004e0a1448b85430aa2088c30490a10bca241455442d7858e1e1c1ba8835243a209c9c7841b14264fec4a64125804e0a1416385510446049412e901305ae0fc40588f5922821f3a1f8c2c7004e0a1448b835f85360b4216bc223058e009c092825d010209ac142891705363d9c850809501621c8c16b841b0cae0fe4a65909f212e42641db8a2f269e247a092c027068a09ac04082850a8615441af81250c110d7e01382c7122e0d141358081050a0a6c1118f6701620b5c092c42309de2872040c027050a245c163829b04460204092922101620b42092c027122e0d140928a0b010209ac14285430aa20d7ca6090fc86bf141c2808a1d143208049b941258102009c163822304ba427409283fb214104961638027050a245c14d82d10446009c058922081030d141358027050a245c16380210446004c0408947128609740929221017a03d44b28952824b1bfc3c3941911fa4dd2040c34504d6009c48b82c70102282c12e817907e10206092834504d6009c163822328fa20f441a87dd243a209c9fd835f01020a2c9108289034e40bc27c8403143a409423292928103009c163826b28fa20d490e8837104e4fec1af88b5107a1f741a28285044a008400987270cfa173426280bd12ba02048c489ce8b9b09ac393867d068a009c81787db050e02044e744c5824a009c4bf8027068a0a142a88221080213e450e91412526118c7d3435f868a009c14282c70a861544111938f14260d7c850841b0c110d7e1a2826b004e0a140108223002617949108a21084202f2092c917004e09ac1a2835f058e251c4aa89430dfa09749a2880b105a209c4af880f106a4e3c092842112990d7e1a2826b004e245c163822306be290450c878704ba55fcaff828d20250d7e1a2826b004e245c163817b06be282c12e83f1a7f620bc41688270fba203c46c9653103624645288421271e28d21afc17b04d6009c111878703f2131461c434584d6009c112822306be0d5c4c38189068a0fc44fb893f03f213b4a4c84c5a01e4dca1f8c637044a088c1ab818906be09ac2e68425098a13cc1f845cd844a088c1ab8189004e173404a8637058e0d14135878702e60d6437b82211872197c119898a8cbf4dd4100842512b517360138223050a150c2a885cc8c6f009c112822306ae062414285430042154400980bd0b9b53047b344c592aa13944ad43f189da2a6a1a2c9170446261c4f6802704420d141ff897b076708cc1634345804e0a1416385510442088c7b3914104661f8c802426b84d624c401382c7050a154411183450466281c4c38a2904ba404c4b2824f1dba427c07a91411ecd0d161358931004e0a142a8822104464014833828705123d5483e80f52282586a135c027058e245c14294ac846b45fcb158928824b1e1cb15947d1205020611281a70e4e04749fa40278102009c1a28917024a08d413582cd085225b2135c2c701d2177c1358a0b14a2184c3c183b309da48e49e543b381c2222c52484f303f65c0c9a39349288e00d4a66886684d703a42ef82c705360b4c13589a1144109aea3e8837116a20d441381f90f0e0b1c10b86130c6e169c2d685a1141e131427683850dfe50249bc87290cc217343dc9446846b245c0928081058e296c4cc81f9059a221c55b85df0c2618dc2d68a78824b020448b823514b626644b382cd110e049445f8ab70bbe2a945578201058e184c2718f30846b02041a28917058e0a6c135897712e6) (q (ReplayFast.packedGroup 6 0x3cfa0cfc1fb033d0a7622f838e84d71ab4ada426583e65b6a131c2012d5d04ee107813a846b1e4cae042178e1a1372108c56d220d0766149947683931e4caaf41a5821a573a06ac01505360b1c06a419f8f0a4d4a0bbc4ed2a6904eead88fb8824b144c41240e98cde51ea040c4671ead009e0c295ae804307e42e040138f1a537a003c223058e0204003825d01d2195c328909f1ece025407c842308360fe4a65909721320edc48f8a6b26be2982003c0e90102001c01382c706ce0894110850b11c217f40e481a5274e14440c18125120e03140ff8013012a00844c08619185a1f943e2813b243a209c19688eb23fe0c644b74021883603a2009c027000e03a43cb85fd241e00842a8801308360f92009c0e9004e17f40094125884e03a60748081058e0884111812502ee0974119906682ef049449082c901020b1c11282210466263a092c33512420b2404082c70a8608842a5822312de09748338125202502061128223004e4a9c040817712e60cec19a896a810305dc040835f058d05de0cf8223044a009c95381d9012a0b1c0408915018a2884a0d817683b308941118027254e020448a82c70532177c2ff8a210c2653540bbc177141502060408007016208941118027254e0b342fe8f6712e5020600380270162089411192a70a86152c07482c901020ddc4b940e9858e0a6c07482d28027001c013850b0a86004c8da84048393009c3cb800711c217f49078988834b001c47084231319067e470800682ef0b1c1128223004e4a9c48a8a21066a27a440483411449032e1a081ca800f001c0658177058e001c14d893705b1001e212800682ef23ec48940cb8846001a012c79925d5006e40481ca800f00941128223004e4a9c0bb81a5000e27a449f801b13da1e4c07487970bfe0a6404a95ff09c2139c3a3870d13ed006e013893f04220b1c16482cb122227fc3c793810a4e5bd427089f70e1a56f2003c025034a084400d82250446009c95382c70442001c4a181c90196282c16482cb122a2884b6182332382094c80240cb858e08cc163917f04d620f40e880c5019603243ee819e839308941118027254e250c0d28025050a006c16382210ea2184c30c829f1442284c16585ff059a282c14c8235012a20f43ee88ed1afe41cc1ee8a18800f0094142801b004e1c741638225042e088413283b320da401417282df0392184c30b81d90bfe41f42b385ef23d222cc00394c483b308844f0833f2d7a2acc83d85af14e107261128221076641b416f801b06920d1c1638265004a0694108850f06ce098c14e82a503b21e2c0e482cb127227420ecc811101e076418d8760853b0094013860704420b1c00d80cd200a009414280270e3a088c14c907d0ace17bc45688b3109a1fcc7f591bd20e60fbc8384263844a08841d9906d05ca006c1a48347058e098c13281a50a1e00941b3879322fe09ac41e8835018a032c3ee88a30d620a7483e8221200a159c01281a504220a1400d80270e3a085c8f4819f11ed0a76303802684d745fc90f82a4842308040ff81fb128e0b2448141c98f261e2c3c78a5106822aca0d2c02502ee27ec00d82c7044a088c01392a7143a098c0d281c904ca23fc142871d042e088414b823320da401483e82e505c60b7c2b389dd04223b3407a8929067629248f486171d7108462b382c70466085c1298031045e1fac3f787ab113e22bc06580530c2e1ac42f49209102616120e4c2c7044208cc7aa41a5923a009a0bbc1c9004a0cd4524895b044a08840a78a8f0a2607e41118027254e28740bc82c70c0e0a6404a80b3125203140bb883d06e505de01382c706ce089411087dd03b2069409d817683930cd401282250446009c95381c902e608443038299012a02cc8bf883d0f9a09ac4a18903030630b44aa930d129909ae0b982250446009c953817902f6245450c8c2d261a284a108ca0b02f2251a0e4c335004a0b1c10880c5039209ac48c41c9858e08440628335004a0724135890283930b1c00d821122fe20f43ee829d0192032c06281c9004a067e1109005044a41b414280270e3a085c1118607053241f404a80b30b92159c0cf88f50bde040401d88af0f65084619a8025044a088c01392a70422250c50587930c0e0a6404a888718721e5c16842118a1e0cd41128221029e009401382c706ce0a6c11182cf05b21e5c2ff8299012a0b4410882d703f606943db9219027620dc196917f274e1aec51d84ff14aa480c52042d7844a08840a7894712a24a4c252833912c508463eb88350f620842168c02709c21d1c386892a859f00940138607004a0b342a182210a96088c14c80f52c360ce42dc4211a2fe251a0bbc32d09c24e9a012c2d7131a24d40fd82250446009c953897302f2006c01282250446009c953897320360d241638221200a0a7414f83b312de05dc19a897682ef143c1638367044a08843c9917f107a20d40ec81771145009616b898d126a07ec1118027058e008411082d1068a0fc416782111322184c27890790806204415280bf084241ac4c481f30aaa0094110844520ea10bc4558984884313fc0134403913207ec91a43f1858e25dc8bf8835243a4b644c0842112d10d161638345044a08840a7898507e20cd44b443f1859e25dc127899d132a1294afc42d185ae08941118027254e25cc00d82c704ca) (ReplayFast.packedGroup 6 0x18d60448634923f0224b30491d811254f22e8c0890ba1246604496f0922f0224b85473781121cda48ac08928d9244e044958692230224a3a490d81125aa2483c0891c71241604495fa92070224b2e48ff811238b247ec0892c651546044855091f70224ac748f98112597a47bc0892ca923d6044963691df022497848ed8112569a470c0892781236e0448e5e91af022494b48c38112493a45bc08923e519d60448674916302249f241138112044a02cc08900b10ae604482b8915302248f14855811223ba417c08924f92096044922a869302241a448198112473a3e9c08923f91df604491ca868b02241a241098112042228ec0890ef907d604481f48a371e04a9f451983f2593401044798112597ca7241f1811201941d741eb8112088439987390bee49f418c41e38f3e12c4b4140898112078c0f581f102c6366a0f8c1f10112078c0b7847908de3a0223cc1f129121164734408983e214741da881908f207c41c880892912215228bc6572c8d02260f883910112145c28d87d31b2e215466f85190e591f4e0f883911b49147628e81e3295e38a43e9824f1b8914760f1851d29b607c41c888550896209240cc81903e20ed428b851b19bd20660f883b50112146c19f8c328ee3479c01b94368ed3151c29f85ba8bfb31bc1198c0283e322dc0f181f102c6362a28cc5fd1c46145c28c869529e107c645b81eb1b4a39020f5c16f03c7078c952877103c620bc6df88190ed23594458811d03e21bb40f5482f8ed21dc46b281e3105e1bcc3768d9f116120be95281e28ee3078c69e877125492096a448e4e8ee31bcc3b842e997124a4c5c941f18bfa100471141e383c60ba46a68dd3006202242fe8e2303e215b41fe83fb072a35c49718e7c83e317f40f88e2285d335342fe8e23105e38a41e281f187ea39020f1c2e91186356c0f186eb1049078e0f881e32c2622a2461c1f103c6230c0b8482f916e20ba461d48b089a3522454c0890396022428b851b114312ac2508c4691170aa414c48559b4a21547258da70896522c73948559b4a118c22694d31b150ba617480890a2e146c66f833f0e590ba62fe8e23077a0fd4174477184a638a23b4c5fd07fa388a0f5c1e303d606e42fe8e230ee21da428b85191a5120be4178854910f151c3504855910e0ba472948198a2e146c37984b885d30ba4714882f1a8a0f0c71a42e987822152044c81911420224714824f1032222c45088a905d237340b7844f1ba522864508818911734f44458e2910320944044488b9032222c3758571118649fc6d948c3903209342b886eb111649fc30e8de4903338c46dc83051b0e058c6dc83051b0e230c69e8db9111637fc17e877103d6093440c8de89187222c6ff8db9060a361c08682fd0bfa388c45894351ad52066191926b10324f0a174c42d2912522c17448bf803e0a02445c2dd1b020b7444548b78bfa0fd4711488b916e222c6dc48b7914222a66c380891b72058c1268d3c91430bf4375857118b6151c461488f984e30a42728c2e8fcb1f9427984e51695221e4438d4d07723902445d4cf1c61221e1de83b51a812216a5583e490ab375c28d851d1c8238d41e394811a81214e23c88d690372e445c984e517310ba628c851b05d2520c40d8d96905f146c28e96a490532b2456184e5158917f641785fd011238a41278db8904b02244298e288bfb20bc41488250bfa5ada412c8251051214e1188d5f04a234ba417c7690ee21384414882f0e8120a641485170a320e2c42984e309d22dfa429c5190a2e0e2c5bd84ef16ed20be442885329162154236882e90ab369c2358854910b114c228885587ee392a429ce7308d20fdc71e482f9b4e114c2348d97296e362a416c4ef09c62f5a414c1eb09c2078c0df81bd2916386c1fc84511c1d2096270949c903739cc1828dcc85d30ba46d38d7b0602360a174c2e91c120bfc6f148118fca3162407c4ab2541202e196833105f11a5e315851d06de4eaa327c1f31c4e093c6da45fb8c9e5a1a2fac5f50bf60c62316c08f02d218b2347c6970d1e0c62401d39f26d520064d58d928fcb2d342768c4e8fc7027c9e947db9fe646047ea47cf83ee05da3e3c3b51ef11ec618f81708ec315c4351472d9866127461a47238ade1822032c0651f690d6e0ca871909b6110c1ad4711813e4d322edc0590375024e04985db04fd1aee0c486888d63106c16d42d383a207541694689840606f2330c2bd20290c0e81a83032035197e06d80288a07062c281970e8c6f07fcae640ad8dfe25e2052c20303ca06e405280ad063d188e0bd81fb2da5186e93082c128a5185e42983a08a97152c2c6858b00d200a22ffc1eb29f517be3868742854f186415345e997ce30846118c0d10d630922e6c49d29ed17062c685ba8b1f163cb1a45b9910a169200ac0150e2116ce00a90a88b0b00545cb4559802a4f822aac0152c91154600a962489bb005485344c5802a16ca214c01522ed108600a96088807005431143f1802a50321d9c01526dd0e3e00a925c80b3005402c4377802a47ea1b3c0150c350d7e00a88da8693005491741c3802a070a1a3c01524250d1600a91c4863f00548ce431b802a467a014c01500510c6600a855885af16a4a0a42d3907220d44108827063d0b4639285ec859f1a2c277872a859b15943dd42a5a0063b2c75b429f83d2))) (q (ReplayFast.packedGroup 6 0xbbe38982ee94371e2450d4c4983f648ca60ac6711b55034e1b780d2981b1e6c92b480f8f16203a537c67914dd20be118882e97c7165428e4bd780664e324f7c5c913dd2f5607d8a4497971e24972421d870a08725cbc1172cd923b610196308b9f173c4764421800e10825c1c0df03e9194e22e8652939f2e0c4e78f8697074484893846d1fa528863e687fa942f001c510462d811618b2329c463142d19163228653053d2deea8d878519992de600383b328d127ae22a89eb223d0a9e90e8869054e4e4412d83d10bb919ee33d951124512d4608a81f485df0bbc1ac4aeb800e0fc256ac149277a1ddc4814ac99f8640b417f90b693b7276c6774ac3895212ac6504abb86a20c5255cd4532aba4a42510c36714412ade5fb823318cd2ad6047828295671aacb724ab199322fdc6338c970f0a186409249e9a53227a49598934955f147c2548cde955b044c48c4aab8f0a3c7c29349e193c21472554d4f90416250c0699210954f1e5c3a34aa58aaa283c399851c9547250c9084a9f8cde0c5254ec4f317c52a663c586872ad6203a54bc8f718b52a5654a8bbd095a2f6a54ac4a909562f02549c70f145104dea7b8bda825f04bc09b8028948b29147694a919d761fb47784a8f88de116c86a4a8d9d523e941268f9095173bf41dd8ef2951307cc69c824d1b692a1e5d38bbd0b9a2ee2542c6c509712a0e1188245105f07cc4174a7f97662cfc28c8bd494f7434453d4a7d974e53dc5de47d38a8a153436387d294f74e7ca0383aa94f31e7432386df12cd200e401814e94ef13a45e84a73a05e3bec12990fa94e3110c2a04a6f86a6045417d4a6ba13a3d8c143902e94cf15d453240cd819a50f24c1c983062916c62af8d350b61299647b869a9207240cb3383188e9f00f479a45f58d82166218dc31b0e9e599c35e85f494c70dac0fa4a61896a566a52dc04711c1258676185538aa625842788b6c94af138c5bd4a559d760a2476e47df8fbe3d52166c0530599294629d85470d3510ce1c18432949b176428e4a49a2fe37043904a378f3a1bd43bb8a3694830a3482b4a3ba4423e32245c065091607d251bc79d0dea5a1451b44d3828e0db436291f11206147408b84d2946f1db447a4a35829e16d49b54a339e5245cc129905889a7079424c84d3088928be1aa829e945701a42c24a298f2e1d0a513c8f70cea0c52512c04b2c19288e246851c9443177418c4a1f811e0a0250ec7890da9286e3c587811a3d21ae5f68c15188221ac6244a1991ee1a8250bc9cf1ff928565c184f309ca2de2509c36b0a3a279e3e989e69423124c3634a0f8aaa1bd2506d13f22e5282e27995c2941304444bb4a078aea516c3044a0391f249ba4edcc8b18de276c61a4a01813e2d3a4ffc065076127f64a1824293f71ab4ab749f9939214724f9c9f31d360f14af049f787f637ea4fac82f049127ce7b58f71077e3a624f8c32b0a3927b6235846f20bd27ae235893493d324d4237929893cf1c4c18c49e1a7261b0418c49659cda3ecc1e08fb712ca408482d49df8a9a0a023e3c7c71ed60eec7b847c787821f1a4eec9dd206e0eec82049dd87820ed4824463783fe18dc3aa922493b70c2467649d7841a23824eac8f913a7044c93749d188de11b489049cf88ca119c230912a939b163c1d749cb93963f5c75983b91fc1272e4e583c5076e3ab24e5ceab077e3f324e4c6c30d7e0c624e3c7890f1633aa4e2c6dd0dce14724e1d057207a0edc82349c19d82415c1e2903c937f19d48c949bd8dc21bc428e49bb8116037a4dcc9b921b60eec86949b9876a0f0487249b79c1634e41e28e26936b4604879846b1f8526ce8a3910d1e1a0edc78b41919dbe26cc0c88ee093670edc1dc8ee49363027c5aa49a3803a268c86949af9f06560c7b749ad8b320d1a4d5c0870db609ea4d4c0850179265e2ca8996934f11a488149a58f2a1d0a0dac1b5035e07d24d1d0e5078a3bca4d0c2031155267618f891693371ce447b448b89160eb24ccd031078a3aea4cac16902ae23ea0b5c16902ae07d20acc15902d607d24c8c58503e911f6086802888f72254448887d110611ec23e8755039e130a4c7c5792e09263661f8b4d18aa184497f498b84ea17724c4c01509ad261e18d8492930b00dca3749818d725552450c8a103952556356895492ff0d3c14c4979860a43e24bbc67505ed135626a83e58bae0f924b9c4d3053d255e4ab8aca92df0d54140496da44e0de24b5c355050525a6386819692cf0dac23a851c8ee301f43b849659f6e0c1417f90ce92c72f2c5e08bb9094a2ef24b0c4f309ca2d924afc233024906360c6802892bb128c612495b9df20ee4870495797262e1c1358b8a92ab08cc8e6495386da051c0fa4951a8fe56e2069c20b01a607d2181c99b06063e424a6c56f2b5913ee3cc84fb0a61252e24684c9099614740328410928f1e6428285308a3713d428d494581aa0aea049c2a90125250e031805f03e9046608c867b284124fe376853b0d4124e64708937835607d22fec36f06da17f40f94935926a24dc7f884691fa124de22884531fb524d6af68ffc9263023c0fa492f8dfe5ac2495c2071f590d7e2b7835f15d524a62ba8dcf2dba19ac33685fb0c11248634d80890cd619b44614089aa921a6a032c08900c9163e044858e8c5b022431645db8112176a2fdc0890bf5) (q (ReplayFast.packedGroup 6 0x5b9c7e24f7f831613625bbcb7f09d22dda71ac00705de0d5c1c78e349eb3515c7ac4f799d4e586a7b8c76d0eea27824a8c30d12a116569cf824513fa16442ca81e503ce25cc24c4f6f82ce24d27b6c1bf030e0eca7b5d19305ee050c0b84f5f9ebe56e27b0c1c124c653421d4c3a9085525464a889349ebf51fc9144f59848a27f4537882e9d933b248318251202136ce234845120a508fe7ac823f02d205bc6d9873f0e7214c26d9cf59047e05a40b78db3067e058c2ba944307f626d63ed89b49b6736cc1fd85309eb305bc7abc16326d13cfe97b86389e770fecb8e4f39ab72468c9144de3aada289a223cde3088d34a66948d4305fe093c8364d439f4a093c7c84a63a3ee0c0a302d0f9216e0c04816423f81f608fc19a816f02d20b6419c836d000e0a4c30386050bf21ea44e4842b07d618ac06e8e530e96254c998897323a908fe07d823e93db1db43ba877713c1104653182f6847f08fc16c829308560fac31f423f847e05bc0b182bd283e0d0480f833b0c0e1cc4208830323ee1502208cd87039612b48ba8ff51a8508fe0038293052e10441b68331066a058c19c80fb08560b64303860507f617e43158e530f5207044e4851d047e0054a9b869f0aa6143487f4411852603ec21583eb0c7e0b6419d84108c7f394c8cc874a882303ec0b183fb02de055c303828506d20df41a087310c7e017420895f5002225dc18189ec9a5f114c88b495192a2510231fc007050a181c30283fb0bf21a7c31f8a71114234ba538ca7106053cd62c78318953f56e454f84449e531fb47854edf9dbe17aa4b4c245105e1c3c11881f3048a090c4fe882f002e00644b44f21aa4e4ac47f684571fad25be047896e917f17641a888bf122138b69bd8068811b02341d94b5196a2005c00c8e2c9e3f2c3c2798ac08fc707fc3f14e4f93624d947274f1bad66192415d4a2b945606fa78bc3470e853c4e2788b329e1b01940fa808b005124c604589309e130044a734e9f816e02a418f415582aa3a6647d93a0887b043447f41f1887a07c41d78017032d26be4d78f091d3e0f0474c4f0987860f1c7b84a2ba31628aa781c18b24913bbe0de83fd037126c64d88b00942f2ed4a7b8bdc92cf1adc50b481b94aa3bfa0a6c79d000e259c47f40db829a036a174c81b05d13b96758846f1e55036e06d95b2949b50cc5268df89dc32b3ca7b8ad69dbf47741ca4ed78eda1662173c56705ce08ba769c8f9087d3b4687c90d708ae43aa4adc95b21ad38f600c8e3c9d9b16b45ef4ecb87ea5c7275cc3f51bf52a8e4178aa29d6f044417b4ead9f5e3cdc1458fc89d37012c4704e39878e3c0a36cc2231c721a3c36c4e8d86820b6a744c23d2d65285e3b686b5142d22a61118047010e50cc18f88a89d0f162c4ff4e818c561d2c06e957a9cff03149674e7d92e607d2739d3db1e45394e3158e529cdb109ca50841b075d39a681690f70512426a72fcec1077e411a729c0dd0575393e589809f16cd392e1548e43065e5aca721c2a92951390628e858f0d8d38f600b8197128538e62ea85d9103138d60f382ba9c63044417d4e2d832e0192714c34f032d389e16d96b301e60aea3b0c0870dc70ab4ac446d98dc61b643b04e2389da2c7a248d1d523321244249859520951d861a488f70ec1386e1b4836f2d65384e08a835c9c1f044417c4e09a62e0de4a838d1c94af0e2c2778a569c0f3f4c81e82ff21811f6e8c087db08c2587a3edd18120a21f6a38dc6e711ee1c6a4dac9b521ad194e32989ce9a87420c81e824f2245294e6a197010fda294a520cf83148245ca6ffd5fd220135162a68d449beb32842d58c9e96a32d441d84de9994632742728c9a9bcb138c2778ce89bc70bbc0cb49d9a1ee27647b04dd7a4e21fb486c8fbb1ba7115486a4c0998124ce2659cfab2c2d26b66fa89ac8b7331ac65d8cb30b72320a6e6d02f20f2093c87d471b8e3627126e0cdc1208937162268f6c9b8340f4226903a9b7f118c22690d49b733e442329024991335c41174b51a492163a4f5c1e5191127a629d92c893bb0be4ab688fe822304445a8493593d224d423689ea938727744e14db38f3e1e6434f4dab978216ac5df46098aea17443998608899f133c2024da7986a53dc61043e58e6a1c341f2840492e725cc5564da5ab5219c4531c1150222298c17a4d87839616bc2d58c369a7b53f46c38d3c9b3f55b447b490d9a5240c2102c2051f590ae648694f90571366e39a8d5e940f17642ea89c492071cfc503463f8c7e240a6b8c03f1ae1365e2ec896e9b1716bc2d68cc89b0f53f4744846b22f127e61b689f89b0749bc2a04d81869e518417d4d7f8a8a14f42dd4abb8bb22aec1404d7b89e213bc5b6474f80721d3a6b8c03700763ce26b5c1891569359602e84109abf1db43b186f49ab7514cb4e94a69a9b11448b14d49a1ae1fb481649ed939e1fb47ce89ed1f452a963ca8aa49a8b14fc3044d43a2421fb482a4d418b5a16bc5c04d3da25e11b48944d3989ea4d1a69ad0f91f8611b48794d2fadae1fb44e74d29a1760bfc7e34ccd8f0e24b2644c1dd0371285628f8a1492cf1e744b341eb8c0607aa311c4e70c45202e0a3880a82a312840a842cf8f0a0b3a39ec7090e7916ce00385b28aa3080c2a849d188ce2742504c1ef1411248e3c68922814b001c05242d78f120b5a62fc79125cd) (ReplayFast.packedGroup 6 0x3cca78cd04922920c048644ee987760f1c50a8ee906023c627f8c301219925764ae8c2096eb2dd4a7b8d8a9e5f16a4b2042ef85de0c626fad61b14e6390c6fa94f71b16423c7b28dcf166137d65ba908f1eca373c59d4d8b9b1637d25bacebf16ea3fc275fc5af0b5633aa75bcf2f1ed5397e1fb8a8b9ece390cb0d4a159cbe0f1c1dd8ebe94133dacab68a08911f1dcc3a1481183ea04446c042f59d6e54e417a44eda7e213b23f2ca8b078e0ef487244a39022154c3f2888f142a128cb254d0ba1d2440481887711ec933665b38c03193a184c97f4b758b5a33b25b1cb75095e12945b14b7599b253742738b7499b3339c2518d0a96c72d8c2738cd8a0434af429281fb16b91c7e318871e9427284c21e5019928a5aca80acb07161213945874a0b94165662808c289212d3b5e3a18ed71e2d403e6c082989f9f18148c9897883d70db40f54a6394c624d24bbcfcf12ed3cd62e88f349fdf020c06f4cf98a1e144c28a8cf89f33112c7cc4ddd9fde30a20c6c3571bba063274ecf831d3a2f8e1298f4a937709142c8924917c5005628e859900290ace15989baa01b18047ef50039d5240067e382531f213ff687c90eb08b63f0a629cc5318b213a46274fb58cb610fa329c49b0ca536060478d808ee30a343b84f2b8f1e4b6a313c05f1e5517d631385f4852f147c14b4bd18cae3a9a102c0af04090ade2ea82b689ab024426a447d844a11f230bc3830c2d24e60238938924315c44904b778e3a551a54cc4ab1531275e1b489d694af295c5bb44ed97ba2f442768b3a83274c6c386819329d53e763418b409c2729ac7258ec29b670fec0e042f585ee384c17a4d4d821a53cc7da82f28cef36cc7ce8d4d0ced3ad6231962299673c8465982531d692cb65c48b932dc22cb27fcc2f705ea045493242b7856e54e27fad4d129e6051c48b4ff19a3a53dc66449ed8eca27b27f7c1ff15c53fae13694d09fcf07fca9d4fe581aa0b627f1c11105e53f7e1fb80fc989b004402595d68fcb1f9462649799f8625e481644bf80b612fa1bfd1990e960dfa7edc44f08ce43c27eacff322e2116c8ae4f2b8566090a73ec8ed231601a252fd5971e5526e64dc8a5f21ad15aea10854728b1157629687a8842315ac10890450aba4102243c487090a39f27e7c36b05e529ee0a78a7a9edb16d44d14f3186a210f2797c2f30cf20d7276dc08b00c2037a752cf2b08ae3c726ebc7571e61373e0ce8fc691db001c7b688ec9a231e2c368423d847a0d0a686cdbf2a9d288e47c8a2298f7132c7c24989837e498c55a47b1806600f475140b59312328a053c0a7016a080c1d987b097071ce4557cd9f0d41286e93a90d8931332747e78b549307250c1948b8292a3079c0ef81b88f0b0c941938353053e07d2354cf33049a425232fc253049e3b6a2fcc95121dd0e361278ea486ff4e7c121859100be105a1a2cf2f20be09348484027804e260a14bca1b0f0a1e3c69140d781ae197a132c76706fd08fe3b286a8845b07747ea4213845a0d0a07ec38d0aea08fc14982970bf22abc30397071b9e0fec1f580072d962624b6e86ed0dba1b9c37580fd2e3a5b7437386eb000e10ac1098e532d25084e3368231048e09943a58591066e0b6207ec007057e03f4109841d068a0db40f48fd9048a06fc4b04c79a5064152557c33f0bf1294e63c8c7b0d6634422fcc38d0bf2294a4dbcf110fb72abc256849f1a1917e63ed85bf047e567c1c687db0bf216fc11f84b30c0e294420c83ab134517e61c687db0aea08fc149833b0662181c2fc83eb136e0b6431f842a936f001c3d4869b0cd629442df82bf083a26dc1a247db871a1f6c529c6070d3d1f6e1c683131bae0bf42ba82850c0e510c1fd87db14a5375e1c6823f1fb60c4c29582fd0aea0a1430394431bad3f6e75383130aea001c14b83310c0e510c528869b07f60fac4c4866b0382154cb0591991d8517d61d385f49fb3382c70e83c307823542404c809181d3f564f684949fa706cc0b84f6fa09e115c82d41b3836606b40fa4f5f829e3d7c8ea4ecf9d9e093c7854a23a50a13245118f6e9fa31e244aa4f299e523b121c6c3fb07193f3e0cf8c7c93f3118c1268d58848f466412389f89f8b0d1c3a24fb9a04a42d418090de9f6b19e49f1435383ea0d4c7074fab8e1a5c322b5c2110ad615848974fa3852e58a26d9cfa31b663ed26a6c2531a993e769258fa304a63e727c6c25320493dbe47c927692a3114486d4677a2d23eaa1c6c2930cee25447c2429d871a0a724a8c9511ebe3dba4a8c30d12a119de33b8f8d1f0a059c1818ea71a7a5c746c34f8d862a059c7c2cf8d1f093ede7db845d08be44ba7dbd17508d2448a7dad65b20893eae88d8453225d3ea681a87ed21bd3e8e82f9659207d3e768bc912908ae459276ad02f0fda43626a6ced51e0a114c7874d2f8c7e0b621c6c38d1a9a11a46974d4d871a35348934c5389c613bc6294f8785760b6279fcf3f262d19de7c386771f193e569988f109f1b3e3422e845f21bd3e3687c846921ad3e26b7b91d506853dc60a484950eca3dc27c3c6771f090d66a3f95b906b10a76902829d2256112c8b34f85a1e643fc23190d88cef0a4c14b8167038224d44a88f5f060619dc7c284f109de181c5a94f85969a13d43038c588cef059c7c2435986b20d5c33b951092a30cc44a883149f0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266e4c98ebf2dc2362a4c6c7db148925ae21382a52c8e0afc198820b01a62632152c0f9054a25ac15f841d084e16fc37786df02a603f410589f1053203cc0f881f4854b109420e8427041625ac079815303ea0b2491182bf01a6200c19c82a49007090cb0d42a5a4460d0c40183ad136e337c5ba82a492d7034c1058171267e0b240a383432822109c4b5820b01a605c40a382bf131b494c4fe961a92d71da437588f193a61502226c44d1e09200e8ea867b100521ae003857b1e2d2126b778c5a8f771eec82047a9a54628722f4cce70b563392152ccd903d6266ca7b9665192d0a7e09381ea83e3023c14f85d912d5034e0f884b501a60afc0b7841d054a03cc37686f10de6056c0b3820b084e17a432781f48bd3212465942a581a603cc15280f905320afc0f88341067e1bb419c86f3096e12d40ad820b084e107434d85e90c9e20422f4c16709360c0c6d3849b035221ac2f485ad29ee263234dc3ad07560034a4f41f181a60a9421280d302de082c16484270b7e056c24d80f303e207d40f98b7511e107c60f480d3059202cc15f841d03e2109c14c89b313ba1a7c3d4830f1b3e356c34d84050a7a14340ca8ab493bb26cc06980b3053203cc25c82c904160afc20e81f1084e126c52f82fd061e356c4ee4a5f85320d0c3628a5f1ab6053c20282b51b2d297e0f48b8e936712e406982c9016607c40ad849b07ea0f9c4d982fd13bb109c2df80e116ea342a4c9cd4116d616ac5b441f183e203cc48ac16f15122452478cd51049a37620f8c0d3054a07c240ac4270b7e126c5ba8a5e854b109c7ef4211956a0a620f8c1e7041607a46e9811101a602cc15f81f10662403a0f8c1e702de082c06980b3057e0b244c984b91ba625fc0b38e8f083a07a408884270b7e03841a1867b05f220544ee91f10a8e15342ae81f1156a1c7427f947907ce08444788ec7274a0a92424c1e903ce21226e9c0d3084e3f7c06980b3057e0b244c984b902ce374c18a8343029e4e7c90891f10a8a151c14c95111569374e0b780d3057e0b244c9849b1bea374c21385bf0599374e06982bf0592374a6fac00d02de034c15f82c9132612e420e842702b60fd48da853b2b2a37d4ad2824509a61d242ae4df581a60afc6e9c9930972059c7148489062a084a532c53d14c9034e07d80d2968354c4a618b9893e727cc27884ef1681034e07c80d296732ce44d5854d08212e0e5c1829e9b2f1cec39a829e97070d5452648498226212253fc46b1ba529be1108067005127ce5ee84f5167527c6aca957693bf14f434d499b993e53dc675490399de53dc6514887868236aa424c9d32ada280a2ffc53b110d063e386818e83d72d9ca7b8b5481a7109406985ff0662390c0f5473782220d3c48845ff8bfe0fec2ff80d306765acc5e8833105fa06467b384e105360fd4aea81910e2b4664b0d45ff81a60cec5e88331067e059c24d84271be9136e34f84270aea10745c140d381a60df41618341066a386c10581eb0b2a12e20f5cbd12c35034e0ad96b301a62f440b381eb09b60ce42ff82b12c3517fe37686e11c3626f453784cd0606143459687371515136e0f596b302b6034c0798e1b09360d0c26d869f0e761cd44248715055a17fc25c4715884e240c7b3871490930ac44f8471589c22cb433e820b084e0aec8c3860b02225294a3f8a7f2a0e36ac53e86d3271623444f988992041136e1a181eb02b65acc069820b01e6386c0b3842709b618ec35f814f09711afe047834f13be383a26dcbd101e65acc26d881506062cb41fd8f6689b7109c15d87670ede126c1fd8f670e863c620f5c15b2d66034c10580f3084e1c54376869f068607ac31d84db04261afc42493a683d71c5437683430d3e5acc0ad8bd101e6386c0b384271b2e20541588fd11ece266c0f54fd19b5624345964d978576461c3b3876f24fe180c3a349b387ee10744d9471582b65acc0698e1b1fa21c54156808f1b2e26f238acfd10de21b840ad96b301a6082c5e880f31c36059c38a961b056225cc49a47159fa20ce40ad96b301a62f4470d81672c360ac41fb89bd1ece29bc1818b2c89b7023c38a867b09b53f460b3842717a2056cb5980d306863f44b0d8815060634f66c38d3c9fa35acc24d84b907ee1d242ae8f191ece0ab431d85fe9e3336ac50b9531220527ce5be8cc30a32344a4e3c6711ff126ce2bc869f236a1a849d3800d0a8e19bcadf42cd884e03845ba82cc832327cca8c819111aa26ca177d1c705dd25560e58d87181e30cc5f488a1138e2552766cf11142a228266cccd919d53afe75f8cec9b5736ac2d78ecc9dd754640c8828713e53ba61dd90be9c53019c2cb841d075d3166213841d080a35fc8624c4f9d7a0f1c8204c47a6620aec729959a859b268c1664a5f9f8e436c2379102859b440486d8efd059a4392504c37d1412297c545896294bf2b2452f4b8f822225fca524091822e024252fcd8703962a2c5ca8b8f170e3f445c248858eda1d8c304409181221344442471586da254c0888714942b28547749023077a3c6250aca5f142a3fc482b4a15942a0c0477583bf218d257e615936518a925763a484a321e6228419c895d17d631646238c55189e304c30987830dfa257a4aed36512b9389e2b985c1203e55dc7134715811e38a206dc49101b5136e26d926105021c5426b5023aa5a) (ReplayFast.packedGroup 6 0x7be2d68d2283234e7c53d41378bb209fa07cc4f3176903ce3ad950881a33f8c20881890e262ce41ae40cf864a1afc0fa40b1826e2eca057cb8b17862e741848ba2814b1d0484589ac80eb12342c986730d8d013607d8075009a0dbc1b480a5084e082c02681ef016202bc0b387bb03e607a41b6836f06d201d40df84e129663f6455b93650a0e17f2058c0af02c6013405780b102ce3874a1f87711c1502c603a80af02661dac02640af809a07a41b7836900ea51a4052c0af2d65013603a80b101f6109c02680d1041603cc03a80a503ea05c47e98187030a062c098943f019d03462138ea70099033e2a585bb0ade3162052c07502a60292026c0fb0099023e11e96b2809b03e403a820b009a04cc098812b011e52c451294b3083a08241fa853b0a7a14fc2a183f11fea08140a980cf122e07d434d8187031658ec3a482110d720a047b38a9521e6181462940cf80ea04c409583f10416054c48b81f5030e062c3a48a2b04224a142ae849105020b0c7b38a8714e61f94166408f809a0afc06780f3040a01d4098812b0266082c0a98191122e07d4a528187031629bca1180d109aa0d04b7b808f188e5aca26ac075122e082c0fa80d10316061c34f84d505860df426d87470e164dea26ad6b31f12084c62394eb274d033e15f804d040a033c03a812b026204cc105842702a6064448b81f511da39f406885b306821b9c36e96b305622714304841d09aa10122d9c5ff0aba0b0c11e455dad66155e19a824481a3109c07e8299042214f42a68a070d41033e03a81e7019e03445bc42bf80ea0134098812b057e03cc105815303ea061c537961a857f081402680f300ea04c4095820b02a606444768e7d057e155c19a8e888aaf01d409981310256054c0c8820b03ea062c73e89172786155c4a089050539155e105842706860b0c6fd837d0b2a3b344aa8cdf0c090afe0a98075122e109c15f80fd0532514c20242e9895a072a102c1670099064657581b2809b01d410588f1009a01d4105849b096e06440e0946912a20d0419c833f0dda062c0c48fe30a160fec1818a8b05d1064602684b500ea082c10282bf038251a44a883390de21bb40c589050a160fd44dd8556809b01d410588f100ea082c213804d05fa0cc47d6833b038251a429585b3083a142c1fd855d12ba5acc40a8191055a299450f4815867620524aec07528d2082c7d68427057e25746cf89df0421257603a82bf0662082c2138de3004d16ce03a83f503810b3650b882d14ed01360ad8075038251a4295818b031212e428583f5059a0cd4161837d13760134241895c809b01d410595a5009a16ca4aec69f0aad0b3603a81c10a161a7c1fd83f50a5612e424d842716ea0b342418f2084230afc10848f1814a05c231dc63b1ede370246ec7550d9d1c5650f82ba811f023c503828083c315ec50740d3aa725bfc489407581f61c5406980751c3a07bc105842703c250fc70587bb0ee3118c3b847bbac261bac424477183e635641268de08e2b03ec03a81f3094708c4b0d42f79efa371203ac0d30416109c03a8715284e0fd42b987691afe52c48da85c10b7e591c80f9411267e494c21283f707ce003c00883390dd6274c17b84d90ee2389c14092730606128a3b8c0d30416504421382bf06062572251c4a326251c5607d807504161c541fc841d084a0fdc1f387710f7603cc74d833115151eee03a871507f2107421283f707ea0f9c3b8804b0f760cec07989d68f7752cc069820b084e1eec19f8a951b561d244f9916c8f771eeca58853b2966012c74d8865165a562c50a477181a6082c0b8814711ba0bf419f8a8b084e038454a8dab14663a743b8905691bb034c1058171028e23c472f88dc91e3034c1058171028e504421383410586282246ec0d3041605c4a08869b0f762cb4b0d88dd0fca2b2238ac07501a61c5419888f124a652c415f853b048a586a478c7150662082c07988ab03ea051415f8243084a0cfc069898d19be2f5238ac07501a6082c38a81e71d36494a38ac20b057e03cc0fa8953028a200a03ac0fb00ea082c06984272c8e1da42df86eb06721c54911965701e61074936894113a620346df90168f772ef478995d48e2b504499f88f080eb109403a80d32b3e0b0c1a083350676034c10584270e2a488c4014715a82205c44aa8cdf028625e460a8ac880eb109403a463b9d6a370214fd417172e4fba03ac0f900ea034c14f81530c760cfc911959f0e290ec62c783b08e2b109c069833901f21eec38a963e8f775acc14d82c7150e2a2cb0d8249056214ec2a28aa514e918ee079820b00ea03e414f815303ea034c3dd863b06624dac8ea86c50cf638a4109463b82a6034c10583432c26567c31d48db87860f04762463b81f2034c213863b152a2a2c46d899b1f6d236e54a83fb1c2518ee2138a7d1e4618ec5ea47bb81a61eea14fc0d32b3e034c105941102e2051c3dd833f24a60a7c373961b150e2aa446d8a8b0e665b2a14fc29f14e21cb214fca7d1b4e089c14f8f9a8f771eec3ed8f9517a91eee2138cdf14fa2f545ba8e9d0c76415c14390ae854b264c0938d86826b2a5453e407581f603e421382a52c8e0cec19f82fd01fa0a1410580f312d6054c09a812d000e0a640fa808f00521094027877b01a6567c03a47718ee2454203ac42701c2266c79480750f75)) (q (ReplayFast.packedGroup 6 0x5bb403b8769085612dc7e1926f10a63f0254bc03f03b23f244a7c56507290a1e6a18fc70ade3aa42c5816f050d1b666a18fc7152e3ef44a783690ade3aa42c5944907223594b7686d9096a4da254bc56f1d520ed4623494f83b215bc7548d431f8e0134a6d95f51ca601044a744b1896210aa2b7c56f2001221e1b48a968ecb11a47e5456f97a201ac546858d050f46b41c8936883b32fbc7548f9107fe3cdc01b856f1f8e15845ea824f1f4a016c8ef800f008a07647dd8c591f5e0e54143884b0f861d940708651110e0b6a62ccfbb1f8e0f04623c16f1f852fbe7c8856f04a63f1a5eac56f1f8e3e445ea82531d512f5682e865101f915be32683f701fa19342b785c181f63a342df456f8ade19342e08a8c97873da481a828d22092cbe1b48b2e967b16bca81464f9b56264c04f8b3d06b906360038291017206322e7c369056e173a1b4c3690c9d2ed603e85c727512e76a58853f285d0dbe04b87aa86d30dbc1b4804d284911e60f3818b08f12e5e24194668b27164c12149eb93d643725c7c4050836529a547ca8f25292a960fe95b681032a94040846d08aa458a5c6c1f91b5927464e789d10ca611ac8b84b899a6a119c23090fe96f303ecafa89b8967f0cec35f4b3d8b562c5259dc5df1d592a1e19489fc93d7404481249bf9c0217943c1923692771e2449d48dd8e9a23724b9c045150d24e68458df0917f0c641a385d10e8d1dde1918c1483d307a44b941f383e624e20d2c1a5137d17562ea89ea82ab07cc0aa47738aca4792339c4eb0ce5082e3bb820a853f12cc14f41938c0e064a1a9c77306a522a63b188be8fe3013445447758eea1fc2166c6c10599136e1c884da8567017c1594115822a360249bc047017a06c40f98936967308040268fe69307080c73e4447822e111a1b6c36d1305091e8bf8e08844308841234b378aca3b7a59ac2231e1928662bc8a1892e7076c4b943e58e660f9218dc0070635064e27f8192966744c475243538cf20d4a598c1f31d3122fe3b788be8db315c436c49758a0225d257fc50515fd2cbe498827e965b012c8d24a1583522852588c7890f0633d22c9c3372d65125624a84930b260eba49fc547127d2bae19e82d895a70a449624abd957a1e2c3c68c9c957b33b43c98ca095534c3cb154aa581023f52544c40f29692a1e02d91de94f70fa43a547af80a61ebca184a778a8e001c4e49407116e0be253ac1c10c1129c69988e532c4e311a537d0ab1dc60ee48524a6589e6388a057c0af178127e60db874892c3268c4b04261a74e580c1a441f384c20fe46da8e0b03e6058c0b389f91c3909861308db494bf013416c40898dd20222519cf1b05b520b64168a7717b928ae28081c0942f37e450f81b8814f001c0534a0f809a5a4a48bc44f2e010dae0c4836b11de01047d646bb85220aacb5941bd8a1606f223ac6bb08ea054c1b58131040604ac0c48339122e03544fe88448dbf479403e93a288eb054c48b8131025603541a0836b009a001c36f82d908ea230a504c08b056e04dc41249f1831235341ab46bb8d760ff499d49eb855a161a417c24f105d277e6d28ac88f0b19d43c2482fa0fa0a347aa4765806e0a1ca2a443f809a111421f928500ee504211ec76d0eca20bc11e47f18eca0c9c4bb47c18f1612bc03993608147479c3f887c10fd6213401b85c700fa0f6c99380a30976528a252cb171622129458949dd8bfe0eba4ebc0fb2be905560b081548fff1ffca284155809a05524dbc33505b1253e14c894e93670d0c8f89229029d070e28e8635247e070a4d6c2a905b1266eb6f890a931b02ec17b94b32cdd223e3a481b3231a223a4b5c2911f0d25263b28948921f2e340e58acb171215dc487495d8ae6170207bc04101ee23ba4aac419294d1d06a1192850e121d02490c6ed24fd15de5658073171513162628d5e891f20541f5804d0ca215dc43c89f708561d2c06e83fb06de15d429f853d0a760a7424789552a2224824aac0dd06de0cd431f8a1f12430dec0fa48f1841a1042108c2111d2923b683f9005060241b243cc04d17dd205632887e5809a0b523edd26f05391eee729842a8e2b079c0c487148f0b1e1420847718a7e14ec6c7444f889e11947cc444fa076113c7c9476b82a627aa339c17b25d918263398b3b0c12108c59e474f91a2220442d847e8d7f013416d46098c122cc4599874f06822cfc3c485a90d7d1d3e3398b3b0c22106459a46bf8ce62cec3048b311666083c35f804d157a18f445d88c110de0d0459f84ad0ed62cd406392f9166e12cc3a789471f391dae339841916751d3e42b88cb079a1b341cc86a710f118263398b3b0d7e013455e8b3308322cd496b96d50b520e641cd8609167d1afe02686bf15791c8e797890a8ce719cc2548b328d7f01cc59946738ce653dc19a8b308ce72cbc0268abd29ee2cc41a08b3f04d62cca304c941166d17f625295048b9f04dc28e45b39ce627622aed6b51709152e2e787228a8700e49c3931c89b735c43a740898ae2022226ad1a101d5123628e8327123d0fc63ed8cde874f088c18f828104fe035448b435d962e027c5b5432b8dd22482184c4e126f50bde28581c080ef004400c807681bf015c06f42cd874e125a15fc3c3057d0b0e328900d15a50afe1da8f14847b0cac12242119f020bdc7ba420b9286265a102d2610809) (q (ReplayFast.packedGroup 6 0x33660268b1298b747b4a254c599c5e0fec1fb8e0d188f11a47104bef8072253a5eac5150a26014c1dc839e971309ac5d74b51896649549de820f0f3e2464b8e4b3d9162273259dc4bf1fb63ff259acb89097d06e61488d6b03712abe98296a08b0300ec2c042bf800e035413782be955b0aa44c44583adba160a0d7c041035e22aa1ddcfcd07763f5a0a2c1451e210afe18f81f4828b05141e082be828b05141de83bb1e15051671c910a814f5a840a292530406029c0dc4a8d8926125c35e843e943b16ac49d875b14391f060ff87c094f307f459e4849909224963cb88868d37195cb5b422d8a0a1e649ae8a8d045a0fe42129465001e1ba49bf86070f32543c2df882505824e72116c3f914f2109430385050f321d1c385802526fa2a34348937f124a001c1048299232a10648da800f0022065c9ce912d05522a5c34d8aad045a14c2556c52f091529e62048a8d124a1e6453c8aa391ae1a8254bd3a70b3222fa53cc505084a181cb01408194f202047a78fca951b14141fb87489513070c16d4a8795ca30c46109493186d29e60408fd51f96114c7f449258c0614142bc8748884b070c212892494cf020c042815888f31b1c28e436986d211e24cac3691329296e1b48a86917f0da445f416b86d205aa52bc3691c6109861b4826092630da449840f786d203da2a5c3690a950cae1b4832a891b0da424643b186d20ec23c2c3690f0903461b480d081a70da4069473786d21cda513c36914b5288e1b48fe294330da479a42f586d20bd2509c369142528261b48a66802b0da400a49bb86d226ea243c369090d16561b48594940f0da451141b386d206ca501c3691ee127fe1b48ed293fb0da45a841b586d206d24fac369166922a61b488a893cf0da450c49e186d22a8a4eac3691c81274e1b48a02939b0da470749c586d23a1a088c369022122161b48884937b0da450349b786d2274a4d0c369155926461b489e092bb0da4513448b86d2122a4adc36913fd05661b4815892970da44e6494386d227d249fc369138924a61b489bc923f0da44fe491d86d2268248cc3691295244e1b4894292230da4494406586d201922c7c3690b1d176e1b485da8bf70da42fd463586d218d2482c369123d23fe1b4891c8ba30da42e848fd86d2246247dc369122523e61b4891091ef0da448248f586d223fa477c36911f923861b488fa91af0da447b48c386d223d2455c36911dd21561b488e090a70da4455482586d2235a40cc369118519d61b4867482270da4089405986d20162408c36910a91df61b4882486930da41a4476586d22062084c369021114761b4851c83eb0da40fa465586d22752110ce17044117561ee874a8b9f0174444438b8716295a2c3c4f303f64f3490d92fc887b05e4085c10b01d91056235876488030da4ab688f8869f10545df42059bf20812161c36912620a0a0e1c33b06d214140e18401004a5b3c10a894704120b0c71e893f066a0922161c215128e05bc2118f7883870da410a89470f4e10041a78419084a001c21186030c0e0b0c4428aaf03860ac40b78f78882b027c5b444018a0a1d2410a83f7128e12cc3d381670e8a3eac49a434f842a12dc4a3428786821afa111c2871f8d06963b689e6829b100407e40cf819e0d3c0a680cf055a088a0a6c15f06d2033c1a7810d061a1dd40a685d50dde10f420a81a502a620421a7c3690dde0c347988824834b0c9419195172ba1033e1b4830d021a1dd40af81a5064a033c2e7843d0caa5bbcb5d94d106a20d3c28e81f5082a161a32ac3690c8e3cc446145cf861a04343ba815f034a033c026865506fa5bbc7f582d8834b0c340d2837d0685033e1b48325019e24c496282ab0b9e1954b5d414d86d2191c0a6422386d20c3411196b314120cdc1bd804d1fc629e416a443d86d209b4156843c834b464c0d286472ddd03ce21885a901e51dce348869906311c6e1b48203132103a61b4848301d11a7602289d68d030f7420b462d88c611947e545c186d21df22c1c3690e361a7a2b7c95b0ade0ef41da8ef08adf434c1e18ef2897f0a1c7e381d91f7612fca138ea8897f01ac1438fc703b23eec54683db8cae2572143c59b20063e440ec8fbb009a093c25f8fa483b315bc754828700b607647e48f9107b60a341448f3701e23eba1edc3690b063f1c7c885c11f7a0edc2b78ea9050e00fc02d81d91f92159402688530a8a0e543f688431096211c42687c3115e1a04154862d01e20a0ca0f8f3706465a74b7483db1f7e529c20d89b687b7171c3b99487130a01f431983db0f9e4c72340c5831f8e3e442e08fbd076e214c0ec8fc90aca00fc1ca8843237e1fb417e85470a7615fc2b78ea9050e0e047d785c923c21c7468d86811f961a7454483ed06723efca0f829b11892a267d7856f1d520a1c02d81d91f923cdc14c94510536164a429c5831f8e17047de857f076e15bc7548287267a0a6c1548faf03b23f242e4803f0b063f1c2b78ea9050e016c2b28381072a1fb442191bf1a36099ca2c82e11f611b662b2945f118917062b78ea9050e01340ec8fc90b2e4e7c54495f50b6a5a3c14d8fbf0082101c7d78b3b2df1160e2b78ea9050e07646b3805b245a195c14c85c0850f3e947c88287049e3f1a143cfa5050e3ef436c8f910ade3aa454b88430f5a52ec203858300aa0e8c23b804d0cae) (ReplayFast.packedGroup 6 0x68c5bf8b7d1ad209f401c875f0eb2167c70a476f80aa02440c983132e0d1d8e0878762842f064c02a80910eba1c8c1ef811d04fa0e4428a850f1a0a085c98d84051926177cb83876f02662dc23b7c1cd0ea634e210bc50f0e4614543ae850103462dc20c9c055012219bc93b875d0e460f7c13e83910a2a143c386821709fe079420285750e72181c2fb8193000e27b418c899114322094b33840302ca2f147758cd28ec7062c48e813101ad024608e83df0e461d74439827d07220154048947909ae10143b1876f2dee2822048c75d0e4635a413e80390ebe1d6428a850f09c20fec27f850103462d844ac8b7116fe106c5be80910b3f26fc691409184fa0e4c02a875d07be4d5c18883811cb63994701844b012219a42f08e5d10ea1f9c195859f1cc5068e3ae84ff09c21c8c08e80550cfa1d7c3ac851503a607340eb87530a1e068c3ee88e30e56341420e841b19de2ca46288d1e90e7015433e875903a607343a985130a1e22344ad850110e52236287851300aa19f43ac81d3039a1d4ca3c8f7f1a1e21cea998b728ebb1c8c288850f0a2a34042898d0900aa508c33e875f0eba1d4cb7b8d1510e6126c671841b250e344a439c7230a1e14442898d0900aa508cb7b8d1507be35a48ea919119c612b472e8e671c0a59cc43980908e47015428a85110a26083c20c8723284633dcb7b84b302924fbc92a86c1128e52d4b09869e8e47015420c820f111a19bc93b84b302921c8c27d8a510d3e584ca5a84f9282d22361ef8419023a13e4104947909ae22343b684b324a91c8e35c8b5087bf0f7c20c805506261c8a446c0550cfa1d6428a81d3039a1d4c2898b6f2a6633fa391c3df07d2015428a8513129e223402694172e3a2c6c6678cfd0d3e108c0e184ad19f61c8c652494f8412488a446d71d13b90f7e02a831307be0134215894f0a22143c28a8d0107d20fac44680550eb2074c0e68753187e2a04682869f2d965c8425a89812b162dc4268891c95031e5cb62494f87d622341ef850f0a2a144468083e119a6059c28a850f150201544a093bd1a0627b425685711cf6394427b8e7887bf01541ef83dd28450f7e207888d27de0f7420783e9111a09f4288850f08360f7c6898af10a22143c6718a9b0722015435c89ed1a2a05942b885a91cde5642446c5110a26143c67c83dd1a11218e003899089ef35a413e8039076e253a13ecd6904fa383427b805507ce0fdc431942900aa52cc44689859b22368c2c6c58d1af122361fa80550af246d4008888d1cc237542c68e84911b01542308455111a3494337926f1a5a120c4c283bf2d2a16346a34d2d9cba163473d4d259cb6163473849859cb21634726488d80aa34b46e88dcb077e19bc93784831b85218e7318e8b0b1a376a27bce0d07ce13dc71583f71c1913de706827d1ad20154a5983f51c2a015428a85110a1e518c2c688631af23754446819d09ee118438e832b1ba1163628a9463109a22b443387c30ebe07340eb87530ace0a344c28c5123c909f6706858d07ea070413e4d23ace64744a22427d9ad20fd413e8b61033a388213ec3f507ce0fdc28a8d9d1b4636445b084f51af2159c13e4b618a2a143c5b0841916cd311e1298dc28b1b163469140438a2a144c623839f1a7e013c021458d9a4a16340b18d3e8b1b349402a86571b7a09346f5858d2355348e0b18d231a4b52cc02a4cdfa896311c6a944398e3a1a7a0b0c58b235a0152048c669020e10e202ac0550122337c0b083f51ae5058602a8cdf02c235742368e2e82c3024402a8cdf1c5e358c69a8d2507ea35cc22f81609a6b015466f8091287e094c6ba4cdf87f20242623c5150a2659c2048c0911c190766b3a8e36812302446238e2e82c305946b7409187fa35a402ac1611c5e145402a809103b2337c72283e71baa316473041d9812238bc0ec83f51c193166a3188670fe6158c146967a83b3118c70f409181223834717846f02ce07624adc5110a26143c68784ff1a11131e28a85132a25115e58f83a598a2344a048c05502c238bc048868b07ea14546ea91e70fd62134a318d3481230584717856300aa14541fa83e71baa09f473040559c5e05842b185150e4a11a4229846d0122015471d83e71b9609f472d409188be11a439285630a2a38fc1f38dd104fa397202ac1611c5e1c942708563012a145402a809108ae35e41f383a488af14541f394b10a7e50bc6e1827d1c99024662c8e330122101202ac72509c2158c70683e70a2a01546bc83a59b2209f614691b280ab1454289943f296214f429f92852636115c6e38ddb28c646cc2bf885f050a0a2c4278daf074a09f402a8da888af145414691b31cc605941298d4682c3316471785150a22144c0b08e4908ae39ec1fa8e8508a611b47388da329620f9ca1f853f1cca3a2ca17807d07ae396442f884f286205946aa445798b205847248c591c5e117c1fa8e8482c33164717816108c639ea0b0ce2f18b2131c72c84571ce2120c23784691b4649dc74294850a8e132c0b0895a8123120c20783ad19f20244297806488af115c71744c798b2131c1dc8d551c5e11bc6a144c798b238bc2b4968b08ae399473884c708d23a126a1c1651b45131e288850f0a56131c6714d3587ce398262dc2531ba1253e62d894e9a47391c69f8d1b84a636f2685ce47077e34fa66fc4632d19)))) (q (q (ReplayFast.packedGroup 6 0xdb60a9855086574e6452640018002229213ec0010e3d085e00087e083af00043db41d38002239a0e6c001114d068e00088a2832723841b6418f840624c41d341618ca6273c4e884151fe505761c48e4f26ca328c58093cd0fc6224c0e892fa825f33bc5898b67193a2ef43c3871103a23dea048cd7b19de13d45b34089884e02247b38f0907f20ff48c189eb044611ac884408993e65752030c05b0cda1a8a02dc693000e1a341b386dd116e1e740448a4d0d2a194449f870d069220443768d9b06825acc02d804901222a5c0a582af1f560184074c15302be07ca048c59714e20aec5019423267d016e328879d084e001c1b3805a81131a4c21380070d1a0d9c49f86ed1b361b74328879d05820ce404480412bea507c54b40899b360ce43ce8651000e0b041b388b7000e02249cf961a811301243868a970296090c7d580170032017c05d81970b8201861118a7f14e5016e00380412bea222402d8a9680ab296c48988fe8087126c02184b702ce0c0c6d34043800e0c540aa80a9025d00a63c28302800300040b08028800300047084029800200a472b8c47008500a602180290346346c7234029808600a402a8c5b1cf10156030816700aa3a0c2358da080ab01540b380610dda010c1e28089012211642288d9c8123010c1e2827c811314542898483199e106425c40439a760224014800102de3942014c029008502262e780888087000404480430346022404885cf1a7d02460d1805501d2391c37580550cae02420acc20d282103a60d18d1a80870fe47194029808603a4014815902ba02241f683ff1c2a38ac69d8db70786085a030c3fd011100a60448007021e011c00080830052018422e83fd1ca90566044805502b2079418981f282b30154337885324ed03a604483fd031d02462b8858b0b6d010e044844b08ba0ff4735400181d2068c04483fd000238fc72281d710be213c02184611b11000604483ed07fa0564074800110a2218404883b51cf659d472e40918326024472e419390a2218428a85112cf214d41ea409188ba3982000c08907da03a428a85110a262f542638091076a0e7c1ce8009000214cc1ca8843109a0f5c6a38d671bdd03a61d2815901120ff4074832b1d0a05942358da281d302241fe81cd074a0ee41c981d303260edc263885110c259d46a38e6102ca03a21dbcd311bee05942358d7c874b01541c986e90ae2068c0eb885f109e131c30e8dea872707340b78393076e0ee46a943938346342a195c1a306560564724432b839a0ee40ac8d5484fb074c72d827d042e372a13ec08907fe39c210bd67510ba364a0ecc6e92dd9075e04483ff07da076472441cd839a068c044805507fe0fb47248e372cea217c42784c7289637ac9618e46839b073442887ad10c2210c6c981591bbe59d46c98dc703a70fb404441cd81121454289839f009e222428a8513073a15f402a950f19bd068e1fc80888087131c6f5804301120ef46b38d3e83274b0c02a415987fe0222048c0891a96359c6f9408981120fa410b4089812209f40ac8089031f119422e8d9c81130564048827d01123984074c46b1b2102260ac8193011214bc6b481592ce62134421809104fa01540d18d9d08a236540c78da10abe51ccb458d27076e03a46c6418f82b202240c7805483470564044827d00aa11ac22c8e6b03463a0c0c7c18f096656020d1c0890a5e056413e80550abe51ccb7d8d4f076e3954074c4832902104c074418f8cde14b42b8832b0dd253bc386818f11de12143224193812209f473a846b1b31056604484f9011214ac048827d1ad201540ac8d911b3259cc225884d1b2a10641fd88430cde11146d19495272e00646d0926d1b190566391827c81130224288850f19c61454680841d163e07340eb875f0ea6106c1d24089842e0fec1f480911ad202246c88da30b1a17da044c08904fa116470c4089842e13fc1fd83e9032609f402a85150a26143c216815916e62dc45b08b7f0346106c5be845708ca0f7c044859e82b3085c1fd83e9012235a40e9898500aa085c27f84e11ad219f43ac85150ea6143c0ac8d050e5601344728b1d085620fc04f8bc5059651f4654415984fa11940938d6903a60e4c10b84ff07f60fa4270875f0eb2143c20e841b02b2027c59489bf16490566270875d0996024413e83911ad201546448d2d0fd6022442696731cca398c27b83c51c9a351c20981588ebb35a413e803900aa19f43ac8515039a075c3a98dc71ba2377cb2280892366376c39583c523a5074e10b84ff09c209f43af87590a2a074c0e687530a1e334c677841b2e4233ac4df87ed1b6d1c8e2328e1e8bef024413e8d691b22368c2b2968a8b1f15d439c85f70b1e0c6210bc09104fa0e446c24193812236cc0c9841b033209f41c880550a22144c287821707d21404285967f1a12344c68b845708ca11641ef832b0b3e3a2cb4c83b7090639622cfcd6904fa00e42f28d231cc6396c27b968887bf35a413e80391cf60f7c72e4457812235a413e80391b22368c1efc5e51a45085e0c9841d083609f41c8875f0a2207340eb87530a1e10141ee845719c5068e048827d072201546d1969908ca10ec73d8b97065639641db8e8a8327144428785151a0228ac048c75d01220f7c13e83910ede101410b80550cde49dc2708723000e1d8c20d81930a1e) (ReplayFast.packedGroup 6 0x14f48da4043828a010a335c20103fe2c3232acac32e11194e3c98b7a8c8b1c3c1fe8aa68573031c3e0420b84160ae20cec095033917ee38b898a8b1b079452d44db83ce16320f4c1e703d100d626d8034837b022c0de43a7807e0e9a2fbc5790dad17ce2998a7f1435175629d8a768ba3001c76b45b792d60b6a2d9c2fd14c508961128a128b3f463c4c1459787061eba2c9c2850b65034e06981f48b1f147c5b1427d8c6609f2123c371048d0ae615c89e08b1b076c39b42ef800e0bba243c4870ca90ee61dc89c08b17162c7fd8fd708a23fb22c5d61508d650022c4ca5706290ab615682810e1614722bad3d9084e061454945719d2e3aec1468efe889b15e4490432b84120fc2132c2db06561e6c1c7823f04ca4a24284851105750cae16d879b274e580c0e0850906560aea20ac7c71eed05861ff83fd0e8d03ee783844d1e1d03660fc81fd157d00c6a26919124e500ae37786eb01f6195c379876900ee509c0b18d830a8205844a0844502d22462001c02b01b200cca5980d90ae2000c7a980311d41000e2b880d9006615d401880031e920fd42298f4c800715d48d380310ae200ac20380d90066000c20a8f4b07ea117c7a6441587ee0f9c5ce8f511e8e3d142e384148aeb15c406c8e968ae300b406c80371d7500ce0198de71d7a00b47a14551858604e206cc16300573a3c07d802b0aa2136c01a8ecb085500ae2b884db006a3a3ca13802b0aea001c03b80d70d3a0364a14854e8aeb03ec747457182de3a3a2aac0fb00ed14b6003852d0855154674784db006a109c015816923be015cb40894102de0fd48da853f0af226dc04040359ae23d0c01a8f928803100422241139cee044a2a4c78d0f122ec229ac7871b62402a0cec11d09c2067453a453387ea058ca14816f166914b606b80d88a2b00b42ad8bb4839b21bc0e64217818e21f410b451398963bda288c5d1258a24c4a7582ad145e07d2287cfdf05b513de0488a7289972ce41c48b5a898f1a7ca988fca80c71754215403d80c60a6201dc03f0f6100be01e803b005d0dbe9248824824300d4090836e864b045caa2402985fa00a217dc31502220c9417d4297852e14a2246c8850e72235c2c744578b1220621b1d36517650d861b2836106c63182210c91f031626ea20ec2db04e20b6220acc6328b90ef610393b4806700e4019803f1d210da6161874886a7190c21042c7a74e0b1c11f43198e6a1cec28e4311a9ee32fa13cc26d05b507ce3c681df818e4d320d8c79926b906960d292791e0a119478e41a59d563ac42258eae829729ec21540d987ce105a052c9b70a8102265ec94f7176101865c58c3b0bca30da02dc4d52a090156b55866f0295005619f8014808739a453e40158cae005402d879d0c92235c35183bd07f2108c20a8657002a010c324893f0dda0514b0d80552d660aa4157805b0ca214eca7c808901d25a8202ac2c5066e091429d806080870d046b386490082005420a8427008601dc80c4043884e0c440438041000e01dc18f89bd031d005620a83fd07f20ef43ce8427000e192400a804123b6222405e831f1282015c101893703ea0da449a401586820cfc1de83f907fa0fb421184150cae5acc32480550a9219443ce8427000e15ec052804301b2259c51980151426079c0ef8eef12c1036600386750632069413c848c808719443ce857b2d6606c415580d912ce1bd44d18042836319443ce84270af6152451981a512525a140a287f1148a0c0c39641a5800e1db40d28a4c80c706c40f940558f3a195c32883f9082a15ec1f683bd07fa106c213864900aa0aa44b386f5055e1e744a0816d0caa19da02ad6b30b26017c11e833d066e0deca5080630e921474721824500aa0d4c57b8f02882b0ce414886570176108c1f683fd07f20ef4328879d082a1d242bd89670dea05bc53989a30121105632b83fd082a586c376822382c6088c83b84611b991056324879d11ae195c02d82c1048a14ec3bf405f80be3fba209d2892d41020e04180e887bf23e418a43d7803223d21dec79d07f20ff420d83d707be00641de86ed096a059c53089d312690ef61de841b07ae16d437585cf14890f7e2e785b524da291425a83ac87af173c24d841b0b6a0ef4375961a87ab192428e43bd8836195c51b43b991b6313a1dbd51b0da90e9e0189606874b20a45328b2309ce2ca21cfcacb17262e140ff84af1cfe54121c9c9250d3d0c4604393ce85f33a0416a42f1803e0bc4141427b891227520dec2ab04f5061633883930d320e7c17c81850622080c0de439f873e46443878c1f07261a6429e867102be0c9419388b115a60aac7b0873b0a3a0cd432482d8873f062460f83930d3214f4101946915a6254c6d2439da342590a1c9c2c324fd0e3e3998739058e14742fd86070fca18ac026820929350b1e39f82c71f460d9e3288b3e858f19ac2ba86a105871a4c1618733000e0b1c2f985550bf50b1e1618733127e0b0c3468693058e013430382d48693001c1b342c785360b1c1c742c388ea0e4c05d83930406013436e876b06925a4c40882c305310d263b58393131a080c36e8795241e001c3468693071e14741a487350e1607048c581bf02c60db40c382411c590e4e1a082030dba001c34686930f2a0e4c14396b306ce204428e83490e6a07049f3924306d90e4e375805b050d)) (q (ReplayFast.packedGroup 6 0x35c06d8c830062394c519800101330264654409d813a08a40758a2104b103f641187cd01f9036e2d7822b04b21fec3fc8833119e54bc2b486d281330b94381809901b603f6075809512a1036e3e28827069502660e781c523ea2fd49204001841201a419d8231066231ac1198bfd1ca632a406a86ad0b5e292c641836101ae02640bf8183047232ec38286150a06546c000409984120cec034833118d6320c0268231146603542d780d70d5a2c2407e8099014f142c1db409991a2234c46588330f9a1ff41e680eb04b202642198705014d01a606a80d706620cec026878b01b62bec57a891b0b5e1ab4a7094df2a122b7c46888c711a6071c44c8833103e1ff48fa8321124e54bc1e6808d04b20b94118823b09c215b401f83991d022c0c1cd8b05029201a451980fd80621422034c39101ae0cfc17e803104060664498828105d6598c3e8812900d23f7206dc78b03fe5364079826b18d2106c63640d581ae0cfc19d8209009a0354586807301b603f2095c2ad057503f66628b0d0cd649043588cac81b70824662804d161a19ac3e5889727fe148c329850309c60c4206ad4f701aa2c9a06bc33f067612a40268209095a2c9c66280d583fa0dcc41e87cd09fa1ac468140a78f9220ac98f80ea811b0b8c09e91f4811716bc058406982de00c41c8833113964664034808b0f7a3aca045c3c5071901a67cf83c1078a3e6c0b78ea2807b080c01e879b0cc100f601e816f0596407c19a833b00620d04840869f009a00c41048203035e3eb44a88a230606361c87a806783960ba425589da807b080c19d80310176254419a8fad1446070402c815b0596407c01e8341057a0df4285869f05320c0cae88d87090e0fd479040598062029a01ec03105960534b484031826200c402c82cb011a00f405d803080cb1e6c907403d807a462c2808065007a00c402c8299232a1534101804d000e04ac04583410bb2151409880d503da574406b8edb250a001c0b3833506fa261c23c403d8062016415e8133006217040f2803d009a001c09885c10b0a061c0d6806500b2019c19a803105960d0410482912b3a2ad4983854d02ce058c1be859f07522752033c03100b201940958131040602ec14c82bd00d235ac033828280d315142ab4059806204c402c8069011b583407e406980b2054c0188069025604c4099804d1fca26b401e405982a600c403480bb00b204ac09881330406023451291b50a7614f41bb8aad007902360a9803100d202ec02c81330406001c300840501b6244c04685c081b718040f3818b171e00f2034c0690412013406d87bb05b1036e03480310ca2237a034c13100d24a344224069840604ac018813101b60afc02c826f0356062c14980070b0a079413880d5080a4b340b18068831f00ac2df40db80620a441018059131200c406d804d083a06fc0c5853d026246d45c740db852a174c4c4405987f60162033c2bf14b624c202cc1ad026604aca1a80310262080c0038299057e0164489891f0766051c4984059806204cc0959435040606b40988299057e001c033827700b20134a12961a80cf00c4099812b286a06b414c8065232a1702032c067009a001c09581310312170406b806500620b6432880db01760acc14c40db88ea04cc026806700ca0d0c09581310312054c0b181670412080c06d83f1284a291206dd36b13ea3d7a033c04d000e04ac09881890b82035c0188209059610aa032c031031204ac098813304060354aed88f312a61c4c2084031853a0c9419a80db00ca06240184065864a0df410180db07e60d040b18167053a054c099812b0262082400380650b8203a438d81b3111e061cb018741058e56ac42489e724aa063c7b38e2d00ce05145dc8bbb17462ef49018bc080cb0c9419a8133009a0df410180db07e60d040b18167053a054c0958131000e079c06a80d7123e08dc0db89f91fde580c3a082c700ca212424c832b148908de0f3850b037d036e192833502c604ac098820301b6035411b87e481a7079c15b897701a508de06a81e7123e08da06dc325068204cc34f837d066a059c14e81530256082410185c101d222c40d9818b2786036c72184211ece0ac44168b4111fa16748b884911141036e2e0818b02a606cc09980e9064a0d0434f8163053a082406d8f67105a2d041a240db82c6054c098804d000e1c6c0348325066a080c45885c10316061c1be834102ce04ac104818f11f61b8c2a685d9058a23f44ea80db08550c9614e8153026604ac0988203009a001cb5980d506da03a445881b3071e023c192438f825604c4b5980d5053a054c1c782c3111d0e3e0a98203025604c4b5980d5116204cc19c93c30b82062c0d980e9009a0b6c310829b053a08242c1838f1c863d9c41690fd1ec6167481788d521390e3e0998153040604ac09896b301aa22c402681b301d20a74192c66d14650a7614e8153025604c42e9818e853b054c0958131000e21e41be829d071e19443f280d506da06cc3a292430c060d1a14ec8790cde0d04099833513e20df40b1820312222d0414e82c50842203214ec1331222059c0a9812b02621f946a280d50b8206cc19283f7053919be098960d10f220540b181670682054c099812b0262082416280d50b7e170407481b32b3e062c535908f0bd2138c75f466d825604c40c79261080a) (q (ReplayFast.packedGroup 6 0xcd460a804d041a0d0419d82cb001e0b140068243037a058c0ab8041037e05bc2ff81b92b1a0ebc0b581c51592556414f8a94838b072c5c5855d095a16bc84641b9809a107c54a8ac9037106fe0b782c50f4a164c0df8651249a3d9a0dfc65101a73d9c5e186e304fe034cb31802903961b2c6ff41bd858a0cd41a096ed001a200a0dcc1cb0aee0e7c5c541b791f61f4c59741b387da105a0d7c6511ecd06b601883bc83571e6c1038660830f18443c793c883070c34094417f932a4f3a0a6c0312d4103de0b491db00ee065c07b41418bb225ba09ecd0d1da104ce0038fc482630eac1d685472ced04a608680310271044e37f84bc8113013416d8113179a0224304820917b212740268ad906822f7c3559505112a224443e8883025214045e981310a162f82098c42f093a13bc23f412986822f7c1048bd90062044c5e683bd01ae2e940c5920317a502260268ad902262f340988be10112070c2048bb1177e2f7caac86ab14f102260268ad903ee044c5e68bd909e2127429188951196022419d8b95066a0d04529812917bd02260898bcd17b21274044413182262f340988bd9093a4f3444a88cb02662f7c355955a82674f3444e883f28fa0d045d841318262044c5e68bbf093e04f40998bde827b013456c81f702262f34b8e833909f210645d08bd3178e0d942d2817b042d04ce0898bcd093e04c40268ad90d5610645e394f5018e0e6c43d887f116a21b428d8757081904c60898bcd02822e8419c8bdf0d561284ab783351761044e0898bd902620d04099413b8276281a099c11317b208243048133172a049c0988bdf0d0e04f47e581c30e6104f60898bd917be01342598ad902c616fc5df8dab095a5b22099c33b026308245d8813117be5c74099833f172904ce304851909f22f4a098cbb10a9204c4104860917c251f441b88b5009a2b640fb84f50d061cac3aa8dbb095a2efa098c4b3041e251a094c6871a21044e0268ad90d7e0d045ef8335174209ac5df40fda45228d207dc6a91d91039e089840081b716ac48083790eb65a5a06bc0310d110356a3e950b265d029e026815f02a62cc2051c2ff1dcd009e02682091612009c04a80a7193a01cc07587c90fee028c66285af175e000412c82271851029e05d80268147009c02680a301760b6a051c015004d026621696f6804f08240188099185251a40c58cbb02e60704270804d1612080c04e8cc7004e19f4198833f18d633145288d770d5a546c9808c9d00e6195400085af2ab60a1446888c911a6216c45a87fd265a59442ef829903720aa412c80a31d2605bc7c14027806251a40c58209013230a418a95b9013a331c1018331067e009c66285470a7e1a0c053816f072e1502053c209198a01345848c9d0b7a01cc2d78f32813b00c417b40998062070428582fd006251a40c581c109c2080c9f58fad097e0264929853326d244b4a5291d7159102661048cbb190600c424d8099096a0ce42dc4099998e0bf43838cc50d3e497c46c882723fe0b74181408d83de33d2045c2531e0101c6186810d0eea089202dcb3301f5004e6bb831480030cc419f833b0412013406b80010116004c02d8ad715b62924566405ba9ee2f6c5528b9e80272b3c5cd8b891765000606b8331067e0cec01882090406013400093b509c2004c02d8b0915ea2c342d7872111a22264493405b802600c41018001276a13847d68095009a035c198833f06760824038805b18d61ab403985af01d61f2446580a680b701cc02d4071998a01cc33584d50a45004e018820300024ed42708fad012a062406b8331067e0cec104804d2526004c0388073011a02fcb0087871a421aec60f408d809a082419f833101ae00040c4803104064ed42709293002601cc1b589151df101c60fe803104064ed427092931f5a02540c482091b5a20f43e6807100e629e407386ab017e214c63b407183fa36b441c88cb10421e34491867d062a0b748fa81d52699004e5938af90f1a16bc00988c711a6207c41f906f06f22ca40e3952524e5000606b83310412013406a80010f1a01c41ba8839119653dc57c85af002501c600080d501ae0cc410480710d5a29e2038c1fd1b5a20d4413883d0f9a20e43fb94f718ca16bc0398a790e5e096407587552641000606a80d706620cec026800100e201cc57a4071809a082401886ad00e62c2457d891b0b5e5384038878b2a12537c56f81c7038a234446388c91132207c41388070a42023419091f509c208c412682e500d22c3c80a86ff2a860d3404a825f0bce0a3a034c03104060134132879706a65c3c163850903822e0c519400181aa035c198833b00620824101804d00d22c2463585af0d5a000412b87fb0fea1fe43e6881f119e03acaf486d3076e025416e867d2b8e009a000c0d506760824198806918d616bc641804d161200c4101823100020b8c04680fd146604cc0984001841201a419d833118d6291c525804d1612000404c81bd0a2e08ec11880d50b5e027406b80db05fa00c40cc813d0b861fa43ea8129097d04f60268281143e476c48a8a448263035c098413394ae153450b4099841201a419d833118d608cc5fe80d50b5e320c0268b0901ae00c4101865b05ca026452b81318a2e43340b78eec8133037404c4001841201a419d833118d608cc5fe8231009a2c2406a85af013a) (ReplayFast.packedGroup 6 0x1161fa971d009a283c086869d008a01dc215862b0a590436026833907ea5c7408686f308560f9c09cc37f2c3504360268a0f06720fd4b8e9253282210ac1f3837f0e962714b0d408181020434018804b067e04e2088c3e71a5d02061fa82ad056e0ce4088833f23ee0202088c3390222305215bc3e707ea12d422182ad02220afc15b8475067e0ce451142bf89ae0cfc8ec42b787ce01341fa971d08560ab41a08339122a42c469742ad809a0fd4b8e842b01ba283a150c01f001e251413782da853f0ff498d429d951e12fa147c28f1e1e3aac2338f06852b05bc9b44293a36246ea147c62d1dc90a2601c92a88503375c55542798b5a3afa02ac6b900a9084688e8211051a18ea13bc4bb284509c62b9861c84d715cc2de4129809604a2132c299002e4c1a09bc4071ab5021e043813684bf040403d422f8ace08ba09bc2910ec25acc09b837d0a39060e191837b06fa3d62023c047030501ee03d935528a1097698193c7259503ce0588a7d01e62ebc98b8f2f0161095e55a82c1143d095603b88ab23b6065a059c0b307fa5c7211fc7a326b908161488204847707f40fc8ac68473184490b9334805f00bc7c9423799da328495c8b6a84674e9c40840b3816610aa115c3df068508a61978588844b001c2ac876484430bc4405421782de3cca0d3cc39034e074408e960100d65042103c12b2d9d07be06386110f0631420f6c74d0eae18f20e7c29905a9071e0188b2c8263120c09841c58062029a0dccbf729ee300a095c04d037204ac3038651151106e68068367037204ac3288f3b0a9601341fd83f705b627dc19a81670b6634f20dcc12b0ca23cec6b0412b82561944026900d05b610ac1f5833506fd04ce3c2890c82574034026865105b60dec1be82d5000e0fec1f5842b0e960374729862b0ba604cc0ad81f5126214440a0812b09121b846a2833513a904ce026865105b60fec16a83f70856394c2e9862b01ba0fac3a5837d0372001c24794c9091a04ac099801f0a8e17d43ed41b98c9a3f7c02686410b7e25342a5877d0e1e0d7c17c842a836f02f4b59412b8c061234110823f181a04aa0dac71d098d06be0d7815d0682143a0d7c50b06d1057616186512d8d04be13c8e528237083c259941081a3024409795d502ba4d945aa40bd837a019c0b1961b066a0cec16280670062488c1214067835e02f432880671cd23d9c1fe83f9221211744f540678ca2083419a833b00ce06bc08d80d10b3602f416582c5068206d40f2815713562a2a0d7c0d1017a019c16282cb06760cd41a0820d02de056c0d781b5a47e2cba0d7c651058a206c128897b0bfe091208dc04d182a369403b933e81a7050c08d40d18682019c19d82cb058a0cd4106804d01a23054a1d8671028601dc0b88dc9247e1c3c17a40d181a20d04b76890c81a30d0419d81cb017a019c33e82c5066a01340688ae5181e2fa435680c50466034c36788c71192234c90e881f116a1ff447582a1063a09543ab825b04ba0a2416e8c1b0e524a9c61d40d3867603441a081cb0f021e2c61d81c3186903461a0833b039602f4033867d03720b1419a80d301a20cd4026833b15c20b1456e82330682019c3d2820d118e234c90e881f0ffa4b649fe825715ce2ba4035861f07261654b0d40d3839619f403980d3035e095c3fc88cf0d9e1ab40da41af81a6072c33e81b717ca09ac21c81ae836f01cc0628233036a23443e686a5168a08243e08c12836b0134a0a86cf0da63044353849b02b257d49de40d3839619f43c0878b01a606bc1198c190386304a0d7cbf103862faa069c07304ae1fe446780d1895a1b4a05ec0670cfa0b14165833b066a0d0402680bd03962e2c5658b850aba2e1c2bb85af04ae1ab43fa87f9243a233c47587510d9d02f603380bd01a20b2c0dc87a50682083402680d31592192446b87312ab213ec0a48159087e57d424940d380ce02f419d81c31b910346162833b066a08340268c151b4a107c73b40bd80ce0cec1a0869f009a0d0419a833b05960714033820d017a258c06881ed02b6277a068c341059602f44b1804d066a0cec0e28067058a1e9410681b7138e12e456440bd809a0d0419a833b0596071403380bd02de01dc60a8a95159102f61a083350676019c16287a5041a16542ff93012c35019e03382cb041a0cec3d28335009a0d0421181c506060b147ac80bd02de5bb4b0d4067817a056c0b78067066a0d0416282cb041a06bc7218b2f2cc6586a05ec06708460cec16582c50f4a0cd41a0820d01a2034c0b8933f282202f42c686430c9a00a44508a4481a708341a0833506760b2c0dc842301a2019c16287a5009a055c8ed8077115657d42c981e701a6190c18d80291141034602681c6817b276499f9411114200a43238a8a80cf02f4211833b059606e4162833506820834026806702fe3c244d485f128223adc18181c511420ffc7344067809a001c74f814d1156079c0c480d111f60c0c0e283ff1cd25b1c03340bd88460cec16581b9058a0cd41a0820d009a056c47080bd036a06fe0f38eee836b013447080bd000e26740fa81b501a223ec0c58303038a0ffcb638c53221106f61a096ec83730b2c19d833506820834026800f002206f40b18157008205bc0df81b90846071e0e28a9512f107164ab81ca83731e9419d83410372191c44341b98022))))) (q (q (q (ReplayFast.packedGroup 6 0xcec19f8331162a327c678958518e207f46d68839107a20dc43e88990fba22d40458b69101e33ac085820f00a233cc27a868313f60b1c29a849b094232346728cdd23460d3c0d34051841e00944a38ce5093612cc028408b809a2c540fe8dad107a2264104803119d624cc67982b7167d01462d28cdc805b00b45b48c37009a08241018b1519d607fc0288341066a33c46388687095654043568cf31a221e6c46883f3113224f46724051805a2da41048ceb006230dc64f917f107a20dc44c88b500a233cc041c2b70d7d01460268b15041233ac0ff82cf12661bfc67884751919012e338804d066a56a403b8f6a805b30dc0938199025612fc0b1922302ce013458a802d012a0d3c14c80830096014409e8f85011618147dc8463220a203491680e2811756e479c811909fe283ca9b880c80a3066461b8127097e00b404a804d162a04ac1a7829902c61a6c04580510ce24c2416c408b8552586a028c199186e049c25f815f02a6013458a802d069e02540958167053224c45078cf100a21a7c0b98947255a33aa041c15f02a624c40b18c3710aa21940f382ab141e33c42df8687012e0144045903480a348fc34f9273050500b661b8199024e12fc0b1802d009a057c095808300a209dc80f869b05b2462414c876905d9020e61b8199024e12fc016804d162a07dc0af92230106289c05c829108fa02fc0f38357087a3232028ce9704a63d02016cbbf014e5012008c0f514ce4f3a005c00b002212fa005c3f5205e002c81694b308be40d2008c3f5205e002c230902c8017002c1fc8f408017004404b8095093614cc75d804d07ee0f9c1fa9033205240bc00594b1296614fc81a87490e4a014401684532056043c22292e912e2240a028c3bf204e50bc229902a805b1c942e3807d16da2c6404f84eb2dc646e2005c3f707ce0fd481785331d76025425f800b08aa40aa008c12b07ce076481a90330ac650fc25f85730a663aec01680952052002c1c2807d0b8e40ac37985bd04e25ae42be90052012086c081400ba06640a47a0807d00a2518cb34800b080e12ec04b928d00221114220804d0cae12c4b77405180a23d04814807d005a217c430884f020a040480d844308ee120c813943100a72f4404b405180a2014c80286e5204d041681483850f66086c10f900520361b94221902708ee50c41ed80968017171c03e83850ab600b4a319669080e12ec09895b9204e406c029857f043e040400585970fce11dc7da40ff9ece0a640ce40e3812e038c1e2947313de211c457825320260aa407f82a9047a025c2ad809507d2192432c90290a3a47942ec8285151609fcb59832906f624c207fc09728e6094c42388af0ab60fa43f29029050a4792071c039072202542b880e301120a64b4789a3166e171c1f48ef481c702542b8803907220fa420d8ef50b6a171c4d18b36812f03941748efd04ee025409591012bfa40c416e90fb0592436c01c80e300e601b45f787ed1086212c04b87c3288a0baa072c2e92c35038e1748efd2062038c126907a81c709dc04a812b220257f416490db00720bd407190e925e6219a071c2e91dfa09dc04a812b220257f416490db0aca0bd4874807d28c62f5c2038f6c812f0ba477e827701ca038c17e903104320b7416490db00720e047128199012e049c3d584bf01fe05d408f92230fae15ac0eb810521750bd616e83e921f50ba616490db02c612fc0b7846521e90b8e0c182d885bb0b7425f82c921b6059c22e90f485bb0b2423590da85930fd487d82c9097e0b74236910285bb09dc1fa90fb0592373c25f80950256440416e82fd061e40c4afe90bb0ace04042c042dd82560fd487d82c9097e115487785f7131e1b9c3a3873d00224dda164c2c92966440a164c277012a04ac88095fd20620f9c87485c707ea43ec2b18725264e472417e88ad038e213457e90ee84ef3d941f6827707f2436a13bc04d04ee0b2417484be84ef427c1fe82e3097e40c487d839121d20b740b181672b3e17e413b880085e35bcc4d142ed855609b44e642eb87d243a2043c2a9047a021a174c3f921b60ff4171c46b21f50b764d390fa859300c494742b78a16420215ac1ff23364902105cca1056e33b20fac5f3097d066e7ad83c11475048e1be833b066a25da085c04d05b21f94091819b0215048e09181c319e5048e672812304122da2091ccf105922c5409181f5067630da0fac1f70dfa1e04b90419b8b7e0b2404a82bd0f4e085427c84190a6205bc09581cf2c360acc15a823d02f316340f881f4824708543d3817302f205ec6468ce50e32042c0cd820b0b7e211425f410b842a1e9c085817302f2323438c947f0522082c80f87de8217048c1648b15018a07dc19d8c37024e042a091c2bd1809044e198963903fa36b441b88b51072232c40e831714da29a461a82dd24be1c9c08988dd0df61be42ad85a30b5614e444f87b5115a048c11385ea82470c2c183812305d90b763c684e101220b7401882030316550c4a98095017e4d3216ec63709d2338a163c6ff0a350afe026803121020b6a15bd35916d50ab656a83f084df00c4aa1411183ee07f45aa410d95de2804044408182be0116022943f008a059ca598d5f067e071c018834101020ce41fa971d009a283c16d88e9085604341f380dd04de135c084c5c10212065a086c1110855) (ReplayFast.packedGroup 6 0x33414d82b10012072c04e80f700fe08740028ef507020f9c77840f782563bfc31986310ac234dc0d186f7127e3c044d2865d04fa2794002409d809a1f1441a80eb291a2b2c15e8ae280ff19943318ee702323bda004c0972c363aec2b0824f0c5e16b40958eff0c6218cc2d085ab019a0a6c02680a901c23a5c76e881b00120ccc8cc8ef30706001404e807f0cca3b9a002c5c90432227c3f487eb100a0014117407f867a025c0958eff0c6618c469b809d1dce19a4333807f1dee068c1728359106a523463e409d9dba0c3418784bf1e0211bc44d8ef107de3bd203fc33d0666025c0958eff0c6618c469b8667034620d4a468c6680130a6c026812b1dfe18bc05480e11d2e3b7469b833b00120c8c773807f013a199c33281a2813b08741f68ef480ff01343e2883501d65234586400982563bfc2e482191a6e46647798383013a1fac8df87ad113e09a413388c5001201fc38183a307421abc0e6840a819b01340958eff1d7602a40708e971dba172440d8219273e0b544388ef303060df477380cb15d60cbc1218a83009e1bdc06687eb013b46f404e40cd87061eb444f83a30742199409280cd17e502a615480b7047a0b640e5837b0f420cdc05440e1812a177c76e81cf0536235205bc2a9047a0b64197837b06fa02a6313859102f1028e29980a91e02059c22680a3097d02a617e8533060a0c0425f81291dcd02761fc8ef0811744947fb845922c1010e1fe804280d315ec2e840438ca21d2403483f9008501a603487970ca2109c020816900be5b1412a405f8ca21c3c553404380be195c00a80a70f2e106c0218651011614ecb018aa708461c3c04e40a7817a0d0a04ec42700ee02741d783d7032102760a283350972056c0b689b309a6064a045c05f002a1e5c32896031545017e03480430f2e109c003865105fa1a5421486990676195c20d8423154e08cc9d396b30e1a1c3c14280f72c36012400385b500be022c04e8915022e582a045c145055a3522034c043017606da021c651084e188400a82c5058207140348043016e022c1018aaf1156359c11987148117010c05b80070ca202a418f85750f2e0b040e2862107f2235c34c8aa704664e9c28488bf040a0382021c0690ca21a6c16081c50c420fe421182c5002a106c2138f0902fe022c3228aa704664e9c3868205153e4cfc92a82bb07e24cc4021408b884e05fc78494a10f2e0d0c0a38077028a16d44a58e6d0e161752034c62108460b0400a841b084e01a4a508f0901fa16d44cb80a7011503f634d808f82de586a034c42305820b1400a8427030a023c0348343150a084a047c015016e001c32882c501520c7c16082af05522a9c119808f0ee60386921871a811f023c38d40a78e1a0276896960a81171e5c28e8a85128501de2118077017a013458080f5193a0ce41988ca11842022c64c868729ad022e03b80bd013a0cc46108339011631f4650804d160203d464e80e1123a062c64d870701fa029c65140fd8d8a1e5c324890709a6106c2da40e1840600c40df408b8ca215d4045409d817a01dc64e8b55013a1f2c44b8339157a038204ec07716aa01345808c9d0836325c616809f174e132c04e833906622af46508c2105822fdc0708891243a4b641288a9881c32b0c950409d809a2c04920841b192d01de211833900ee01345898ced013a044c677409d867201dc1988c350f2e01dc04e804d162607f46768b67171a20f43e680e1107220741b88abd02a21a1c28c812719b6338c18586c50e1a094c28e95c90c3e126c0888cd2813b106c026807704122c4c1b88339157a33b40a38cd3125a01ac0a6849b013a1c74089409d84120dc455e8cef013a0412070d2410836334a03bc33929ee4d9427080e10a3e1944026810b00ee0cc4b01849b0f2e22dc28e870d0b1e475420d80fc80ef1e5c32885750c921474384849b000e051c101814d23b601dc4058d6707e2176c0f491d482174d9427080e10ca24e9a070c147026201343c982010a3e0de4a7b811f107a126c44c814d00d60384252892d0836042a070c131028e53dc24d814d009a1e4c081936509ca138408f80310a3e4dac07085cf2a86106c66841318a3e02449b2411f802a147c9b284e1023e37949b2410382062c6208fc26f012103860a4804d080e10ac3c9849b06e2047c070892d00d605341608100823f01342558b1681c30384203842b093604f4098936509c2194424d811f07324e9c9de413d81c2101c215810309de4d92098c15d0cae1ae46f88649127e4d9438684f109c62d9208fc1fd06f220f4437935b0956301a088c0c703fa0de45b38711177a04441608c02822320d490e883d10de4d6cb27839926d631ba04ec1fd06e20de441a921d107a21bca7b8cd3018e4d3404a811114fa027c04e8b668223031c16081b90c324d6c151964f25b20e6412d8c6f046247c419889b3029e19ec932410588460412085ccd519a617f4667410583fa0dc41bc8839119620841f894f719da334c66d8ab302a224b46d3825106624ff463741038836108c6778103020a1734670410599ae052425a82b526ca01ac0a68d7a820707f467a8379107a22642118cef09564ffa080c4270846034207ac1ff0222082464e408b99463284213808b1601029e6f492d12705022e31b8c9c80a3379467184e919dd00b6016812b009a)) (q (ReplayFast.packedGroup 6 0x5bc1048031032214045078697196504565e8807f8002082403f80d7059e347203fc0410002035c0a6807f011a025a03fc1150592072c101803122fe53dc9b2883d106a126c27084e50f9a209c55781bb04de01ac0b981891a3201fc5508841275a32542d680231e7e266c1a5834d0c1e178c1709206829b01040008031022a53dc24d8aaf0b9e002208acd8b012d035e2d7809680cf0b7c169404180020824101803105fa591c198833f067606440338285210202ec28083e907ea4fac54f837f1f4e010404b406780022cfa020cb7507821fb4227401388361252000c0410062080c00083f5002a51a44a8818b0cae004c92986ed096a23dc65940138062000400a9469031625441018475067e1e7402083f5035e05bc32489a10b061502000c0d70662010409580310a160454a34801301ae01042808031040604549f58a9f0412019c0008fad0a1604ac1fa81351ece0a746bb8a16822b0ff4020401385320b0408a80131ad5035e02080d7016f195c1fa80b7137205bc4d140d780820ff405380410a161a7c018820327d63eb41fa80410062140414e92290882120c20d8a34808300c484080310382010c104804080a319641ea40418cae0b94000833f01ae062c020816f00a229ca020c0d7031600c494481c10406053402089d71ace41dc54683f085cb00c40e082e902de01042998b7905c90ba601881c105c7025c00282e305cb005405b42e3878a0fe47c642dd918224ea04fcb67013e3362162c39d0ef100ee0df8b3900760b1216dc12702ed0b6621780a885ab56ecb21426784ce2f02168c00b20490b3e2d68096855b237492f40e18a0209ba01dc1fd01c100be01d83a7005d02de03b80a6809b013405b4103809a040a086c04d0219001e00382ac85430134150423b809a08ea12ac04d04a904be026812e839f01340e740d1809a03420d7c04d035d0b26026866a82ff01340bf40e7809a039a06cc04d01b1078600381e0858b013426542b3809a10720a5c04d0295018e0268062851701341d24185809a0612144c04d150d09fe026864e84c3001c130427d809a16da13bc04d094909c6026890e84d3001c26240df809a037a133c04d06b9093e0268ddc847b0134159421f800e27b210ec04d1e1108660268b30842701344d84205809a3c7a100c04d1dc107a602694a083af01348ed41d3800e27220e6c0070d1d06fe0268388834f001c26e41a3809a56320cec0070805064e0038346832301342154183809a2bca0bcc04d15c505d60268ae482bb01345764151809a2b2a09ec04d15ad04de0268ace8263013456d4129809a2bea092c04d15bd047e0268b02823301345804117809a2c62089c04d15a104460268b0a821701345734105809a2bba07fc04d162d03f60268abe81ef013457a40e3809a2b02070c04d158903360268b2a8153013458240a3809a2c3204ec04d161d01fe0268b20809f0134583403f800a025c129800a80732a745ed4037905e37fa00ecfdd07760ed41e08fe0801314cc4dc4005800a3bc400483f71dfd00260028ef107ce3bd400e8e9700723bec01f80970ab6177c0268ebb0ae200dcb0d8009009e12fc94e80ff05fe1b7c1548ee70c5e0b8a027c0051de23aec01c8efb007e00240518ef905fa071c2248ef6807300141fa8ef0800b3aec00e8005025615c2002c391003a3a5c01f961b001204ac17e8eff013a3bec002807f1dba1014b4782a91de60bc401f8391003a3a5c0958eff00fe3b7401c80970abe0e5442188470f5a22bc1688b370bda3c0429b871d0b621b244f49211048a013c1918137102d001601f812b1dfe0024b0d801d1d2e025c026862f000a3b74b4782a905b208f41bd81830b1a3b9c18082ff1e0212fc0b38ef9092e112c289409d803a3a5c01f812b1dfe0024b0d8039012e157c026809d0c5e18cc00285ad1dba0e5415488431096211c16c884d0f8622bc0c18ee707d20c0417f8ef500fa5114a3794870f9e59a204ec12b01c500761fe83f91df63bc400e846b097d007675d809d05223b741fe8efb07f23bc42348f0107da3bd401f845d08a23be477b9423021e2e5c25d801d100102760e2804d019a3c2475d809d097e0c1417f8f0101523b9a066c3fd013a0bf475d8031097e1424944830505fe3c04773867104062cf2054c03f0eee586a04ec009007f0134b7683410cae00fc778857307f20fdc1fa83e71d2e3bfc2b88efb1dea1afc2dd85c700fa0a6434d86ef284a09b4780874906de46e425d96e2807f1a6c7808bd108c63be2002c55b051602542ef825b0c5e16b42d0804d000a073c14c829b12fa481a002c6311a6e027433386330cca074c40986691dee166c1458ebb000a093c17e82ff007e12fc0e38ef0813b196c026862f0b3602542ef825b1dce586c00281cf05320c8c17e82af11e20b6a043c381255e2fba03fc5c9012e3bc42af80391a562cdc45682f11346213477a94710b6900fe2ad85ad0c622fbc14488eb0ffd002675d961b02563bfc002800900fe0a6c1548edd0b92235474b83f905ce00fc778407f82563bfc00480971d7615849cf807f1d2e479c3f788af23ca3bd41f389a3152101fe9cf801d02563bfc00483f91521007677983f9003900260958571010e2952002c12b1dfe025c75d824f0ac2586c026862f0b5a18c431985a10b5602a440d8edd01c2) (q (ReplayFast.packedGroup 6 0x3d9c1384101802a1944080403f8cae00fa080c2c11ab60a6201fc973007d029e05e8797002a194454182432d661c3c1324071814e012605e8001009205bc32b807105820294145810080e3106c03880490c921e7400a86512d661b8414c823d03e2245207cc03b0c1203e409e8bc517ba2ebc03992410f0e2aa207cd4f701f20772108c13d178a2f745d7807319990776a7b8523112e1f2c5d49343026d023e00a8651050a0b22038c0490cae023a024c65705d6586c32480710cae0b84175893f0dee012433e82e30836108c11885b5028a01dc1618101058209140ee9667097a2ac464e40718cae1e7437a86b70d6a0b84175841b146e0514b428649002a194401981e10af6170c00a86510c5e4da40389277223a084431d8b371f720b9a175c2e11eae01241708657067e0ce40b196cb097e4a0417242e385c2195c3ce8423002a1944270840505d60b8c0f083e107150b8e32482e10ca2138432b82eb05c60bc4211893f05da26e406842f18cae106ca5a8a37067e5b2a171c6510cae1384175841b05c616d4b0d42ed802a194420285d705820bb41f1871926450bb600a865105d10bae024893885c7195c170814508460242170c6570a6600fa07dcec90cbe03ea081ccf519461e340814173802a19440b9426184c240ca164ce4b1ecd088e168902b08b212fa0cdc0150ca2066c76c40c3818603ba03fc01500fe186a021c3150662136a00ac04302de010c00a96ed07fa359c111422992ba08a2021c65700850b0e6518cef0f26040a0cac19522d9069e32881a71d8d07ae59b961c8087108c0f583f92b3e0ff4000804309ed07ae17183f909360ff400082fd017a010c145810103d6240c14284f51da90a2e13482c884a7154c039828a832b3c94129905480ff06541f4807e857f235cb4f42ad8ae20f1c4ec4027804e2d6a14fc3ed053d0a8652f86bf0552237a14ec303053a0c9c17e8b3b245256e438c8051050d0a7617e91f716750a1e35f91a314bd09a6002826184a6025a127c1b70fc908fe14c828684731e042d582390eb61d5ca9086ce84731e0431e88bb1172232c45a82ac844b094c84241f582c6001209dd71d0f3e58fc09d96fc83df5bb40a241a78582090a0bcd71d047e16fc8b6415f89664d72084c19318563084084817902be2d1c0fb81ef1842057c5a38109032630ac05281cb0b52069cb328c28834f05e40d38c21014a072c084819318561e242d480950256031c1168505080a0f4411c41a7984204240c98c2b03ea089428280a5039606c425981a6844b30840bc815f168e07dc0c98c2b021207be0f78c2e83eb057c5a38179032630ac08480c718521e3c27889e2834f129c612414b87324b72084cc23034e064c6158c21014a30bc0af8b47083230a4084814b279a2f9c448874b1106018c1e8932f184d069e611817902be2d1c0fb8c21034e072c0c98c2b083230a4218875702be2d1c06e862b032630ac6108789083230a40848063082e309c1e88622834f072c0c98c2b02f22f9c309815f168e07dc2188419185106762d596bf2a3e1d6c3d441938846064c61781791852093c0af8b4718424f3444b87cb08364d0c6114193884630846148179014a072c20d82b91845057e0208c20821330ac2d68108829730a40bc878f049e58f2084cc2902f230ac1cc878f049e01cc254885881a706441f3874a814b0cfc024812b0e9226941fa80a5096a3eac0b3829c814b04ac02487490f2a17bc20489a50e161c240d78d5f04d2283c1fa814b26d2488c94296f72859012634d834105c25c7402481f503210126376812b05c21e543a381f50d261c3c069800f00921afc0528693009204ac445819d2c35003e007937681a704ac0fa82870672283c069837f07da222a069c1a70f2a1c3c34a8339120a067408492530d26064c2fa8fab01a60892084c1f505c21a5416187950256057c1a08339050e580c3a382bf0e1e1c3450782a104c2037408442618d2a0b0c0fa82e10256057c36e828706720afcb0187950e8e1c343a096f70d2609842cc922307590afe911824311160abc513422585c21e5409582eb0e8d07d617086510f2a1d1c20d86ed008607d41f2800f003e0afc17541f58d261a341a48225007e06761768165033a18d417084b51f5607d20cec2e10d261a340ce83492e3a0642176c12b05c2580ca14893f02c60b842aa82eb8e7a26d2174c07f05310b8634686930e6a0b841a4893e85cb41dc2328fa685c31cd417081a7127d0b4e16989b900ba567a170c50503210b6616c804e85a70ec44dc400b801636e2164c99905a10afe34a855081eb07f407a42338ca208ca0eec1dd0b1909ee3288aa682ab00c40aa421b8ca228a2101c12b247906ee148876080cb04ac032418f82560c220b9c2851515045610d851481cb077417d40a58e664e72041c27b0a3901fe3288b8e8083080c01880010106010434d85bf008a1da40c7933f2d460292020c001008202ec35f404180020104104807f025600c435f8a5f0382222c270895f0b5a039203fc083008200041048203006201fc02281af141e1afc05d817312ca045407084750b0505ce23a83390082080c0188a2305e6155499f41158c56064203fc031022a0adc03f414d80622aba08ac0010d7d020e00080310106045400082be822b045437886f30002080c02280411b92) (ReplayFast.packedGroup 6 0xc420941b98352069e1a081a6836f0ce40d4ccf50956045c0168cf503fe06720d3d3651945068e2d580fe8337171ca43829323c1000600082a0832b00041434193800208fa0c8c0010549034e00080d2809b0004026402d800200b2040c001010101160008044821b0004086418f800209e20b9c001047502ce00080b2825f0004097416b8002073a046c0010119039e00080e681130004044416980020a5a0abc0010565018e000806280c30004030414780020a220a0c001141d04f6000827e826b0004ac24131800217a2088c00104f904160008b74820700044c941018002362a07cc0011b550396000824681bf00046c340d180021da2066c0011a8102f600081c8816f000494f40b180020642053c001169d027e0008bfe811f00045f6408b80023102041c001195501fe0008d0680ef0004088407580020412038c00116b901a60008cc880bf000462a405d8002330a028c001190901260008cbc8087000460540398002033201ac00118b9007e0008d188033000468e40178002293a00ac0011969004e0008b80801f0004665400d8002297a004c0010d7d001ea26879b066a2412000c0010a66004a000c00100ee0024003800d062a1a6c0b9400d800201dc009943f02e5001e00082850012194400a8f67011e01dc00988a92c36012403840018026005c16080150ca20a641fa800f0c92195c1f386590836012403b80bd057e001c29d853d048a00041418ab5010500060248013002a0024328829907ea003c15f83e708360004211931b04e60e2c761816301be010c0b540078092004c00a80090ca20a6400782bf00ee000421194b1236a0e5c18a895d001a31340d184db06a201fc2fd891512960e2c0038194801f194402f87490466003c1414017809202f400984230ca20fd432b80170e9250a454a801914f9005e20d8423009202f4000860901a2084409e8bb300724d92009c0bd00ee005c2118013003e126c0b78bd102e629f200fc0130846012455e8001002e106c32b8035003e04d201accd501fe328413381de803f00042118035013e007c1094035884600d464e8cd903e6334a01ac42300922af400a8651003e046464b8ac329b22f8c520401f895653da009c04900ee004c0b7849b002e108c32b8173003302c410085af00e63bf2009c017009201dc21180150ca2004c32b801903de0ee44d791990069006600f815726d215540eb80090f2e195c20d86512c0a01dc02480150d220f9413d805109fe44b400c8545296a284200cc21f05a5004e32b89b900ee007c00b86570cb200640a4841b002a19448cc806903ae05a48f5805d296a004c4a5854500ea246426740758836012400b8009084600540c794431576066c108813d06c501a600a8049084619441dc89af006b2914763828d1529007e32b801700ee0124211816303de05cc8cc8a951489006620d80770032005420a89c3083601240008017084619441f88a0d051a03e200cd1992902568452240178596000401a801708460054328850d05d1005e20d801900ee002400a86510f2e55a4a63821b0c96252432b82990582176498381f1014e465400b801f00d224542e080e5075a11140094035806a012400c828500120bf421186510cb217bc081820b0d063ea201ac6510032005400486590c920b0432b857b0532012403b8423006a101403f807509720b4c2ec9307099a020e8ca801f0b8208aa03ac0150ca2101432c86490012195c024807701061764028807509be136c18a8163051501d621d848500ea08ac0b181448107095c8ca8863043e2454264925480ff1c6413a88632d3500d6324865900fe0fa430d8ab906b61b048fc4019802a194400482cb0846012403b800100760b0414c8313061e1a6c33e828508361964324810112ba101405b84ff0e6a0c64353808b0032126c0b7808313462af40dc82370da236ec4638ab7054e325a00cc0150ca2002434d830f009201dc00086490836040414282c10cb2108c14c8405016e13fc39a808b0a8a029c00c94b52c3500660248077002a1944004830f0d36000420d8101080a19242118299058202dc18c83130cb2257414284ff0e6a022c2a286c70292170c053803505fa18bc24988fd003215540d381ef05ce07aa045c0090d361944b02871d00920054189803505fa108c317886309720fc44ff808b0bda245c45987f3045d02de34d8a511aee1434122969d0506075cb0d407786620022038c45704d500fe00e89c305fe381c77490c28013106c32b8071002a194403b803f02623d9c6ff81b7055602dc36186c5075600240388077007e04c400a86510cae37fc0db8f67055602dc3628049084612e415640b78ca200547b38051028224540b582ac807f01c403b803f0cae012400a865105320b2c1608193028e1b0c3628327075604040d4923f03a615e405b8404835328540d481dd82c60a720a3c14700a20cb433c85d906a208820c9c0490846072c0c9878d265605740398c08826302f403880770cae012421181dd027a2f245d9813100e60ad20eec0d717b504f6257932b04020ae45d4403f883616d403880770cae00fc09e800982de002209ec657134500fe02486490cb2279c01f841b0b6a012405b403f80e20c8c20d85b500e201dc32b803f0606058c50a403f8836012400a8651007e101405e81010126)))) (q (q (ReplayFast.packedGroup 6 0x138c2788ce716d61c349b380b0805300a4029812b1ecd014e14282a9049d00a6142800906760a14014800900a601841bf834100ca07a42ff824880cb08240584061850a0cd40044029850a002412781c500220ac4157837d06f600a4114801a80a70a1404983ed07d63d9a008c06102aa093c00883fd077900460de805300c207a4008808500ca0a7c1fe83ff083201d42768ec3066a466203ac07501e2586a03ac81b04a64422032c061010a07a42da90cb043a0dec1be894b00ea0aec0f3812300c901d603a835509150216030801100a60fe4042808f0116072400283412dda04ac130408f812a0224304808f02262edc0fb8611018e03b41a087cd05ba2f02047c06107f20044045cbd11345021631580dd036501860308189010a310c0ed81e50432494a032c6db05560d5a030c06502fe087419d820d066a071400d806106063adc0dd812280c30cec1a0806080eb0aac127406587fa06b2030c69f00a71c3c3cd8160806b1aac250899e8047008c295816700e60d04012869f00364ec40d4402383ee0d04012801b1bf6138427c8073005a06a4a9b8b1100460b6c67340238d0a08e200dc075003601940848341004654c4012812b006a1a7c0e58053066a5bb406f880922fa2fa415e806080eb008c00d806502120d040e584ad006a16a4a9880250d3e014c03996ed042e2dda011c023003601940848341039600d43c48053004a00845a981f72ace106462240358036082400d806502120d0401280352a621a7c05384f500ea019408483412dda037c8bc4075803614ac012803500ca04241a095310d3e01d400d806502120d04ae296ed01be3e3a03ac0650212006c1a080250a5600d4a98869f042a1e9c08682bd1d7213e420c80e72dda037c89780fb1ffd019602981c100ca022c047802d00e601d2047c05300361e4448585ad107230c4410892d00d6094409d833918664ff4607408b8832006a032c01b0832019203ac0530036009401a8ccd011501960298371028e01cc00d81c103fa0094104971d022e13e43c38379125a20e441b808b169230f43fb88b513363cfc48480d518b20962029c01b00a60d040848075004a060c10480fd28fa20ec45e841902ea317c0854053811e072c03a801b00a604240d88109039601d42d5808f003600940c180650e4a3cfa029c5ab09c2014c6fd408f839601d40ba85a9011e006c0de8025030612b487d852b16ed023e08481cb003600940c1802301b254c4032c10900ea006c01281830f06036a011c2090037023c065801b004601940a892cb113a20fc0c3890b0211061e0658065003605440ff8341039612ac0ce406580ca04240119365003501960db81c3007a0af45a140238386006c27084ef09c6019401181ef03c22d4a011c06503be006c27781c3011e0424011826301f9008e00d808f025607640c18c530176008c1e883dd030e31120ecc031056d019600d84e309de070c065860917322e440328008836f070c065801b03b2138427181b703d607bc3048065172107be101870d03562d2a0f5c1b70036076427781c301962d4c5cc81e192ea314a0efc01b0956072c25484ef014a019a0ecc29b001a070c06581d902a200f407e41d9811e006c3c781ff2735070e00d84f10386072c1a0801b26ca04220e3c39900c5030e03680c28387006c25581fb011e13c491a8897117a22544658a1c833b023c065801b033a05420dcc5c50dfa1c048f4408f803606e40e58075019602240e38109057a023c06281c2837306e40e3c1c70036577c0e584ab0469071e00d936509de029401a40cb850a032c00441c38f8200b2065c0cb0d92070606f815dadda025a02fc42f08f5008e280818b038213640e384048037017c0ae8c35038616b40ec801b02120034020879103fa266c4968023169a25b404a8c3f0eae08c40af812f04b64f7c60e401b80be057415e8341066a006c5f541d9986a017c2d681a70011006e00d8c12838705740398c3483730d0408441b1841203620d2c3650d66558a0b5c1a5051e0154ac0415f8256394c0b540fb82c6059c19a82bd04120cec91182430f4e4d741a08153042a1e9c01284f9083206f40738495075a06e4a9b80fa82af4a14a1187090e8504d60f081570bb9009628280248173025c0c884be804b10941168607004a077c3cc960302be27fc0d8937f15fe070c05282090532025405c81d90cfa00b424d81670b1604040818131026a07e427595ff2c22323a05cc425045a181c01281df053202e43cc815f15fe06c40ec852f26fe08240f58a7104aa268a0f5c1c30019077e4aa82910809075e05d826e83a707dcb6141cf850a00220e4c0210bca00b2046c0210b5e02320dcc3f50289045e010879f2e3a045c2aa841909f200ac0dc8d65290223f4b7b41b9841e011425b89b8822f0cfc09d84b70f3e106408b83ab11865a94b658d5e827712dc0a4813b0235045e1078045096e15bc010c1170352328c01680212926335c033841919dd00860108cf50b5600b2010c1a91946045c016890b107a1f740338cef04122db4b8e833f187613e401041b785360032010c02119d106a6016834119ea16ac0d3c1bd012d019e28f80670936240c1a081a880cf06a40d381b900d606dc63a81a9005a1e3c08b8341067e35ec6518c3b08ea45fc99c8067192106e60dc84e11af6) (q (ReplayFast.packedGroup 6 0xe2039643112e1f2c061805d2da6092c43387c30006511202ec1d1030205f416a806f0f7d015600a802d0232009cb218897117a01540588407039e2e9c05d80f502564bd4af282810c1a183c2cd805d00c642048b7816500d1018e5188a2d07d20fd4889867f0f72092a02ecf7307ea3e2a02ac5a70bc618e2022c119005a590c44b88bd008a157c2b28638808b046401696431122220c37e80f5033201141628d5703a2030446696d325aa210c22c8031109a0f6479e40458a8601e403e96d2802f009c0e78017008a01cc5d3805500b714040eb405580e607fc05e802d0a524e045fb8893243222444138067146228b4036806f16aa01448d18c7c80a313cc0cf92b51062502412f8586808b005401380bd039e01dc09b809d023216b4020803b01c608142949363112a224c30988572432049403191a3073204a41e4892f08de4ad201fc0bd001e02746008a052c85005e0068027017a0114a6c81ff002e14a444b87cb01de02fc0288b5500e22d5c9f4862b073200fa028c045004e02f40ff8529112e1f2c075809501c1011600b80e30316073c09b80bb0a02315a00bc027017a00540df801700ee02746248897117a04642d688591e560e640318124802f009c05e94d9002a06fc29488970f9603bc0628017001e32bc60083dd0e9600841cc85ad10b1005e00a81bf004e02f429488970f9603bc06281d101d6030c4499219112a215c0e78045002e01442d683cb038e027a028c02d174e169c2d08bf7146206648d18c7d016a20c402d892e802f009c279809b0702157c00b85ad145a0e5442181211a65005e01381cf002e1f640284045804e13cc06580bd002a06fc29488970f9603bc06280c329b2073c02280b109e606fc29488970f9603bc06080c503aa02fc075889510ee21f4340839910b200b45d3936325c21d6c306860f0902326402a802d0bc62fdc51884f32dee468c2168c7d08e220c402dc67f240d015601685e3146228b404d8bef010e210c09087ab0cfe10dc23940458c16523c041862b013d00fe00a86810161009e065833f002a032c01381bf00ba02946638783003602b43458127190605dc0ca8cba806b02940654027802a009a015c42f09c64b2c44b87cb018622f444888830f1e4904616825d27e601bc03e81b90ce6130c0be87be803b359c0324015839e009400a801d00d6082401585ad00e60274071813709ea00fcb7680a3095a1a0c02280a905ae2344464888110b622d401a82c7011e013a022c683041e12cc0a48b772c2645d201fc015004a00740158073013a1e0c10480e300d65c7419c80f7083213e408f804f0c220694054833f027500ae00a802b2e3a0094010878304122d5408c80f509f2326c37e817b2e4201d2015c025004232843418101002a1e0c08c8419192e024c5e583991176022c4658c99196e1aac366401d81965c7400483fb0a0e13e400a80450b5a032c01f879f004a083c25b833907d201542aa802b014e058cb7b85550722003402d80d5003a357c09a401d872200744e1833f182a031c00d40d58722270c31486250a9e07340b18c1500360074063c2ff2a1a0ed486440a7887e1104aa588fc80ab032c25b820f0a0e13e4022803f07221e7c012800d014e01540a2805b2dee508ca0840a781a21a6c21f8b3280b7016c53840558722015202dc26d13f901560f1879f083214ac0a28d5f118501160538015019600940108783023203d4b8e8339083213e46338c971936184496e81a50732250464c403f841e00fc06383f52a2900fe022803f018e005402a8f0b0b5a046407a820f2a2a106427c8c97029605aa02ac03f008a031c34d828e808b031c02280d1041e545402a84f925090156022803f018e083ca8a83f50d36016a022c20f0672005401f80c72a2a0fd478585ad18ce00940108783023203d41fa820916aa106427c8c971936021430892dd1e1e06941cc8055193100fe06380cb0056058c19f85550672083c022879f007e25dcad4854e807f006c10480251f665b2c9408f5d083252d401f812716a9032e080815c818f05bc00240a784122d52034c88b1d85005605380490832020c27c8077005a01cc012800f04125c7403896ed020201a42598015073613d48a194811e5901a6053804909f25c740808069041201c40168025001e13d42568178814f01dc0168073004a003c104807103ee029c20c808324821f1444192ef2bb2026400a40a7804a003c27484bb00ee00b4039806902021e0434184ad014e005405b94150d561d3a053d6ed004a12cc793917514a2022c20c94b4812718446fe9215235d023e047800c80a30654028408fa34604a2045c4b3041e052424b941727de1af427c843e810b1a2c03ac33f00350196445800c800f001c1814029805201d42d7806480eb00b401485ab00520196364815c80a70cec00d4029850a0024029812b050a019403a802902de0cec0bf89d9003637fc1e0822705a101d603a802980ca00a4b0d407580ca014c014828502de0cec2aa824f04120cd4018801b0022089c1798ac90162243474083c10d3a4092008c0111255014e029802503920194095802922d501961428061837a0022029c053050a0d04004405380c2014cb7680970b3633b4014961b01fe00b4142806b02c6355c04a82f70279018667680ff005a4c54010405399da) (ReplayFast.packedGroup 6 0x4012803b00320bf40b3800d068600bc1f88f89021e3ce48c18049029d009600a811d004a008401c8003008620e440e8085061500e600a82fd2a6e0c2c40e80031072010a011c28b000200e4001803f014a008a025c49b020a025a022c0a50046000a01fc2fd017100e625f801500020bf404b841909464014004804901660642017c015020a415a011c015008620e440e802101224d9434595d316cd00660e7804480270054830904103364132007c0151d7a410482190071e8640ec80e9039070e19a408381148003006c009816f0676586c00d833f001e004c0b6815b02ce002400681cf09360134157888b122a0fe4470802f000200b414d8003004600eca7b810500320392011c11b002a006c16890332026008c36c844709a240a2011c0150445004e00d804b00360cec00d8023067e058c00940238036013cb0d801b067600e400d8023002a0c4c2bd800d055e0a64018830d025a1704055803f032e31ec31d404f809a586a01fc18d05de090471a4039802a002e005902c80470fe414c401582560054030804e802b014401c80550682006c0118015001a013c002869b049a0c0c47682af01d100e614c803900ae014c19f828505fa1fb402696ed007d015e01180150036013c34d81bd000a019412688ec80ab5bb40274039801e0cfc0078023002a006c01c805500ae1a6c7dc80050786181202bc055002a567a02ac01b00461bb40b383028073003c0138141111600e2029c027009d011e06280c90141008e02796ed00a2013c0298051009e04ac00d869b0046033c02381928047005401184be80a71dc4b7540518a2e013e00a826880970cec0044045952a03ca01fc03f049a089201fc0151d9d00e600a961a806f0d040074015825600fc01c80090532005419f800f05fa00fc006803902c604ac154804b062a1a6c01b8044809700542998163061e0a5200ac04b007e002400680390aaa013c19c801504da0bca027c01b007e058c0b7829d007e012c2aa8009001a00e409594a512fe305c34f4015802a0022025c01b00961a6c01f8009001a058c0958039111634a2025c16f02c60a7401fc06b041a014c17e822702de058c19a8341037a003c016804f009600fc486404f82c614cc14a4049801a222c0044037806e1fb2022c5331f4d010e1b9948d02e500e6014806b00720d04007802d066a069c01fc5ab01f203fc639803d057a040c0e9801c8073222402b8d67001a04443b3862b02de02c41fe935c806b04cc00d402b8f1e4e6a008c0310021007600681bd001a0d04007801d180d009e030869b2dda06f42b9802707f20ccc068812b053200341368c4d2369009e1ed943f284e0e4400d84bf05a2008e182880c803f0204007401d805a16ac04b4019ac8233b200bc02d012e0014081802303450056095829880270024b7684bf0a660074172400f802a000c009800f04125bb404b80250b5a0234066803928fa20f43e684fd083201fa00ac00f041200940ae808d067600540c881b4802b057400985ad007201cc0fa40138b5e0572007d6ed01ae003c0ae85ad09520062007d6ed001e003412782cf025600640218039018a01cc0ff80ef0f96225c0b485230f3613843a3870d003e139c0d58012801f00a4007801901120af4a7b8002801f5bb41674003804e003c0658003006a005400b84a909c612749658891110600ac0108b5519320264aec402b804e003c0658003002a005c27192cb1122220c24e84a908ea00ac5e78c7c805710b4b7b8c98802b009c0018015002f12a40164015804e000c00a84a91936016c0044015804e00d400180150952019a00ac027001e07fc01a80bd0006073c00a88932702486427784a903fe2e9c64d8b5517ee468c63e86ff256a119c9df401589de4b2a007c027000612a408c4003806a013c01380bd002a000c01d801714161494448888310d2032c0e78045001e297452c8b5f007e33040158cb92dee25042168399179e0ce46fe8c87233204bc657402b912e1f2c06188bd1122220c33984c100be07b438085cb0b4e16842d6802b0c2d01160018017002a143401380bd0076282c29288970f96032c02780c3117a224c90c8891104e225443e812b039e01140248b59175a28fc521938117f60174031840f128232c464d80d300aa55442d6809b292e01443ad8c81027e09b4097807b003a29ba031c017002a000c01d8027017a282c292804f00924e045fd874b0732326c03993e880bb005c0018049009e009c05e80150076329cab38c9a808b013c01380bd002a000c00b8a0b039e017401d852500e2225c3e58b55008a015202ec04f004e02f400a80030076005c5058525112e1f2c44992191122220c43480cb039e4cbcaec83d1085a5bdc05b938125de10d45d58a3917f20174652806318fe24bc22d92b480c70ce4136863e80bb30b4a6c8ded1bfa0f4c04d8596809f009c05e8015000600ec00b8a0b0a4a224444180cb013a013c07195d9085a5bdc16c40038082000a02ac07301d501162d693630c1a18442908897117a07b444a885700e60b541e781d101825b4c98e91d10495000e00a8199002e009c05e80cb0256073c08c802d145a28c407a8ba700ce37a464d96430dfa4e045fb80bb0162101c02280550bc2000c08c802d2c86224444180f5058a074496a842d08ea5bdc63e8d6d1931))) (q (ReplayFast.packedGroup 4 0xd040068013002d001e17e9569000d004e00a871d0052059c05883f507d2101c00981911f423e4c0cd8f96802f0034001802906820cd400082fd001e059c004802d06fa0dec91e82070e921c34a1d890d031e040c07c8131057a139c4b48ec2801f000c0048017001a0064270871d02a604740148341066a00b41be83fd01620fd400f83e9006613fc20382cd0ef60dfc009815710d6057c0c7810301f204c48c8825b03f61e3c29382bd02f6003c0d08891003a0e5490e861310960a8c3e1804680330d0491e8749274e1c34a59942324aa00541f88c78801b000c1a0800903520034001833501620fa409c400d801a00b200bc003068200241bd8159267e05c40a18019002e007e00a871d000600a41a0833501620fd41f4840707e20dfc0098a3d1d81005e0008341003200a419a802d06fa0dec17e923d2c061c3496080351592063c08180f904ee07ec2c7801680330054014802d0352025c816800d031e040c07c827709c207ec00bc2bd00560072006c015012e40bc0c784f302050026001800106820bf400b4003802a00340008041041200b400c81af067211d4001800900420164a46849b107220743459571060e322c16f8c6e80330034000820905fa012c0a6400d802a008c0b3800d003e0ee2006c023000200940228023005a) (q (ReplayFast.packedGroup 2 0x2c00480051f720f0c010868b0005002e013936880130bf4a7940078a2e006a001c0152069000600a800102c605bc0054001800200dc001400180060004004800d00520294018803d000e03e40c2890c801b0024001800105fa003419a8341007a0044057400d802a0724819400980020bf400780090006) (ReplayFast.packedGroup 1 0x12b00021a6c0de8bd1000e077409580012dda0ce4003869b01a22f4401380a51f9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35904 : (runProg 6 (evenMask 217) (s35904,get4 s35904 0) p35904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h42 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7172,(R u1 Z3 1)⟩,⟨(R u15 Z768 15),Z4460,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1967 102),Z5463,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2795 102),Z6412,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3722,Z7356,(R u1 Z213 1)⟩,⟨Z1074,Z4634,Z1074,Z1074⟩,⟨Z2214,Z5658,Z2214,Z2214⟩,⟨Z2972,Z6688,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z414 1),Z3966,(R (R Z7730 u30 30) u94 94),(R u1 Z414 1)⟩,⟨Z1297,(R Z4849 u100 100),Z1297,Z1297⟩,⟨(R u102 Z2383 102),Z5828,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3136 63),(R (R Z6838 u30 30) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4282,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5190,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6112,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3265 63),Z7026,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7222 u82 82),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4502,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2066 104),(R Z5532 u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2841 127),(R (R Z6519 u30 30) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3769,(R (R Z7442 u30 30) u94 94),(R Z270 u38 38)⟩,⟨(R Z1150 u24 24),Z4703,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2245 42),(R Z5715 u100 100),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3015 u106 106),Z6730,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4012 u100 100),Z7759,(R u42 Z466 42)⟩,⟨(R Z1366 u28 28),Z4896,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2475 u40 40),Z5871,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3185,Z6871,Z3185,Z3185⟩⟩,⟨⟨Z693,Z4318,Z693,Z693⟩,⟨Z1788,Z5349,Z1788,Z1788⟩,⟨(R u20 Z2654 20),Z6159,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u127 Z3297 127),(R Z7051 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7254 u82 82),(R u65 Z62 65)⟩,⟨Z962,Z4534,Z962,Z962⟩,⟨(R Z2131 u106 106),Z5563,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2886,Z6552,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z302 15),Z3831,Z7592,(R u15 Z302 15)⟩,⟨(R u88 Z1212 88),Z4757,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2317,Z5746,Z2317,Z2317⟩,⟨(R u127 Z3061 127),(R Z6759 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4140,Z7790,(R u15 Z531 15)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z5087,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u113 Z2528 113),Z5992,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3224,(R (R (R Z6906 u30 30) u82 82) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R Z722 u94 94),Z4360,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1832,(R Z5380 u100 100),Z1832,Z1832⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6198 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3378,(R (R Z7122 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7290 u82 82),(R u65 Z127 65)⟩,⟨Z1032,(R Z4558 u100 100),Z1032,Z1032⟩,⟨(R u42 Z2149 42),Z5587,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2921 49),Z6615,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z3877,(R (R Z7700 u30 30) u94 94),Z353⟩,⟨Z1242,Z4813,Z1242,Z1242⟩,⟨Z2348,(R Z5778 u100 100),Z2348,Z2348⟩,⟨(R u92 Z3107 92),Z6784,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u76 Z604 76),Z4180,Z7835,(R u76 Z604 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5149 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6034 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3247 63),(R (R Z6987 u30 30) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4410,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1905 102),Z5416,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2755,(R Z6230 u82 82),Z2755,Z2755⟩,⟨Z3460,Z7142,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R Z7179 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),Z4468,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1989,Z5484,Z1989,Z1989⟩,⟨Z2801,Z6448,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z227 65),Z3739,Z7384,(R u65 Z227 65)⟩,⟨Z1083,Z4646,Z1083,Z1083⟩,⟨Z2223,(R Z5664 u100 100),Z2223,Z2223⟩,⟨Z2983,Z6700,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),Z3988,Z7737,(R u65 Z434 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4855,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2390,Z5853,Z2390,Z2390⟩,⟨(R u127 Z3151 127),Z6844,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4294,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5329,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6131,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3269 63),Z7031,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R (R Z7240 u30 30) u82 82) u94 94),(R u65 Z34 65)⟩,⟨(R u20 Z876 20),Z4510,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u104 Z2076 104),Z5538,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2850 127),(R (R Z6524 u30 30) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3792,Z7451,(R u102 Z282 102)⟩,⟨(R u88 Z1156 88),Z4710,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2253 42),Z5728,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3023 63),(R (R Z6737 u30 30) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4034,Z7763,(R Z480 u12 12)⟩,⟨(R u92 Z1375 92),Z4900,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2479 u40 40),Z5960,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3199 u30 30),Z6876,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),Z4326,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1809,Z5365,Z1809,Z1809⟩,⟨Z2664,(R Z6171 u82 82),Z2664,Z2664⟩,⟨Z3316,Z7062,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7262 u82 82),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),Z4538,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2137 42),Z5574,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6563,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z314 15),Z3859,Z7602,(R u15 Z314 15)⟩,⟨(R u88 Z1222 88),Z4767,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2327,Z5750,Z2327,Z2327⟩,⟨Z3071,(R Z6763 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4148,Z7795,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1465,Z5107,Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6008,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3228 u94 94),(R Z6911 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4368,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1839 u40 40),Z5395,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2707 49),(R Z6210 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3394,(R (R Z7126 u30 30) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z7299,Z139⟩,⟨Z1046,(R Z4573 u100 100),Z1046,Z1046⟩,⟨(R u42 Z2153 42),Z5600,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u49 Z2932 49),Z6656,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3881,(R (R Z7709 u30 30) u94 94),(R Z375 u40 40)⟩,⟨Z1259,Z4820,Z1259,Z1259⟩,⟨(R u42 Z2354 42),(R Z5782 u100 100),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3111,Z6809,Z3111,Z3111⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4188,Z7841,(R u92 (R u76 Z608 76) 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5154 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6059 u30 30) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),(R (R Z6991 u30 30) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4422,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5421 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2775,(R (R Z6252 u30 30) u94 94),Z2775,Z2775⟩,⟨Z3467,Z7158,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R Z7187 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4476 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2009 104),Z5515,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2814 63),(R (R Z6499 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3758,Z7394,(R u65 Z238 65)⟩,⟨(R u88 Z1105 88),Z4680,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2236,(R Z5671 u100 100),Z2236,Z2236⟩,⟨Z2998,(R Z6714 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z446 65),Z3998,Z7744,(R u65 Z446 65)⟩,⟨Z1324,(R Z4862 u100 100),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5860,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),Z6851,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4302,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,Z5335,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6139,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7042 u30 30) u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R (R (R Z7245 u30 30) u82 82) u94 94),(R u1 Z38 1)⟩,⟨Z917,(R Z4515 u100 100),Z917,Z917⟩,⟨(R u42 Z2087 42),(R Z5543 u100 100),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2860,(R (R Z6532 u30 30) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u102 Z288 102),Z3816,Z7481,(R u102 Z288 102)⟩,⟨(R u88 Z1162 88),Z4720,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2274,Z5738,Z2274,Z2274⟩,⟨(R u63 Z3036 63),Z6743,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4046,Z7768,(R u76 Z496 76)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z5077,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2503,Z5967,Z2503,Z2503⟩,⟨(R Z3203 u30 30),Z6881,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z708,Z4340,Z708,Z708⟩,⟨(R Z1815 u100 100),Z5370,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2668,(R Z6182 u82 82),Z2668,Z2668⟩,⟨Z3320,(R (R Z7096 u30 30) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7279 u82 82),(R u1 Z91 1)⟩,⟨(R u20 Z980 20),Z4542,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u42 Z2141 42),Z5579,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6583,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3863,Z7631,(R u79 Z331 79)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z4789 u100 100),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2339,(R Z5763 u100 100),Z2339,Z2339⟩,⟨(R Z3094 u28 28),Z6770,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u76 Z593 76),Z4166,Z7809,(R u76 Z593 76)⟩,⟨Z1491,Z5113,Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6018,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3234 63),(R Z6915 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4378,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z5408,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z6215 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3412,Z7131,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3688,(R (R Z7343 u30 30) u94 94),(R u20 Z157 20)⟩,⟨Z1053,(R Z4578 u100 100),Z1053,Z1053⟩,⟨(R u42 Z2157 42),(R Z5614 u100 100),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u113 Z2947 113),Z6667,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3885,(R (R Z7722 u30 30) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1273,Z4824,Z1273,Z1273⟩,⟨(R u42 Z2361 42),(R Z5786 u100 100),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u92 Z3116 92),(R (R Z6829 u30 30) u94 94),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u76 Z613 76),Z4264,Z7845,(R u76 Z613 76)⟩,⟨Z1606,Z5168,Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6084,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),Z6998,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4432 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1958 102),Z5430,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2779 u38 38),Z6272,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3495,Z7162,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,(R Z7199 u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4494,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5520,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6511 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z250,Z3762,(R (R Z7435 u30 30) u94 94),Z250⟩,⟨(R (R Z1127 u82 82) u94 94),Z4692,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2241,(R Z5711 u100 100),Z2241,Z2241⟩,⟨Z3009,Z6721,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z452 65),Z4006,Z7755,(R u65 Z452 65)⟩,⟨Z1355,(R Z4867 u100 100),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5866,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),Z6855,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4310,Z671,Z671⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨Z2645,Z6151,Z2645,Z2645⟩,⟨(R u127 Z3293 127),(R Z7047 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7249 u82 82),(R u1 Z42 1)⟩,⟨(R u20 Z925 20),Z4529,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2109,(R Z5549 u100 100),Z2109,Z2109⟩,⟨(R (R Z2882 u24 24) u40 40),Z6540,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z292 102),Z3827,(R (R Z7584 u30 30) u94 94),(R u102 Z292 102)⟩,⟨Z1174,Z4728,Z1174,Z1174⟩,⟨(R (R Z2289 u100 100) u106 106),Z5742,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3050 127),(R Z6751 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4130,Z7786,(R Z510 u106 106)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z5083,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u49 Z2524 49),(R (R Z5986 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3214,Z6891,Z3214,Z3214⟩⟩,⟨⟨(R Z718 u94 94),Z4352,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1822,(R Z5376 u100 100),Z1822,Z1822⟩,⟨(R Z2695 u84 84),(R (R (R Z6192 u30 30) u82 82) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3326,Z7104,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R Z7285 u82 82),(R u65 Z116 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z4549,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u42 Z2145 42),Z5583,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6595,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,(R (R Z7693 u30 30) u94 94),(R u79 Z343 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4796,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2343,(R Z5774 u100 100),Z2343,Z2343⟩,⟨Z3099,Z6777,Z3099,Z3099⟩⟩,⟨⟨(R u76 Z600 76),Z4173,Z7816,(R u76 Z600 76)⟩,⟨(R Z1495 u94 94),Z5143,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2540 113),Z6026,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3239 63),(R (R Z6935 u30 30) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4400,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),Z5412,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6222 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,Z7135,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3716,(R (R Z7349 u30 30) u94 94),(R u1 Z199 1)⟩,⟨Z1064,(R Z4586 u100 100),Z1064,Z1064⟩,⟨Z2191,Z5640,Z2191,Z2191⟩,⟨(R u113 Z2956 113),Z6679,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3927,(R (R Z7726 u30 30) u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1286,Z4834,Z1286,Z1286⟩,⟨(R u102 Z2376 102),Z5824,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3125 63),(R (R Z6834 u30 30) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4272,Z7850,(R u15 Z621 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5184,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R Z6103 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3260 127),Z7006,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4452,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5458,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2789 102),Z6292,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3512,Z7166,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R Z7173 u82 82),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4462,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1968 102),(R Z5469 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2796 102),Z6419,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z7357,(R u65 Z221 65)⟩,⟨Z1075,Z4636,Z1075,Z1075⟩,⟨Z2217,Z5659,Z2217,Z2217⟩,⟨(R u42 Z2977 42),Z6691,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3978,(R (R Z7731 u30 30) u94 94),(R u1 Z415 1)⟩,⟨Z1298,Z4851,Z1298,Z1298⟩,⟨Z2384,Z5833,Z2384,Z2384⟩,⟨(R u63 Z3137 63),Z6839,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4284,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5191,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6120,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3266 63),Z7028,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7224 u82 82),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4504,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5534,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z6520 u30 30) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3771,Z7444,(R Z272 u38 38)⟩,⟨(R Z1153 u24 24),Z4704,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2247,(R Z5716 u100 100),Z2247,Z2247⟩,⟨(R Z3016 u106 106),(R Z6731 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u42 Z469 42),Z4020,Z7760,(R u42 Z469 42)⟩,⟨(R u92 Z1369 92),Z4897,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2476 u40 40),Z5872,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3191,Z6873,Z3191,Z3191⟩⟩,⟨⟨(R Z694 u30 30),Z4320,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1789,(R Z5353 u100 100),Z1789,Z1789⟩,⟨(R u20 Z2656 20),Z6163,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨(R u127 Z3298 127),(R Z7052 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R Z7255 u82 82),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z4535,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2133 u106 106),Z5564,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2889 88),Z6553,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,Z7594,(R u15 Z305 15)⟩,⟨(R u88 Z1216 88),Z4763,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2318,Z5747,Z2318,Z2318⟩,⟨(R u127 Z3062 127),(R Z6760 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4142,Z7791,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u92 (R Z1442 u84 84) 92),Z5088,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u113 Z2529 113),Z5994,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3225 u94 94),(R Z6907 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4362,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1833,(R Z5381 u100 100),Z1833,Z1833⟩,⟨Z2700,(R Z6199 u82 82),Z2700,Z2700⟩,⟨Z3380,(R (R Z7123 u30 30) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R Z7291 u82 82),(R u65 Z128 65)⟩,⟨Z1037,(R Z4560 u100 100),Z1037,Z1037⟩,⟨(R u42 Z2150 42),(R Z5588 u100 100),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2926 49),Z6619,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z354,Z3878,(R (R Z7701 u30 30) u94 94),Z354⟩,⟨Z1247,Z4815,Z1247,Z1247⟩,⟨(R u42 Z2349 42),(R Z5779 u100 100),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3108,Z6789,Z3108,Z3108⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4182,Z7836,(R u92 (R u76 Z605 76) 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5151 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6035 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),(R (R Z6988 u30 30) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4412,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),Z5417,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2764,(R Z6232 u82 82),Z2764,Z2764⟩,⟨Z3463,Z7143,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R Z7183 u82 82),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4470,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2001 u40 40),Z5506,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,(R (R Z6494 u30 30) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3741,Z7387,(R u65 Z232 65)⟩,⟨Z1086,Z4648,Z1086,Z1086⟩,⟨Z2224,(R Z5668 u100 100),Z2224,Z2224⟩,⟨(R u42 Z2984 42),Z6703,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3992,Z7738,(R u65 Z437 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4856,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u102 Z2394 102),Z5855,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3152 127),Z6845,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4296,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5330 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6132,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3270 63),Z7032,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R (R (R Z7242 u30 30) u82 82) u94 94),Z35⟩,⟨(R u20 Z877 20),Z4512,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5539,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2852 127),(R (R Z6527 u30 30) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3794,Z7457,(R u102 Z283 102)⟩,⟨(R u88 Z1158 88),Z4712,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2254 42),Z5729,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3024 63),Z6738,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4036,Z7765,(R u76 Z486 76)⟩,⟨(R u92 Z1376 92),Z4901,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u104 Z2491 104),(R Z5962 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R Z3200 u30 30),Z6877,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z702,Z4328,Z702,Z702⟩,⟨(R Z1812 u100 100),Z5367,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u20 Z2665 20),(R Z6172 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3317,Z7065,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7264 u82 82),(R u65 Z70 65)⟩,⟨Z969,Z4539,Z969,Z969⟩,⟨(R u42 Z2138 42),Z5575,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u104 Z2897 104),Z6568,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3860,Z7604,(R u15 Z317 15)⟩,⟨(R u88 Z1223 88),Z4785,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2328,Z5751,Z2328,Z2328⟩,⟨Z3085,Z6764,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),(R Z4152 u100 100),Z7796,(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),Z5110,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2533 113),Z6011,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3229 u94 94),(R Z6912 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z729 15),Z4370,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1840 u40 40),Z5404,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2717 49),(R Z6211 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3395,(R (R Z7127 u30 30) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3683,Z7304,Z141⟩,⟨Z1048,(R Z4574 u100 100),Z1048,Z1048⟩,⟨(R u42 Z2154 42),Z5604,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2940 113),Z6659,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3882,(R (R Z7718 u30 30) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1260,Z4821,Z1260,Z1260⟩,⟨(R u42 Z2355 42),(R Z5783 u100 100),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u92 Z3112 92),Z6813,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u76 Z609 76),Z4254,Z7842,(R u76 Z609 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5155 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6060 u30 30) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),Z6992,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4424,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5427,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2776 u38 38),Z6255,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3488,Z7159,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R (R (R Z7191 u30 30) u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),Z4482,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2010 104),Z5517,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2815 63),(R (R Z6500 u30 30) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,Z7395,(R u65 Z239 65)⟩,⟨(R u88 Z1106 88),Z4684,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2237,Z5683,Z2237,Z2237⟩,⟨Z3002,Z6715,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z4000,Z7746,(R u65 Z447 65)⟩,⟨(R u92 Z1330 92),(R Z4864 u100 100),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5863,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6852,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4304,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u42 Z1726 42),Z5336,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2634 113),Z6140,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3274 63),(R Z7043 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R (R Z7246 u30 30) u82 82) u94 94),(R u1 Z39 1)⟩,⟨(R u20 Z922 20),(R Z4516 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u42 Z2089 42),(R Z5545 u100 100),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2870,Z6535,Z2870,Z2870⟩⟩,⟨⟨(R u102 Z289 102),Z3817,Z7486,(R u102 Z289 102)⟩,⟨Z1167,Z4722,Z1167,Z1167⟩,⟨(R u76 Z2275 76),Z5739,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3037 63),Z6745,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z497 76),Z4048,Z7782,(R u76 Z497 76)⟩,⟨(R u92 Z1424 92),(R Z5078 u100 100),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u49 Z2509 49),Z5968,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3208,Z6882,Z3208,Z3208⟩⟩,⟨⟨Z710,Z4346,Z710,Z710⟩,⟨Z1817,Z5371,Z1817,Z1817⟩,⟨Z2678,(R Z6184 u82 82),Z2678,Z2678⟩,⟨Z3321,Z7097,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z7282 u82 82),(R u1 Z92 1)⟩,⟨(R u20 Z986 20),Z4544,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u42 Z2142 42),Z5580,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u104 Z2902 104),Z6584,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R (R Z7688 u30 30) u94 94),(R u79 Z334 79)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4791,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2340,(R Z5764 u100 100),Z2340,Z2340⟩,⟨(R Z3095 u28 28),Z6774,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4168,Z7811,(R u92 (R u76 Z594 76) 92)⟩,⟨Z1492,Z5114,Z1492,Z1492⟩,⟨(R u113 Z2537 113),Z6019,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3235 63),(R Z6916 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4380,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1886,Z5409,Z1886,Z1886⟩,⟨(R u113 Z2733 113),(R Z6216 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3418,Z7132,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3701,(R (R Z7345 u30 30) u94 94),(R u20 Z160 20)⟩,⟨Z1057,(R Z4580 u100 100),Z1057,Z1057⟩,⟨(R u42 Z2159 42),(R Z5615 u100 100),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u113 Z2952 113),Z6672,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3886,(R (R Z7723 u30 30) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1282,Z4825,Z1282,Z1282⟩,⟨Z2364,(R Z5787 u100 100),Z2364,Z2364⟩,⟨(R u92 Z3117 92),(R (R Z6830 u30 30) u94 94),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z618,Z4266,Z7846,Z618⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5179,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2570 113),Z6087,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3256 127),Z6999,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4440,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1960 102),Z5441,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2781,Z6275,Z2781,Z2781⟩,⟨Z3496,Z7163,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R (R (R Z7216 u30 30) u82 82) u94 94),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4496,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5522 u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6512 u30 30) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z3763,(R (R Z7439 u30 30) u94 94),Z258⟩,⟨Z1129,Z4694,Z1129,Z1129⟩,⟨Z2242,(R Z5712 u100 100),Z2242,Z2242⟩,⟨(R Z3012 u106 106),Z6722,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z455,Z4007,Z7756,Z455⟩,⟨Z1357,Z4877,Z1357,Z1357⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5867,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,Z6860,Z3175,Z3175⟩⟩,⟨⟨Z676,Z4312,Z676,Z676⟩,⟨Z1770,Z5341,Z1770,Z1770⟩,⟨Z2647,Z6152,Z2647,Z2647⟩,⟨(R u127 Z3294 127),(R Z7048 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7251 u82 82),(R u1 Z43 1)⟩,⟨(R u20 Z926 20),Z4530,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2122,(R Z5550 u100 100),Z2122,Z2122⟩,⟨(R (R Z2883 u24 24) u40 40),Z6547,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z293 102),Z3828,(R (R Z7585 u30 30) u94 94),(R u102 Z293 102)⟩,⟨Z1181,Z4732,Z1181,Z1181⟩,⟨Z2295,Z5743,Z2295,Z2295⟩,⟨(R u127 Z3051 127),(R (R (R Z6753 u30 30) u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,Z4132,Z7787,Z512⟩,⟨(R u92 (R u76 Z1432 76) 92),Z5084,(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u113 Z2525 113),(R (R Z5987 u30 30) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3215,Z6895,Z3215,Z3215⟩⟩,⟨⟨Z719,Z4354,Z719,Z719⟩,⟨Z1826,(R Z5377 u100 100),Z1826,Z1826⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6194 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3352,(R (R Z7118 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R Z7286 u82 82),(R u65 Z117 65)⟩,⟨Z1023,Z4550,Z1023,Z1023⟩,⟨(R u42 Z2146 42),Z5584,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2912,Z6607,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R (R Z7694 u30 30) u94 94),(R u79 Z344 79)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z4797,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2344,(R Z5775 u100 100),Z2344,Z2344⟩,⟨Z3100,Z6778,Z3100,Z3100⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4174,Z7817,(R u92 (R u76 Z601 76) 92)⟩,⟨(R Z1496 u94 94),Z5144,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2542 49),Z6028,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),Z6936,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4404,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),Z5413,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6223 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3455,Z7136,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3718,(R (R Z7350 u30 30) u94 94),(R u1 Z200 1)⟩,⟨Z1070,(R Z4588 u100 100),Z1070,Z1070⟩,⟨Z2210,Z5650,Z2210,Z2210⟩,⟨(R u113 Z2958 113),Z6683,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3950,(R (R Z7727 u30 30) u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1287,Z4838,Z1287,Z1287⟩,⟨Z2377,Z5825,Z2377,Z2377⟩,⟨(R u63 Z3126 63),(R (R Z6835 u30 30) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4274 u100 100),Z7851,(R u15 Z622 15)⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5186,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R Z2593 u82 82),(R Z6104 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3261 127),Z7007,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4454,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5459,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2791 102),Z6312,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3514,Z7167,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R (R (R Z7177 u30 30) u82 82) u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),Z4464,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1975 102),(R Z5470 u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2798 102),Z6431,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,Z7359,(R u65 Z225 65)⟩,⟨Z1076,Z4640,Z1076,Z1076⟩,⟨Z2218,Z5660,Z2218,Z2218⟩,⟨Z2978,Z6695,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z420 1),Z3980,(R (R Z7732 u30 30) u94 94),(R u1 Z420 1)⟩,⟨Z1308,Z4853,Z1308,Z1308⟩,⟨(R u102 Z2388 102),Z5834,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3139 63),Z6842,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4290,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5313,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2619,(R (R Z6127 u30 30) u94 94),Z2619,Z2619⟩,⟨(R u63 Z3267 63),Z7029,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R (R Z7238 u30 30) u82 82) u94 94),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4506,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5536,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2847 127),(R (R Z6521 u30 30) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3773,Z7449,Z275⟩,⟨(R Z1154 u24 24),Z4706,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2248,Z5726,Z2248,Z2248⟩,⟨(R Z3017 u106 106),Z6732,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z476,Z4028,Z7761,Z476⟩,⟨(R u92 Z1370 92),Z4898,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2477,Z5955,Z2477,Z2477⟩,⟨Z3194,Z6874,Z3194,Z3194⟩⟩,⟨⟨(R Z695 u30 30),Z4322,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1791,Z5360,Z1791,Z1791⟩,⟨Z2658,Z6164,Z2658,Z2658⟩,⟨(R u127 Z3299 127),(R (R Z7057 u30 30) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7256 u82 82),(R u65 Z65 65)⟩,⟨(R Z965 u84 84),Z4536,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2134 u106 106),Z5565,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 Z2891 104),Z6555,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,Z7596,(R u15 Z308 15)⟩,⟨(R u88 Z1217 88),Z4764,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2319,Z5748,Z2319,Z2319⟩,⟨(R u127 Z3063 127),(R Z6761 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4144,Z7793,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,Z5102,Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z5996,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3226 u94 94),(R Z6908 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4364,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1834,Z5393,Z1834,Z1834⟩,⟨(R u49 Z2705 49),(R Z6200 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3392,(R (R Z7124 u30 30) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,Z7294,(R u65 Z129 65)⟩,⟨Z1038,(R Z4568 u100 100),Z1038,Z1038⟩,⟨(R u42 Z2151 42),Z5594,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u49 Z2927 49),Z6623,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z364,Z3879,(R (R Z7702 u30 30) u94 94),Z364⟩,⟨Z1248,(R Z4816 u100 100),Z1248,Z1248⟩,⟨Z2351,(R Z5780 u100 100),Z2351,Z2351⟩,⟨Z3109,Z6790,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z606 76),Z4184,Z7837,(R u76 Z606 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5152 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6036 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3249 127),(R (R Z6989 u30 30) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4419,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z5418,Z1923,Z1923⟩,⟨Z2768,Z6244,Z2768,Z2768⟩,⟨Z3464,Z7144,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R Z7184 u82 82),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4472,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2002 u40 40),Z5510,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z6495 u30 30) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3746,Z7389,(R u65 Z233 65)⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨Z2229,(R Z5669 u100 100),Z2229,Z2229⟩,⟨Z2992,Z6705,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),Z3994,Z7739,(R u65 Z440 65)⟩,⟨(R u92 Z1317 92),Z4857,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2397 u106 106),Z5858,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3153 127),Z6846,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4298,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5332,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6135,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3271 63),Z7034,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R (R (R Z7243 u30 30) u82 82) u94 94),(R u1 Z36 1)⟩,⟨(R u20 Z878 20),(R Z4513 u100 100),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨Z2855,(R (R Z6528 u30 30) u94 94),Z2855,Z2855⟩⟩,⟨⟨Z284,Z3810,Z7458,Z284⟩,⟨(R u88 Z1159 88),Z4716,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2256 42),Z5730,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3025 63),Z6739,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4040,Z7766,(R u76 Z488 76)⟩,⟨Z1393,Z5074,Z1393,Z1393⟩,⟨(R u104 Z2497 104),(R Z5963 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R Z3201 u30 30),Z6878,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z704,(R Z4332 u100 100),Z704,Z704⟩,⟨(R Z1813 u100 100),Z5368,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2666 20),(R Z6174 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3318,Z7067,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3642,(R Z7269 u82 82),(R Z87 u82 82)⟩,⟨(R u20 Z973 20),Z4540,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u42 Z2139 42),Z5576,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u88 Z2898 88),Z6571,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,Z7624,(R u15 Z320 15)⟩,⟨(R u88 Z1224 88),Z4786,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2331,Z5752,Z2331,Z2331⟩,⟨Z3092,(R (R Z6768 u30 30) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),Z4158,Z7804,(R u79 Z556 79)⟩,⟨(R Z1471 u30 30),Z5111,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2534 113),Z6012,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3232 63),(R Z6913 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4372,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1843 u40 40),Z5405,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2719 49),(R Z6212 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3397,Z7128,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3684,(R (R Z7321 u30 30) u94 94),(R u20 Z147 20)⟩,⟨Z1051,(R Z4575 u100 100),Z1051,Z1051⟩,⟨(R u42 Z2155 42),Z5605,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2943 113),Z6660,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3883,(R (R Z7719 u30 30) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1261,Z4822,Z1261,Z1261⟩,⟨Z2358,(R Z5784 u100 100),Z2358,Z2358⟩,⟨(R u92 Z3113 92),Z6815,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4258,Z7843,(R u92 (R u76 Z610 76) 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5156 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6080,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3253 127),Z6995,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4426,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5428,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2777 u38 38),Z6256,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3489,Z7160,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R Z7192 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),Z4484,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2013 104),Z5518,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2820 63),(R (R Z6503 u30 30) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z247,Z3760,Z7396,Z247⟩,⟨Z1112,Z4688,Z1112,Z1112⟩,⟨Z2238,Z5700,Z2238,Z2238⟩,⟨Z3004,Z6716,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z449 65),Z4002,Z7747,(R u65 Z449 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4865 u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5864,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z6853,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4306,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u38 38),Z5337,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2635 113),Z6147,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3291 127),(R Z7044 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R (R Z7247 u30 30) u82 82) u94 94),(R u1 Z40 1)⟩,⟨(R u20 Z923 20),Z4522,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u42 Z2090 42),(R Z5547 u100 100),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z2880 u40 40),Z6536,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z290,Z3823,(R (R Z7578 u30 30) u94 94),Z290⟩,⟨Z1168,Z4724,Z1168,Z1168⟩,⟨(R u76 Z2278 76),Z5740,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3045 127),Z6747,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4126,Z7783,(R u76 Z499 76)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z5080,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u49 Z2510 49),Z5972,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3209,(R Z6884 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z712,Z4348,Z712,Z712⟩,⟨Z1820,Z5372,Z1820,Z1820⟩,⟨Z2684,(R (R (R Z6190 u30 30) u82 82) u94 94),Z2684,Z2684⟩,⟨Z3324,Z7098,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R Z7283 u82 82),(R u1 Z104 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z4546,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u42 Z2143 42),Z5581,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u88 Z2903 88),Z6587,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R (R Z7691 u30 30) u94 94),(R u79 Z340 79)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4794,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2341,(R Z5766 u100 100),Z2341,Z2341⟩,⟨(R Z3096 u28 28),Z6775,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u76 Z595 76),Z4170,Z7812,(R u76 Z595 76)⟩,⟨Z1493,(R Z5138 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z6023,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3237 63),(R (R Z6921 u30 30) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4384 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1892 u38 38),Z5410,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6219 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3420,Z7133,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3704,(R (R Z7347 u30 30) u94 94),(R Z163 u12 12)⟩,⟨Z1058,(R Z4582 u100 100),Z1058,Z1058⟩,⟨(R u42 Z2162 42),(R Z5616 u100 100),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u113 Z2953 113),Z6675,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3895,(R (R Z7724 u30 30) u94 94),(R u88 Z391 88)⟩,⟨Z1283,Z4827,Z1283,Z1283⟩,⟨(R u42 Z2367 42),(R Z5788 u100 100),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3118,(R (R Z6831 u30 30) u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z619 15),Z4268,Z7847,(R u15 Z619 15)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5181,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2572 113),Z6091,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),Z7000,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4448,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5444 u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2782 102),Z6276,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3508,Z7164,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7217 u82 82),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4498,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5528,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z6514 u30 30) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z259,Z3764,(R (R Z7440 u30 30) u94 94),Z259⟩,⟨Z1141,Z4696,Z1141,Z1141⟩,⟨(R u42 Z2243 42),(R Z5713 u100 100),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3013,Z6726,Z3013,Z3013⟩⟩,⟨⟨Z459,Z4008,Z7757,Z459⟩,⟨(R Z1363 u28 28),Z4879,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5869,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,Z6869,Z3177,Z3177⟩⟩,⟨⟨Z689,Z4314,Z689,Z689⟩,⟨Z1786,(R Z5342 u100 100),Z1786,Z1786⟩,⟨Z2652,Z6155,Z2652,Z2652⟩,⟨(R u127 Z3295 127),(R Z7049 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7252 u82 82),(R u1 Z44 1)⟩,⟨Z960,Z4532,Z960,Z960⟩,⟨Z2125,Z5561,Z2125,Z2125⟩,⟨(R (R Z2884 u24 24) u40 40),Z6548,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z294,Z3829,(R (R Z7587 u30 30) u94 94),Z294⟩,⟨(R u88 Z1210 88),Z4752,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2300,Z5744,Z2300,Z2300⟩,⟨(R u127 Z3056 127),(R Z6754 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4136,Z7788,(R u15 Z524 15)⟩,⟨(R u92 Z1433 92),Z5085,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u113 Z2526 113),(R (R Z5988 u30 30) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3217,Z6899,Z3217,Z3217⟩⟩,⟨⟨(R Z720 u94 94),Z4356,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1827,(R Z5378 u100 100),Z1827,Z1827⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6195 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3372,(R (R Z7119 u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R Z7287 u82 82),(R u65 Z118 65)⟩,⟨Z1025,Z4551,Z1025,Z1025⟩,⟨(R u42 Z2147 42),Z5585,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2917 49),Z6611,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R (R Z7695 u30 30) u94 94),(R u79 Z346 79)⟩,⟨Z1235,Z4799,Z1235,Z1235⟩,⟨Z2345,(R Z5776 u100 100),Z2345,Z2345⟩,⟨(R u92 Z3101 92),(R (R Z6782 u30 30) u94 94),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u76 Z602 76),Z4176,Z7833,(R u76 Z602 76)⟩,⟨(R Z1497 u94 94),Z5145,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),Z6031,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),Z6941,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4406,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),Z5414,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2750,(R Z6226 u82 82),Z2750,Z2750⟩,⟨Z3456,Z7140,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,(R (R Z7351 u30 30) u94 94),(R u1 Z201 1)⟩,⟨Z1071,Z4628,Z1071,Z1071⟩,⟨Z2211,(R Z5653 u100 100),Z2211,Z2211⟩,⟨Z2965,Z6684,Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3954,(R (R Z7728 u30 30) u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1288,(R Z4839 u100 100),Z1288,Z1288⟩,⟨Z2378,Z5826,Z2378,Z2378⟩,⟨(R u63 Z3127 63),(R (R Z6836 u30 30) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4275 u100 100),Z7852,(R u15 Z631 15)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5187,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2594,Z6107,Z2594,Z2594⟩,⟨(R u127 Z3263 127),Z7022,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4456,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5460,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2793 102),Z6344,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3515,Z7169,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R Z7178 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),Z4466,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,(R Z5471 u100 100),Z1977,Z1977⟩,⟨(R u102 Z2799 102),Z6432,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3738,Z7361,(R u65 Z226 65)⟩,⟨Z1082,Z4644,Z1082,Z1082⟩,⟨Z2219,Z5662,Z2219,Z2219⟩,⟨(R u42 Z2981 42),Z6697,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3986,Z7736,(R u1 Z426 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4854,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u102 Z2389 102),Z5835,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3140 63),Z6843,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4292,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5327,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6128 u30 30) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3268 63),Z7030,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R (R Z7239 u30 30) u82 82) u94 94),(R u65 Z32 65)⟩,⟨(R u20 Z875 20),Z4508,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5537,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z6522 u30 30) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z281,Z3774,Z7450,Z281⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨Z2250,Z5727,Z2250,Z2250⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R u42 Z478 42),Z4032,Z7762,(R u42 Z478 42)⟩,⟨(R u92 Z1371 92),Z4899,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2478 u40 40),Z5959,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3198,Z6875,Z3198,Z3198⟩⟩,⟨⟨(R Z696 u30 30),Z4324,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1808,(R Z5363 u100 100),Z1808,Z1808⟩,⟨(R u20 Z2660 20),Z6168,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨(R u127 Z3300 127),Z7058,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7260 u82 82),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z4537,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,Z5573,Z2135,Z2135⟩,⟨(R u88 Z2892 88),Z6559,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,Z7600,(R u15 Z309 15)⟩,⟨(R u88 Z1218 88),Z4765,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2326,Z5749,Z2326,Z2326⟩,⟨Z3068,(R Z6762 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4146,Z7794,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1464,Z5104,Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z5999,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3227 u94 94),(R Z6909 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4366,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1838,Z5394,Z1838,Z1838⟩,⟨(R u49 Z2706 49),(R Z6203 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3393,(R (R Z7125 u30 30) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R (R Z7296 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z1045,(R Z4572 u100 100),Z1045,Z1045⟩,⟨(R u42 Z2152 42),(R Z5598 u100 100),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u49 Z2930 49),Z6655,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3880,(R (R Z7704 u30 30) u94 94),(R Z374 u24 24)⟩,⟨Z1254,Z4818,Z1254,Z1254⟩,⟨Z2352,(R Z5781 u100 100),Z2352,Z2352⟩,⟨(R u92 Z3110 92),(R (R Z6807 u30 30) u94 94),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4186,Z7839,(R u92 (R u76 Z607 76) 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5153 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6040,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3250 127),(R (R Z6990 u30 30) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4420,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5420,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2771,(R (R Z6250 u30 30) u94 94),Z2771,Z2771⟩,⟨Z3465,Z7151,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R Z7186 u82 82),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4474 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z2004 104),(R Z5511 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2811 63),(R (R Z6496 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7392,(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4678,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2230,(R Z5670 u100 100),Z2230,Z2230⟩,⟨Z2995,Z6713,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z441 65),Z3996,Z7740,(R u65 Z441 65)⟩,⟨(R u92 Z1318 92),Z4858,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5859,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),Z6847,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4300,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5334,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6136,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3272 63),Z7035,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R (R (R Z7244 u30 30) u82 82) u94 94),(R u1 Z37 1)⟩,⟨Z889,(R Z4514 u100 100),Z889,Z889⟩,⟨(R u42 Z2084 42),Z5541,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2859,(R (R Z6531 u30 30) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z287,Z3813,Z7480,Z287⟩,⟨(R u88 Z1161 88),Z4718,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2259,Z5731,Z2259,Z2259⟩,⟨(R u63 Z3030 63),Z6742,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z491,Z4044,Z7767,Z491⟩,⟨(R u92 Z1421 92),Z5075,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u104 Z2498 104),(R Z5964 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R Z3202 u30 30),Z6880,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z706,Z4338,Z706,Z706⟩,⟨(R Z1814 u100 100),Z5369,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2667 20),(R Z6175 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3319,(R (R Z7071 u30 30) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7278 u82 82),Z88⟩,⟨(R u20 Z974 20),Z4541,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u42 Z2140 42),Z5577,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u88 Z2900 88),Z6580,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3862,Z7626,(R u79 Z328 79)⟩,⟨(R u88 Z1228 88),Z4788,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2338,(R Z5762 u100 100),Z2338,Z2338⟩,⟨(R Z3093 u28 28),Z6769,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z557 79),Z4160,Z7807,(R u79 Z557 79)⟩,⟨Z1490,Z5112,Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6015,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3233 63),(R Z6914 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4374,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1844 u40 40),Z5406,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2727 113),(R Z6214 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3399,Z7129,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3686,Z7327,(R u20 Z153 20)⟩,⟨Z1052,(R Z4576 u100 100),Z1052,Z1052⟩,⟨(R u42 Z2156 42),(R Z5613 u100 100),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2946 113),Z6663,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3884,(R (R Z7720 u30 30) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1268,Z4823,Z1268,Z1268⟩,⟨(R u42 Z2360 42),(R Z5785 u100 100),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u92 Z3115 92),Z6817,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4262,Z7844,(R u92 (R u76 Z611 76) 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5166,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),Z6083,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),Z6996,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4428,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1957 102),Z5429,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2778 u38 38),Z6263,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3491,Z7161,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R Z7197 u82 82),(R u65 Z24 65)⟩,⟨Z811,Z4492,Z811,Z811⟩,⟨Z2029,Z5519,Z2029,Z2029⟩,⟨(R u63 Z2824 63),(R (R Z6504 u30 30) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z249,Z3761,(R (R Z7434 u30 30) u94 94),Z249⟩,⟨(R u88 Z1118 88),Z4690,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2240,(R Z5709 u100 100),Z2240,Z2240⟩,⟨Z3006,(R (R Z6720 u30 30) u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z450 65),Z4004,Z7754,(R u65 Z450 65)⟩,⟨Z1341,(R Z4866 u100 100),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5865,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z6854,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,Z4308,Z669,Z669⟩,⟨(R (R Z1762 u100 100) u106 106),Z5338,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z6148,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3292 127),(R Z7045 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7248 u82 82),(R u1 Z41 1)⟩,⟨(R u20 Z924 20),Z4524,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u42 Z2093 42),(R Z5548 u100 100),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R Z2881 u24 24),Z6539,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 Z291 102),Z3826,(R (R Z7583 u30 30) u94 94),(R u102 Z291 102)⟩,⟨Z1171,Z4726,Z1171,Z1171⟩,⟨(R u76 Z2287 76),Z5741,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3049 127),(R Z6749 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z502,Z4128,Z7784,Z502⟩,⟨(R u92 Z1427 92),Z5082,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2514 49),(R (R Z5985 u30 30) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3211,(R (R Z6890 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z715,Z4350,Z715,Z715⟩,⟨Z1821,(R Z5374 u100 100),Z1821,Z1821⟩,⟨(R Z2694 u100 100),(R (R (R Z6191 u30 30) u82 82) u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R Z7284 u82 82),(R u65 Z115 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z4548,(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u42 Z2144 42),Z5582,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6591,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R (R Z7692 u30 30) u94 94),(R u79 Z341 79)⟩,⟨(R u88 Z1232 88),Z4795,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2342,(R Z5767 u100 100),Z2342,Z2342⟩,⟨(R Z3097 u28 28),Z6776,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4172,Z7814,(R u92 (R u76 Z599 76) 92)⟩,⟨(R Z1494 u94 94),Z5140,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2539 113),Z6024,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3238 63),Z6929,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4392,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1893 u38 38),Z5411,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6220 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,Z7134,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3710,(R (R Z7348 u30 30) u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨Z1059,(R Z4584 u100 100),Z1059,Z1059⟩,⟨Z2189,Z5639,Z2189,Z2189⟩,⟨(R u113 Z2955 113),Z6676,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3903,(R (R Z7725 u30 30) u94 94),(R u104 Z392 104)⟩,⟨Z1285,Z4833,Z1285,Z1285⟩,⟨(R Z2372 u38 38),Z5823,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3124,(R (R Z6833 u30 30) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),Z4270,Z7848,(R u15 Z620 15)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5183,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2573 113),(R Z6102 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3259 127),Z7004,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4450,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5454 u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2787 102),Z6279,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3510,Z7165,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7218 u82 82),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4500,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2064 104),Z5530,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2840 127),(R (R Z6515 u30 30) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,Z3765,(R (R Z7441 u30 30) u94 94),Z261⟩,⟨Z1142,Z4700,Z1142,Z1142⟩,⟨(R u42 Z2244 42),(R Z5714 u100 100),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3014 u106 106),Z6728,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z465,(R Z4010 u100 100),Z7758,Z465⟩,⟨(R Z1364 u28 28),Z4894,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,Z5870,Z2454,Z2454⟩,⟨Z3182,Z6870,Z3182,Z3182⟩⟩,⟨⟨(R Z692 u30 30),Z4316,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1787,Z5348,Z1787,Z1787⟩,⟨Z2653,Z6156,Z2653,Z2653⟩,⟨(R u127 Z3296 127),(R Z7050 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7253 u82 82),(R u1 Z45 1)⟩,⟨Z961,Z4533,Z961,Z961⟩,⟨(R Z2130 u106 106),Z5562,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6551,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3830,Z7588,Z300⟩,⟨(R u88 Z1211 88),Z4754,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2312,Z5745,Z2312,Z2312⟩,⟨(R u127 Z3057 127),(R Z6755 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4138,Z7789,(R u15 Z525 15)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z5086,(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R u113 Z2527 113),Z5991,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R Z6901 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z721 u94 94),Z4358,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1828,(R Z5379 u100 100),Z1828,Z1828⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6196 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3375,(R (R Z7120 u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R Z7289 u82 82),(R u65 Z126 65)⟩,⟨Z1031,Z4552,Z1031,Z1031⟩,⟨(R u42 Z2148 42),Z5586,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2920 49),Z6612,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3876,(R (R Z7696 u30 30) u94 94),Z349⟩,⟨Z1236,Z4802,Z1236,Z1236⟩,⟨Z2347,(R Z5777 u100 100),Z2347,Z2347⟩,⟨(R u92 Z3106 92),Z6783,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4178,Z7834,(R u92 (R u76 Z603 76) 92)⟩,⟨Z1499,Z5147,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6032,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),(R (R Z6960 u30 30) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4408,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),Z5415,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2753,(R Z6227 u82 82),Z2753,Z2753⟩,⟨Z3458,Z7141,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3721,(R (R Z7352 u30 30) u94 94),(R u1 Z206 1)⟩,⟨Z1072,Z4632,Z1072,Z1072⟩,⟨Z2212,Z5657,Z2212,Z2212⟩,⟨(R u42 Z2971 42),Z6685,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z406,Z3959,(R (R Z7729 u30 30) u94 94),Z406⟩,⟨Z1296,Z4844,Z1296,Z1296⟩,⟨(R u102 Z2382 102),Z5827,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3128 63),(R (R Z6837 u30 30) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4276 u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1659,Z5189,Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6108,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3264,Z7023,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),Z4458,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5461,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2794,(R (R Z6408 u30 30) u94 94),Z2794,Z2794⟩,⟨Z3517,Z7171,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35904 ok35904)
